(** * Between two learning steps, the search makes only finitely many steps
    (Definition 4.1, Lemma 4.2 and Lemma 4.3 of the paper)

    The paper argues with an infinite sequence of sequents and the final classes of the
    labels.  Here is a constructive version of the same argument. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Learned Soundness Star Search.
Import ListNotations.

Lemma dfilter_le {A} (Q Q' : A -> Prop) Qd Qd' l :
  (forall a, In a l -> Q' a -> Q a) -> length (dfilter Q' Qd' l) <= length (dfilter Q Qd l).
Proof.
  unfold dfilter. induction l as [|a l IH]; intros H; simpl; auto.
  assert (IH' := IH (fun b Hb => H b (or_intror Hb))).
  pose proof (H a (or_introl eq_refl)).
  destruct (Qd' a), (Qd a); simpl; try lia; tauto.
Qed.

Lemma dfilter_lt {A} (Q Q' : A -> Prop) Qd Qd' l :
  (forall a, In a l -> Q' a -> Q a) -> (exists a, In a l /\ Q a /\ ~ Q' a) ->
  length (dfilter Q' Qd' l) < length (dfilter Q Qd l).
Proof.
  intros H (a & Ha & HQ & HN). induction l as [|b l IH]; [destruct Ha|].
  pose proof (dfilter_le Q Q' Qd Qd' l (fun c Hc => H c (or_intror Hc))) as Hle.
  assert (Hb := H b (or_introl eq_refl)). unfold dfilter in *. simpl.
  destruct Ha as [->|Ha].
  - destruct (Qd' a), (Qd a); simpl; try lia; tauto.
  - specialize (IH (fun c Hc => H c (or_intror Hc)) Ha).
    destruct (Qd' b), (Qd b); simpl; try lia; tauto.
Qed.

Fixpoint bools (n : nat) : list (list bool) :=
  match n with 0 => [[]] | S n => map (cons true) (bools n) ++ map (cons false) (bools n) end.

Lemma bools_In l : In l (bools (length l)).
Proof.
  induction l as [|b l IH]; simpl; auto. apply in_app_iff.
  destruct b; [left|right]; apply in_map; auto.
Qed.

Section Search.
Variable X : list (nat * nat).
Hypothesis X_pos : forall m n, In (m, n) X -> 1 <= m.
Variable e : nat.
Hypothesis e_pos : 0 < e.
Variable S0 : list form.
Hypothesis S0_ne : S0 <> [].

Notation star := (star e e_pos).
Notation demands := (demands X e e_pos).
Notation is_demand := (is_demand X e).
Notation dhappy := (dhappy e e_pos).
Notation attached := (attached e).
Notation pdesc := (pdesc e).
Notation embp := (embp e).
Notation emb := (emb e).
Notation open := (open e S0).

(** ** Step (3) of the algorithm *)

(** A search state in a round: the current sequent, and its labels in the order in which
    they have been created. *)
Definition sq : Type := tree * list label.

(** Step (2): Γ⋆_k is happy for some k. *)
Definition stop (P : list tree) (st : sq) : Prop :=
  exists k, 1 <= k /\ happy (of_list X) (star P (fst st) (firstn k (snd st))).

(** [k] is the smallest number such that Γ⋆_k has an unhappy demand without an attached
    witness, and [δ] is such a demand. *)
Definition pick (P : list tree) (t : tree) (o : list label) (k : nat) (δ : demand) : Prop :=
  k <= length o /\ In δ (demands P t (firstn k o)) /\
  ~ dhappy P t (firstn k o) δ /\ ~ attached P t δ /\
  forall k', k' < k -> forall δ', In δ' (demands P t (firstn k' o)) ->
    dhappy P t (firstn k' o) δ' \/ attached P t δ'.

Definition enumerates (t : tree) (o : list label) : Prop := forall x, In x o <-> islab t x.

Definition extend (P : list tree) (st st' : sq) : Prop :=
  ~ stop P st /\
  exists k δ N, pick P (fst st) (snd st) k δ /\ In (fst st') (premises S0 (fst st) δ) /\
    open P (fst st') /\ snd st' = snd st ++ N /\ enumerates (fst st') (snd st').

Definition Inv (P : list tree) (st : sq) : Prop :=
  open P (fst st) /\ enumerates (fst st) (snd st) /\ exists o, snd st = [] :: o.

(** The sequents only grow. *)
Definition grows (t t' : tree) : Prop :=
  sim t t' /\ root t' = root t /\
  forall x, islab t x -> islab t' x /\ root (T t' x) = root (T t x) /\ sim (T t x) (T t' x).

Lemma grows_graft t x s : islab t x -> grows t (graft t x s).
Proof.
  intros Hx. split; [apply sim_graft|]. split; [apply root_graft|]. intros y Hy.
  destruct (sub_graft_old t x s _ y _ (islab_T _ _ Hx) (islab_T _ _ Hy)) as [(c & -> & H)|H].
  - split; [eexists; eauto|]. rewrite (T_sub _ _ _ H). split; [apply root_graft|apply sim_graft].
  - split; [eexists; eauto|]. rewrite (T_sub _ _ _ H). split; auto using sim_refl.
Qed.

Lemma premises_graft t δ t' : In t' (premises S0 t δ) ->
  exists x s, t' = graft t x s /\ islab t x.
Proof.
  destruct δ as [x A|m n x ys]; simpl.
  - destruct (sub t x) as [u|] eqn:E; [|intros []]. intros H. apply in_map_iff in H.
    destruct H as (s & <- & _). exists x, s. split; auto. exists u; auto.
  - destruct (sub t x) as [u|] eqn:E; [|intros []]. destruct (sub t (last ys x)); [|intros []].
    intros H. apply in_map_iff in H. destruct H as (s & <- & _). exists x, s. split; auto.
    exists u; auto.
Qed.

Lemma extend_grows P st st' : extend P st st' -> grows (fst st) (fst st').
Proof.
  intros (_ & k & δ & N & _ & H & _). apply premises_graft in H.
  destruct H as (x & s & -> & Hx). now apply grows_graft.
Qed.

Lemma extend_Inv P st st' : Inv P st -> extend P st st' -> Inv P st'.
Proof.
  intros (_ & _ & o & Ho) (_ & k & δ & N & _ & _ & H1 & H2 & H3). split; [auto|split; [auto|]].
  rewrite H2, Ho. simpl. eauto.
Qed.

(** ** Classes (Definition 4.1)

    x ≈_P y iff the trees of x and y have the same [cls]. *)
Definition U (P : list tree) : list (tree * nat) := list_prod (LX P) (seq 0 e).

Definition cls (P : list tree) (t : tree) : fset * list bool :=
  (root t, map (fun q => if embp_dec e e_pos (fst q) (snd q) t then true else false) (U P)).

Definition cls_dec : forall c c' : fset * list bool, {c = c'} + {c <> c'}.
Proof. decide equality; [apply list_eq_dec, bool_dec|apply list_eq_dec, form_eq_dec]. Defined.

Lemma cls_embp P s s' : cls P s = cls P s' -> root s = root s' /\
  forall v, In v (LX P) -> forall i, embp v i s -> embp v i s'.
Proof.
  intros H. injection H as Hr Hm. split; auto. intros v Hv i Hi.
  destruct (cong_small e e_pos i) as (j & Hj & Hc).
  assert (Hin : In (v, j) (U P)) by (apply in_prod; auto; apply in_seq; lia).
  pose proof (ext_in_map Hm _ Hin) as E. simpl in E.
  destruct (embp_dec e e_pos v j s) as [_|HN].
  - destruct (embp_dec e e_pos v j s') as [H'|_]; [|discriminate].
    eapply embp_cong; [apply cong_sym; eauto|auto].
  - exfalso. apply HN. eapply embp_cong; eauto.
Qed.

Lemma cls_emb P s s' : cls P s = cls P s' ->
  forall v, In v (LX P) -> forall i, emb v i s -> emb v i s'.
Proof.
  intros H v Hv i Hi. destruct (cls_embp _ _ _ H) as (Hr & He).
  apply emb_split in Hi. apply emb_split. destruct Hi as [Hi|(Hc & Hh)]; [left; auto|right].
  split; auto. apply hits_inv in Hh. destruct Hh as (H1 & H2). apply hits_make.
  - now rewrite <- Hr.
  - intros w Hw. apply He; auto. eapply LX_kids; eauto.
Qed.

(** Lemma 4.2 *)
Lemma cls_pdesc P s s' t t' : cls P s = cls P s' -> cls P t = cls P t' ->
  pdesc P s t -> pdesc P s' t'.
Proof.
  intros Hs Ht (H1 & H2). split.
  - destruct (cls_embp _ _ _ Hs) as (<- & _). destruct (cls_embp _ _ _ Ht) as (<- & _). auto.
  - intros v Hv i Hi. apply (proj2 (cls_embp _ _ _ Hs)); auto. apply H2; auto.
    eapply cls_emb; [symmetry; exact Ht|auto|exact Hi].
Qed.

Definition allcls (P : list tree) : list (fset * list bool) :=
  list_prod (types S0) (bools (length (U P))).

Lemma cls_all P t : good S0 t -> In (cls P t) (allcls P).
Proof.
  intros H. apply in_prod; [apply (good_inv S0 _ H)|].
  rewrite <- (length_map (fun q => if embp_dec e e_pos (fst q) (snd q) t then true else false) (U P)).
  apply bools_In.
Qed.

(** The number of classes that do not occur among the labels in [V]. *)
Definition occurs P t V (c : fset * list bool) : Prop := exists x, In x V /\ cls P (T t x) = c.
Definition occurs_dec P t V c : dec (occurs P t V c).
Proof. apply existsb_dec. intros x. apply cls_dec. Defined.

Definition unused P t V : nat :=
  length (dfilter (fun c => ~ occurs P t V c) (fun c => not_dec (occurs_dec P t V c)) (allcls P)).

Lemma unused_lt P t V B x : good S0 t -> incl V B -> In x B -> islab t x ->
  ~ occurs P t V (cls P (T t x)) -> unused P t B < unused P t V.
Proof.
  intros Hg HI Hx Hl HN. apply dfilter_lt.
  - intros c _ H (y & Hy & Hc). apply H. exists y; auto.
  - exists (cls P (T t x)). split; [apply cls_all; eapply good_T; eauto|]. split; auto.
    intros H; apply H. exists x; auto.
Qed.

Lemma unused_same P t t' V : (forall x, In x V -> cls P (T t' x) = cls P (T t x)) ->
  unused P t' V <= unused P t V.
Proof.
  intros H. apply dfilter_le. intros c _ HN (y & Hy & Hc). apply HN. exists y. rewrite H; auto.
Qed.

(** The number of times that the classes of the labels in [B] can still change. *)
Definition room P t B : nat :=
  length (dfilter (fun q : label * (tree * nat) => ~ embp (fst (snd q)) (snd (snd q)) (T t (fst q)))
                  (fun q => not_dec (embp_dec e e_pos _ _ _)) (list_prod B (U P))).

Lemma room_le P t t' B : grows t t' -> (forall x, In x B -> islab t x) -> room P t' B <= room P t B.
Proof.
  intros Hg HB. apply dfilter_le. intros (x & (v & i)) Hq HN H; simpl in *. apply HN.
  apply in_prod_iff in Hq. eapply embp_sim; eauto. apply Hg, HB; tauto.
Qed.

Lemma room_lt P t t' B x : grows t t' -> (forall x, In x B -> islab t x) ->
  In x B -> cls P (T t' x) <> cls P (T t x) -> room P t' B < room P t B.
Proof.
  intros Hg HB Hx HN.
  assert (Hm : forall x, In x B -> forall v i, embp v i (T t x) -> embp v i (T t' x)).
  { intros y Hy v i H. eapply embp_sim; eauto. apply Hg, HB, Hy. }
  apply dfilter_lt.
  - intros (y & (v & i)) Hq H0 H; simpl in *. apply in_prod_iff in Hq. apply H0, Hm; tauto.
  - destruct (list_exists_dec (fun q => ~ embp (fst q) (snd q) (T t x) /\ embp (fst q) (snd q) (T t' x))
      (fun q => and_dec (not_dec (embp_dec e e_pos _ _ _)) (embp_dec e e_pos _ _ _)) (U P))
      as [((v & i) & Hin & H1 & H2)|H].
    + exists (x, (v, i)). split; [apply in_prod; auto|]. simpl in *. tauto.
    + exfalso. apply HN. unfold cls. f_equal; [apply Hg, HB, Hx|]. apply map_ext_in.
      intros (v & i) Hq. simpl. specialize (H _ Hq). simpl in H. specialize (Hm x Hx v i).
      destruct (embp_dec e e_pos v i (T t x)), (embp_dec e e_pos v i (T t' x)); auto; tauto.
Qed.

(** ** Steps that do not change the classes of the labels in [V] *)
Definition stepX (P : list tree) (V : list label) (st' st : sq) : Prop :=
  extend P st st' /\ forall x, In x V -> cls P (T (fst st') x) = cls P (T (fst st) x).

(** A general scheme: if all witnesses are among the labels in [B], and there is always
    a class in [B] that does not occur in [V], then we can use an induction hypothesis
    for [B]. *)
Lemma phase2 P V B (J : sq -> Prop) :
  (forall st st', J st -> stepX P V st' st -> J st') ->
  (forall st, J st -> incl V B /\ forall x, In x B -> islab (fst st) x) ->
  (forall st st', J st -> extend P st st' ->
     exists x, In x B /\ ~ occurs P (fst st) V (cls P (T (fst st) x))) ->
  (forall st, J st -> (exists x, In x B /\ ~ occurs P (fst st) V (cls P (T (fst st) x))) ->
     Acc (stepX P B) st) ->
  forall st, J st -> Acc (stepX P V) st.
Proof.
  intros J1 J2 J3 J4.
  assert (H : forall n st, room P (fst st) B <= n -> J st -> Acc (stepX P V) st).
  { induction n as [n IHn] using lt_wf_ind.
    assert (HA : forall st, Acc (stepX P B) st -> room P (fst st) B <= n -> J st -> Acc (stepX P V) st).
    { induction 1 as [st _ IH]. intros Hr HJ. constructor. intros st' Hst'.
      pose proof (extend_grows _ _ _ (proj1 Hst')) as Hg. destruct (J2 _ HJ) as (HV & HB).
      destruct (list_forall_dec (fun x => cls P (T (fst st') x) = cls P (T (fst st) x))
        (fun x => cls_dec _ _) B) as [Hc|(x & Hx & Hc)].
      - apply IH; [split; [apply Hst'|auto]| |eauto].
        pose proof (room_le P _ _ B Hg HB). lia.
      - pose proof (room_lt P _ _ B x Hg HB Hx Hc) as Hlt.
        apply (IHn (room P (fst st') B)); eauto. lia. }
    intros st Hr HJ. constructor. intros st' Hst'.
    assert (HAcc : Acc (stepX P B) st) by (apply J4; eauto; eapply J3; eauto; apply Hst').
    apply (Acc_inv (HA st HAcc Hr HJ) Hst'). }
  intros st. eapply H; eauto.
Qed.

(** ** Demands and witnesses under such steps *)

(** An attached witness that only uses labels in [B]. *)
Definition attachedB (P : list tree) (t : tree) (B : list label) (δ : demand) : Prop :=
  match δ with
  | DF x A => exists i, islab t (x ++ [i]) /\ In (x ++ [i]) B /\ In A (root (T t (x ++ [i])))
  | DP m n x ys => exists c, m = S (length c) /\ islab t (x ++ c) /\
      (forall c1 c2, c = c1 ++ c2 -> c1 <> [] -> In (x ++ c1) B) /\
      pdesc P (T t (x ++ c)) (T t (last ys x))
  end.

Lemma islab_prefix t x c : islab t (x ++ c) -> islab t x.
Proof. intros (s & Hs). rewrite sub_app in Hs. destruct (sub t x) eqn:E; [eexists; eauto|discriminate]. Qed.

Lemma T_app t x c : islab t x -> sub t (x ++ c) = sub (T t x) c.
Proof. intros H. rewrite sub_app, (islab_T _ _ H). auto. Qed.

Lemma attached_B P t o δ : enumerates t o -> (match δ with DF x _ | DP _ _ x _ => islab t x end) ->
  attached P t δ -> attachedB P t o δ.
Proof.
  intros He Hx H. destruct δ as [x A|m n x ys]; simpl in *.
  - destruct H as (c & Hc & HA). apply In_nth_error in Hc. destruct Hc as (i & Hi).
    assert (Hs : sub t (x ++ [i]) = Some c).
    { rewrite T_app; auto. simpl. now rewrite Hi. }
    exists i. split; [eexists; eauto|]. split; [apply He; eexists; eauto|].
    now rewrite (T_sub _ _ _ Hs).
  - destruct H as (j & w & -> & Hd & Ha). destruct (Desc_sub _ _ _ Hd) as (c & Hl & Hc).
    rewrite <- T_app in Hc; auto. exists c. split; [auto|]. split; [eexists; eauto|]. split.
    + intros c1 c2 -> _. apply He. apply islab_prefix with c2. rewrite <- app_assoc. eexists; eauto.
    + now rewrite (T_sub _ _ _ Hc).
Qed.

Lemma B_attached P t B δ : attachedB P t B δ -> attached P t δ.
Proof.
  destruct δ as [x A|m n x ys]; simpl.
  - intros (i & Hl & _ & HA). exists (T t (x ++ [i])). split; auto.
    pose proof (islab_prefix _ _ _ Hl) as Hx. pose proof (islab_T _ _ Hl) as H.
    rewrite T_app in H; auto. simpl in H.
    destruct (nth_error (kids (T t x)) i) eqn:E; [|discriminate]. injection H as ->.
    eapply nth_error_In; eauto.
  - intros (c & -> & Hl & _ & Ha). exists (length c), (T t (x ++ c)). split; [auto|split; auto].
    apply sub_Desc. pose proof (islab_prefix _ _ _ Hl) as Hx. rewrite <- T_app; auto.
    now apply islab_T.
Qed.

Lemma pdesc_child_T P t x i : good S0 t -> islab t (x ++ [i]) -> pdesc P (T t x) (T t (x ++ [i])).
Proof.
  intros Hg Hi. pose proof (islab_prefix _ _ _ Hi) as Hx.
  apply pdesc_child with S0; [eapply good_T; eauto|].
  pose proof (islab_T _ _ Hi) as H. rewrite T_app in H; auto. simpl in H.
  destruct (nth_error (kids (T t x)) i) eqn:E; [|discriminate]. injection H as ->.
  eapply nth_error_In; eauto.
Qed.

(** If all classes of [B] occur in [V], then a demand with a witness in [B] is happy in
    the part of Γ⋆ with the labels in [V]. *)
Lemma witness_path P t V : good S0 t -> forall c x x' z,
  In x' V -> cls P (T t x') = cls P (T t x) -> islab t (x ++ c) ->
  (forall c1 c2, c = c1 ++ c2 -> c1 <> [] -> occurs P t V (cls P (T t (x ++ c1)))) ->
  In z V -> pdesc P (T t (x ++ c)) (T t z) ->
  rpath (edge (star P t V)) (S (length c)) x' z.
Proof.
  intros Hg. induction c as [|i c IH]; intros x x' z Hx' Hc Hl Ho Hz Ha.
  - rewrite app_nil_r in Ha. simpl. exists z. split; auto. apply star_rel.
    split; [auto|split; [auto|]]. eapply cls_pdesc; [symmetry; eauto|reflexivity|auto].
  - change (i :: c) with ([i] ++ c) in *. rewrite app_assoc in *.
    destruct (Ho [i] c eq_refl) as (y & Hy & Hcy); [discriminate|].
    exists y. split.
    + apply star_rel. split; [auto|split; [auto|]].
      eapply cls_pdesc; [symmetry; eauto|symmetry; eauto|].
      apply pdesc_child_T; auto. eapply islab_prefix; eauto.
    + apply (IH (x ++ [i]) y z); auto.
      intros c1 c2 -> Hn. rewrite <- app_assoc. apply (Ho ([i] ++ c1) c2); auto. discriminate.
Qed.

Lemma covered_happy P t V B δ : good S0 t -> (forall x, In x V -> islab t x) ->
  (forall x, In x B -> occurs P t V (cls P (T t x))) ->
  is_demand P t V δ -> attachedB P t B δ -> dhappy P t V δ.
Proof.
  intros Hg HV HB Hd Ha. destruct δ as [x A|m n x ys]; simpl in *.
  - destruct Ha as (i & Hl & Hi & HA). destruct (HB _ Hi) as (y & Hy & Hc).
    exists y. split; auto. split.
    + eapply cls_pdesc; [reflexivity|symmetry; eauto|]. now apply pdesc_child_T.
    + unfold frm. destruct (cls_embp _ _ _ Hc) as (-> & _). auto.
  - destruct Ha as (c & -> & Hl & Hc & Ha). destruct Hd as (_ & Hx & _ & Hs).
    apply witness_path with (x := x); auto.
    + intros c1 c2 E Hn. apply HB. eauto.
    + revert Hx Hs. clear. revert x. induction ys as [|y ys IH]; intros x Hx H; auto.
      rewrite last_cons. apply IH; apply H.
Qed.

Section Step.
Variables (P : list tree) (V : list label) (st st' : sq).
Hypothesis HInv : Inv P st.
Hypothesis HV : forall x, In x V -> islab (fst st) x.
Hypothesis Hst : stepX P V st' st.

Notation t := (fst st).
Notation t' := (fst st').

Lemma step_grows : grows t t'.
Proof. apply (extend_grows P), Hst. Qed.

Lemma step_pdesc x y : In x V -> In y V -> (pdesc P (T t x) (T t y) <-> pdesc P (T t' x) (T t' y)).
Proof.
  intros Hx Hy. destruct Hst as (_ & Hc). split; apply cls_pdesc; auto using eq_sym.
Qed.

Lemma step_root x : In x V -> root (T t' x) = root (T t x).
Proof. intros Hx. apply step_grows, HV, Hx. Qed.

Lemma step_starpath ys : forall x, In x V -> (starpath e P t V x ys <-> starpath e P t' V x ys).
Proof.
  induction ys as [|y ys IH]; intros x Hx; simpl; [tauto|].
  split; intros (Hy & Ha & H); (split; [auto|split; [apply (step_pdesc x y); auto|apply (IH y); auto]]).
Qed.

Lemma step_demand δ : is_demand P t V δ <-> is_demand P t' V δ.
Proof.
  destruct δ as [x A|m n x ys]; simpl.
  - unfold frm. split; intros (Hx & H); split; auto; [rewrite step_root|rewrite step_root in H]; auto.
  - split; intros (H1 & Hx & H2 & H3); (split; [auto|split; [auto|split; [auto|apply (step_starpath ys x); auto]]]).
Qed.

Lemma step_dhappy δ : is_demand P t V δ -> dhappy P t V δ -> dhappy P t' V δ.
Proof.
  destruct δ as [x A|m n x ys]; simpl.
  - intros (Hx & _) (y & Hy & Ha & HA). exists y. split; auto. split.
    + now apply step_pdesc.
    + unfold frm. now rewrite step_root.
  - intros _. apply rpath_mono. intros u v H. unfold edge in *. apply star_rel in H. apply star_rel.
    destruct H as (Hu & Hv & H). split; auto. split; auto. now apply step_pdesc.
Qed.

Lemma last_in x ys : In x V -> starpath e P t V x ys -> In (last ys x) V.
Proof.
  revert x; induction ys as [|y ys IH]; intros x Hx H; auto. rewrite last_cons.
  apply IH; apply H.
Qed.

(** Claim 1 in the proof of Lemma 4.3 *)
Lemma step_attached B δ : is_demand P t V δ -> attachedB P t B δ -> attachedB P t' B δ.
Proof.
  destruct step_grows as (_ & _ & Hg). destruct Hst as (_ & Hc).
  destruct δ as [x A|m n x ys]; simpl.
  - intros _ (i & Hl & Hi & HA). exists i. destruct (Hg _ Hl) as (H1 & H2 & _).
    split; [auto|]. rewrite H2. auto.
  - intros (_ & Hx & _ & Hs) (c & -> & Hl & HB & Ha). exists c.
    destruct (Hg _ Hl) as (H1 & H2 & H3). split; [auto|]. split; [auto|]. split; [auto|].
    pose proof (last_in _ _ Hx Hs) as Hz.
    destruct Ha as (A1 & A2). split.
    + rewrite H2. destruct (Hg _ (HV _ Hz)) as (_ & -> & _). auto.
    + intros v Hv i Hi. eapply embp_sim; [|apply H3]. apply A2; auto.
      apply (cls_emb P (T t' (last ys x)) _ (Hc _ Hz) v Hv i Hi).
Qed.
End Step.

(** Structure of the new branches *)
Lemma ext_shape Ss : forall l Sz rb cs s, In s (ext l Ss Sz rb cs) ->
  exists lz, In lz (types Sz) /\ incl rb lz /\ Desc (length Ss) s (Node lz cs).
Proof.
  induction Ss as [|S' Ss IH]; intros l Sz rb cs s H; simpl in H.
  - apply in_map_iff in H. destruct H as (lz & <- & H). apply dfilter_In in H.
    exists lz. split; [tauto|split; [tauto|constructor]].
  - apply in_flat_map in H. destruct H as (l' & _ & H). apply in_map_iff in H.
    destruct H as (s' & <- & H). destruct (IH _ _ _ _ _ H) as (lz & H1 & H2 & H3).
    exists lz. split; [auto|split; [auto|]]. simpl. econstructor; eauto. simpl; auto.
Qed.

Lemma Desc_parent d t s : Desc (S d) t s -> exists w, Desc d t w /\ In s (kids w).
Proof.
  revert t; induction d as [|d IH]; intros t H.
  - apply Desc_inv_S in H. destruct H as (c & Hc & H). apply Desc_inv_0 in H; subst.
    exists t; split; auto. constructor.
  - apply Desc_inv_S in H. destruct H as (c & Hc & H). destruct (IH c H) as (w & Hw & Hs).
    exists w; split; auto. econstructor; eauto.
Qed.

(** Claim 2 in the proof of Lemma 4.3 *)
Lemma step_new P V st st' δ : Inv P st -> (forall x, In x V -> islab (fst st) x) ->
  stepX P V st' st -> is_demand P (fst st) V δ ->
  In (fst st') (premises S0 (fst st) δ) -> attached P (fst st') δ.
Proof.
  intros HI HV Hst Hd Hp. pose proof (proj1 Hst) as He. pose proof (extend_Inv _ _ _ HI He) as HI'.
  destruct st as (t & o), st' as (t' & o'); simpl in *.
  destruct HI as ((Hg & _) & _). destruct HI' as ((Hg' & _) & _). simpl in *.
  destruct δ as [x A|m n x ys].
  - destruct Hd as (Hx & _). simpl in Hp. pose proof (islab_T _ _ (HV _ Hx)) as Hs. rewrite Hs in Hp.
    apply in_map_iff in Hp. destruct Hp as (s & <- & Hin).
    apply (ext_shape []) in Hin. destruct Hin as (lz & _ & Hi & HD). simpl in HD.
    apply Desc_inv_0 in HD. subst s. simpl.
    rewrite (T_sub _ _ _ (sub_graft_at _ _ _ _ Hs)). exists (Node lz []). simpl.
    rewrite in_app_iff. split; [simpl; auto|]. apply Hi; simpl; auto.
  - destruct Hd as (Hmn & Hx & Hl & Hsp). pose proof (last_in P V (t, o) _ _ Hx Hsp) as Hz.
    simpl in Hp. pose proof (islab_T _ _ (HV _ Hx)) as Hs. pose proof (islab_T _ _ (HV _ Hz)) as Hsz.
    rewrite Hs, Hsz in Hp. apply in_map_iff in Hp. destruct Hp as (s & E & Hin).
    apply ext_shape in Hin. destruct Hin as (lz & Hlz & Hi & HD).
    assert (lz = root (T t (last ys x))) as ->.
    { symmetry. eapply types_incl_eq; eauto. eapply good_root_T; eauto. }
    rewrite <- tree_eta, repeat_length in HD.
    assert (Hs' : sub t' x = Some (Node (root (T t x)) (kids (T t x) ++ [s])))
      by (rewrite <- E; apply sub_graft_at; auto).
    assert (HD' : Desc (S (pred m)) (T t' x) (T t (last ys x))).
    { rewrite (T_sub _ _ _ Hs'). econstructor; [|exact HD]. simpl. rewrite in_app_iff. simpl; auto. }
    destruct (Desc_parent _ _ _ HD') as (w & Hw & Hk).
    exists (pred m), w. split; [pose proof (X_pos _ _ Hmn); lia|]. split; auto.
    assert (Hgw : good S0 w) by (eapply good_Desc; [|eauto]; eapply good_T; eauto; eexists; eauto).
    destruct (step_grows P V (t, o) (t', o') Hst) as (_ & _ & Hgr). simpl in Hgr.
    destruct (Hgr _ (HV _ Hz)) as (_ & Hr & _).
    destruct (pdesc_child e S0 P w _ Hgw Hk) as (A1 & A2). split.
    + now rewrite Hr.
    + intros v Hv i Hvi. apply A2; auto.
      apply (cls_emb P (T t' (last ys x)) _ (proj2 Hst _ Hz) v Hv i Hvi).
Qed.

Lemma firstn_prefix {A} (o N : list A) k : k <= length o -> firstn k (o ++ N) = firstn k o.
Proof. intros H. rewrite firstn_app. replace (k - length o) with 0 by lia. simpl. apply app_nil_r. Qed.

Lemma firstn_incl {A} (o : list A) k k' : k <= k' -> incl (firstn k o) (firstn k' o).
Proof.
  intros H x Hx. replace k with (Nat.min k k') in Hx by lia. rewrite <- firstn_firstn in Hx.
  rewrite <- (firstn_skipn k (firstn k' o)). apply in_app_iff. auto.
Qed.

Lemma demand_mono P t V Y δ : incl V Y -> is_demand P t V δ -> is_demand P t Y δ.
Proof.
  intros HI. destruct δ as [x A|m n x ys]; simpl; [intuition|].
  intros (H1 & H2 & H3 & H4). split; [auto|split; [auto|split; [auto|]]]. clear H2 H3.
  revert x H4. induction ys as [|y ys IH]; intros x H; simpl in *; auto. intuition.
Qed.

(** ** The induction *)
Theorem round_terminates P : forall u k t o, unused P t (firstn k o) <= u -> Inv P (t, o) ->
  k <= length o -> Acc (stepX P (firstn k o)) (t, o).
Proof.
  induction u as [u IHu] using lt_wf_ind. intros k t o Hu HI Hk.
  (* the induction hypothesis, for more classes *)
  assert (IH' : forall V B b st, incl V B -> B = firstn b (snd st) -> b <= length (snd st) ->
            Inv P st -> unused P (fst st) V <= u ->
            (exists x, In x B /\ ~ occurs P (fst st) V (cls P (T (fst st) x))) -> Acc (stepX P B) st).
  { intros V B b (t1 & o1) HXB HB Hb HI1 Hu1 (x & Hx & Hn). simpl in *. subst B.
    assert (Hlx : islab t1 x).
    { destruct HI1 as (_ & He & _). apply He. simpl.
      rewrite <- (firstn_skipn b o1). apply in_app_iff. auto. }
    apply (IHu (unused P t1 (firstn b o1))); auto.
    eapply Nat.lt_le_trans; [|exact Hu1]. apply unused_lt with x; auto. apply HI1. }
  destruct k as [|k0].
  { (* no labels are fixed yet: use the root *)
    simpl in *. apply (phase2 P [] [[]] (fun st => Inv P st /\ unused P (fst st) [] <= u)); auto.
    - intros st st' (H1 & H2) Hst. split; [eapply extend_Inv; [eauto|apply Hst]|].
      eapply Nat.le_trans; [apply unused_same, Hst|auto].
    - intros st _. split; [intros x []|]. intros x [<-|[]]. exists (fst st); auto.
    - intros st st' _ _. exists []. split; [simpl; auto|]. intros (x & [] & _).
    - intros st (H1 & H2) Hx. destruct H1 as (Ho & He & o1 & E).
      apply (IH' [] [[]] 1); auto; try (rewrite E; simpl; auto; lia).
      + intros x [].
      + split; [auto|split; eauto]. }
  remember (S k0) as k eqn:Ek. set (V := firstn k o) in *. set (D := demands P t V).
  set (JJ := fun st : sq => Inv P st /\ V = firstn k (snd st) /\ k <= length (snd st) /\
               unused P (fst st) V <= u /\ forall δ, In δ D <-> is_demand P (fst st) V δ).
  assert (HXl : forall st, JJ st -> forall x, In x V -> islab (fst st) x).
  { intros st ((_ & He & _) & HV & _) x Hx. apply He. rewrite HV in Hx.
    rewrite <- (firstn_skipn k (snd st)). apply in_app_iff. auto. }
  assert (HJJ : forall st st', JJ st -> stepX P V st' st -> JJ st').
  { intros st st' HJ Hst. pose proof (HXl _ HJ) as Hl. destruct HJ as (H1 & H2 & H3 & H4 & H5).
    pose proof (proj1 Hst) as (_ & k1 & d1 & N & _ & _ & _ & HN & _).
    split; [eapply extend_Inv; [eauto|apply Hst]|].
    split; [rewrite HN, firstn_prefix; auto|]. split; [rewrite HN, length_app; lia|].
    split; [eapply Nat.le_trans; [apply unused_same, Hst|auto]|].
    intros δ. rewrite H5. apply (step_demand P V st st'); auto. }
  assert (Hmain : forall N st, length (dfilter (fun δ => ~ attached P (fst st) δ)
             (fun δ => not_dec (attached_dec e e_pos P (fst st) δ)) D) <= N -> JJ st -> Acc (stepX P V) st).
  { induction N as [N IHN] using lt_wf_ind. intros st HN HJ.
    destruct (list_exists_dec (fun δ => ~ dhappy P (fst st) V δ /\ ~ attached P (fst st) δ)
      (fun δ => and_dec (not_dec (dhappy_dec e e_pos P (fst st) V δ))
                        (not_dec (attached_dec e e_pos P (fst st) δ))) D) as [(δ & Hd & Hd1 & Hd2)|Hno].
    - (* there is an unhappy demand of Γ⋆_k without an attached witness *)
      constructor. intros st' Hst. pose proof (HXl _ HJ) as Hl. pose proof (HJJ _ _ HJ Hst) as HJ'.
      pose proof HJ as (H1 & H2 & H3 & H4 & H5).
      pose proof (proj1 Hst) as (_ & k1 & d1 & N1 & Hpick & Hprem & _).
      destruct Hpick as (P1 & P2 & P3 & P4 & P5).
      assert (Hk1 : k1 <= k).
      { destruct (Nat.le_gt_cases k1 k); auto. exfalso.
        destruct (P5 k) with (δ' := δ) as [Hc|Hc]; auto.
        - rewrite <- H2. apply demands_spec. now apply H5.
        - rewrite <- H2 in Hc. auto. }
      assert (Hd1X : is_demand P (fst st) V d1).
      { apply demands_spec in P2. eapply demand_mono; [|eauto]. rewrite H2. now apply firstn_incl. }
      eapply (IHN _ (Nat.lt_le_trans _ _ _ _ HN)); [apply le_n|auto].
      Unshelve. apply dfilter_lt.
      + intros δ' Hd' Hn Ha. apply Hn. apply H5 in Hd'.
        apply B_attached with (snd st). apply (step_attached P V st st'); auto.
        apply attached_B; auto; [apply H1|].
        destruct δ' as [x A|m n x ys]; simpl in Hd'; apply Hl; tauto.
      + exists d1. split; [now apply H5|]. split; auto. intros Hn. apply Hn.
        eapply step_new; eauto.
    - (* all unhappy demands of Γ⋆_k have an attached witness *)
      pose (B := snd st).
      apply (phase2 P V B (fun st1 => JJ st1 /\ B = firstn (length B) (snd st1) /\
               length B <= length (snd st1) /\
               forall δ, In δ D -> dhappy P (fst st1) V δ \/ attachedB P (fst st1) B δ)).
      + intros st1 st2 (J1 & J2 & J3 & J4) Hst. pose proof (HXl _ J1) as Hl.
        pose proof J1 as (H1 & _ & _ & _ & H5).
        split; [eauto|]. pose proof (proj1 Hst) as (_ & k1 & d1 & N1 & _ & _ & _ & HN1 & _).
        split; [rewrite HN1, firstn_prefix; auto|]. split; [rewrite HN1, length_app; lia|].
        intros δ Hd. pose proof (proj1 (H5 δ) Hd) as Hd'. destruct (J4 δ Hd) as [Hh|Hh].
        * left. apply (step_dhappy P V st1 st2); auto.
        * right. apply (step_attached P V st1 st2); auto.
      + intros st1 (J1 & J2 & J3 & J4). pose proof J1 as ((_ & He & _) & _). split.
        * unfold B. destruct HJ as (_ & -> & H3 & _). intros x Hx.
          rewrite <- (firstn_skipn k (snd st)). apply in_app_iff. auto.
        * intros x Hx. apply He. rewrite J2 in Hx. rewrite <- (firstn_skipn (length B) (snd st1)).
          apply in_app_iff. auto.
      + intros st1 st2 (J1 & J2 & J3 & J4) (Hns & _).
        destruct (list_exists_dec (fun x => ~ occurs P (fst st1) V (cls P (T (fst st1) x)))
          (fun x => not_dec (occurs_dec P (fst st1) V _)) B) as [(x & Hx & Hn)|Hall]; [eauto|].
        exfalso. apply Hns. pose proof (HXl _ J1) as Hl.
        pose proof J1 as ((Ho & _) & H2 & _ & _ & H5). exists k. split; [lia|]. rewrite <- H2.
        apply (proj2 (happy_star X e e_pos S0 S0_ne P (fst st1) V (proj1 Ho) Hl)).
        intros δ Hd. apply demands_spec in Hd.
        destruct (J4 δ) as [Hh|Hh]; [now apply H5|auto|].
        apply covered_happy with B; auto; [apply Ho|]. intros x Hx.
        destruct (occurs_dec P (fst st1) V (cls P (T (fst st1) x))) as [Hoc|Hoc]; auto.
        exfalso; eapply Hall; eauto.
      + intros st1 (J1 & J2 & J3 & J4) Hx. pose proof J1 as (H1 & _ & _ & H4 & _).
        apply (IH' V B (length B)); auto.
        unfold B. destruct HJ as (_ & -> & H3 & _). intros x Hx'.
        rewrite <- (firstn_skipn k (snd st)). apply in_app_iff. auto.
      + split; [auto|]. unfold B. split; [now rewrite firstn_all|]. split; [auto|].
        intros δ Hd. destruct (dhappy_dec e e_pos P (fst st) V δ) as [Hh|Hh]; [auto|right].
        destruct (attached_dec e e_pos P (fst st) δ) as [Ha|Ha]; [|exfalso; eapply Hno; eauto].
        apply attached_B; auto; [apply HJ|]. apply HJ in Hd.
        pose proof (HXl _ HJ) as Hl.
        destruct δ as [x A|m n x ys]; simpl in Hd; apply Hl; tauto. }
  apply (Hmain _ (t, o) (le_n _)). split; [auto|split; [auto|split; [auto|split; [auto|]]]].
  intros δ. unfold D. apply demands_spec.
Qed.

(** Lemma 4.3: for a fixed set of learned sequents, Step (3) can be applied only finitely
    often, whatever choices we make. *)
Corollary extend_wf P st : Inv P st -> Acc (fun st' st => extend P st st') st.
Proof.
  destruct st as (t & o). intros HI.
  pose proof (round_terminates P _ 0 t o (le_n _) HI (Nat.le_0_l _)) as H.
  simpl in H. induction H as [st _ IH]. constructor. intros st' Hst. apply IH.
  - split; auto. intros x [].
  - eapply extend_Inv; eauto.
Qed.
End Search.

(** * The sequent Γ⋆, demands, and dead ends (Section 3.5 of the paper) *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Learned Soundness Star.
Import ListNotations.

(** The tree T(x) of the label [x]. *)
Definition T (t : tree) (x : label) : tree :=
  match sub t x with Some s => s | None => Node [] [] end.

(** [x] is a label of [t]. *)
Definition islab (t : tree) (x : label) : Prop := exists s, sub t x = Some s.

Lemma T_sub t x s : sub t x = Some s -> T t x = s.
Proof. unfold T. now intros ->. Qed.

Lemma islab_T t x : islab t x -> sub t x = Some (T t x).
Proof. intros (s & Hs). now rewrite (T_sub _ _ _ Hs). Qed.

Lemma good_T S0 t x : good S0 t -> islab t x -> good S0 (T t x).
Proof. intros H Hx. eapply good_Desc; eauto using sub_Desc, islab_T. Qed.

Section Search.
Variable X : list (nat * nat).
Hypothesis X_pos : forall m n, In (m, n) X -> 1 <= m.
Variable e : nat.
Hypothesis e_pos : 0 < e.
Variable S0 : list form.
Hypothesis S0_ne : S0 <> [].

(** ** Γ⋆ and Γ⋆_k (Definition 3.15), and their demands (Definition 3.16)

    [star P t V] is the part of Γ⋆ in which only the labels in [V] occur.  So this is Γ⋆_k if [V]
    contains the first k labels.  [lpdesc P t x y] is x ◁_P y. *)
Definition frm (t : tree) (x : label) : fset := root (T t x).
Definition lpdesc (P : list tree) (t : tree) (x y : label) : Prop := pdesc e P (T t x) (T t y).
Definition lpdesc_dec P t x y : dec (lpdesc P t x y) := pdesc_dec e e_pos P (T t x) (T t y).

Definition star (P : list tree) (t : tree) (V : list label) : sequent :=
  gstar (frm t) (lpdesc P t) (lpdesc_dec P t) V.
Definition starpath (P : list tree) (t : tree) (V : list label) : label -> list label -> Prop :=
  gpath (lpdesc P t) V.
Definition demands (P : list tree) (t : tree) (V : list label) : list demand :=
  gdemands X (frm t) (lpdesc P t) (lpdesc_dec P t) V.
Definition is_demand (P : list tree) (t : tree) (V : list label) (δ : demand) : Prop :=
  gis_demand X (frm t) (lpdesc P t) V δ.
Definition dhappy (P : list tree) (t : tree) (V : list label) (δ : demand) : Prop :=
  gdhappy (frm t) (lpdesc P t) (lpdesc_dec P t) V δ.

Lemma star_fm P t V x A :
  In (Fm x A) (star P t V) <-> In x V /\ In A (root (T t x)).
Proof. apply gstar_fm. Qed.

Lemma star_rel P t V x y :
  In (Rel x y) (star P t V) <-> In x V /\ In y V /\ pdesc e P (T t x) (T t y).
Proof. apply gstar_rel. Qed.

Lemma demands_spec P t V δ : In δ (demands P t V) <-> is_demand P t V δ.
Proof. apply gdemands_spec. Qed.

Lemma types_ne l : In l (types S0) -> exists A, In A l.
Proof.
  intros H. apply types_spec in H. destruct H as (H & _). destruct S0 as [|A S1]; [congruence|].
  destruct (H A) as [HA|HA]; [left; simpl; auto| |]; eauto.
Qed.

Lemma good_root_T t x : good S0 t -> islab t x -> In (root (T t x)) (types S0).
Proof. intros H Hx. apply (good_inv S0 _ (good_T _ _ _ H Hx)). Qed.

(** In Γ⋆, we only have to take care of the demands. *)
Lemma happy_star P t V : good S0 t -> (forall x, In x V -> islab t x) ->
  (happy (of_list X) (star P t V) <-> forall δ, In δ (demands P t V) -> dhappy P t V δ).
Proof.
  intros Hg HV. apply gstar_happy.
  - intros x Hx. pose proof (good_root_T _ _ Hg (HV _ Hx)) as Ht. now apply types_spec in Ht.
  - intros x Hx E. destruct (types_ne _ (good_root_T _ _ Hg (HV _ Hx))) as (A & H).
    unfold frm in E. rewrite E in H. destruct H.
  - intros x y _ _ (H & _). exact H.
Qed.

(** ** Loops (Definition 3.13)

    A loop of Γ is a relational atom xRy with x ◁_P y, such that y is not a child of x in Γ. *)
Definition loop (P : list tree) (t : tree) (x y : label) : Prop :=
  islab t x /\ islab t y /\ lpdesc P t x y /\ ~ In (Rel x y) (seqt t).

(** Γ⋆ is obtained from Γ by adding all loops of Γ (Definition 3.15). *)
Theorem star_loops P t V x y : good S0 t -> (forall z, In z V <-> islab t z) ->
  (In (Rel x y) (star P t V) <-> In (Rel x y) (seqt t) \/ loop P t x y).
Proof.
  intros Hg HV. rewrite star_rel, !HV. split.
  - intros (Hx & Hy & H). destruct (in_dec item_eq_dec (Rel x y) (seqt t)) as [Hr|Hr]; auto.
    right. split; [auto|split; [auto|split; auto]].
  - intros [Hr|(Hx & Hy & H & _)]; [|auto]. apply seqt_rel in Hr. destruct Hr as (i & s & -> & Hs).
    pose proof Hs as Hs'. apply sub_snoc in Hs'. destruct Hs' as (u & Hu & Hi).
    split; [eexists; eauto|split; [eexists; eauto|]]. rewrite (T_sub _ _ _ Hu), (T_sub _ _ _ Hs).
    apply (pdesc_child e S0); [|eapply nth_error_In; eauto].
    rewrite <- (T_sub _ _ _ Hu). apply good_T; auto. eexists; eauto.
Qed.

(** ** Attached witnesses (Definition 3.16) *)
Definition attached (P : list tree) (t : tree) (δ : demand) : Prop :=
  match δ with
  | DF x A => exists c, In c (kids (T t x)) /\ In A (root c)
  | DP m n x ys => exists j w, m = S j /\ Desc j (T t x) w /\ pdesc e P w (T t (last ys x))
  end.

(** ** Decidability *)
Definition dhappy_dec P t V δ : dec (dhappy P t V δ).
Proof. apply gdhappy_dec. Defined.

Definition attached_dec P t δ : dec (attached P t δ).
Proof.
  destruct δ as [x A|m n x ys]; simpl.
  - apply existsb_dec. intros c. apply mem_dec.
  - destruct m as [|j]; [right; intros (j & w & H & _); discriminate|].
    destruct (desc_ex_dec (T t x) (fun δ w => δ = j /\ pdesc e P w (T t (last ys x)))) as [H|H].
    + intros δ w. apply and_dec; [apply Nat.eq_dec|apply pdesc_dec; auto].
    + left. destruct H as (δ & w & Hd & -> & Ha). eauto.
    + right. intros (j' & w & E & Hd & Ha). injection E as <-. apply H. eauto.
Defined.

(** ** Dead ends: first we replace a path with loops by a real one (Construction 3.17)

    [unloop t δ] is Γ_δ together with δ'. *)

(** The new branch with copies of y, y_1, ..., where the last one gets a copy of its tree. *)
Fixpoint branch (t : tree) (y : label) (ys : list label) : tree :=
  match ys with
  | [] => T t y
  | y' :: ys => Node (root (T t y)) [branch t y' ys]
  end.

Fixpoint newpath (x : label) (k : nat) (n : nat) : list label :=
  match n with 0 => [] | S n => (x ++ [k]) :: newpath (x ++ [k]) 0 n end.

Definition realpath_dec : forall ys x, dec (realpath x ys).
Proof.
  induction ys as [|y ys IH]; intros x; simpl; [left; auto|]. apply and_dec; auto.
  destruct (list_eq_dec Nat.eq_dec y (x ++ [last y 0])) as [E|E]; [left; eauto|right].
  intros (i & ->). apply E. now rewrite last_last.
Defined.

Definition unloop (t : tree) (δ : demand) : tree * demand :=
  match δ with
  | DP m n x (y :: ys) =>
      if realpath_dec (y :: ys) x then (t, δ)
      else (graft t x (branch t y ys), DP m n x (newpath x (length (kids (T t x))) (S (length ys))))
  | _ => (t, δ)
  end.

Lemma last_newpath n : forall x k, last (newpath x k (S n)) x = x ++ k :: repeat 0 n.
Proof.
  induction n as [|n IH]; intros x k; [reflexivity|].
  change (newpath x k (S (S n))) with ((x ++ [k]) :: newpath (x ++ [k]) 0 (S n)).
  rewrite last_cons, IH, <- app_assoc. reflexivity.
Qed.

Lemma realpath_newpath n : forall x k, realpath x (newpath x k n).
Proof. induction n as [|n IH]; intros x k; simpl; eauto. Qed.

Lemma length_newpath n : forall x k, length (newpath x k n) = n.
Proof. induction n as [|n IH]; intros x k; simpl; auto. Qed.

Lemma sub_branch t ys : forall y, sub (branch t y ys) (repeat 0 (length ys)) = Some (T t (last ys y)).
Proof.
  induction ys as [|y' ys IH]; intros y; [reflexivity|]. rewrite last_cons. simpl. apply IH.
Qed.

Lemma copies_refl P t s : good S0 t -> (exists d, Desc d t s) -> copies e P t s s.
Proof.
  intros Hg. induction s as [l ts IH] using tree_ind'. intros (d & Hd).
  constructor; [eauto|auto|]. intros c Hc. exists c. split.
  - apply IH; auto. exists (d + 1). eapply Desc_trans; eauto using Desc_kid.
  - apply pdesc_child with S0; auto. eapply good_Desc; eauto.
Qed.

Lemma copies_branch P t V : good S0 t -> (forall x, In x V -> islab t x) ->
  forall ys y, In y V -> starpath P t V y ys -> copies e P t (branch t y ys) (T t y).
Proof.
  intros Hg HV. assert (HD : forall y, In y V -> exists d, Desc d t (T t y)).
  { intros y Hy. exists (length y). apply sub_Desc, islab_T, HV, Hy. }
  induction ys as [|y' ys IH]; intros y Hy H; simpl.
  - apply copies_refl; auto.
  - destruct H as (Hy' & Ha & H). constructor; [auto|auto|]. simpl.
    intros c [<-|[]]. exists (T t y'). split; auto.
Qed.

Lemma copies_graft P t br t' : good S0 t -> copies e P t br t' ->
  forall a s u, (exists d, Desc d t s) -> sub s a = Some u -> pdesc e P u t' ->
    copies e P t (graft s a br) s.
Proof.
  intros Hg Hbr. induction a as [|i a IH]; intros s u (d & Hd) Hu Ha.
  - simpl in Hu. injection Hu as <-. constructor; [eauto|auto|]. simpl. intros c Hc.
    apply in_app_iff in Hc. destruct Hc as [Hc|[<-|[]]]; [|eauto].
    exists c. split.
    + apply copies_refl; auto. exists (d + 1). eapply Desc_trans; eauto using Desc_kid.
    + apply pdesc_child with S0; auto. eapply good_Desc; eauto.
  - simpl in Hu. destruct (nth_error (kids s) i) as [c0|] eqn:E; [|discriminate].
    constructor; [eauto|auto|]. simpl. intros c Hc. apply In_nth_error in Hc. destruct Hc as (j & Hj).
    rewrite nth_upd_nth in Hj. destruct (nth_error (kids s) j) as [c1|] eqn:E1;
      [|destruct (Nat.eq_dec i j); discriminate].
    assert (Hin : In c1 (kids s)) by eauto using nth_error_In.
    assert (Hd1 : exists d, Desc d t c1) by (exists (d + 1); eapply Desc_trans; eauto using Desc_kid).
    assert (Hac : pdesc e P s c1) by (apply pdesc_child with S0; auto; eapply good_Desc; eauto).
    exists c1. split; auto. destruct (Nat.eq_dec i j) as [->|Hn]; simpl in Hj; injection Hj as <-.
    + assert (c1 = c0) as -> by congruence. eauto.
    + apply copies_refl; auto.
Qed.

(** Lemma 3.18 *)
Lemma unloop_open P t V δ : open e S0 P t -> (forall x, In x V -> islab t x) ->
  is_demand P t V δ -> open e S0 P (fst (unloop t δ)).
Proof.
  intros Ho HV Hd. destruct δ as [x A|m n x [|y ys]]; simpl; auto.
  destruct (_ : dec _); simpl; auto. destruct Hd as (_ & Hx & _ & Hy & Ha & Hs).
  apply copy_lemma with (Δ := t) (Δ' := t); auto. destruct Ho as (Hg & _).
  apply copies_graft with (t' := T t y) (u := T t x); auto.
  - apply copies_branch with V; auto.
  - exists 0. constructor.
  - apply islab_T; auto.
Qed.

Lemma unloop_demand P t V δ : good S0 t -> (forall x, In x V -> islab t x) ->
  is_demand P t V δ -> demand_in X (fst (unloop t δ)) (snd (unloop t δ)).
Proof.
  intros Hg HV Hd. destruct δ as [x A|m n x [|y ys]].
  - destruct Hd as (Hx & H). exists (T t x). split; auto. apply islab_T; auto.
  - destruct Hd as (H1 & Hx & H2 & _). simpl in *. split; [auto|split; [auto|split; [auto|]]].
    exists (T t x). apply islab_T; auto.
  - destruct Hd as (H1 & Hx & H2 & H3). cbn [unloop]. destruct (realpath_dec (y :: ys) x) as [Hr|Hr].
    + split; [auto|split; [auto|split; [auto|]]]. exists (T t (last (y :: ys) x)). apply islab_T, HV.
      clear - H3. rewrite last_cons. destruct H3 as (Hy & _ & H). revert y Hy H.
      induction ys as [|z ys IH]; intros y Hy H; auto. rewrite last_cons. apply IH; apply H.
    + cbn [fst snd demand_in]. split; [auto|split; [|split]].
      * rewrite length_newpath. auto.
      * apply realpath_newpath.
      * rewrite last_newpath. rewrite (sub_graft_new t x _ (T t x)).
        -- rewrite sub_branch. eauto.
        -- apply islab_T; auto.
Qed.

Lemma unloop_dead P t V δ : good S0 t -> (forall x, In x V -> islab t x) ->
  is_demand P t V δ ->
  (forall Δ, In Δ (premises S0 t δ) -> blocked e P Δ) ->
  forall Δ, In Δ (premises S0 (fst (unloop t δ)) (snd (unloop t δ))) -> blocked e P Δ.
Proof.
  intros Hg HV Hd H. destruct δ as [x A|m n x [|y ys]]; auto. cbn [unloop].
  destruct (realpath_dec (y :: ys) x) as [Hr|Hr]; auto. cbn [fst snd].
  destruct Hd as (_ & Hx & _ & H3).
  assert (Hsx : sub t x = Some (T t x)) by (apply islab_T; auto).
  assert (Hz : sub t (last (y :: ys) x) = Some (T t (last (y :: ys) x))).
  { apply islab_T, HV. clear - H3. rewrite last_cons. destruct H3 as (Hy & _ & H). revert y Hy H.
    induction ys as [|z ys IH]; intros y Hy H; auto. rewrite last_cons. apply IH; apply H. }
  intros Δ HM. unfold premises in *. rewrite last_newpath in HM.
  rewrite (sub_graft_at _ _ _ _ Hsx), (sub_graft_new _ _ _ _ _ Hsx), sub_branch in HM.
  rewrite Hsx, Hz in H. rewrite last_cons in H. cbn [root] in HM.
  apply in_map_iff in HM. destruct HM as (s & <- & Hs).
  destruct (H (graft t x s)) as (Θ & HΘ & Hi); [apply in_map; auto|].
  exists Θ. split; auto. eapply into_sim; eauto. apply sim_graft_graft.
Qed.

End Search.

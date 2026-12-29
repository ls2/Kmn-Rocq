(** * Proof search for pseudo-dense logics (Section 7 of the paper, and Theorem 8.1) *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Soundness Kruskal Star Search Termination
  Algorithm.
Import ListNotations.

(** ** Levels

    Let d be the modal depth of F.  Instead of the level i of a label we mostly use
    r = d - i, i.e., the number of levels that are left. *)

Definition le_md (r : nat) (A : form) : Prop := md A <= r.
Definition le_md_dec r q : dec (le_md r q) := le_dec _ _.
(** The formulas that are allowed at a label with [r] levels left are those with
    [relevant (al F r) A]: the relevant formulas of modal depth at most [r]. *)
Definition al (F : form) (r : nat) : list form :=
  dfilter (fun A => md A <= r) (fun A => le_dec (md A) r) (sf F).

Lemma al_In F r A : In A (al F r) <-> In A (subf F) /\ md A <= r.
Proof. unfold al. rewrite dfilter_In, sf_In. tauto. Qed.

Lemma al_closed F r : closedp (al F r).
Proof.
  intros A HA. apply al_In in HA. destruct HA as (HA & Hm).
  destruct A; auto; simpl in Hm; rewrite !al_In; (split; split; [|lia| |lia]);
    (eapply subf_trans; [|exact HA]); simpl; right; apply in_app_iff; auto using subf_refl.
Qed.

Lemma al_modal F r : mok (al F r) (al F (pred r)).
Proof.
  intros A [HA|HA]; apply al_In in HA; destruct HA as (HA & Hm); simpl in Hm; apply al_In;
    (split; [|lia]); (eapply subf_trans; [|exact HA]); simpl; right; apply subf_refl.
Qed.

Lemma md_subf A F : In A (subf F) -> md A <= md F.
Proof.
  revert A; induction F as [a|a|B IHB C IHC|B IHB C IHC|B IHB|B IHB]; intros A H; simpl in H;
    (destruct H as [<-|H]; [auto|]); try contradiction; simpl;
    try (apply in_app_iff in H; destruct H as [H|H]; [apply IHB in H|apply IHC in H]; lia);
    apply IHB in H; lia.
Qed.

Lemma relevant_al F r A : relevant (al F r) A <-> relevant (subf F) A /\ md A <= r.
Proof. unfold relevant. rewrite !al_In, md_neg. tauto. Qed.

(** ** Copies at a higher level (Definition 7.2) *)
Fixpoint trunc (r : nat) (t : tree) : tree :=
  Node (dfilter (le_md r) (le_md_dec r) (root t))
       (match r with 0 => [] | S r' => map (trunc r') (kids t) end).

Lemma sim_trunc r : forall s t, sim s t -> sim (trunc r s) (trunc r t).
Proof.
  induction r as [|r IH]; intros s t H; apply sim_inv in H; destruct H as (H1 & H2);
    apply sim_make; simpl; try (intros q Hq; apply dfilter_In in Hq; apply dfilter_In; intuition).
  - intros c [].
  - intros c Hc. apply in_map_iff in Hc. destruct Hc as (c0 & <- & Hc).
    destruct (H2 _ Hc) as (c' & Hc' & Hs). exists (trunc r c'). split; auto. now apply in_map.
Qed.

Lemma trunc_sim r : forall t, sim (trunc r t) t.
Proof.
  induction r as [|r IH]; intros t; apply sim_make; simpl;
    try (intros q Hq; apply dfilter_In in Hq; tauto).
  - intros c [].
  - intros c Hc. apply in_map_iff in Hc. destruct Hc as (c0 & <- & Hc). eauto.
Qed.

Lemma trunc_trunc r : forall r' t, r <= r' -> sim (trunc r t) (trunc r (trunc r' t)).
Proof.
  induction r as [|r IH]; intros r' t Hr; destruct r' as [|r']; try lia; apply sim_make; simpl;
    try (intros q Hq; apply dfilter_In in Hq; destruct Hq as (Hq & Hm); unfold le_md in *;
         apply dfilter_In; split; [apply dfilter_In; split; auto; unfold le_md; lia|auto]);
    try (intros c []; fail).
  intros c Hc. apply in_map_iff in Hc. destruct Hc as (c0 & <- & Hc).
  exists (trunc r (trunc r' c0)). split; [|apply IH; lia]. apply in_map_iff.
  exists (trunc r' c0). split; auto. now apply in_map.
Qed.

Lemma trunc_le r r' t : r <= r' -> sim (trunc r t) (trunc r' t).
Proof. intros H. eapply sim_trans; [apply (trunc_trunc r r'); auto|apply trunc_sim]. Qed.

Lemma Desc_trunc d : forall r t s, Desc d t s -> d <= r -> Desc d (trunc r t) (trunc (r - d) s).
Proof.
  induction d as [|d IH]; intros r t s H Hr.
  - apply Desc_inv_0 in H; subst. rewrite Nat.sub_0_r. constructor.
  - apply Desc_inv_S in H. destruct H as (c & Hc & H). destruct r as [|r]; [lia|].
    econstructor; [simpl; apply in_map; eauto|]. apply IH; auto. lia.
Qed.

Section Dense.
Variable X : list (nat * nat).
Hypothesis Hdense : forall m n, In (m, n) X -> n < m.
Variable F : form.
Notation al := (al F).
Notation d := (md F).
Notation X' := (of_list X).

(** ** Nice, semi-saturated and not axiomatic sequents (Definition 7.1) *)
Fixpoint dgood (r : nat) (t : tree) : Prop :=
  In (root t) (types (al r)) /\
  match r with
  | 0 => kids t = []
  | S r' => forall c, In c (kids t) -> coh (root t) (root c) /\ dgood r' c
  end.

Lemma dgood_root r t : dgood r t -> In (root t) (types (al r)).
Proof. destruct r; simpl; tauto. Qed.

Lemma dgood_kid r t c : dgood r t -> In c (kids t) ->
  exists r', r = S r' /\ coh (root t) (root c) /\ dgood r' c.
Proof.
  destruct r as [|r]; simpl; intros (_ & H) Hc; [rewrite H in Hc; destruct Hc|].
  exists r. split; auto.
Qed.

Lemma dgood_Desc j : forall r t s, dgood r t -> Desc j t s -> j <= r /\ dgood (r - j) s.
Proof.
  induction j as [|j IH]; intros r t s Ht Hd.
  - apply Desc_inv_0 in Hd; subst. rewrite Nat.sub_0_r. split; [lia|auto].
  - apply Desc_inv_S in Hd. destruct Hd as (c & Hc & Hd).
    destruct (dgood_kid _ _ _ Ht Hc) as (r' & -> & _ & Hg). destruct (IH _ _ _ Hg Hd) as (H1 & H2).
    split; [lia|exact H2].
Qed.

Lemma dgood_make r t : In (root t) (types (al r)) ->
  (forall c, In c (kids t) -> exists r', r = S r' /\ coh (root t) (root c) /\ dgood r' c) -> dgood r t.
Proof.
  intros H1 H2. destruct r as [|r]; simpl; split; auto.
  - destruct (kids t) as [|c ts]; auto. destruct (H2 c) as (r' & E & _); [simpl; auto|discriminate].
  - intros c Hc. destruct (H2 c Hc) as (r' & E & H). injection E as ->. auto.
Qed.

(** Restricting a type *)
Lemma types_restrict r r' l : r' <= r -> In l (types (al r)) ->
  In (dfilter (le_md r') (le_md_dec r') l) (types (al r')).
Proof.
  intros Hr Hl. pose proof (types_spec _ _ Hl) as (H1 & H2 & H3).
  apply dfilter_In. split.
  - apply dfilter_In in Hl. destruct Hl as (Hl & _). clear H1 H2 H3.
    assert (E : al r' = dfilter (fun A => md A <= r') (fun A => le_dec (md A) r') (al r)).
    { unfold Dense.al. induction (sf F) as [|A S IH]; auto. unfold dfilter in *. simpl.
      destruct (le_dec (md A) r) as [Hd|Hd], (le_dec (md A) r') as [Hd'|Hd']; simpl;
        try (destruct (le_dec (md A) r'); try lia); try (now rewrite IH); try lia. }
    rewrite E. clear E. revert l Hl. induction (al r) as [|A S IH]; simpl; intros l Hl.
    + destruct Hl as [<-|[]]. simpl; auto.
    + apply in_app_iff in Hl. rewrite !in_map_iff in Hl.
      unfold dfilter in *. simpl.
      destruct Hl as [(l' & <- & Hl)|(l' & <- & Hl)]; simpl; unfold le_md_dec at 1; simpl.
      * destruct (le_dec (md A) r'); [|now apply IH]. simpl. apply in_app_iff. left. apply in_map, IH; auto.
      * pose proof (md_neg A) as Hmd. destruct (le_dec (md A) r'), (le_dec (md (neg A)) r'); try lia;
          [|now apply IH]. simpl. apply in_app_iff. right. apply in_map, IH; auto.
  - intros A Hq. apply dfilter_In in Hq. destruct Hq as (Hq & Hm). unfold le_md in Hm.
    destruct (H3 _ Hq) as (Hs & Hn). split.
    + assert (HD : forall B, In B l -> md B <= md A -> In B (dfilter (le_md r') (le_md_dec r') l)).
      { intros B HB HmB. apply dfilter_In. split; auto. unfold le_md; lia. }
      destruct A; simpl in *; auto;
        [destruct Hs; [left|right]; apply HD; auto; lia|destruct Hs; split; apply HD; auto; lia].
    + intros H. apply dfilter_In in H. apply Hn. apply H.
Qed.

Lemma coh_restrict r l l' : coh l l' ->
  coh (dfilter (le_md (S r)) (le_md_dec (S r)) l) (dfilter (le_md r) (le_md_dec r) l').
Proof.
  intros H A Hq. apply dfilter_In in Hq. destruct Hq as (Hq & Hm). unfold le_md in Hm.
  pose proof (H _ Hq) as Hc. destruct A; simpl in *; auto. apply dfilter_In; split; auto.
  unfold le_md. lia.
Qed.

Lemma trunc_good r' : forall r t, dgood r t -> r' <= r -> dgood r' (trunc r' t).
Proof.
  induction r' as [|r' IH]; intros r t Ht Hr.
  - simpl. split; auto. eapply types_restrict; [exact Hr|]. now apply dgood_root.
  - destruct r as [|r]; [lia|]. apply dgood_make.
    + apply (types_restrict (S r)); auto. now apply dgood_root.
    + intros c Hc. simpl in Hc. apply in_map_iff in Hc. destruct Hc as (c0 & <- & Hc).
      destruct Ht as (_ & Ht). destruct (Ht _ Hc) as (H1 & H2). exists r'. split; [auto|].
      split; [|apply (IH r); auto; lia]. simpl root.
      replace (root (trunc r' c0)) with (dfilter (le_md r') (le_md_dec r') (root c0)) by (destruct r'; auto).
      now apply coh_restrict.
Qed.

Lemma root_trunc_incl r t : incl (root (trunc r t)) (root t).
Proof. apply (sim_inv _ _ (trunc_sim r t)). Qed.

(** ** The relation x ◁ y, and Γ⋆ (Definition 7.3) *)
Section Tree.
Variable t : tree.
Hypothesis Ht : dgood d t.

Lemma lab_level x : islab t x -> length x <= d /\ dgood (d - length x) (T t x).
Proof. intros H. apply (dgood_Desc _ d t); auto. now apply sub_Desc, islab_T. Qed.

Definition ddesc (x y : label) : Prop :=
  length x = d \/
  (length y <= S (length x) /\
   exists c, In c (kids (T t x)) /\ sim (trunc (d - S (length x)) (T t y)) c).

Definition ddesc_dec x y : dec (ddesc x y).
Proof.
  apply or_dec; [apply Nat.eq_dec|]. apply and_dec; [apply le_dec|].
  apply existsb_dec. intros c. apply sim_dec.
Defined.

Definition dstar : sequent := gstar (frm t) ddesc ddesc_dec (addrs t).
Definition dis_demand (δ : demand) : Prop := gis_demand X (frm t) ddesc (addrs t) δ.
Definition ddemands : list demand := gdemands X (frm t) ddesc ddesc_dec (addrs t).
Definition ddhappy (δ : demand) : Prop := gdhappy (frm t) ddesc ddesc_dec (addrs t) δ.

Lemma addrs_islab x : In x (addrs t) <-> islab t x.
Proof. apply addrs_spec. Qed.

Lemma ddesc_child x i : islab t (x ++ [i]) -> ddesc x (x ++ [i]).
Proof.
  intros H. right. split; [rewrite length_app; simpl; lia|].
  exists (T t (x ++ [i])). split; [|apply trunc_sim].
  pose proof (islab_prefix _ _ _ H) as Hx. pose proof (islab_T _ _ H) as Hs.
  rewrite T_app in Hs; auto. simpl in Hs.
  destruct (nth_error (kids (T t x)) i) eqn:E; [|discriminate]. injection Hs as <-.
  eapply nth_error_In; eauto.
Qed.

(** Lemma 7.4 *)
Lemma ddesc_coh x y : In x (addrs t) -> In y (addrs t) -> ddesc x y -> coh (frm t x) (frm t y).
Proof.
  rewrite !addrs_islab. intros Hx Hy Ha A Hp. unfold frm in *.
  destruct A as [a|a|A B|A B|B|B]; simpl; auto.
  destruct (lab_level _ Hx) as (Lx & Gx). destruct (lab_level _ Hy) as (Ly & Gy).
  assert (Hin : relevant (al (d - length x)) (Dia B)) by (eapply types_spec; [apply dgood_root; eauto|eauto]).
  apply relevant_al in Hin. simpl in Hin. destruct Hin as (Hrel & Hm).
  destruct Ha as [Ha|(Hl & c & Hc & Hs)]; [lia|].
  destruct (dgood_kid _ _ _ Gx Hc) as (r' & Er & Hco & Gc).
  assert (HB : In B (root c)) by exact (Hco _ Hp).
  assert (HBy : relevant (al (d - length y)) B).
  { apply relevant_al. split; [|lia]. eapply relevant_subf; [exact Hrel|]. simpl. auto using subf_refl. }
  destruct (types_spec _ _ (dgood_root _ _ Gy)) as (Hy1 & _).
  destruct (types_spec _ _ (dgood_root _ _ Gc)) as (_ & _ & Hsat).
  destruct (Hy1 B HBy) as [H|H]; auto. exfalso.
  apply (Hsat _ HB). apply sim_inv in Hs. apply (proj1 Hs).
  destruct (d - S (length x)) eqn:E'; simpl; apply dfilter_In; split; auto; unfold le_md; rewrite md_neg; lia.
Qed.

Lemma types_ne' r l : In l (types (al r)) -> al r <> [] -> l <> [].
Proof.
  intros H Hn. apply types_spec in H. destruct H as (H & _). intros ->.
  destruct (al r) as [|A S]; [congruence|]. destruct (H A) as [[]|[]]. left; simpl; auto.
Qed.

(** There is always a formula of modal depth 0. *)
Lemma al_ne r : al r <> [].
Proof.
  assert (H : exists A, In A (subf F) /\ md A = 0).
  { clear. induction F as [a|a|A (C & H1 & H2) B _|A (C & H1 & H2) B _
                         |A (C & H1 & H2)|A (C & H1 & H2)];
      try (eexists; split; [simpl; left; reflexivity|reflexivity]);
      exists C; split; auto; simpl; right; try (apply in_app_iff); auto. }
  destruct H as (A & H1 & H2). intros E. assert (H : In A (al r)) by (apply al_In; split; auto; lia).
  rewrite E in H. destruct H.
Qed.

Lemma dstar_happy : happy X' dstar <-> forall δ, In δ ddemands -> ddhappy δ.
Proof.
  apply gstar_happy.
  - intros x Hx. apply addrs_islab in Hx. destruct (lab_level _ Hx) as (_ & H).
    apply dgood_root, types_spec in H. apply H.
  - intros x Hx. apply addrs_islab in Hx. destruct (lab_level _ Hx) as (_ & H).
    eapply types_ne'; [apply dgood_root; eauto|apply al_ne].
  - apply ddesc_coh.
Qed.

(** ** Loops are never wrong (Lemma 7.5) *)
Lemma gpath_level ys : forall x, In x (addrs t) -> gpath ddesc (addrs t) x ys ->
  length (last ys x) <= length x + length ys.
Proof.
  induction ys as [|y ys IH]; intros x Hx H; [simpl; lia|]. rewrite last_cons.
  destruct H as (Hy & Ha & H). specialize (IH y Hy H). simpl.
  apply addrs_islab in Hy. destruct (lab_level _ Hy) as (Ly & _).
  destruct Ha as [Ha|(Hl & _)]; lia.
Qed.

Lemma real ys : forall x, In x (addrs t) -> gpath ddesc (addrs t) x ys -> length x + length ys <= d ->
  exists s, Desc (length ys) (T t x) s /\ sim (trunc (d - (length x + length ys)) (T t (last ys x))) s.
Proof.
  induction ys as [|y ys IH]; intros x Hx H Hd.
  - exists (T t x). split; [constructor|]. apply trunc_sim.
  - rewrite last_cons. destruct H as (Hy & Ha & H). simpl in Hd.
    destruct Ha as [Ha|(Hl & c & Hc & Hs)]; [lia|].
    destruct (IH y Hy H) as (s & Hds & Hss); [lia|].
    set (r := d - S (length x)) in *.
    assert (HDt : Desc (length ys) (trunc r (T t y)) (trunc (r - length ys) s)).
    { apply Desc_trunc; auto. unfold r. lia. }
    destruct (sim_Desc _ _ _ HDt _ Hs) as (s' & Hds' & Hss').
    exists s'. split; [simpl; econstructor; eauto|].
    eapply sim_trans; [|exact Hss'].
    replace (d - (length x + length (y :: ys))) with (r - length ys) by (unfold r; simpl; lia).
    eapply sim_trans; [|apply sim_trunc; exact Hss]. apply trunc_trunc. unfold r. lia.
Qed.

Lemma Desc_label j x s : islab t x -> Desc j (T t x) s ->
  exists c, length c = j /\ sub t (x ++ c) = Some s.
Proof.
  intros Hx H. apply Desc_sub in H. destruct H as (c & Hl & Hc). exists c. split; auto.
  rewrite T_app; auto.
Qed.

(** A real path is a path of Γ⋆. *)
Lemma real_rpath c : forall x, islab t (x ++ c) -> rpath (edge dstar) (length c) x (x ++ c).
Proof.
  induction c as [|i c IH]; intros x H; simpl.
  - now rewrite app_nil_r.
  - change (i :: c) with ([i] ++ c) in *. rewrite app_assoc in *.
    pose proof (islab_prefix _ _ _ H) as Hxi. exists (x ++ [i]). split; auto.
    apply gstar_rel. rewrite !addrs_islab. split; [eapply islab_prefix; eauto|].
    split; auto. now apply ddesc_child.
Qed.

(** From a label at level d, we can reach every label with a path of any length k >= 1. *)
Lemma top_rpath x z k : islab t x -> islab t z -> length x = d -> rpath (edge dstar) (S k) x z.
Proof.
  intros Hx Hz Hl. induction k as [|k IH].
  - simpl. exists z. split; auto. apply gstar_rel. rewrite !addrs_islab. split; [auto|split; [auto|left; auto]].
  - exists x. split; auto. apply gstar_rel. rewrite !addrs_islab. split; [auto|split; [auto|left; auto]].
Qed.

(** Lemma 7.6 *)
Lemma top m n x ys : n < m -> In x (addrs t) -> length ys = n -> gpath ddesc (addrs t) x ys ->
  ~ rpath (edge dstar) m x (last ys x) -> length x + n < d.
Proof.
  intros Hmn Hx Hn Hp Hu. destruct (Nat.lt_ge_cases (length x + n) d) as [H|H]; auto. exfalso. apply Hu.
  pose proof (proj1 (addrs_islab x) Hx) as Hlx. destruct (lab_level _ Hlx) as (Lx & _).
  set (l := d - length x).
  assert (Hp1 : gpath ddesc (addrs t) x (firstn l ys)).
  { clearbody l. clear - Hp. revert x l Hp. induction ys as [|y ys IH]; intros x [|l] Hp; simpl; auto.
    destruct Hp as (H1 & H2 & H3). auto. }
  assert (Hl1 : length (firstn l ys) = l) by (rewrite length_firstn; unfold l; lia).
  destruct (real _ x Hx Hp1) as (s & Hs & _); [rewrite Hl1; unfold l; lia|]. rewrite Hl1 in Hs.
  destruct (Desc_label _ _ _ Hlx Hs) as (c & Hc & Hsub).
  assert (Hlc : islab t (x ++ c)) by (eexists; eauto).
  assert (Hz : islab t (last ys x)) by (apply addrs_islab; eapply gpath_last; eauto).
  replace m with (length c + S (pred (m - l))) by (rewrite Hc; unfold l; lia).
  apply rpath_app with (x ++ c).
  - now apply real_rpath.
  - apply top_rpath; auto. rewrite length_app. unfold l in Hc. lia.
Qed.
End Tree.

(** ** Premise sequents *)
Fixpoint down (k r : nat) : list (list form) :=
  match k with 0 => [] | S k => al (pred r) :: down k (pred r) end.

Definition dbranch (r : nat) (l : fset) (δ : demand) (t : tree) : list tree :=
  match δ with
  | DF x A => ext l [] (al (pred r)) [A] []
  | DP m n x ys =>
      if le_dec m r
      then let z := trunc (r - m) (T t (last ys x)) in
           ext l (down (pred m) r) (al (r - m)) (root z) (kids z)
      else ext l (down (pred r) r) (al 0) [] []
  end.

Definition dlabel (δ : demand) : label := match δ with DF x _ | DP _ _ x _ => x end.

Definition dpremises (t : tree) (δ : demand) : list tree :=
  let x := dlabel δ in
  map (graft t x) (dbranch (d - length x) (root (T t x)) δ t).

Lemma length_down k : forall r, length (down k r) = k.
Proof. induction k; intros r; simpl; auto. Qed.

Lemma ext_dgood k : forall r l r' rb cs s, r = S (k + r') ->
  (forall lz, In lz (types (al r')) -> incl rb lz -> dgood r' (Node lz cs)) ->
  In s (ext l (down k r) (al r') rb cs) ->
  coh l (root s) /\ dgood (k + r') s /\ exists lz, incl rb lz /\ Desc k s (Node lz cs).
Proof.
  induction k as [|k IH]; intros r l r' rb cs s -> Hz H; simpl in H.
  - apply in_map_iff in H. destruct H as (lz & <- & H). apply dfilter_In in H.
    destruct H as (H1 & H2 & H3). split; [auto|split; [apply Hz; auto|]].
    exists lz. split; auto. constructor.
  - apply in_flat_map in H. destruct H as (l' & Hl' & H). apply dfilter_In in Hl'.
    destruct Hl' as (H1 & H2). apply in_map_iff in H. destruct H as (s' & <- & H).
    destruct (IH _ _ _ _ _ _ eq_refl Hz H) as (G1 & G2 & lz & G3 & G4).
    split; auto. split.
    + apply dgood_make; [exact H1|]. simpl. intros c [<-|[]]. exists (k + r'). auto.
    + exists lz. split; auto. econstructor; simpl; eauto.
Qed.

Lemma dgood_graft s : forall x r t u, dgood r t -> sub t x = Some u ->
  coh (root u) (root s) -> dgood (pred (r - length x)) s -> length x < r -> dgood r (graft t x s).
Proof.
  induction x as [|i x IH]; intros r t u Ht Hu Hc Hs Hl; simpl in *.
  - injection Hu as <-. apply dgood_make; simpl; [now apply dgood_root|].
    intros c Hc'. apply in_app_iff in Hc'. destruct Hc' as [Hc'|[<-|[]]].
    + eapply dgood_kid; eauto.
    + exists (pred r). split; [lia|]. split; auto. now rewrite Nat.sub_0_r in Hs.
  - destruct (nth_error (kids t) i) as [c0|] eqn:E; [|discriminate].
    apply dgood_make; simpl; [now apply dgood_root|].
    intros c Hc'. apply In_nth_error in Hc'. destruct Hc' as (j & Hj). rewrite nth_upd_nth in Hj.
    destruct (Nat.eq_dec i j) as [<-|Hn].
    + rewrite E in Hj. simpl in Hj. injection Hj as <-. rewrite root_graft.
      destruct (dgood_kid _ _ _ Ht (nth_error_In _ _ E)) as (r' & -> & G1 & G2).
      exists r'. split; auto. split; auto. eapply IH; eauto. lia.
    + eapply dgood_kid; eauto using nth_error_In.
Qed.

(** What we know about the new branch at an unhappy demand *)
Lemma dbranch_spec t δ s : dgood d t -> dis_demand t δ -> ~ ddhappy t δ ->
  In s (dbranch (d - length (dlabel δ)) (root (T t (dlabel δ))) δ t) ->
  length (dlabel δ) < d /\ coh (root (T t (dlabel δ))) (root s) /\
  dgood (pred (d - length (dlabel δ))) s /\
  match δ with
  | DF x A => In A (root s)
  | DP m n x ys =>
      let r := d - length x in
      if le_dec m r then exists s', Desc (pred m) s s' /\ sim (trunc (r - m) (T t (last ys x))) s'
      else exists s', Desc (pred r) s s'
  end.
Proof.
  intros Ht Hd Hh Hs. destruct δ as [x A|m n x ys]; cbn [dlabel dbranch] in *.
  - destruct Hd as (Hx & Hp). apply addrs_islab in Hx.
    destruct (lab_level t Ht _ Hx) as (Lx & Gx).
    assert (Hr : S (md A) <= d - length x).
    { destruct (types_spec _ _ (dgood_root _ _ Gx)) as (_ & H & _). apply H, relevant_al in Hp.
      simpl in Hp; lia. }
    apply (ext_dgood 0 (d - length x) _ (pred (d - length x))) in Hs; [|lia|].
    + destruct Hs as (H1 & H2 & lz & H3 & H4). apply Desc_inv_0 in H4. subst s. simpl in *.
      split; [lia|]. split; [auto|split; [auto|]]. apply H3; simpl; auto.
    + intros lz Hlz _. apply dgood_make; auto. intros c [].
  - destruct Hd as (Hmn & Hx & Hl & Hp).
    pose proof (Hdense _ _ Hmn) as Hlt.
    pose proof (top t Ht m n x ys Hlt Hx Hl Hp Hh) as Htop.
    pose proof (gpath_last _ _ _ _ Hx Hp) as Hz.
    apply addrs_islab in Hx. apply addrs_islab in Hz.
    pose proof (gpath_level t Ht ys x (proj2 (addrs_islab t x) Hx) Hp) as Lz.
    destruct (lab_level t Ht _ Hz) as (Lz' & Gz).
    set (r := d - length x) in *. destruct (le_dec m r) as [Hm|Hm].
    + assert (Gt : dgood (r - m) (trunc (r - m) (T t (last ys x)))).
      { apply (trunc_good _ (d - length (last ys x))); auto. unfold r. lia. }
      apply (ext_dgood (pred m) r _ (r - m)) in Hs; [|lia|].
      * destruct Hs as (H1 & H2 & lz & H3 & H4). split; [lia|]. split; auto.
        split; [replace (pred r) with (pred m + (r - m)) by lia; auto|].
        eexists; split; eauto. rewrite (tree_eta (trunc _ _)). constructor; auto.
        intros c Hc. exists c; auto using sim_refl.
      * intros lz Hlz Hi. rewrite <- (types_incl_eq _ _ _ (dgood_root _ _ Gt) Hlz Hi).
        rewrite <- tree_eta. auto.
    + apply (ext_dgood (pred r) r _ 0) in Hs; [|lia|].
      * destruct Hs as (H1 & H2 & lz & H3 & H4). rewrite Nat.add_0_r in H2.
        split; [lia|]. split; auto. split; auto. eauto.
      * intros lz Hlz _. apply dgood_make; auto. intros c [].
Qed.

Lemma dpremises_good t δ Δ : dgood d t -> dis_demand t δ -> ~ ddhappy t δ ->
  In Δ (dpremises t δ) -> dgood d Δ.
Proof.
  intros Ht Hd Hh HM. unfold dpremises in HM. apply in_map_iff in HM. destruct HM as (s & <- & Hs).
  destruct (dbranch_spec t δ s Ht Hd Hh Hs) as (H1 & H2 & H3 & _).
  assert (Hx : islab t (dlabel δ)) by (apply addrs_islab; destruct δ; simpl in *; apply Hd).
  eapply dgood_graft; eauto. now apply islab_T.
Qed.

(** ** Folding (Definition 7.7) *)
Fixpoint prune (ts : list tree) : list tree :=
  match ts with
  | [] => []
  | c :: ts =>
      let ts' := prune ts in
      if existsb_dec (sim c) (sim_dec c) ts' then ts'
      else c :: dfilter (fun c' => ~ sim c' c) (fun c' => not_dec (sim_dec c' c)) ts'
  end.

Fixpoint fold (t : tree) : tree := match t with Node l ts => Node l (prune (map fold ts)) end.

(** No child can be mapped into another one. *)
Inductive antichain : list tree -> Prop :=
| ac_nil : antichain []
| ac_cons c ts : (forall c', In c' ts -> ~ sim c c' /\ ~ sim c' c) -> antichain ts -> antichain (c :: ts).

Definition folded (t : tree) : Prop := forall j s, Desc j t s -> antichain (kids s).

Lemma prune_incl ts : incl (prune ts) ts.
Proof.
  induction ts as [|c ts IH]; simpl; [apply incl_refl|].
  destruct (existsb_dec _ _ _); intros x Hx; [right; auto|].
  destruct Hx as [<-|Hx]; [left; auto|right]. apply dfilter_In in Hx. apply IH; tauto.
Qed.

Lemma prune_sim ts : forall c, In c ts -> exists c', In c' (prune ts) /\ sim c c'.
Proof.
  induction ts as [|c0 ts IH]; simpl; intros c Hc; [destruct Hc|].
  destruct (existsb_dec _ _ _) as [H|H].
  - destruct Hc as [<-|Hc]; auto.
  - destruct Hc as [<-|Hc]; [exists c0; split; [simpl; auto|apply sim_refl]|].
    destruct (IH c Hc) as (c' & Hc' & Hs). destruct (sim_dec c' c0) as [H'|H'].
    + exists c0. split; [simpl; auto|]. eapply sim_trans; eauto.
    + exists c'. split; auto. right. apply dfilter_In. auto.
Qed.

Lemma antichain_filter ts Q Qd : antichain ts -> antichain (dfilter Q Qd ts).
Proof.
  induction 1 as [|c ts H1 _ IH]; simpl; [constructor|].
  unfold dfilter in *. simpl. destruct (Qd c); auto. constructor; auto.
  intros c' Hc'. apply filter_In in Hc'. apply H1; tauto.
Qed.

Lemma prune_antichain ts : antichain (prune ts).
Proof.
  induction ts as [|c ts IH]; simpl; [constructor|].
  destruct (existsb_dec _ _ _) as [H|H]; auto. constructor; [|now apply antichain_filter].
  intros c' Hc'. apply dfilter_In in Hc'. destruct Hc' as (H1 & H2). split; auto.
  intros H3. apply H. eauto.
Qed.

Lemma root_fold t : root (fold t) = root t.
Proof. destruct t; auto. Qed.

Lemma sim_fold t : sim t (fold t).
Proof.
  induction t as [l ts IH] using tree_ind'. simpl. constructor; [apply incl_refl|].
  intros c Hc. destruct (prune_sim (map fold ts) (fold c)) as (c' & H1 & H2); [now apply in_map|].
  exists c'. split; auto. eapply sim_trans; [apply IH; auto|auto].
Qed.

Lemma fold_sim t : sim (fold t) t.
Proof.
  induction t as [l ts IH] using tree_ind'. simpl. constructor; [apply incl_refl|].
  intros c Hc. apply prune_incl in Hc. apply in_map_iff in Hc. destruct Hc as (c0 & <- & Hc). eauto.
Qed.

Lemma fold_folded t : folded (fold t).
Proof.
  induction t as [l ts IH] using tree_ind'. intros j s Hd. inversion Hd as [|j' ? c ? Hc Hd']; subst.
  - simpl. apply prune_antichain.
  - simpl in Hc. apply prune_incl in Hc. apply in_map_iff in Hc. destruct Hc as (c0 & <- & Hc).
    eapply IH; eauto.
Qed.

Lemma fold_good t : forall r, dgood r t -> dgood r (fold t).
Proof.
  induction t as [l ts IH] using tree_ind'. intros r H. apply dgood_make; simpl; [now apply dgood_root in H|].
  intros c Hc. apply prune_incl in Hc. apply in_map_iff in Hc. destruct Hc as (c0 & <- & Hc).
  destruct (dgood_kid _ _ _ H Hc) as (r' & -> & H1 & H2). exists r'. rewrite root_fold. auto.
Qed.

Lemma antichain_eq ts c c' : antichain ts -> In c ts -> In c' ts -> sim c c' -> c = c'.
Proof.
  induction 1 as [|c0 ts H1 _ IH]; simpl; [tauto|]. intros [<-|Hc] [<-|Hc'] Hs; auto.
  - destruct (H1 _ Hc'); contradiction.
  - destruct (H1 _ Hc); contradiction.
Qed.

Lemma antichain_NoDup ts i j c : antichain ts -> nth_error ts i = Some c -> nth_error ts j = Some c -> i = j.
Proof.
  intros H. revert i j. induction H as [|c0 ts H1 _ IH]; intros [|i] [|j]; simpl; try discriminate; auto.
  - intros E1 E2. injection E1 as ->. destruct (H1 c (nth_error_In _ _ E2)) as (H & _).
    destruct H; apply sim_refl.
  - intros E1 E2. injection E2 as ->. destruct (H1 c (nth_error_In _ _ E1)) as (H & _).
    destruct H; apply sim_refl.
Qed.

(** Lemma 7.10(a): every homomorphism from a folded sequent to itself is the identity. *)
Theorem folded_rigid t (h : label -> label) : folded t -> h [] = [] ->
  (forall x i, islab t (x ++ [i]) -> exists j, h (x ++ [i]) = h x ++ [j]) ->
  (forall x, islab t x -> islab t (h x) /\ incl (root (T t x)) (root (T t (h x)))) ->
  forall x, islab t x -> h x = x.
Proof.
  intros Hf H0 Hk Hr.
  assert (Hs : forall s x, sub t x = Some s -> sim s (T t (h x))).
  { induction s as [l ts IH] using tree_ind'. intros x Hx.
    assert (Hlx : islab t x) by (eexists; eauto).
    destruct (Hr x Hlx) as (H1 & H2). rewrite (T_sub _ _ _ Hx) in H2. apply sim_make; auto.
    simpl. intros c Hc. pose proof Hc as Hc'. apply In_nth_error in Hc. destruct Hc as (i & Hi).
    assert (Hxi : sub t (x ++ [i]) = Some c) by (apply sub_snoc; eauto).
    destruct (Hk x i) as (j & Hj); [eexists; eauto|]. exists (T t (h (x ++ [i]))). split; [|eauto].
    destruct (Hr (x ++ [i])) as (Hl & _); [eexists; eauto|]. pose proof (islab_T _ _ Hl) as E.
    rewrite Hj in E |- *. rewrite T_app in E; auto. simpl in E.
    destruct (nth_error (kids (T t (h x))) j) eqn:Ej; [|discriminate]. injection E as <-.
    eapply nth_error_In; eauto. }
  induction x as [|i x IH] using rev_ind; intros Hx; auto.
  pose proof (islab_prefix _ _ _ Hx) as Hlx. specialize (IH Hlx).
  destruct (Hk x i Hx) as (j & Hj). rewrite IH in Hj. rewrite Hj. do 2 f_equal.
  destruct (Hr _ Hx) as (Hl & _). rewrite Hj in Hl.
  pose proof (islab_T _ _ Hx) as E1. pose proof (islab_T _ _ Hl) as E2.
  pose proof (Hs _ _ E1) as Hsim. rewrite Hj in Hsim.
  rewrite T_app in E1, E2; auto. simpl in E1, E2.
  destruct (nth_error (kids (T t x)) i) as [c1|] eqn:Ei; [|discriminate].
  destruct (nth_error (kids (T t x)) j) as [c2|] eqn:Ej; [|discriminate].
  injection E1 as E1. injection E2 as E2. rewrite <- E1, <- E2 in Hsim.
  assert (Ha : antichain (kids (T t x))) by (eapply Hf, sub_Desc, islab_T; eauto).
  assert (c1 = c2) as <- by (eapply antichain_eq; eauto using nth_error_In).
  eapply antichain_NoDup; eauto.
Qed.

(** The consequence that we need: if we add a branch to a folded sequent, and the result
    can be mapped back, then the new branch can be mapped to an old one at the same place. *)
Lemma folded_graft s : forall x t u, folded t -> sub t x = Some u -> sim (graft t x s) t ->
  exists c, In c (kids u) /\ sim s c.
Proof.
  induction x as [|i x IH]; intros t u Hf Hu Hs; simpl in *.
  - injection Hu as <-. apply sim_inv in Hs. simpl in Hs. apply (proj2 Hs).
    rewrite in_app_iff; simpl; auto.
  - destruct (nth_error (kids t) i) as [c0|] eqn:E; [|discriminate].
    assert (H0 : In c0 (kids t)) by eauto using nth_error_In.
    apply sim_inv in Hs. simpl in Hs. destruct Hs as (_ & Hs).
    destruct (Hs (graft c0 x s)) as (c1 & H1 & H2).
    { apply nth_error_In with i. rewrite nth_upd_nth, E. destruct (Nat.eq_dec i i); [reflexivity|congruence]. }
    assert (c0 = c1) as <-.
    { eapply antichain_eq; [apply (Hf 0 t); constructor|auto|auto|].
      eapply sim_trans; [apply sim_graft|eauto]. }
    apply (IH c0 u); auto. intros j v Hv. apply (Hf (S j)). econstructor; eauto.
Qed.

(** Lemma 7.11 *)
Lemma grow t δ Δ : dgood d t -> folded t -> dis_demand t δ -> ~ ddhappy t δ ->
  In Δ (dpremises t δ) -> ~ sim Δ t.
Proof.
  intros Ht Hf Hd Hh HM Hsim. unfold dpremises in HM. apply in_map_iff in HM.
  destruct HM as (s & <- & Hs). destruct (dbranch_spec t δ s Ht Hd Hh Hs) as (Hlx & _ & _ & Hsp).
  assert (Hx : islab t (dlabel δ)) by (apply addrs_islab; destruct δ; simpl in *; apply Hd).
  destruct (folded_graft s _ _ _ Hf (islab_T _ _ Hx) Hsim) as (c & Hc & Hsc).
  apply Hh. destruct δ as [x A|m n x ys]; cbn [dlabel] in *.
  - (* a formula *)
    apply In_nth_error in Hc. destruct Hc as (i & Hi).
    assert (Hxi : sub t (x ++ [i]) = Some c) by (rewrite T_app; auto; simpl; now rewrite Hi).
    exists (x ++ [i]). split; [apply addrs_islab; eexists; eauto|]. split.
    + apply ddesc_child. eexists; eauto.
    + unfold frm. rewrite (T_sub _ _ _ Hxi). apply (sim_inv _ _ Hsc). auto.
  - (* a path *)
    destruct Hd as (Hmn & Hxa & Hl & Hp). pose proof (Hdense _ _ Hmn) as Hlt.
    pose proof (gpath_last _ _ _ _ Hxa Hp) as Hz.
    pose proof (gpath_level t Ht ys x Hxa Hp) as Lz.
    pose proof (proj1 (addrs_islab _ _) Hz) as Hzl.
    cbn [ddhappy gdhappy]. change (rpath (edge (dstar t)) m x (last ys x)).
    set (r := d - length x) in *. simpl in Hsp. destruct (le_dec m r) as [Hm|Hm].
    + destruct Hsp as (s' & Hd1 & Hs1). destruct (sim_Desc _ _ _ Hd1 _ Hsc) as (s2 & Hd2 & Hs2).
      assert (HD : Desc (S (pred m)) (T t x) s2) by (econstructor; eauto).
      apply Desc_parent in HD. destruct HD as (w & Hw & Hk).
      destruct (Desc_label t _ _ _ Hx Hw) as (c' & Hc' & Hsub).
      assert (Hlc : islab t (x ++ c')) by (eexists; eauto).
      replace m with (length c' + 1) by lia. apply rpath_app with (x ++ c'); [now apply real_rpath|].
      simpl. exists (last ys x). split; auto. apply gstar_rel.
      split; [now apply addrs_islab|]. split; [auto|]. right.
      rewrite length_app, Hc'. split; [lia|].
      exists s2. rewrite (T_sub _ _ _ Hsub). split; auto.
      replace (d - S (length x + pred m)) with (r - m) by (unfold r; lia).
      eapply sim_trans; eauto.
    + destruct Hsp as (s' & Hd1). destruct (sim_Desc _ _ _ Hd1 _ Hsc) as (s2 & Hd2 & _).
      assert (HD : Desc (S (pred r)) (T t x) s2) by (econstructor; eauto).
      destruct (Desc_label t _ _ _ Hx HD) as (c' & Hc' & Hsub).
      assert (Hlc : islab t (x ++ c')) by (eexists; eauto).
      replace m with (length c' + S (pred (m - r))) by lia.
      apply rpath_app with (x ++ c'); [now apply real_rpath|].
      apply top_rpath; auto. rewrite length_app. unfold r in *. lia.
Qed.

(** ** Termination (Theorem 7.12)

    Up to homomorphisms in both directions, there are only finitely many nice sequents
    (Lemma 7.10(b)). *)
Fixpoint cands (r : nat) : list tree :=
  match r with
  | 0 => map (fun l => Node l []) (types (al 0))
  | S r' => flat_map (fun l => map (Node l) (sublists (cands r'))) (types (al (S r')))
  end.

Lemma cands_complete r : forall t, dgood r t -> exists c, In c (cands r) /\ sim t c /\ sim c t.
Proof.
  induction r as [|r IH]; intros t H.
  - destruct H as (H1 & H2). exists t. split; [|auto using sim_refl]. simpl. apply in_map_iff.
    exists (root t). split; auto. rewrite <- H2. symmetry. apply tree_eta.
  - pose (ks := dfilter (fun c => exists c', In c' (kids t) /\ (sim c c' /\ sim c' c))
             (fun c => existsb_dec _ (fun c' => and_dec (sim_dec c c') (sim_dec c' c)) (kids t)) (cands r)).
    exists (Node (root t) ks). split; [|split].
    + simpl. apply in_flat_map. exists (root t). split; [now apply dgood_root|].
      apply in_map. unfold ks, dfilter. apply filter_sublists.
    + apply sim_make; simpl; [apply incl_refl|]. intros c Hc.
      destruct H as (_ & H). destruct (H c Hc) as (_ & Hg). destruct (IH c Hg) as (c' & H1 & H2 & H3).
      exists c'. split; auto. apply dfilter_In. split; auto. exists c; auto.
    + apply sim_make; simpl; [apply incl_refl|]. intros c Hc. apply dfilter_In in Hc.
      destruct Hc as (_ & c' & H1 & H2 & _). eauto.
Qed.

(** [dchild t t']: the sequent t' is a child of t in Algorithm 7.8. *)
Definition dchild (t t' : tree) : Prop :=
  exists δ Δ, dis_demand t δ /\ ~ ddhappy t δ /\ In Δ (dpremises t δ) /\ t' = fold Δ.

Definition dok (t : tree) : Prop := dgood d t /\ folded t.

Lemma dchild_ok t t' : dok t -> dchild t t' -> dok t'.
Proof.
  intros (H1 & H2) (δ & Δ & H3 & H4 & H5 & ->). split; [|apply fold_folded].
  apply fold_good. eapply dpremises_good; eauto.
Qed.

Theorem dchild_wf t : dok t -> Acc (fun t' t => dchild t t') t.
Proof.
  assert (H : forall n t, length (dfilter (fun c => ~ sim c t) (fun c => not_dec (sim_dec c t)) (cands d)) <= n ->
            dok t -> Acc (fun t' t => dchild t t') t).
  { induction n as [n IH] using lt_wf_ind. intros t0 Hn Hok. constructor. intros t1 Hc.
    pose proof (dchild_ok _ _ Hok Hc) as Hok1. destruct Hc as (δ & Δ & H3 & H4 & H5 & ->).
    eapply (IH _ (Nat.lt_le_trans _ _ _ _ Hn)); [apply le_n|auto]. Unshelve.
    assert (H01 : sim t0 Δ).
    { unfold dpremises in H5. apply in_map_iff in H5. destruct H5 as (s & <- & _). apply sim_graft. }
    assert (HM1 : sim Δ (fold Δ)) by apply sim_fold.
    destruct (cands_complete d _ (proj1 Hok1)) as (c & Hc & Hc1 & Hc2). apply dfilter_lt.
    - intros c' _ HN H. apply HN. eauto using sim_trans.
    - exists c. split; auto. split; [|tauto]. intros H.
      eapply (grow t0 δ Δ); eauto; try apply Hok. eapply sim_trans; [exact HM1|].
      eapply sim_trans; [exact Hc1|exact H]. }
  apply (H _ t (le_n _)).
Qed.

(** ** Soundness (Theorem 7.12) *)
Lemma sim_maps T0 : forall t t' a, sim t t' -> sub T0 a = Some t' -> maps (seqt T0) t a.
Proof.
  induction t as [l ts IH] using tree_ind'; intros t' a Hs Ha. apply sim_inv in Hs.
  destruct Hs as (H1 & H2). constructor.
  - intros A Hp. apply seqt_fm. exists t'. split; auto.
  - intros c Hc. destruct (H2 c Hc) as (c' & Hc' & Hs). apply In_nth_error in Hc'.
    destruct Hc' as (i & Hi). assert (Hai : sub T0 (a ++ [i]) = Some c') by (apply sub_snoc; eauto).
    exists (a ++ [i]). split; [apply seqt_rel; eauto|eauto].
Qed.

Lemma maps_kid Γ t a : maps Γ t a -> forall c, In c (kids t) -> exists y, In (Rel a y) Γ /\ maps Γ c y.
Proof. intros H. destruct H as [l ts x _ H]. exact H. Qed.

Lemma sim_prov t t' : sim t t' -> prov X' (seqt t) -> prov X' (seqt t').
Proof. intros H. apply maps_prov with (x := []). eapply sim_maps; eauto. Qed.

Lemma mchain_down k : forall r, mchain (al r) (down k r) (al (pred (r - k))).
Proof.
  induction k as [|k IH]; intros r; simpl.
  - rewrite Nat.sub_0_r. split; [apply al_closed|apply al_modal].
  - split; [apply al_closed|]. split; [apply al_modal|].
    replace (pred (r - S k)) with (pred (pred r - k)) by lia. apply IH.
Qed.

Theorem dsound t δ : dok t -> dis_demand t δ -> ~ ddhappy t δ ->
  (forall Δ, In Δ (dpremises t δ) -> prov X' (seqt Δ)) -> prov X' (seqt t).
Proof.
  intros (Ht & _) Hd Hh H.
  assert (Hx : islab t (dlabel δ)) by (apply addrs_islab; destruct δ; simpl in *; apply Hd).
  pose proof (islab_T _ _ Hx) as Hsx. destruct (lab_level t Ht _ Hx) as (Lx & Gx).
  assert (Huse : forall s y Γ, In s (dbranch (d - length (dlabel δ)) (root (T t (dlabel δ))) δ t) ->
            incl (seqt t) Γ -> In (Rel (dlabel δ) y) Γ -> maps Γ s y -> prov X' Γ).
  { intros s y Γ Hs HI Hr Hm. eapply maps_prov; [|apply H].
    - eapply maps_graft; eauto.
    - unfold dpremises. now apply in_map. }
  assert (HQ1 : forall l' t0 v y Γ, (forall A, In A l' -> In (Fm v A) Γ) ->
            In (Rel v y) Γ -> maps Γ t0 y -> maps Γ (Node l' [t0]) v).
  { intros l' t0 v y Γ Hl' Hr Hm. constructor; auto. intros c [<-|[]]. eauto. }
  assert (Hl : forall A, In A (root (T t (dlabel δ))) ->
            In (Fm (dlabel δ) A) (seqt t) /\ relevant (al (d - length (dlabel δ))) A).
  { intros A Hp. split; [apply seqt_fm; eauto|].
    destruct (types_spec _ _ (dgood_root _ _ Gx)) as (_ & H1 & _). eauto. }
  destruct δ as [x A|m n x ys]; cbn [dlabel dbranch] in *.
  - (* a formula *)
    destruct Hd as (_ & Hin). unfold frm in Hin. pose proof (Hl _ Hin) as (Hin1 & Hin2).
    destruct (fresh_one (labels (seqt t))) as (y & Hy).
    set (Γ := Rel x y :: Fm y A :: seqt t).
    assert (HG : prov X' Γ).
    { eapply (ext_prov X' (fun s y Γ => maps Γ s y) y (al (pred (d - length x))) [A] [] Γ) with
        (Ss := []) (S := al (d - length x)) (l := root (T t x)) (x := x) (vs := []); auto using incl_refl.
      - intros l' Γ' _ Hl'. constructor; auto. intros c [].
      - intros B [<-|[]]. split; [unfold Γ; simpl; auto|].
        apply (mok_box _ _ _ (al_modal F (d - length x))); auto.
      - split; [apply al_closed|apply al_modal].
      - intros i [<-|[]]. unfold Γ; simpl; auto.
      - intros B Hq. split; [unfold Γ; right; right|]; apply (Hl _ Hq).
      - intros s y' Γ' Hs HI Hr Hm. apply (Huse s y' Γ'); auto.
        intros i Hi. apply HI. unfold Γ; simpl; auto. }
    apply p_box with (x := x) (y := y) (A := A); auto.
  - (* a path *)
    destruct Hd as (Hmn & Hxa & Hlen & Hp). pose proof (Hdense _ _ Hmn) as Hlt.
    pose proof (top t Ht m n x ys Hlt Hxa Hlen Hp Hh) as Htop.
    pose proof (gpath_level t Ht ys x Hxa Hp) as Lz.
    destruct (real t ys x Hxa Hp) as (s0 & Hs0 & Hsim0); [lia|]. rewrite Hlen in *.
    destruct (Desc_label t _ _ _ Hx Hs0) as (c & Hc & Hsub).
    destruct (fresh_list (labels (seqt t)) (pred m)) as (vs & Hvs & Hnd & Hfr).
    assert (Hne : t <> Node [] []).
    { intros ->. pose proof (dgood_root _ _ Ht) as Hr. simpl in Hr.
      eapply types_ne'; eauto using al_ne. }
    apply p_R with (m := m) (n := n) (x := x) (z := x ++ c) (vs := vs); auto.
    { lia. }
    { eapply seqt_label; eauto. }
    { rewrite sub_app, Hsx in Hsub. simpl in Hsub. rewrite <- Hc. eapply seqt_path; eauto. }
    set (Γ := chain x vs (x ++ c) ++ seqt t).
    assert (HI : incl (seqt t) Γ) by apply incl_appr, incl_refl.
    set (r := d - length x) in *. destruct (le_dec m r) as [Hm|Hm].
    + set (z := trunc (r - m) (T t (last ys x))) in *.
      assert (Hz : sim z s0).
      { eapply sim_trans; [|exact Hsim0]. apply trunc_le. unfold r. lia. }
      assert (Gz : dgood (r - m) z).
      { assert (Hzl : islab t (last ys x)) by (apply addrs_islab; eapply gpath_last; eauto).
        destruct (lab_level t Ht _ Hzl) as (Lz' & Gz'). eapply trunc_good; eauto. unfold r; lia. }
      eapply (ext_prov X' (fun s y Γ => maps Γ s y) (x ++ c) (al (r - m)) (root z) (kids z) (seqt t)) with
        (Ss := down (pred m) r) (S := al r) (l := root (T t x)) (x := x) (vs := vs); auto.
      * intros l' Γ' HI' Hl'. constructor; auto. intros k Hk.
        pose proof (sim_maps t z s0 (x ++ c) Hz Hsub) as Hmz. destruct (maps_kid _ _ _ Hmz k Hk) as (y & Hy & Hmy).
        exists y. split; auto. eapply maps_mono; eauto.
      * intros A Hp'. split.
        -- apply seqt_fm. exists s0. split; auto. apply (sim_inv _ _ Hz); auto.
        -- destruct (types_spec _ _ (dgood_root _ _ Gz)) as (_ & H1 & _). eauto.
      * now rewrite length_down.
      * replace (r - m) with (pred (r - pred m)) by lia. apply mchain_down.
      * apply incl_appl, incl_refl.
      * intros A Hp'. split; [apply HI|]; apply (Hl _ Hp').
      * intros s y Γ' Hs HI' Hr Hm'. apply (Huse s y Γ'); auto. eapply incl_tran; eauto.
    + (* the new path is longer than the levels that are left *)
      assert (Hv : exists vs1 v vs2, vs = vs1 ++ v :: vs2 /\ length vs1 = pred r).
      { destruct (nth_error vs (pred r)) as [v|] eqn:Ev.
        - apply nth_error_split in Ev. destruct Ev as (l1 & l2 & E1 & E2). eauto.
        - apply nth_error_None in Ev. unfold r in *. lia. }
      destruct Hv as (vs1 & v & vs2 & E & Hl1).
      assert (Hch : incl (chain x vs1 v) (chain x vs (x ++ c))).
      { rewrite E. clear. generalize (x ++ c) as z. intros z. revert x.
        induction vs1 as [|u vs1 IH]; intros x; simpl.
        - intros i [<-|[]]. simpl; auto.
        - intros i [<-|Hi]; [simpl; auto|]. right. apply IH; auto. }
      eapply (ext_prov X' (fun s y Γ => maps Γ s y) v (al 0) [] [] (seqt t)) with
        (Ss := down (pred r) r) (S := al r) (l := root (T t x)) (x := x) (vs := vs1); auto.
      * intros l' Γ' HI' Hl'. constructor; auto. intros k [].
      * intros A [].
      * now rewrite length_down.
      * replace 0 with (pred (r - pred r)) by (unfold r in *; lia). apply mchain_down.
      * eapply incl_tran; [exact Hch|]. apply incl_appl, incl_refl.
      * intros A Hp'. split; [apply HI|]; apply (Hl _ Hp').
      * intros s y Γ' Hs HI' Hr Hm'. apply (Huse s y Γ'); auto. eapply incl_tran; eauto.
Qed.

(** ** Algorithm 7.8

    A state is the list of the leaves of the tree of sequents that are not axiomatic. *)
Definition dstarts : list tree :=
  map (fun l => Node l []) (dfilter (In F) (mem_dec F) (types (al d))).

Inductive dstep : list tree -> list tree -> Prop :=
| d_extend l1 t l2 δ :
    dis_demand t δ -> ~ ddhappy t δ ->
    dstep (l1 ++ t :: l2) (l1 ++ map fold (dpremises t δ) ++ l2).

Definition dends_countermodel (ls : list tree) : Prop :=
  exists t, In t ls /\ happy X' (dstar t).

Definition DInv (ls : list tree) : Prop :=
  forall t, In t ls -> dok t /\ In F (root t).

Lemma dstarts_inv : DInv dstarts.
Proof.
  intros t H. unfold dstarts in H. apply in_map_iff in H. destruct H as (l & <- & H).
  apply dfilter_In in H. destruct H as (H1 & H2). split; [split|]; auto.
  - apply dgood_make; auto. intros c [].
  - intros j s Hd. inversion Hd as [|? ? c ? Hc]; subst; [constructor|destruct Hc].
Qed.

Lemma dstep_inv ls ls' : DInv ls -> dstep ls ls' -> DInv ls'.
Proof.
  intros HI Hs. destruct Hs as [l1 t l2 δ H1 H2]. intros t' Ht'.
  destruct (HI t) as (Hok & HF); [apply in_app_iff; simpl; auto|].
  rewrite !in_app_iff in Ht'.
  destruct Ht' as [Ht'|[Ht'|Ht']]; try (apply HI; rewrite in_app_iff; simpl; tauto).
  apply in_map_iff in Ht'. destruct Ht' as (Δ & <- & HM). split.
  - eapply dchild_ok; eauto. exists δ, Δ. auto.
  - rewrite root_fold. unfold dpremises in HM. apply in_map_iff in HM.
    destruct HM as (s & <- & _). now rewrite root_graft.
Qed.

(** Termination, whatever choices are made. *)
Lemma dstep_app l1 l2 ls : dstep (l1 ++ l2) ls ->
  (exists l1', dstep l1 l1' /\ ls = l1' ++ l2) \/ (exists l2', dstep l2 l2' /\ ls = l1 ++ l2').
Proof.
  intros H. inversion H as [k1 t k2 δ H1 H2 E1 E2]; subst.
  destruct (app_eq_app _ _ _ _ E1) as (l & [(-> & E)|(-> & E)]).
  - right. exists (l ++ map fold (dpremises t δ) ++ k2). split.
    + rewrite E. constructor; auto.
    + now rewrite <- app_assoc.
  - destruct l as [|t' l]; simpl in E.
    + rewrite app_nil_r. right. exists (map fold (dpremises t δ) ++ k2). split; auto.
      rewrite <- E. apply (d_extend []); auto.
    + injection E as <- E. subst k2. left. exists (k1 ++ map fold (dpremises t δ) ++ l).
      split; [constructor; auto|]. now rewrite <- !app_assoc.
Qed.

Lemma dacc_app l1 : Acc (fun a b => dstep b a) l1 -> forall l2, Acc (fun a b => dstep b a) l2 ->
  Acc (fun a b => dstep b a) (l1 ++ l2).
Proof.
  induction 1 as [l1 H1 IH1]. induction 1 as [l2 H2 IH2]. constructor. intros ls Hs.
  apply dstep_app in Hs. destruct Hs as [(l1' & Hs & ->)|(l2' & Hs & ->)].
  - apply IH1; auto. constructor; auto.
  - apply IH2; auto.
Qed.

Theorem dstep_terminates ls : DInv ls -> Acc (fun a b => dstep b a) ls.
Proof.
  induction ls as [|t ls IH]; intros HI.
  - constructor. intros ls Hs. inversion Hs. destruct l1; discriminate.
  - apply (dacc_app [t]); [|apply IH; intros t' H; apply HI; simpl; auto].
    assert (Ht : dok t) by (apply HI; simpl; auto). clear HI IH.
    pose proof (dchild_wf t Ht) as HA. revert Ht. induction HA as [t _ IH]. intros Ht. constructor. intros ls' Hs.
    inversion Hs as [l1 t' l2 δ H1 H2 E1 E2]. destruct l1 as [|x [|y l1]]; try discriminate.
    simpl in E1. injection E1 as -> ->. simpl. rewrite app_nil_r.
    assert (Hch : forall Δ, In Δ (dpremises t δ) -> dchild t (fold Δ)) by (intros Δ HM; exists δ, Δ; auto).
    revert Hch. generalize (dpremises t δ) as Ms. induction Ms as [|Δ Ms IHM]; intros Hch; simpl.
    + constructor. intros l Hl. inversion Hl. destruct l1; discriminate.
    + apply (dacc_app [fold Δ]).
      * apply IH; [apply Hch; simpl; auto|]. apply (dchild_ok t); auto. apply Hch; simpl; auto.
      * apply IHM. intros Δ' HM'. apply Hch; simpl; auto.
Qed.

(** Completeness *)
Theorem dcountermodel ls : DInv ls -> dends_countermodel ls -> countermodel X' F.
Proof.
  intros HI (t & Ht & Hh). destruct (HI t Ht) as (_ & HF).
  apply (happy_countermodel _ _ [] F Hh). apply gstar_fm. split.
  - apply addrs_islab. exists t. reflexivity.
  - exact HF.
Qed.

(** Soundness: if all leaves are provable, then so is the root. *)
Theorem dstep_sound ls ls' : DInv ls -> dstep ls ls' ->
  (forall t, In t ls' -> prov X' (seqt t)) -> forall t, In t ls -> prov X' (seqt t).
Proof.
  intros HI Hs H. destruct Hs as [l1 t0 l2 δ H1 H2]. intros t Ht. apply in_app_iff in Ht.
  destruct Ht as [Ht|[<-|Ht]]; try (apply H; rewrite !in_app_iff; auto; fail).
  apply (dsound t0 δ); auto; [apply HI; rewrite in_app_iff; simpl; auto|].
  intros Δ HM. eapply sim_prov; [apply fold_sim|]. apply H. rewrite !in_app_iff. right; left.
  now apply in_map.
Qed.

Theorem dstarts_sound : (forall t, In t dstarts -> prov X' (seqt t)) -> prov X' [Fm [] F].
Proof.
  intros H. apply (cut_all X' [] (al d)); [simpl; auto|]. intros l Hl.
  assert (Hin : forall A, In A l -> In (Fm [] A) (fms [] l ++ [Fm [] F])).
  { intros A Hp. apply in_app_iff. left. now apply fms_In. }
  destruct (lsat_dec l) as [Hs|Hs]; [|eapply bad_prov; eauto using al_closed].
  destruct (mem_dec F l) as [HF|HF].
  - assert (HM : In (Node l []) dstarts).
    { unfold dstarts. apply in_map_iff. exists l. split; auto. apply dfilter_In. split; auto.
      apply dfilter_In; auto. }
    eapply prov_weak; [exact (H _ HM)|]. intros i Hi. unfold seqt, node_items in Hi. simpl in Hi.
    rewrite !app_nil_r in Hi. apply in_app_iff. left. exact Hi.
  - destruct (assigns_spec _ _ Hl) as (H1 & _).
    destruct (H1 F) as [HF'|HF']; [left; apply al_In; split; [apply subf_refl|lia]|contradiction|].
    apply (gen_id X' F []); auto. apply in_app_iff; simpl; auto.
Qed.

(** One step of the algorithm on a leaf *)
Definition find_ddemand t : dgood d t ->
  { δ | dis_demand t δ /\ ~ ddhappy t δ } + { happy X' (dstar t) }.
Proof.
  intros Ht.
  destruct (list_exists_dec (fun δ => ~ ddhappy t δ)
     (fun δ => not_dec (gdhappy_dec (frm t) (ddesc t) (ddesc_dec t) (addrs t) δ)) (ddemands t))
    as [(δ & H1 & H2)|H].
  - left. exists δ. split; auto. unfold ddemands in H1. now apply gdemands_spec in H1.
  - right. apply dstar_happy; auto. intros δ Hdl.
    destruct (gdhappy_dec (frm t) (ddesc t) (ddesc_dec t) (addrs t) δ) as [Hh|Hh]; auto.
    exfalso; eapply H; eauto.
Defined.

Definition drun : forall ls, DInv ls -> Acc (fun a b => dstep b a) ls ->
  {forall t, In t ls -> prov X' (seqt t)} + {countermodel X' F}.
Proof.
  fix drun 3. intros ls HI HA. destruct ls as [|t ls].
  - left. intros t [].
  - destruct (find_ddemand t) as [(δ & H1 & H2)|Hh].
    + apply HI; simpl; auto.
    + assert (Hs : dstep (t :: ls) (map fold (dpremises t δ) ++ ls)) by (apply (d_extend []); auto).
      destruct (drun (map fold (dpremises t δ) ++ ls)) as [H|H].
      * exact (dstep_inv _ _ HI Hs).
      * exact (Acc_inv HA Hs).
      * left. exact (dstep_sound _ _ HI Hs H).
      * right. exact H.
    + right. apply (dcountermodel (t :: ls) HI). exists t. simpl; auto.
Defined.

(** Theorem 7.12, and Theorem 8.1 *)
Definition decide_dense : {prov X' [Fm [] F]} + {countermodel X' F}.
Proof.
  destruct (drun dstarts dstarts_inv (dstep_terminates _ dstarts_inv)) as [H|H].
  - left. now apply dstarts_sound.
  - right. exact H.
Defined.
End Dense.

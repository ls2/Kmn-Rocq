(** * Demands, premise sequents, and soundness of learning
    (Sections 3.2, 3.5 and 6 of the paper, and Lemma 8.2) *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Trees Premises Learned.
Import ListNotations.

(** ** Demands δ (Definition 3.16)

    [DF x A]: the formula x:□A needs a label y with xRy and y:A.
    [DP m n x ys]: the path ⟨x, y_1, ..., y_n⟩ should be happy for the axiom (m,n). *)
Inductive demand : Type :=
| DF (x : label) (A : form)
| DP (m n : nat) (x : label) (ys : list label).

(** ** Premise sequents of Γ at δ (Definition 3.4), without the axiomatic ones *)
Definition premises (S0 : list form) (Γ : tree) (δ : demand) : list tree :=
  match δ with
  | DF x A =>
      match sub Γ x with
      | Some u => map (graft Γ x) (ext (root u) [] S0 [A] [])
      | None => []
      end
  | DP m n x ys =>
      match sub Γ x, sub Γ (last ys x) with
      | Some u, Some w => map (graft Γ x) (ext (root u) (repeat S0 (pred m)) S0 (root w) (kids w))
      | _, _ => []
      end
  end.

(** A real path in a tree: every label is a child of the one before. *)
Fixpoint realpath (x : label) (ys : list label) : Prop :=
  match ys with
  | [] => True
  | y :: ys => (exists i, y = x ++ [i]) /\ realpath y ys
  end.

(** The demand occurs in the tree [Γ]. *)
Definition demand_in (X : list (nat * nat)) (Γ : tree) (δ : demand) : Prop :=
  match δ with
  | DF x A => exists u, sub Γ x = Some u /\ In (□A) (root u)
  | DP m n x ys => In (m, n) X /\ length ys = n /\ realpath x ys /\
                   exists w, sub Γ (last ys x) = Some w
  end.

Lemma last_cons {A} (ys : list A) y x : last (y :: ys) x = last ys y.
Proof. revert y x; induction ys as [|z ys IH]; intros y x; auto.
  change (last (z :: ys) x = last (z :: ys) y). now rewrite !IH. Qed.

Lemma realpath_last ys : forall x, realpath x ys -> exists c, length c = length ys /\ last ys x = x ++ c.
Proof.
  induction ys as [|y ys IH]; intros x H.
  - exists []. rewrite app_nil_r; auto.
  - destruct H as ((i & ->) & H). destruct (IH _ H) as (c & Hc & Hl).
    exists (i :: c). simpl length. rewrite last_cons, Hl, <- app_assoc. auto.
Qed.

(** All formulas of the tree are relevant. *)
Definition nice (S0 : list form) (Γ : tree) : Prop :=
  Γ <> Node [] [] /\ forall d s, Desc d Γ s -> forall A, In A (root s) -> relevant S0 A.

(** ** Shortening paths (Lemma 6.1 and Lemma 8.2) *)
Section Sound.
Variable X : list (nat * nat).
Variables a b : nat.
Hypothesis Hab : In (a, b) X.
Hypothesis Ha : 1 <= a.
Hypothesis Hlt : a < b.
(** All axioms have m >= 1, and m >= a unless n = 0.  This follows from Condition (6) of the
    paper and the choice of [a]. *)
Hypothesis Hcond : forall m n, In (m, n) X -> 1 <= m /\ (n = 0 \/ a <= m).

Notation e := (b - a).
Notation X' := (of_list X).

Lemma chain_path x vs z Γ : incl (chain x vs z) Γ -> rpath (edge Γ) (S (length vs)) x z.
Proof.
  revert x; induction vs as [|v vs IH]; intros x HI; simpl.
  - exists z; split; auto. apply HI; simpl; auto.
  - exists v; split; [apply HI; simpl; auto|]. apply IH. intros i Hi. apply HI; simpl; auto.
Qed.

Lemma path_chain Γ k : forall x z, rpath (edge Γ) (S k) x z ->
  exists vs, length vs = k /\ incl (chain x vs z) Γ.
Proof.
  induction k as [|k IH]; intros x z (y & Hy & H).
  - simpl in H. subst. exists []; split; auto. intros i [<-|[]]; auto.
  - destruct (IH _ _ H) as (vs & Hl & Hc). exists (y :: vs). split; [simpl; auto|].
    intros i [<-|Hi]; auto.
Qed.

Lemma edge_mono Γ Δ k x y : incl Γ Δ -> rpath (edge Γ) k x y -> rpath (edge Δ) k x y.
Proof. intros HI. apply rpath_mono. intros u v; apply HI. Qed.

(** One application of the rule R^m_n. *)
Lemma path_step m n Γ x u k z : In (m, n) X -> 1 <= m -> In x (labels Γ) ->
  rpath (edge Γ) n x u -> rpath (edge Γ) k u z ->
  (forall Δ, incl Γ Δ -> rpath (edge Δ) (m + k) x z -> prov X' Δ) -> prov X' Γ.
Proof.
  intros Hmn Hm Hx Hp Hq H.
  destruct (fresh_list (labels Γ) (pred m)) as (vs & Hl & Hn & Hf).
  apply p_R with (m := m) (n := n) (x := x) (z := u) (vs := vs); auto.
  - lia.
  - apply H; [apply incl_appr, incl_refl|]. apply rpath_app with u.
    + replace m with (S (length vs)) by lia. apply chain_path. apply incl_appl, incl_refl.
    + eapply edge_mono; [|eauto]. apply incl_appr, incl_refl.
Qed.

Lemma shrink m Γ x z : a <= m -> forall i Γ', incl Γ Γ' -> In x (labels Γ') ->
  rpath (edge Γ') (m + i * e) x z ->
  (forall Δ, incl Γ Δ -> rpath (edge Δ) m x z -> prov X' Δ) -> prov X' Γ'.
Proof.
  intros Hm. induction i as [|i IH]; intros Γ' HI Hx Hp H.
  - apply H; auto. now rewrite Nat.add_0_r in Hp.
  - replace (m + S i * e) with (b + (m - a + i * e)) in Hp by lia.
    apply rpath_split in Hp. destruct Hp as (u & Hp & Hq).
    apply (path_step a b Γ' x u (m - a + i * e) z); auto.
    intros H' HI' Hp'. apply IH; auto.
    + eapply incl_tran; eauto.
    + eapply labels_incl; eauto.
    + replace (m + i * e) with (a + (m - a + i * e)) by lia. auto.
Qed.

Definition long_path (n l : nat) : Prop := (n = 0 -> l = 0) /\ n <= l /\ cong e l n.

Lemma shorten_gen m n l Γ x z : In (m, n) X -> long_path n l ->
  In x (labels Γ) -> rpath (edge Γ) l x z ->
  (forall Δ vs, incl Γ Δ -> length vs = pred m -> incl (chain x vs z) Δ -> prov X' Δ) ->
  prov X' Γ.
Proof.
  intros Hmn (Hl0 & Hl & Hc) Hx Hp H.
  destruct (Hcond m n Hmn) as (Hm & Hn).
  assert (Hend : forall Δ, incl Γ Δ -> rpath (edge Δ) m x z -> prov X' Δ).
  { intros H' HI Hp'. replace m with (S (pred m)) in Hp' by lia.
    apply path_chain in Hp'. destruct Hp' as (vs & Hvs & Hch). eauto. }
  assert (Hi : exists i, l = n + i * e /\ (n = 0 -> i = 0)).
  { destruct Hc as (u & v & Hc). destruct (Nat.eq_dec n 0) as [->|Hn0].
    - exists 0. rewrite Hl0; auto.
    - exists (v - u). split; [|lia]. rewrite Nat.mul_sub_distr_r.
      destruct (Nat.le_gt_cases (u * e) (v * e)); [lia|].
      (* then l < n *) lia. }
  destruct Hi as (i & -> & Hi0). apply rpath_split in Hp. destruct Hp as (u & Hp & Hq).
  apply (path_step m n Γ x u (i * e) z); auto. intros H1 HI1 Hp1.
  destruct Hn as [->|Hn].
  - rewrite (Hi0 eq_refl) in Hp1. rewrite Nat.add_0_r in Hp1. auto.
  - apply (shrink m Γ x z Hn i H1); auto. eapply labels_incl; eauto.
Qed.

(** Lemma 6.1 and Lemma 8.2, as stated in the paper. *)
Lemma shorten m n l Γ x z vs : In (m, n) X -> long_path n l ->
  In x (labels Γ) -> rpath (edge Γ) l x z ->
  length vs = pred m -> NoDup vs -> (forall v, In v vs -> fresh v Γ) ->
  prov X' (chain x vs z ++ Γ) -> prov X' Γ.
Proof.
  intros Hmn Hl Hx Hp Hvs Hn Hf HP. eapply shorten_gen; eauto. intros H ws HI Hws Hch.
  apply (prov_sub _ _ (upd (fun u => u) vs ws) _ HP). rewrite map_app, chain_sub, upd_map; try congruence.
  assert (Ho : forall u, In u (labels Γ) -> upd (fun u => u) vs ws u = u).
  { intros u Hu. apply upd_other. intros Hv; apply (Hf u); auto. }
  rewrite !Ho; eauto using rpath_edge_label.
  rewrite (isub_ext _ (fun u => u) Γ), isub_id; auto. apply incl_app; auto.
Qed.

(** ** Dead ends are strongly provable (Lemma 6.3)

    Here is the version with premise sequents.  The version with semi-saturation trees is
    in SemiSat.v ([deadend_tree]). *)
Variable S0 : list form.
Hypothesis S0_closed : closedp S0.
Hypothesis S0_modal : mok S0 S0.

Lemma mchain_repeat k : mchain S0 (repeat S0 k) S0.
Proof. induction k; simpl; auto. Qed.

Lemma smaps_node Γ l' t v y : (forall A, In A l' -> In (Fm v A) Γ) ->
  In (Rel v y) Γ -> smaps e Γ t y -> smaps e Γ (Node l' [t]) v.
Proof.
  intros Hl Hr (t' & Hs & Hm). exists (Node l' [t']). split.
  - constructor. constructor; [|constructor]. exists 0, t'. split; [apply cong_refl|auto].
  - constructor; auto. intros c [<-|[]]. eauto.
Qed.

Theorem deadend P Θ δ :
  (forall Θ0, In Θ0 P -> strong X' e Θ0) ->
  nice S0 Θ -> demand_in X Θ δ ->
  (forall Δ, In Δ (premises S0 Θ δ) -> blocked e P Δ) ->
  strong X' e Θ.
Proof.
  intros HP (HK0 & HΘ) Hd HB Θ' HK'.
  (* every blocked premise yields a proof, wherever its stretching can be found *)
  assert (Huse : forall x u x' u' t y Γ, sub Θ x = Some u -> sub Θ' x' = Some u' ->
     (forall s s', stretch e s s' -> stretch e (graft Θ x s) (graft Θ' x' s')) ->
     blocked e P (graft Θ x t) -> incl (seqt Θ') Γ -> In (Rel x' y) Γ -> smaps e Γ t y ->
     prov X' Γ).
  { intros x u x' u' t y Γ Hu Hu' Hg (Θ0 & HK1 & Hinto) HI Hr (t' & Ht & Hm).
    pose proof (transfer _ _ _ _ (HP Θ0 HK1) Hinto _ (Hg _ _ Ht)) as Hprov.
    eapply maps_prov; [|apply Hprov]. eapply maps_graft; eauto. }
  assert (HK0' : Θ' <> Node [] []).
  { intros ->. apply HK0. apply stretch_inv in HK'. simpl in HK'. destruct HK' as (Hr & Hk).
    inversion Hk. rewrite (tree_eta Θ). congruence. }
  destruct δ as [x A|m n x ys]; simpl in Hd.
  - (* a formula *)
    destruct Hd as (u & Hu & Hin). simpl in HB. rewrite Hu in HB.
    destruct (stretch_addr e x Θ Θ' u HK' Hu) as (x' & u' & Hu' & Hs & _ & _ & _ & Hg).
    destruct (stretch_inv _ _ _ Hs) as (Hr & _).
    destruct (fresh_one (labels (seqt Θ'))) as (y & Hy).
    pose proof (sub_Desc _ _ _ Hu) as HDu.
    assert (HA : relevant S0 A) by (apply (mok_box S0 S0); eauto).
    set (Γ := Rel x' y :: Fm y A :: seqt Θ').
    assert (HG : prov X' Γ).
    { eapply (ext_prov X' (fun t y Γ => smaps e Γ t y) y S0 [A] [] Γ) with
        (Ss := []) (S := S0) (l := root u) (x := x') (vs := []); auto using incl_refl.
      - intros; eapply smaps_node; eauto.
      - intros l' Γ' _ Hl'. exists (Node l' []). split; [apply stretch_refl|].
        constructor; auto. intros t [].
      - intros B [<-|[]]. split; auto. unfold Γ; simpl; auto.
      - simpl; auto.
      - intros i [<-|[]]. unfold Γ; simpl; auto.
      - intros B Hq. split; [|eapply HΘ; eauto]. unfold Γ. right; right.
        apply seqt_fm. exists u'. rewrite Hr; auto.
      - intros t y' Γ' Ht HI Hr' Hs'.
        apply (Huse x u x' u' t y' Γ'); auto.
        + apply HB. apply in_map; auto.
        + intros i Hi. apply HI. unfold Γ; simpl; auto. }
    apply p_box with (x := x') (y := y) (A := A); auto. apply seqt_fm. exists u'. rewrite Hr; auto.
  - (* a path *)
    destruct Hd as (Hmn & Hlen & Hreal & w & Hw).
    destruct (realpath_last _ _ Hreal) as (c & Hlc & Hz). simpl in HB. rewrite Hw in HB.
    rewrite Hz in *. rewrite sub_app in Hw.
    destruct (sub Θ x) as [u|] eqn:Hu; [|discriminate].
    destruct (stretch_addr e x Θ Θ' u HK' Hu) as (x' & u' & Hu' & Hs & _ & _ & _ & Hg).
    destruct (stretch_inv _ _ _ Hs) as (Hr & _).
    destruct (stretch_addr e c u u' w Hs Hw) as (c' & w' & Hw' & Hsw & Hl1 & Hl2 & Hl3 & _).
    destruct (stretch_inv _ _ _ Hsw) as (Hrw & Hkw).
    pose proof (sub_Desc _ _ _ Hu) as HDu. pose proof (sub_Desc _ _ _ Hw) as HDw.
    assert (Hz' : sub Θ' (x' ++ c') = Some w') by (rewrite sub_app, Hu'; auto).
    apply (shorten_gen m n (length c') (seqt Θ') x' (x' ++ c')); auto.
    + split; [|split].
      * intros ->. destruct c; [|simpl in *; lia]. rewrite Hl3; auto.
      * lia.
      * rewrite <- Hlen, <- Hlc. auto.
    + eapply seqt_label; eauto.
    + eapply seqt_path; eauto.
    + intros Γ vs HI Hvs Hch.
      eapply (ext_prov X' (fun t y Γ => smaps e Γ t y) (x' ++ c') S0 (root w) (kids w) (seqt Θ'))
        with (Ss := repeat S0 (pred m)) (S := S0) (l := root u) (x := x') (vs := vs); auto.
      * intros; eapply smaps_node; eauto.
      * intros l' Γ' HI' Hl'. exists (Node l' (kids w')). split; [constructor; auto|].
        constructor; auto. intros t Ht. apply In_nth_error in Ht. destruct Ht as (i & Hi).
        assert (Ht : sub Θ' ((x' ++ c') ++ [i]) = Some t) by (apply sub_snoc; eauto).
        exists ((x' ++ c') ++ [i]). split; [apply HI', seqt_rel; eauto|].
        eapply maps_seqt; eauto.
      * intros A Hp. split.
        -- apply seqt_fm. exists w'. rewrite Hrw; auto.
        -- eapply HΘ; [|eauto]. eapply Desc_trans; eauto.
      * rewrite repeat_length; auto.
      * apply mchain_repeat.
      * intros A Hp. split.
        -- apply HI, seqt_fm. exists u'. rewrite Hr; auto.
        -- eapply HΘ; eauto.
      * intros t y' Γ' Ht HI' Hr' Hs'. apply (Huse x u x' u' t y' Γ'); auto.
        -- apply HB. apply in_map; auto.
        -- eapply incl_tran; eauto.
Qed.

End Sound.

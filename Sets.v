(** * Sets of axioms (Section 8 of the paper), and the logics with one axiom *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Algorithm Dense.
Import ListNotations.

(** ** Changing the set of axioms *)

Lemma prov_mono (X X' : axioms) Γ : (forall m n, X m n -> X' m n) -> prov X Γ -> prov X' Γ.
Proof.
  intros HS H; induction H.
  - eapply p_ax; eauto.
  - eapply p_and; eauto.
  - eapply p_or; eauto.
  - eapply p_box; eauto.
  - eapply p_dia; eauto.
  - eapply p_R; eauto.
Qed.

(** All [X]-frames are [X']-frames. *)
Definition frames_incl (X X' : axioms) : Prop :=
  forall (W : Type) (R : W -> W -> Prop), frame_for X R -> frame_for X' R.

Lemma countermodel_frames X X' F : frames_incl X X' -> countermodel X F -> countermodel X' F.
Proof. intros H (M & H1 & H2 & H3). exists M. split; [auto|split; [apply H, H2|auto]]. Qed.

(** ** The decision procedures *)

(** What we get for every formula: a proof in labK_X or a finite countermodel. *)
Definition result (X : axioms) (F : form) : Type :=
  {prov X [Fm [] F]} + {countermodel X F}.

(** Theorem 8.1 *)
Theorem setdense X : (forall m n, In (m, n) X -> n < m) -> forall F, result (of_list X) F.
Proof. intros H F. apply decide_dense, H. Defined.

(** Theorem 8.3.  The last hypothesis is Condition (6) of the paper. *)
Theorem settrans X a b :
  (forall m n, In (m, n) X -> 1 <= m /\ m <> n) ->
  In (a, b) X -> a < b ->
  (forall m n, In (m, n) X -> m < n -> a <= m) ->
  (forall m n, In (m, n) X -> n < m -> 1 <= n -> a <= m) ->
  forall F, result (of_list X) F.
Proof.
  intros Hpos Hab Hlt Hmin Hcond F. apply (decide_trans X a b Hab); auto.
  - apply (Hpos a b Hab).
  - intros m n H. destruct (Hpos m n H) as (H1 & H2). split; auto.
    destruct (Nat.eq_dec n 0) as [->|Hn]; auto. right.
    destruct (Nat.lt_ge_cases m n) as [Hmn|Hmn]; [eapply Hmin; eauto|eapply Hcond; eauto; lia].
Defined.

(** The pseudo-transitive axiom with the smallest [a] *)
Lemma smallest (X : list (nat * nat)) :
  { p | In p X /\ fst p < snd p /\ forall m n, In (m, n) X -> m < n -> fst p <= m } +
  { forall m n, In (m, n) X -> n <= m }.
Proof.
  induction X as [|(m, n) X [((a, b) & H1 & H2 & H3)|IH]]; simpl in *.
  - right. intros m n [].
  - left. destruct (lt_dec m n) as [Hl|Hl]; [destruct (le_dec m a) as [Ha|Ha]|].
    + exists (m, n). simpl. split; [auto|split; [auto|]]. intros m' n' [E|H] Hl'.
      * injection E as <- <-. auto.
      * specialize (H3 _ _ H Hl'). lia.
    + exists (a, b). simpl. split; [auto|split; [auto|]]. intros m' n' [E|H] Hl'.
      * injection E as <- <-. lia.
      * eauto.
    + exists (a, b). simpl. split; [auto|split; [auto|]]. intros m' n' [E|H] Hl'.
      * injection E as <- <-. lia.
      * eauto.
  - destruct (lt_dec m n) as [Hl|Hl]; [left; exists (m, n)|right]; simpl.
    + split; [auto|split; [auto|]]. intros m' n' [E|H] Hl'.
      * injection E as <- <-. auto.
      * specialize (IH _ _ H). lia.
    + intros m' n' [E|H]; [injection E as <- <-; lia|auto].
Defined.

(** Corollary 8.4 *)
Lemma refl_longer {W} (R : W -> W -> Prop) : (forall x, R x x) -> forall k n x y,
  rpath R n x y -> rpath R (k + n) x y.
Proof. intros H; induction k as [|k IH]; intros n x y Hp; simpl; auto. exists x; auto. Qed.

Theorem reflexive X : (forall m n, In (m, n) X -> 1 <= m /\ m <> n) -> In (1, 0) X ->
  forall F, result (of_list X) F.
Proof.
  intros Hpos H10 F.
  set (keep := fun p : nat * nat => (fst p <? snd p) || ((fst p =? 1) && (snd p =? 0))).
  set (S1 := filter keep X).
  assert (HS1 : forall m n, In (m, n) S1 <-> In (m, n) X /\ (m < n \/ m = 1 /\ n = 0)).
  { intros m n. unfold S1, keep. rewrite filter_In. simpl.
    rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, !Nat.eqb_eq. tauto. }
  assert (Hr : result (of_list S1) F).
  { destruct (smallest S1) as [((a, b) & H1 & H2 & H3)|H]; simpl in *.
    - apply (settrans S1 a b); auto.
      + intros m n H. apply Hpos, HS1, H.
      + intros m n H Hl Hn. apply HS1 in H. lia.
    - apply setdense. intros m n Hi. pose proof (H _ _ Hi). apply HS1 in Hi. lia. }
  destruct Hr as [H|H]; [left|right].
  - eapply prov_mono; [|exact H]. intros m n Hi. apply HS1 in Hi. apply Hi.
  - eapply countermodel_frames; [|exact H]. intros W R HR m n Hi x y Hp.
    destruct (Nat.lt_ge_cases m n) as [Hl|Hl]; [apply (HR m n); auto; apply HS1; auto|].
    replace m with ((m - n) + n) by lia. apply refl_longer; auto.
    intros z. destruct (HR 1 0) with (x := z) (y := z) as (u & Hu & E); simpl; auto.
    + apply HS1. auto.
    + simpl in E. now subst.
Defined.

(** The first three lines of Figure 7. *)
Definition covered (X : list (nat * nat)) : Prop :=
  (forall m n, In (m, n) X -> 1 <= m /\ m <> n) /\
  ((forall m n, In (m, n) X -> n < m) \/
   (exists a b, In (a, b) X /\ a < b /\ (forall m n, In (m, n) X -> m < n -> a <= m) /\
                (forall m n, In (m, n) X -> n < m -> 1 <= n -> a <= m)) \/
   In (1, 0) X).

Theorem decide_set X : covered X -> forall F, result (of_list X) F.
Proof.
  intros (Hpos & Hc) F.
  destruct (in_dec (fun p q : nat * nat => ltac:(decide equality; apply Nat.eq_dec) : {p = q} + {p <> q}) (1, 0) X)
    as [H|H]; [now apply reflexive|].
  destruct (smallest X) as [((a, b) & H1 & H2 & H3)|H0]; simpl in *.
  - apply (settrans X a b); auto. destruct Hc as [Hc|[(a' & b' & H1' & H2' & H3' & H4')|Hc]].
    + specialize (Hc _ _ H1). lia.
    + intros m n Hi Hl Hn. pose proof (H4' m n Hi Hl Hn). pose proof (H3 _ _ H1' H2'). lia.
    + contradiction.
  - apply setdense. intros m n Hi. specialize (H0 m n Hi). destruct (Hpos m n Hi). lia.
Defined.

(** ** One axiom: Theorems 4.5, 5.1, 6.4 and 7.12 together *)
Theorem decide_single m n : 1 <= m -> forall F, result (single m n) F.
Proof.
  intros Hm F. destruct (Nat.eq_dec m n) as [<-|Hn].
  - (* K *)
    assert (H : result (of_list []) F) by (apply setdense; intros ? ? []).
    destruct H as [H|H]; [left|right].
    + eapply prov_mono; [|exact H]. intros ? ? [].
    + eapply countermodel_frames; [|exact H]. intros W R _ m' n' (-> & ->) x y Hp. exact Hp.
  - assert (H : result (of_list [(m, n)]) F).
    { apply decide_set. split.
      - intros m' n' [E|[]]. injection E as <- <-. auto.
      - destruct (Nat.lt_ge_cases m n) as [Hl|Hl].
        + right; left. exists m, n. split; [simpl; auto|split; [auto|]].
          split; intros m' n' [E|[]]; injection E as <- <-; lia.
        + left. intros m' n' [E|[]]; injection E as <- <-; lia. }
    destruct H as [H|H]; [left|right].
    + eapply prov_mono; [|exact H]. intros m' n' [E|[]]. injection E as <- <-. split; auto.
    + eapply countermodel_frames; [|exact H]. intros W R HR m' n' (-> & ->). apply (HR m n). unfold of_list. simpl. auto.
Defined.

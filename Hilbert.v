(** * The logics as Hilbert systems: Theorem 2.2 of the paper, and the relation to labK_X

    The paper quotes Theorem 2.2 (Kripke completeness) from the literature.  Here we prove it
    with the usual canonical model.  This needs excluded middle, which is a hypothesis of the
    theorems, and not an axiom.  For axioms with m = 0 (where all paths of length n are
    cycles) we also need that sets of formulas with the same elements are equal. *)
From Stdlib Require Import List Arith Lia Bool.
From Stdlib Require Cantor ClassicalFacts.
From PseudoK Require Import Syntax Labelled Models Trees Premises Algorithm Dense Sets Zero Infinite.
Import ListNotations.

(** ** Formulas can be enumerated *)
Definition pr (a b : nat) : nat := Cantor.to_nat (a, b).
Lemma pr_inj a b a' b' : pr a b = pr a' b' -> a = a' /\ b = b'.
Proof. unfold pr. intros H. apply Cantor.to_nat_inj in H. now injection H. Qed.

Fixpoint code (A : form) : nat :=
  match A with
  | Atom a => pr 0 a
  | NAtom a => pr 1 a
  | And A B => pr 2 (pr (code A) (code B))
  | Or A B => pr 3 (pr (code A) (code B))
  | Box A => pr 4 (code A)
  | Dia A => pr 5 (code A)
  end.

Lemma code_inj A : forall B, code A = code B -> A = B.
Proof.
  induction A; intros [] H; simpl in H; apply pr_inj in H; destruct H as (H1 & H2); try discriminate; auto;
    try (now f_equal; auto); apply pr_inj in H2; destruct H2; f_equal; auto.
Qed.

(** ** Implication and falsum

    They are not in the language, but they can be defined, and they are convenient here. *)
Definition Imp (A B : form) : form := Or (neg A) B.
Definition Bot : form := And (Atom 0) (NAtom 0).

Lemma peval_Imp v A B : peval v (Imp A B) = implb (peval v A) (peval v B).
Proof. unfold Imp. simpl. rewrite peval_neg. now destruct (peval v A). Qed.
Lemma peval_Bot v : peval v Bot = false.
Proof. unfold Bot. simpl. now destruct (v (Atom 0)). Qed.

(** The axioms and modus ponens with implications *)
Lemma t_K' X A B : theorem X (Imp (Box (Imp A B)) (Imp (Box A) (Box B))).
Proof. unfold Imp. simpl. rewrite neg_neg. apply t_K. Qed.
Lemma t_ax' X m n A : X m n -> theorem X (Imp (boxn m A) (boxn n A)).
Proof. intros H. unfold Imp. rewrite neg_boxn. now apply t_ax. Qed.
Lemma t_mp' X A B : theorem X (Imp A B) -> theorem X A -> theorem X B.
Proof. apply t_mp. Qed.
Global Opaque Imp Bot.

Ltac pv := simpl; rewrite ?peval_Imp, ?peval_neg, ?peval_Bot; simpl;
  rewrite ?peval_Imp, ?peval_neg, ?peval_Bot, ?neg_neg.

(** ** Derivations from sets of formulas *)
Definition imps (l : list form) (A : form) : form := fold_right Imp A l.

Lemma peval_imps v l A : peval v (imps l A) = true <->
  ((forall B, In B l -> peval v B = true) -> peval v A = true).
Proof.
  induction l as [|B l IH]; simpl.
  - split; auto.
  - rewrite peval_Imp, implb_true_iff, IH. split; intros H; auto. intros HB Hl. apply H. intros C [<-|HC]; auto.
Qed.

Definition set := form -> Prop.
Definition add (Γ : set) (A : form) : set := fun B => Γ B \/ B = A.

Section Hilbert.
Variable X : axioms.
Notation "|- A" := (theorem X A) (at level 70, A at level 69).

Definition ded (Γ : set) (A : form) : Prop := exists l, (forall B, In B l -> Γ B) /\ |- imps l A.
Definition cons (Γ : set) : Prop := ~ ded Γ Bot.

Lemma ded_thm (Γ : set) A : |- A -> ded Γ A.
Proof. intros H. exists []. split; auto. intros B []. Qed.

Lemma ded_in (Γ : set) A : Γ A -> ded Γ A.
Proof.
  intros H. exists [A]. split; [intros B [<-|[]]; auto|]. apply t_taut. intros v. pv.
  now destruct (peval v A).
Qed.

Lemma ded_mp Γ A B : ded Γ (Imp A B) -> ded Γ A -> ded Γ B.
Proof.
  intros (l & H1 & H2) (l' & H1' & H2'). exists (l ++ l'). split.
  - intros C HC. apply in_app_iff in HC. destruct HC; auto.
  - eapply t_mp'; [|exact H2']. eapply t_mp'; [|exact H2]. apply t_taut. intros v. pv.
    rewrite !implb_true_iff, !peval_imps, ?peval_Imp. intros H3 H4 H5.
    assert (E : implb (peval v A) (peval v B) = true).
    { apply H3. intros C HC. apply H5, in_app_iff; auto. }
    rewrite implb_true_iff in E. apply E, H4. intros C HC. apply H5, in_app_iff; auto.
Qed.

(** Propositional consequences *)
Lemma ded_taut1 Γ A B : (forall v, implb (peval v A) (peval v B) = true) -> ded Γ A -> ded Γ B.
Proof. intros H. apply ded_mp. apply ded_thm, t_taut. intros v. rewrite peval_Imp. apply H. Qed.
Lemma ded_taut2 Γ A B C : (forall v, implb (peval v A) (implb (peval v B) (peval v C)) = true) ->
  ded Γ A -> ded Γ B -> ded Γ C.
Proof. intros H H1. apply ded_mp. eapply ded_mp; [|exact H1]. apply ded_thm, t_taut.
  intros v. rewrite !peval_Imp. apply H. Qed.

Lemma ded_mono (Γ Γ' : set) A : (forall B, Γ B -> Γ' B) -> ded Γ A -> ded Γ' A.
Proof. intros H (l & H1 & H2). exists l; auto. Qed.

Lemma ded_add Γ A B : ded (add Γ A) B -> ded Γ (Imp A B).
Proof.
  intros (l & H1 & H2). exists (filter (fun C => if form_eq_dec C A then false else true) l). split.
  - intros C HC. apply filter_In in HC. destruct HC as (HC & E).
    destruct (form_eq_dec C A); [discriminate|]. destruct (H1 C HC); [auto|contradiction].
  - eapply t_mp'; [|exact H2]. apply t_taut. intros v. pv.
    rewrite implb_true_iff, !peval_imps, ?peval_Imp, implb_true_iff. intros H3 H4 H5. apply H3.
    intros C HC. destruct (form_eq_dec C A) as [->|Hn]; auto. apply H4. apply filter_In. split; auto.
    now destruct (form_eq_dec C A).
Qed.

(** ** Maximal consistent sets *)
Hypothesis EM : excluded_middle.

Definition mcs (Γ : set) : Prop := cons Γ /\ forall A, Γ A \/ Γ (neg A).

Lemma mcs_ded Γ A : mcs Γ -> ded Γ A -> Γ A.
Proof.
  intros (H1 & H2) H. destruct (H2 A) as [HA|HA]; auto. exfalso. apply H1.
  eapply (ded_taut2 _ (neg A) A); [|apply ded_in; exact HA|auto].
  intros v. pv. now destruct (peval v A).
Qed.

Lemma mcs_neg Γ A : mcs Γ -> Γ (neg A) <-> ~ Γ A.
Proof.
  intros H. split.
  - intros H1 H2. apply H. eapply (ded_taut2 _ (neg A) A); [|apply ded_in; auto|apply ded_in; auto].
    intros v. pv. now destruct (peval v A).
  - intros HN. destruct (proj2 H A); [contradiction|auto].
Qed.

(** Lindenbaum's Lemma *)
Section Lindenbaum.
Variable Γ : set.
Hypothesis HG : cons Γ.

Fixpoint stage (n : nat) : set :=
  match n with
  | 0 => Γ
  | S n => fun B => stage n B \/ (code B = n /\ cons (add (stage n) B))
  end.
Definition maximal : set := fun B => exists n, stage n B.

Lemma stage_mono n k B : n <= k -> stage n B -> stage k B.
Proof. induction 1 as [|k _ IH]; auto. intros H'; left; auto. Qed.

Lemma stage_cons n : cons (stage n).
Proof.
  induction n as [|n IH]; [exact HG|]. intros H.
  destruct (EM (exists B, code B = n /\ cons (add (stage n) B))) as [(B & E & HB)|HN].
  - apply HB. eapply ded_mono; [|exact H]. intros C [HC|(E' & _)]; [left; auto|right].
    apply code_inj. congruence.
  - apply IH. eapply ded_mono; [|exact H]. intros C [HC|(E' & HC)]; auto. exfalso; eauto.
Qed.

Lemma maximal_ded A : ded maximal A -> exists n, ded (stage n) A.
Proof.
  intros (l & H1 & H2).
  assert (H : exists n, forall B, In B l -> stage n B).
  { clear H2. induction l as [|B l IH]; [exists 0; intros B []|].
    destruct IH as (n & Hn); [intros; apply H1; simpl; auto|].
    destruct (H1 B) as (k & Hk); [simpl; auto|]. exists (max n k).
    intros C [<-|HC]; [apply (stage_mono k)|apply (stage_mono n)]; auto; lia. }
  destruct H as (n & Hn). exists n, l. auto.
Qed.

Lemma maximal_mcs : mcs maximal /\ forall A, Γ A -> maximal A.
Proof.
  assert (Hc : cons maximal) by (intros H; apply maximal_ded in H; destruct H as (n & H); now apply stage_cons in H).
  assert (Hd : forall A, maximal A \/ ded maximal (neg A)).
  { intros A. destruct (EM (cons (add (stage (code A)) A))) as [H|H].
    - left. exists (S (code A)). right. auto.
    - right. assert (H' : ded (add (stage (code A)) A) Bot) by (destruct (EM (ded (add (stage (code A)) A) Bot)); tauto).
      apply ded_add in H'. eapply ded_mono; [|eapply ded_taut1; [|exact H']].
      + intros B HB. exists (code A). exact HB.
      + intros v. pv. now destruct (peval v A). }
  split; [split; auto|].
  - intros A. destruct (Hd A) as [H|H]; auto. destruct (Hd (neg A)) as [H'|H']; auto. exfalso.
    apply Hc. eapply (ded_taut2 _ (neg A) (neg (neg A))); eauto.
    intros v. pv. now destruct (peval v A).
  - intros A HA. exists 0. exact HA.
Qed.
End Lindenbaum.

(** ** Modal reasoning *)
Lemma box_mono A B : |- Imp A B -> |- Imp (Box A) (Box B).
Proof. intros H. eapply t_mp'; [apply t_K'|]. now apply t_nec. Qed.

Lemma boxn_mono n A B : |- Imp A B -> |- Imp (boxn n A) (boxn n B).
Proof. intros H. induction n as [|n IH]; simpl; auto using box_mono. Qed.

Definition unbox (Γ : set) : set := fun A => Γ (Box A).

Lemma ded_box Γ A : ded (unbox Γ) A -> ded Γ (Box A).
Proof.
  intros (l & H1 & H2). exists (map Box l). split.
  - intros B HB. apply in_map_iff in HB. destruct HB as (C & <- & HC). apply (H1 C HC).
  - clear H1. revert A H2. induction l as [|B l IH]; intros A H; simpl.
    + now apply t_nec.
    + (* from B → l → A to □B → □l → □A *)
      assert (H' : |- imps l (Imp B A)).
      { eapply t_mp'; [|exact H]. apply t_taut. intros v. pv.
        rewrite !implb_true_iff, !peval_imps, ?peval_Imp, implb_true_iff. auto. }
      apply IH in H'. simpl in H'. eapply t_mp'; [|exact H']. eapply t_mp'; [|apply (t_K' X B A)].
      apply t_taut. intros v. pv. rewrite !implb_true_iff, !peval_imps. simpl.
      auto.
Qed.

(** ** The canonical model *)
Definition cw : Type := { Γ : set | mcs Γ }.
Definition crel (x y : cw) : Prop := forall A, proj1_sig x (Box A) -> proj1_sig y A.
Definition canonical : model :=
  {| world := cw; acc := crel; val := fun x a => proj1_sig x (Atom a) |}.

Lemma extend_to (Γ : set) : cons Γ -> exists y : cw, forall A, Γ A -> proj1_sig y A.
Proof. intros H. destruct (maximal_mcs Γ H) as (H1 & H2). exists (exist _ (maximal Γ) H1). exact H2. Qed.

Lemma c_ded (x : cw) A : ded (proj1_sig x) A -> proj1_sig x A.
Proof. apply mcs_ded, (proj2_sig x). Qed.
Lemma c_neg (x : cw) A : proj1_sig x (neg A) <-> ~ proj1_sig x A.
Proof. apply mcs_neg, (proj2_sig x). Qed.

Lemma c_box (x : cw) A : ~ proj1_sig x (Box A) -> exists y, crel x y /\ ~ proj1_sig y A.
Proof.
  intros H. destruct (extend_to (add (unbox (proj1_sig x)) (neg A))) as (y & Hy).
  - intros HN. apply H, c_ded, ded_box. apply ded_add in HN.
    eapply ded_taut1; [|exact HN]. intros v. pv. now destruct (peval v A).
  - exists y. split.
    + intros B HB. apply Hy. left. exact HB.
    + apply c_neg, Hy. right. auto.
Qed.

Lemma c_dia (x : cw) A : proj1_sig x (Dia A) <-> ~ proj1_sig x (Box (neg A)).
Proof. rewrite <- c_neg. simpl. now rewrite neg_neg. Qed.

Lemma truth A : forall x : cw, force canonical x A <-> proj1_sig x A.
Proof.
  induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros x; simpl.
  - tauto.
  - symmetry. apply (c_neg x (Atom a)).
  - rewrite IHA, IHB. split.
    + intros (H1 & H2). apply c_ded. eapply (ded_taut2 _ A B); eauto using ded_in.
      intros v. pv. now destruct (peval v A), (peval v B).
    + intros H. split; apply c_ded; (eapply (ded_taut1 _ (And A B)); [|now apply ded_in]);
        intros v; simpl; now destruct (peval v A), (peval v B).
  - rewrite IHA, IHB. split.
    + intros [H|H]; apply c_ded; (eapply ded_taut1; [|apply ded_in, H]);
        intros v; simpl; now destruct (peval v A), (peval v B).
    + intros H. destruct (EM (proj1_sig x A)) as [HA|HA]; auto. right. apply c_neg in HA. apply c_ded.
      eapply (ded_taut2 _ (Or A B) (neg A)); [|now apply ded_in|now apply ded_in].
      intros v. pv. now destruct (peval v A), (peval v B).
  - split.
    + intros H. destruct (EM (proj1_sig x (Box A))) as [HA|HA]; auto. exfalso.
      apply c_box in HA. destruct HA as (y & Hy & HN). apply HN, IHA, H, Hy.
    + intros H y Hy. apply IHA. apply Hy, H.
  - rewrite c_dia. split.
    + intros (y & Hy & H) HN. apply IHA in H. apply Hy in HN. apply c_neg in HN. contradiction.
    + intros H. apply c_box in H. destruct H as (y & Hy & H). exists y. split; auto. apply IHA.
      destruct (EM (proj1_sig y A)) as [HA|HA]; auto. exfalso. apply H, c_neg, HA.
Qed.

(** If everything that is necessary at x in m >= 1 steps is true at y, then there is a path of
    length m from x to y. *)
Lemma c_path m : forall x y : cw, (forall A, proj1_sig x (boxn (S m) A) -> proj1_sig y A) ->
  rpath crel (S m) x y.
Proof.
  induction m as [|m IH]; intros x y H.
  - exists y. split; [exact H|reflexivity].
  - set (D := fun C => unbox (proj1_sig x) C \/ exists B, C = neg (boxn (S m) B) /\ ~ proj1_sig y B).
    assert (Hl : forall l, (forall C, In C l -> D C) -> exists B, ~ proj1_sig y B /\
              ded (unbox (proj1_sig x)) (Imp (imps l Bot) (boxn (S m) B))).
    { induction l as [|C l IHl]; intros Hl.
      - exists Bot. split.
        + intros HB. apply (proj1 (proj2_sig y)). now apply ded_in.
        + apply ded_thm, t_taut. intros v. pv. reflexivity.
      - destruct IHl as (B & HB & Hd); [intros; apply Hl; simpl; auto|].
        destruct (Hl C) as [HC|(B' & -> & HB')]; [simpl; auto| |].
        + exists B. split; auto.
          eapply (ded_taut2 _ C (Imp (imps l Bot) (boxn (S m) B))); [|now apply ded_in|exact Hd].
          intros v. pv. now destruct (peval v C), (peval v (imps l Bot)), (v (Box (boxn m B))).
        + exists (Or B B'). split.
          * intros HO. apply c_neg in HB. apply HB'. apply c_ded.
            eapply (ded_taut2 _ (Or B B') (neg B)); [|now apply ded_in|now apply ded_in].
            intros v. pv. now destruct (peval v B), (peval v B').
          * assert (M1 : |- Imp (boxn (S m) B) (boxn (S m) (Or B B'))).
            { apply boxn_mono, t_taut. intros v. pv. now destruct (peval v B), (peval v B'). }
            assert (M2 : |- Imp (boxn (S m) B') (boxn (S m) (Or B B'))).
            { apply boxn_mono, t_taut. intros v. pv. now destruct (peval v B), (peval v B'). }
            eapply ded_mp; [|exact Hd].
            eapply (ded_taut2 _ (Imp (boxn (S m) B) (boxn (S m) (Or B B')))
                                (Imp (boxn (S m) B') (boxn (S m) (Or B B')))); [|now apply ded_thm|now apply ded_thm].
            intros v. pv. now destruct (peval v (imps l Bot)), (v (Box (boxn m B))), (v (Box (boxn m B'))),
              (v (Box (boxn m (Or B B')))). }
    destruct (extend_to D) as (z & Hz).
    + intros (l & H1 & H2). destruct (Hl l H1) as (B & HB & Hd). apply HB, H.
      apply c_ded. change (boxn (S (S m)) B) with (Box (boxn (S m) B)). apply ded_box.
      eapply ded_mp; [exact Hd|]. now apply ded_thm.
    + exists z. split.
      * intros A HA. apply Hz. left. exact HA.
      * apply IH. intros B HB. destruct (EM (proj1_sig y B)) as [HB'|HB']; auto. exfalso.
        apply (proj1 (c_neg z (boxn (S m) B))); auto. apply Hz. right. eauto.
Qed.

Lemma c_boxn n A : forall x y : cw, rpath crel n x y -> proj1_sig x (boxn n A) -> proj1_sig y A.
Proof.
  induction n as [|n IH]; intros x y H HA; simpl in *; [now subst|].
  destruct H as (z & Hz & H). eapply IH; eauto.
Qed.

Lemma canonical_axiom m n : X m n -> forall x y : cw, rpath crel n x y ->
  forall A, proj1_sig x (boxn m A) -> proj1_sig y A.
Proof.
  intros Hmn x y Hp A HA. apply (c_boxn n A x y Hp). apply c_ded.
  eapply ded_mp; [apply ded_thm, (t_ax' X m n A Hmn)|]. now apply ded_in.
Qed.

(** If a formula is not a theorem, then it is false at a world of the canonical model. *)
Lemma canonical_false F : ~ |- F -> exists x, ~ force canonical x F.
Proof.
  intros H. destruct (extend_to (fun A => A = neg F)) as (x & Hx).
  - intros (l & H1 & H2). apply H. eapply t_mp'; [|exact H2]. apply t_taut. intros v. pv.
    rewrite implb_true_iff, peval_imps, peval_Bot. intros H3. destruct (peval v F) eqn:E; auto. apply H3.
    intros B HB. rewrite (H1 B HB), peval_neg. now rewrite E.
  - exists x. rewrite truth. apply c_neg, Hx. reflexivity.
Qed.

(** Theorem 2.2, for all sets of axioms with m >= 1 *)
Theorem kripke F : (forall m n, X m n -> 1 <= m) -> (|- F <-> kvalid X F).
Proof.
  intros Hpos. split.
  - intros H M HM. apply (theorem_sound X F H M); auto. intros w A. apply EM.
  - intros H. destruct (EM (|- F)) as [HF|HF]; auto. exfalso.
    destruct (canonical_false F HF) as (x & Hx). apply Hx, H.
    intros m n Hmn u v Hp. pose proof (Hpos _ _ Hmn). destruct m as [|m]; [lia|].
    apply c_path. now apply (canonical_axiom (S m) n).
Qed.

(** Theorem 2.2, for arbitrary sets of axioms *)
Definition set_extensionality : Prop := forall Γ Γ' : set, (forall A, Γ A <-> Γ' A) -> Γ = Γ'.

Theorem kripke_all F : set_extensionality -> (|- F <-> kvalid X F).
Proof.
  intros HE. split.
  - intros H M HM. apply (theorem_sound X F H M); auto. intros w A. apply EM.
  - intros H. destruct (EM (|- F)) as [HF|HF]; auto. exfalso.
    destruct (canonical_false F HF) as (x & Hx). apply Hx, H.
    intros m n Hmn u v Hp. destruct m as [|m]; [|apply c_path; now apply (canonical_axiom (S m) n)].
    pose proof (canonical_axiom 0 n Hmn u v Hp) as Hi. simpl in Hi. simpl.
    destruct u as (Γ & HG), v as (Γ' & HG'). simpl in *.
    assert (E : Γ = Γ').
    { apply HE. intros A. split; auto. intros HA. destruct (proj2 HG A) as [HA'|HA']; auto.
      exfalso. apply Hi in HA'. apply (proj1 (mcs_neg Γ' A HG') HA' HA). }
    subst Γ'. f_equal. apply (ClassicalFacts.proof_irrelevance_cci EM).
Qed.
End Hilbert.

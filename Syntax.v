(** * Formulas, frames, models, and the logics K + { ♢^m Ā ∨ □^n A }
    (Section 2.1 of the paper) *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

(** ** Formulas

    Negation occurs only at atoms: [NAtom a] is the negated atom ā.  The negation Ā of an
    arbitrary formula A is [neg A].  It is defined via the de Morgan laws. *)
Inductive form : Type :=
| Atom (a : nat)
| NAtom (a : nat)
| And (A B : form)
| Or (A B : form)
| Box (A : form)
| Dia (A : form).

(** The symbols of the paper *)
Declare Scope form_scope.
Delimit Scope form_scope with form.
Bind Scope form_scope with form.
Notation "□ A" := (Box A) (at level 35, right associativity, format "□ A") : form_scope.
Notation "♢ A" := (Dia A) (at level 35, right associativity, format "♢ A") : form_scope.
Notation "A ∧ B" := (And A B) (at level 80, right associativity) : form_scope.
Notation "A ∨ B" := (Or A B) (at level 85, right associativity) : form_scope.
Open Scope form_scope.

Definition form_eq_dec : forall A B : form, {A = B} + {A <> B}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Fixpoint neg (A : form) : form :=
  match A with
  | Atom a => NAtom a
  | NAtom a => Atom a
  | A ∧ B => neg A ∨ neg B
  | A ∨ B => neg A ∧ neg B
  | □A => ♢(neg A)
  | ♢A => □(neg A)
  end.

Lemma neg_neg A : neg (neg A) = A.
Proof. induction A; simpl; congruence. Qed.

Lemma neg_inj A B : neg A = neg B -> A = B.
Proof. intros H. rewrite <- (neg_neg A), H. apply neg_neg. Qed.

Lemma neg_neq A : neg A <> A.
Proof. destruct A; discriminate. Qed.

Fixpoint boxn (k : nat) (A : form) : form :=
  match k with 0 => A | S k => □(boxn k A) end.
Fixpoint dian (k : nat) (A : form) : form :=
  match k with 0 => A | S k => ♢(dian k A) end.

Lemma neg_boxn k A : neg (boxn k A) = dian k (neg A).
Proof. induction k; simpl; congruence. Qed.

(** The axiom ♢^m Ā ∨ □^n A, display (1) of the paper *)
Definition ax (m n : nat) (A : form) : form := dian m (neg A) ∨ boxn n A.

(** The number of symbols ∧, ∨, □, ♢ in a formula (proof of Theorem 2.6) *)
Fixpoint size (A : form) : nat :=
  match A with
  | Atom _ | NAtom _ => 0
  | And A B | Or A B => S (size A + size B)
  | Box A | Dia A => S (size A)
  end.

Lemma size_neg A : size (neg A) = size A.
Proof. induction A; simpl; congruence. Qed.

(** Modal depth (Section 7). *)
Fixpoint md (A : form) : nat :=
  match A with
  | Atom _ | NAtom _ => 0
  | And A B | Or A B => Nat.max (md A) (md B)
  | Box A | Dia A => S (md A)
  end.

Lemma md_neg A : md (neg A) = md A.
Proof. induction A; simpl; congruence. Qed.

(** Subformulas. *)
Fixpoint subf (A : form) : list form :=
  A :: match A with
       | Atom _ | NAtom _ => []
       | And A B | Or A B => subf A ++ subf B
       | Box A | Dia A => subf A
       end.

Lemma subf_neg A : subf (neg A) = map neg (subf A).
Proof. induction A; simpl; rewrite ?map_app; congruence. Qed.

(** The relevant formulas of Definition 3.1 are those with [relevant (subf F) A].  We
    need this also for other sets than [subf F] (Section 7). *)
Definition relevant (S : list form) (A : form) : Prop := In A S \/ In (neg A) S.

Lemma relevant_neg S A : relevant S (neg A) <-> relevant S A.
Proof. unfold relevant. rewrite neg_neg. tauto. Qed.

(** ** Sets of axioms

    [X m n] means that ♢^m Ā ∨ □^n A is an axiom, i.e., (m,n) ∈ X in Section 8. *)
Definition axioms : Type := nat -> nat -> Prop.
Definition single (m n : nat) : axioms := fun m' n' => m' = m /\ n' = n.
Definition of_list (l : list (nat * nat)) : axioms := fun m n => In (m, n) l.

(** ** Frames and models (Definition 2.1) *)

(** [rpath R k x y]: there is a path of length [k] from [x] to [y]. *)
Fixpoint rpath {W : Type} (R : W -> W -> Prop) (k : nat) (x y : W) : Prop :=
  match k with
  | 0 => x = y
  | S k => exists z, R x z /\ rpath R k z y
  end.

(** [frame_for X R]: the frame [(W,R)] is a K_X-frame. *)
Definition frame_for (X : axioms) {W : Type} (R : W -> W -> Prop) : Prop :=
  forall m n, X m n -> forall x y, rpath R n x y -> rpath R m x y.

Record model : Type := Model {
  world : Type;
  acc : world -> world -> Prop;
  val : world -> nat -> Prop }.

Definition model_for (X : axioms) (M : model) : Prop := frame_for X (acc M).

Fixpoint force (M : model) (w : world M) (A : form) : Prop :=
  match A with
  | Atom a => val M w a
  | NAtom a => ~ val M w a
  | A ∧ B => force M w A /\ force M w B
  | A ∨ B => force M w A \/ force M w B
  | □A => forall v, acc M w v -> force M v A
  | ♢A => exists v, acc M w v /\ force M v A
  end.

(** Truth at all worlds of all K_X-models *)
Definition kvalid (X : axioms) (A : form) : Prop :=
  forall M, model_for X M -> forall w, force M w A.

Definition finite (T : Type) : Prop := exists l : list T, forall x, In x l.

(** Forcing is decidable in the model [M].  If we assume excluded middle, then this
    holds for all models. *)
Definition decides (M : model) : Prop := forall w A, force M w A \/ ~ force M w A.

(** Finite models, where it is decidable if wRv, and if the atom a is true at w. *)
Definition finite_model (M : model) : Prop :=
  finite (world M) /\
  (forall x y, acc M x y \/ ~ acc M x y) /\ (forall x a, val M x a \/ ~ val M x a).

Definition countermodel (X : axioms) (F : form) : Prop :=
  exists M : model, finite_model M /\ model_for X M /\ exists w, ~ force M w F.

(** ** The logic as a Hilbert system *)

(** Propositional tautologies.  The atoms and the formulas □A count as propositional
    variables, and ♢A counts as the negation of □Ā. *)
Fixpoint peval (v : form -> bool) (A : form) : bool :=
  match A with
  | Atom a => v (Atom a)
  | NAtom a => negb (v (Atom a))
  | And A B => peval v A && peval v B
  | Or A B => peval v A || peval v B
  | Box A => v (Box A)
  | Dia A => negb (v (Box (neg A)))
  end.

(** The axioms are the propositional tautologies, the axiom of K, and the axioms in [X]. *)
Inductive theorem (X : axioms) : form -> Prop :=
| t_taut A : (forall v, peval v A = true) -> theorem X A
| t_K A B : theorem X (♢(A ∧ neg B) ∨ (♢(neg A) ∨ □B))
| t_ax m n A : X m n -> theorem X (ax m n A)
| t_mp A B : theorem X (neg A ∨ B) -> theorem X A -> theorem X B
| t_nec A : theorem X A -> theorem X (□A).

Lemma peval_neg v A : peval v (neg A) = negb (peval v A).
Proof.
  induction A; simpl; rewrite ?negb_involutive, ?neg_neg; auto.
  - now rewrite negb_andb, IHA1, IHA2.
  - now rewrite negb_orb, IHA1, IHA2.
Qed.

(** ** Basic facts *)

Lemma rpath_app {W} (R : W -> W -> Prop) j k x y z :
  rpath R j x y -> rpath R k y z -> rpath R (j + k) x z.
Proof.
  revert x; induction j as [|j IH]; simpl; intros x H1 H2.
  - now subst.
  - destruct H1 as (u & Hu & H1). exists u; split; auto.
Qed.

Lemma rpath_split {W} (R : W -> W -> Prop) j k x z :
  rpath R (j + k) x z -> exists y, rpath R j x y /\ rpath R k y z.
Proof.
  revert x; induction j as [|j IH]; simpl; intros x H.
  - exists x; auto.
  - destruct H as (u & Hu & H). destruct (IH _ H) as (y & H1 & H2).
    exists y; split; auto. exists u; auto.
Qed.

Lemma rpath_mono {W} (R R' : W -> W -> Prop) k x y :
  (forall x y, R x y -> R' x y) -> rpath R k x y -> rpath R' k x y.
Proof.
  intros HR; revert x; induction k as [|k IH]; simpl; intros x H; auto.
  destruct H as (u & Hu & H); exists u; auto.
Qed.

Lemma rpath_map {W W'} (f : W -> W') (R : W -> W -> Prop) (R' : W' -> W' -> Prop) k x y :
  (forall x y, R x y -> R' (f x) (f y)) -> rpath R k x y -> rpath R' k (f x) (f y).
Proof.
  intros HR; revert x; induction k as [|k IH]; simpl; intros x H; subst; auto.
  destruct H as (u & Hu & H); exists (f u); auto.
Qed.

Lemma subf_refl A : In A (subf A).
Proof. destruct A; simpl; auto. Qed.

Lemma subf_trans A B C : In A (subf B) -> In B (subf C) -> In A (subf C).
Proof.
  intros HA; induction C; simpl; intros [H|H]; subst; auto;
    try (now simpl in HA); try contradiction;
    try (right; apply in_app_iff in H; apply in_app_iff; tauto);
    try (right; auto).
Qed.

(** If [A] is relevant, then so are its subformulas. *)
Lemma relevant_subf F A B : relevant (subf F) A -> In B (subf A) -> relevant (subf F) B.
Proof.
  intros [H|H] HB; [left; eauto using subf_trans|right].
  apply (subf_trans _ (neg A)); auto. rewrite subf_neg. now apply in_map.
Qed.

Lemma force_boxn M w k A :
  force M w (boxn k A) <-> forall v, rpath (acc M) k w v -> force M v A.
Proof.
  revert w; induction k as [|k IH]; simpl; intros w; split; intros H.
  - intros v ->; auto.
  - apply H; auto.
  - intros v (u & Hu & Hp). apply (proj1 (IH u)); auto.
  - intros v Hv. apply IH. intros u Hu. apply H. exists v; auto.
Qed.

Lemma force_neg M w A : decides M -> (force M w (neg A) <-> ~ force M w A).
Proof.
  intros Hd. revert w; induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros w; simpl.
  - tauto.
  - destruct (Hd w (Atom a)) as [H|H]; simpl in H; tauto.
  - rewrite IHA, IHB. destruct (Hd w A), (Hd w B); tauto.
  - rewrite IHA, IHB. tauto.
  - split.
    + intros (v & Hv & HA) H. apply IHA in HA. auto.
    + intros H. destruct (Hd w (Dia (neg A))) as [HD|HD]; auto. exfalso. apply H.
      intros v Hv. destruct (Hd v A) as [HA|HA]; auto. exfalso. apply HD. simpl.
      exists v; split; auto. now apply IHA.
  - split.
    + intros H (v & Hv & HA). specialize (H v Hv). apply IHA in H. auto.
    + intros H v Hv. apply IHA. intros HA. apply H. eauto.
Qed.

Lemma force_dian M w k A :
  force M w (dian k A) <-> exists v, rpath (acc M) k w v /\ force M v A.
Proof.
  revert w; induction k as [|k IH]; simpl; intros w; split.
  - eauto.
  - intros (v & -> & H); auto.
  - intros (u & Hu & H). apply IH in H. destruct H as (v & Hv & H). eauto.
  - intros (v & (u & Hu & Hv) & H). exists u; split; auto. apply IH; eauto.
Qed.

(** In models with decidable forcing, everything provable in the Hilbert
    system is true.  (All models are of this kind if we assume excluded middle.) *)
Lemma theorem_sound X A : theorem X A ->
  forall M, decides M -> model_for X M -> forall w, force M w A.
Proof.
  intros H M Hd HM; induction H; intros w; simpl.
  - (* tautologies *)
    assert (Hv : forall L : list form, exists l : list (form * bool), forall B, In B L ->
              exists b, In (B, b) l /\ (b = true <-> force M w B) /\
              forall b', In (B, b') l -> b' = b).
    { induction L as [|B L IHL].
      - exists []; simpl; tauto.
      - destruct IHL as (l & Hl).
        destruct (in_dec form_eq_dec B L) as [HB|HB].
        + exists l. intros C [<-|HC]; auto.
        + assert (Hl' : exists l, (forall C, In C L -> exists b, In (C, b) l /\
              (b = true <-> force M w C) /\ forall b', In (C, b') l -> b' = b) /\
              forall b, ~ In (B, b) l).
          { exists (filter (fun p => if form_eq_dec (fst p) B then false else true) l).
            split.
            - intros C HC. destruct (Hl C HC) as (b & H1 & H2 & H3).
              exists b; split; [|split]; auto.
              + apply filter_In; split; auto. simpl.
                destruct (form_eq_dec C B); subst; auto.
              + intros b' Hb'; apply filter_In in Hb'; apply H3; tauto.
            - intros b Hb; apply filter_In in Hb; simpl in Hb.
              destruct (form_eq_dec B B); try tauto; destruct Hb; congruence. }
          destruct Hl' as (l' & Hl1 & Hl2).
          destruct (Hd w B) as [HF|HF].
          * exists ((B, true) :: l'). intros C [<-|HC].
            -- exists true; simpl; split; [auto|split; [tauto|]].
               intros b' [E|E]; [congruence|now apply Hl2 in E].
            -- destruct (Hl1 C HC) as (b & H1 & H2 & H3).
               exists b; simpl; split; [auto|split; auto].
               intros b' [E|E]; [congruence|auto].
          * exists ((B, false) :: l'). intros C [<-|HC].
            -- exists false; simpl; split; [auto|split; [split; [discriminate|tauto]|]].
               intros b' [E|E]; [congruence|now apply Hl2 in E].
            -- destruct (Hl1 C HC) as (b & H1 & H2 & H3).
               exists b; simpl; split; [auto|split; auto].
               intros b' [E|E]; [congruence|auto]. }
    destruct (Hv (flat_map (fun B => [B; neg B]) (subf A))) as (l & Hl).
    pose (v := fun B => existsb (fun p => if form_eq_dec (fst p) B then snd p else false) l).
    assert (Hv' : forall B, In B (subf A) ->
              (v B = true <-> force M w B) /\ (v (neg B) = true <-> force M w (neg B))).
    { assert (H0 : forall B, In B (flat_map (fun B => [B; neg B]) (subf A)) ->
                (v B = true <-> force M w B)).
      { intros B HB. destruct (Hl B HB) as (b & H1 & H2 & H3). rewrite <- H2. unfold v. split.
        - intros E; apply existsb_exists in E. destruct E as ((C, b') & HC & E). simpl in E.
          destruct (form_eq_dec C B); [subst|discriminate]. now rewrite <- (H3 _ HC).
        - intros ->. apply existsb_exists. exists (B, true); split; auto. simpl.
          destruct (form_eq_dec B B); congruence. }
      intros B HB. split; apply H0, in_flat_map; exists B; simpl; auto. }
    clear Hv Hl.
    assert (He : forall B, In B (subf A) -> (peval v B = true <-> force M w B)).
    { intros B; induction B; intros HB; simpl.
      - now apply Hv'.
      - rewrite negb_true_iff, <- not_true_iff_false. apply Hv' in HB. simpl in HB. tauto.
      - rewrite andb_true_iff, IHB1, IHB2; try tauto;
          apply (subf_trans _ (And B1 B2) _); auto; simpl; right;
          apply in_app_iff; auto using subf_refl.
      - rewrite orb_true_iff, IHB1, IHB2; try tauto;
          apply (subf_trans _ (Or B1 B2) _); auto; simpl; right;
          apply in_app_iff; auto using subf_refl.
      - now apply Hv'.
      - rewrite negb_true_iff, <- not_true_iff_false. apply Hv' in HB. simpl in HB.
        destruct HB as (_ & HB). rewrite HB.
        change (~ force M w (neg (Dia B)) <-> force M w (Dia B)).
        rewrite force_neg by auto. destruct (Hd w (Dia B)); tauto. }
    apply He; auto using subf_refl.
  - destruct (Hd w (Dia (And A (neg B)))) as [H1|H1]; [left; exact H1|right].
    destruct (Hd w (Dia (neg A))) as [H2|H2]; [left; exact H2|right].
    intros v Hv. destruct (Hd v B) as [HB|HB]; auto. exfalso.
    destruct (Hd v A) as [HA|HA].
    + apply H1. exists v; simpl. split; auto. split; auto. now apply force_neg.
    + apply H2. exists v; simpl. split; auto. now apply force_neg.
  - destruct (Hd w (dian m (neg A))) as [H1|H1]; [left; exact H1|right].
    apply force_boxn. intros v Hv. destruct (Hd v A) as [HA|HA]; auto. exfalso.
    apply H1, force_dian. exists v. split; [apply (HM m n); auto|now apply force_neg].
  - destruct (IHtheorem1 w) as [H1|H1]; auto. apply force_neg in H1; auto.
    exfalso; auto.
  - intros v _; apply IHtheorem.
Qed.

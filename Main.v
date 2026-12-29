(** * Main theorems

    1. Every theorem of the Hilbert system has a proof in labK_X (constructively).
    2. With excluded middle: F is a theorem iff it has a proof in labK_X.
    3. Decidability, for one axiom ♢^m Ā ∨ □^n A with arbitrary m and n, and for the
       sets of axioms in Section 8. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Algorithm Dense Sets Zero Infinite Hilbert.
Import ListNotations.

(** ** From the Hilbert system to labK_X *)
Section ToLab.
Variable X : axioms.
Hypothesis Hpos : forall m n, X m n -> 1 <= m.

Notation P A := (prov X [Fm [] A]).

Lemma lab_at A : P A -> forall x Γ, In (Fm x A) Γ -> prov X Γ.
Proof.
  intros H x Γ Hi. apply (prov_sub X _ (fun _ => x) Γ H). intros i [<-|[]]. exact Hi.
Qed.

Lemma lab_taut A : (forall v, peval v A = true) -> P A.
Proof.
  intros H. apply (cut_all X [] (sf A)); [simpl; auto|]. intros l Hl.
  assert (Hin : forall B, In B l -> In (Fm [] B) (fms [] l ++ [Fm [] A])).
  { intros B Hp. apply in_app_iff. left. now apply fms_In. }
  destruct (lsat_dec l) as [Hs|Hs]; [|eapply bad_prov; eauto using sf_closed].
  destruct (assigns_spec _ _ Hl) as (H1 & _).
  (* the formulas in [l] are false for the following [v] *)
  set (v := fun B => if mem_dec B l then false else true).
  assert (HV : forall D, (In D l -> v D = false) /\ (In (neg D) l -> v D = true)).
  { intros D. unfold v. destruct (mem_dec D l) as [HD|HD]; split; intros HD'; auto; [|contradiction].
    exfalso. exact (proj2 (Hs _ HD) HD'). }
  assert (HE : forall B, In B l -> peval v B = false).
  { induction B as [a|a|B IHB C IHC|B IHB C IHC|B IHB|B IHB]; intros HB;
      pose proof (proj1 (Hs _ HB)) as HS; simpl in HS; simpl.
    - now apply HV.
    - apply negb_false_iff. now apply (HV (Atom a)).
    - destruct HS as [HS|HS]; [rewrite IHB|rewrite IHC, andb_false_r]; auto.
    - rewrite IHB, IHC; tauto.
    - now apply HV.
    - apply negb_false_iff. apply (HV (Box (neg B))). simpl. now rewrite neg_neg. }
  destruct (H1 A) as [HA|HA]; [left; apply sf_In, subf_refl| |].
  - exfalso. apply HE in HA. rewrite H in HA. discriminate.
  - apply (gen_id X A []); auto. apply in_app_iff; simpl; auto.
Qed.

(** Applying the rule □ exactly [n] times, and the rule ♢ exactly [m] times *)
Lemma lab_boxes n : forall A x Γ, In (Fm x (boxn n A)) Γ ->
  (forall y Γ', incl Γ Γ' -> In x (labels Γ') -> rpath (edge Γ') n x y -> In (Fm y A) Γ' -> prov X Γ') ->
  prov X Γ.
Proof.
  induction n as [|n IH]; intros A x Γ Hi H; simpl in Hi.
  - apply (H x Γ); simpl; auto using incl_refl. apply labels_spec. eauto 6.
  - destruct (fresh_one (labels Γ)) as (y & Hy). apply (p_box X Γ x y (boxn n A)); auto.
    apply (IH A y); [simpl; auto|]. intros z Γ' HI Hl Hp Hz. apply (H z Γ'); auto.
    + intros i Hi'. apply HI. simpl; auto.
    + apply labels_spec. left. exists y. apply HI. simpl; auto.
    + exists y. split; auto. apply HI. simpl; auto.
Qed.

Lemma lab_dias m : forall A x y Γ, In (Fm x (dian m A)) Γ -> rpath (edge Γ) m x y ->
  prov X (Fm y A :: Γ) -> prov X Γ.
Proof.
  induction m as [|m IH]; intros A x y Γ Hi Hp H; simpl in Hi.
  - simpl in Hp. subst y. eapply prov_weak; [exact H|]. intros i [<-|Hi']; auto.
  - destruct Hp as (z & Hz & Hp). apply (p_dia X Γ x z (dian m A)); auto.
    apply (IH A z y); [simpl; auto| |].
    + eapply rpath_mono; [|exact Hp]. intros u v Huv. right. exact Huv.
    + eapply prov_weak; [exact H|]. intros i [<-|Hi']; simpl; auto.
Qed.

Lemma chain_rpath Γ : forall vs x z, incl (chain x vs z) Γ -> rpath (edge Γ) (S (length vs)) x z.
Proof.
  induction vs as [|v vs IH]; intros x z H.
  - exists z. split; [apply H; simpl; auto|reflexivity].
  - exists v. split; [apply H; simpl; auto|]. apply IH. intros i Hi. apply H. simpl; auto.
Qed.

Theorem theorem_lab A : theorem X A -> P A.
Proof.
  induction 1 as [A H|A B|m n A H|A B H1 IH1 H2 IH2|A H IH].
  - now apply lab_taut.
  - (* the axiom of K *)
    apply (p_or X _ [] (Dia (And A (neg B))) (Or (Dia (neg A)) (Box B))); [simpl; auto|].
    apply (p_or X _ [] (Dia (neg A)) (Box B)); [simpl; auto|].
    match goal with |- prov _ ?Γ => destruct (fresh_one (labels Γ)) as (y & Hy) end.
    apply (p_box X _ [] y B); [simpl; auto|exact Hy|].
    apply (p_dia X _ [] y (And A (neg B))); [simpl; auto|simpl; tauto|].
    apply (p_dia X _ [] y (neg A)); [simpl; auto|simpl; tauto|].
    apply (p_and X _ y A (neg B)); [simpl; auto| |].
    + apply (gen_id X A y); simpl; auto.
    + apply (gen_id X B y); simpl; auto 10.
  - (* the axiom ♢^m Ā ∨ □^n A *)
    pose proof (Hpos _ _ H) as Hm.
    apply (p_or X _ [] (dian m (neg A)) (boxn n A)); [simpl; auto|].
    eapply (lab_boxes n A []); [simpl; auto|]. intros y Γ' HI Hl Hp Hy.
    destruct (fresh_list (labels Γ') (pred m)) as (vs & Hvs & Hnd & Hfr).
    apply (p_R X Γ' m n [] y vs); auto; [lia|].
    apply (lab_dias m (neg A) [] y).
    + apply in_app_iff. right. apply HI. simpl; auto.
    + replace m with (S (length vs)) by lia. apply chain_rpath, incl_appl, incl_refl.
    + apply (gen_id X A y); simpl; auto. right. apply in_app_iff; auto.
  - (* modus ponens, with two cuts *)
    apply (cut X A []); [simpl; auto|apply (lab_at _ IH2 []); simpl; auto|].
    apply (cut X (Or (neg A) B) []); [simpl; auto|apply (lab_at _ IH1 []); simpl; auto|].
    simpl. rewrite neg_neg. apply (p_and X _ [] A (neg B)); [simpl; auto| |].
    + apply (gen_id X A []); simpl; auto.
    + apply (gen_id X B []); simpl; auto 10.
  - (* necessitation *)
    destruct (fresh_one [@nil nat]) as (y & Hy).
    apply (p_box X _ [] y A); [simpl; auto|exact Hy|]. apply (lab_at _ IH y). simpl; auto.
Qed.

(** Theorem 2.7 *)
Theorem lab_complete F : excluded_middle -> (P F <-> theorem X F).
Proof.
  intros EM. split; [|apply theorem_lab]. intros H.
  apply (kripke X EM F Hpos). intros M HM w.
  destruct (EM (force M w F)) as [HF|HF]; auto. exfalso.
  apply (prov_sound _ _ H M (fun _ _ => EM _) HM (fun _ => w)).
  split; intros ? ? [E|[]]; try discriminate. injection E as; subst; auto.
Qed.
End ToLab.

(** A theorem has no countermodel (constructively). *)
Lemma theorem_no_countermodel X F : theorem X F -> ~ countermodel X F.
Proof.
  intros H (M & Hf & HM & w & Hw). apply Hw. apply (theorem_sound X F H M); auto.
  now apply finite_model_decides.
Qed.

(** ** Decidability *)

(** For the sets in the first three lines of Figure 7.  The proof of this theorem contains the
    algorithms.  Excluded middle is only used in the proof that the answer is correct. *)
Theorem decidable_set X : excluded_middle -> covered X ->
  forall F, {theorem (of_list X) F} + {~ theorem (of_list X) F}.
Proof.
  intros EM HS F. destruct (decide_set X HS F) as [H|H]; [left|right].
  - apply lab_complete; auto. intros m n Hmn. now apply (proj1 HS m n).
  - intros HT. exact (theorem_no_countermodel _ _ HT H).
Defined.

(** The finite model property, for the same sets *)
Theorem finite_model_property X F : excluded_middle -> covered X ->
  (theorem (of_list X) F <-> ~ countermodel (of_list X) F).
Proof.
  intros EM HS. split; [apply theorem_no_countermodel|]. intros HN.
  destruct (decide_set X HS F) as [H|H]; [|contradiction].
  apply lab_complete; auto. intros m n Hmn. now apply (proj1 HS m n).
Qed.

(** One axiom with m >= 1 *)
Theorem decidable_single m n : excluded_middle -> 1 <= m ->
  forall F, {theorem (single m n) F} + {~ theorem (single m n) F}.
Proof.
  intros EM Hm F. destruct (decide_single m n Hm F) as [H|H]; [left|right].
  - apply lab_complete; auto. intros m' n' (-> & _). auto.
  - intros HT. exact (theorem_no_countermodel _ _ HT H).
Defined.

(** One axiom ♢^m Ā ∨ □^n A, for all numbers m and n *)
Theorem decidable_all m n : excluded_middle -> set_extensionality ->
  forall F, {theorem (single m n) F} + {~ theorem (single m n) F}.
Proof.
  intros EM HE F. destruct (decide_one m n F) as [H|H]; [left|right].
  - apply (kripke_all (single m n) EM F HE). intros M HM w. apply H; auto. intros ? ?. apply EM.
  - intros HT. exact (theorem_no_countermodel _ _ HT H).
Defined.

(** Infinite sets of axioms (Section 8.3): the logic is the logic of a finite subset. *)
Theorem infinite_set (X : axioms) : excluded_middle -> (forall m n, X m n -> 1 <= m /\ m <> n) ->
  (forall m n, X m n -> n < m) \/
  (exists a b, X a b /\ a < b /\ (forall m n, X m n -> m < n -> a <= m) /\
               (forall m n, X m n -> n < m -> 1 <= n -> a <= m)) ->
  exists l, covered l /\ (forall m n, In (m, n) l -> X m n) /\
            forall F, theorem X F <-> theorem (of_list l) F.
Proof.
  intros EM Hpos H. destruct (finite_subset EM X Hpos H) as (l & H1 & H2 & H3 & H4).
  exists l. split; [auto|split; [auto|]]. intros F.
  rewrite (kripke X EM F (fun m n Hmn => proj1 (Hpos m n Hmn))).
  rewrite (kripke (of_list l) EM F (fun m n Hmn => proj1 (proj1 H1 m n Hmn))).
  split; intros HF M HM; apply HF; [now apply H3|now apply H4].
Qed.

(** * Semi-saturation (Definitions 3.2 and 3.4, Lemmas 3.3, 3.5 and 6.3, Remark 3.20)

    In the other files, the premise sequents are computed directly, by the functions
    [premises] and [dpremises], and those that are axiomatic are left out.  Here we show that
    this is what the paper defines: the leaves of a semi-saturation tree. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Soundness Star Search Termination Algorithm Learned Dense.
Import ListNotations.

(** Definition 2.11 *)
Definition axiomatic (Γ : sequent) : Prop := exists x A, In (Fm x A) Γ /\ In (Fm x (neg A)) Γ.

Lemma axiomatic_prov X Γ : axiomatic Γ -> prov X Γ.
Proof. intros (x & A & H1 & H2). apply (gen_id X A x); auto. Qed.

Lemma axiomatic_incl Γ Δ : incl Γ Δ -> axiomatic Γ -> axiomatic Δ.
Proof. intros HI (x & A & H1 & H2). exists x, A. auto. Qed.

Lemma fm_dec Γ x A : dec (In (Fm x A) Γ).
Proof. apply in_dec, item_eq_dec. Defined.

Lemma axiomatic_dec Γ : dec (axiomatic Γ).
Proof.
  destruct (existsb_dec (fun i => match i with Fm x A => In (Fm x (neg A)) Γ | _ => False end)
    (fun i => match i with Fm x A => fm_dec Γ x (neg A) | _ => right (fun f => f) end) Γ) as [H|H]; [left|right].
  - destruct H as ([x y|x A] & H1 & H2); [destruct H2|]. exists x, A. auto.
  - intros (x & A & H1 & H2). apply H. exists (Fm x A). auto.
Qed.

(** Two lists that represent the same sequent *)
Definition same (Γ Δ : sequent) : Prop := incl Γ Δ /\ incl Δ Γ.

Section SemiSat.
(** The formulas that may be added at the label [x] are the [A] with [relevant (S x) A].  In
    Definition 3.2, [S x] is the set of all subformulas of F.  In Section 7 it depends on the
    level of x.  In order to say that formulas are only added at some of the labels, we take
    the empty set for all other labels. *)
Variable S : label -> list form.

(** The rules cannot add a formula because of x:A any more. *)
Definition done (Γ : sequent) (x : label) (A : form) : Prop :=
  match A with
  | And A B => relevant (S x) A -> relevant (S x) B -> In (Fm x A) Γ \/ In (Fm x B) Γ
  | Or A B => relevant (S x) A -> relevant (S x) B -> In (Fm x A) Γ /\ In (Fm x B) Γ
  | Dia A => forall y, In (Rel x y) Γ -> relevant (S y) A -> In (Fm y A) Γ
  | _ => True
  end.

(** Semi-saturated sequents (Definition 3.2) *)
Definition semisat (Γ : sequent) : Prop :=
  (forall x A, In x (labels Γ) -> relevant (S x) A -> In (Fm x A) Γ \/ In (Fm x (neg A)) Γ) /\
  (forall x A, In (Fm x A) Γ -> done Γ x A).

(** Semi-saturation trees (Definition 3.2), constructed with the rules ∧, ∨, ♢ and cut, where
    no rule is applied to an axiomatic sequent, and no premise is equal to the conclusion.
    The second argument is the list of the leaves. *)
Inductive sstree : sequent -> list sequent -> Prop :=
| s_leaf Γ : sstree Γ [Γ]
| s_and Γ x A B L L' : ~ axiomatic Γ ->
    In (Fm x (A ∧ B)) Γ -> relevant (S x) A -> relevant (S x) B ->
    ~ same (Fm x A :: Γ) Γ -> ~ same (Fm x B :: Γ) Γ ->
    sstree (Fm x A :: Γ) L -> sstree (Fm x B :: Γ) L' -> sstree Γ (L ++ L')
| s_or Γ x A B L : ~ axiomatic Γ ->
    In (Fm x (A ∨ B)) Γ -> relevant (S x) A -> relevant (S x) B ->
    ~ same (Fm x A :: Fm x B :: Γ) Γ ->
    sstree (Fm x A :: Fm x B :: Γ) L -> sstree Γ L
| s_dia Γ x y A L : ~ axiomatic Γ ->
    In (Rel x y) Γ -> In (Fm x (♢ A)) Γ -> relevant (S y) A ->
    ~ same (Fm y A :: Γ) Γ ->
    sstree (Fm y A :: Γ) L -> sstree Γ L
| s_cut Γ x A L L' : ~ axiomatic Γ ->
    In x (labels Γ) -> relevant (S x) A ->
    ~ same (Fm x A :: Γ) Γ -> ~ same (Fm x (neg A) :: Γ) Γ ->
    sstree (Fm x A :: Γ) L -> sstree (Fm x (neg A) :: Γ) L' -> sstree Γ (L ++ L').

(** [ssat Γ L] is the rule s-sat with conclusion [Γ] and premises [L]: every leaf is
    semi-saturated or axiomatic. *)
Definition ssat (Γ : sequent) (L : list sequent) : Prop :=
  sstree Γ L /\ forall Δ, In Δ L -> semisat Δ \/ axiomatic Δ.

Lemma same_add i Γ : same (i :: Γ) Γ <-> In i Γ.
Proof.
  split; [intros (H & _); apply H; simpl; auto|]. intros H. split; [|intros j Hj; simpl; auto].
  intros j [<-|Hj]; auto.
Qed.
Lemma same_add2 i j Γ : same (i :: j :: Γ) Γ <-> In i Γ /\ In j Γ.
Proof.
  split; [intros (H & _); split; apply H; simpl; auto|]. intros (Hi & Hj). split; [|intros k Hk; simpl; auto].
  intros k [<-|[<-|Hk]]; auto.
Qed.

(** If all leaves are provable, then so is the conclusion. *)
Lemma sstree_sound X Γ L : sstree Γ L -> (forall Δ, In Δ L -> prov X Δ) -> prov X Γ.
Proof.
  induction 1 as [Γ|Γ x A B L L' _ Hi HA HB _ _ _ IH _ IH'|Γ x A B L _ Hi HA HB _ _ IH
    |Γ x y A L _ Hr Hi HA _ _ IH|Γ x A L L' _ Hx HA _ _ _ IH _ IH']; intros HL.
  - apply HL. simpl; auto.
  - eapply p_and; eauto; [apply IH|apply IH']; intros; apply HL, in_app_iff; auto.
  - eapply p_or; eauto.
  - eapply p_dia; eauto.
  - eapply (cut X A x); eauto; [apply IH|apply IH']; intros; apply HL, in_app_iff; auto.
Qed.
Lemma ssat_sound X Γ L : ssat Γ L -> (forall Δ, In Δ L -> prov X Δ) -> prov X Γ.
Proof. intros (H & _). now apply sstree_sound. Qed.

(** What the leaves look like *)
Definition extends (Γ Δ : sequent) : Prop :=
  incl Γ Δ /\ (forall x y, In (Rel x y) Δ -> In (Rel x y) Γ) /\
  (forall x A, In (Fm x A) Δ -> In (Fm x A) Γ \/ (In x (labels Γ) /\ relevant (S x) A)).

Lemma extends_refl Γ : extends Γ Γ.
Proof. split; [apply incl_refl|auto]. Qed.

Lemma extends_step1 Γ x A Δ : In x (labels Γ) -> relevant (S x) A -> extends (Fm x A :: Γ) Δ -> extends Γ Δ.
Proof.
  intros Hx HA (H1 & H2 & H3). split; [|split].
  - intros i Hi. apply H1. simpl; auto.
  - intros u v Hr. destruct (H2 _ _ Hr) as [E|Hr']; [discriminate|auto].
  - intros u B Hf. destruct (H3 _ _ Hf) as [[E|Hf']|(Hu & HB)]; auto.
    + injection E as <- <-. auto.
    + right. split; auto. simpl in Hu. destruct Hu as [<-|Hu]; auto.
Qed.

Lemma sstree_leaves Γ L : sstree Γ L -> forall Δ, In Δ L -> extends Γ Δ.
Proof.
  assert (Hlab : forall Γ x A, In (Fm x A) Γ -> In x (labels Γ)) by (intros; apply labels_spec; eauto 6).
  assert (H2 : forall Γ x A B Δ, In x (labels Γ) -> relevant (S x) A -> relevant (S x) B ->
            extends (Fm x A :: Fm x B :: Γ) Δ -> extends Γ Δ).
  { clear. intros Γ x A B Δ Hx HA HB HE. apply (extends_step1 Γ x B); auto.
    apply (extends_step1 _ x A); auto. simpl; auto. }
  induction 1 as [Γ|Γ x A B L L' _ Hi HA HB _ _ _ IH _ IH'|Γ x A B L _ Hi HA HB _ _ IH
    |Γ x y A L _ Hr Hi HA _ _ IH|Γ x A L L' _ Hx HA _ _ _ IH _ IH']; intros Δ HL;
    try (apply in_app_iff in HL; destruct HL as [HL|HL]; [apply IH in HL|apply IH' in HL]);
    try (apply IH in HL);
    try (eapply H2; [| | |exact HL]; eauto; fail);
    try (eapply extends_step1; [| |exact HL]; rewrite ?relevant_neg; eauto; apply labels_spec; eauto; fail).
  destruct HL as [<-|[]]. apply extends_refl.
Qed.

Lemma ssat_leaves Γ L : ssat Γ L -> forall Δ, In Δ L ->
  extends Γ Δ /\ (semisat Δ \/ axiomatic Δ).
Proof. intros (H1 & H2) Δ HH. split; [eapply sstree_leaves; eauto|auto]. Qed.

(** We go from the root to a leaf, and always choose a premise that is contained in Δ. *)
Lemma go_up Γ L Δ : sstree Γ L -> extends Γ Δ -> semisat Δ -> exists Λ, In Λ L /\ extends Λ Δ.
Proof.
  intros HG HE HM.
  assert (Hadd : forall Γ x A, extends Γ Δ -> In (Fm x A) Δ -> extends (Fm x A :: Γ) Δ).
  { clear. intros Γ x A (H1 & H2 & H3) Hi. split; [|split].
    - intros i [<-|Hi']; auto.
    - intros u v Hr. right. auto.
    - intros u B Hf. destruct (H3 _ _ Hf) as [Hf'|(Hu & HB)]; simpl; auto. }
  pose proof HM as (_ & HD).
  induction HG as [Γ|Γ x A B L L' _ Hi HA HB _ _ _ IH _ IH'|Γ x A B L _ Hi HA HB _ _ IH
    |Γ x y A L _ Hr Hi HA _ _ IH|Γ x A L L' _ Hx HA _ _ _ IH _ IH'];
    try (pose proof (HD _ _ (proj1 HE _ Hi)) as Hd; simpl in Hd).
  - exists Γ. simpl; auto.
  - destruct (Hd HA HB) as [Hd'|Hd']; [destruct IH as (Λ & H1 & H2)|destruct IH' as (Λ & H1 & H2)]; auto;
      exists Λ; rewrite in_app_iff; auto.
  - destruct (Hd HA HB). apply IH. auto.
  - apply IH. apply Hadd; auto. apply Hd; auto. now apply HE.
  - destruct (proj1 HM x A) as [Hd'|Hd']; auto.
    { apply labels_spec in Hx. apply labels_spec. pose proof (proj1 HE) as Hin.
      destruct Hx as [(y & Hx)|[(y & Hx)|(B & Hx)]]; eauto 6. }
    + destruct IH as (Λ & H1 & H2); auto. exists Λ; rewrite in_app_iff; auto.
    + destruct IH' as (Λ & H1 & H2); auto. exists Λ; rewrite in_app_iff; auto.
Qed.

(** Lemma 3.3 *)
Theorem minimal Γ L Δ : ssat Γ L -> extends Γ Δ -> semisat Δ -> ~ axiomatic Δ ->
  exists Λ, In Λ L /\ same Λ Δ.
Proof.
  intros (HG & HL) HE HM HN. destruct (go_up _ _ _ HG HE HM) as (Λ & HH & HE').
  exists Λ. split; auto. split; [apply HE'|]. destruct (HL Λ HH) as [HS|HS].
  - intros [x y|x A] Hi; [now apply HE'|]. pose proof HE' as (H1 & _ & H3).
    destruct (H3 _ _ Hi) as [Hi'|(Hx & HA)]; auto.
    destruct (proj1 HS x A Hx HA) as [Hi'|Hi']; auto. exfalso; apply HN; exists x, A; auto.
  - exfalso. apply HN. eapply axiomatic_incl; [apply HE'|exact HS].
Qed.

(** ** Every sequent has a semi-saturation *)
Lemma relevant_dec S0 A : dec (relevant S0 A).
Proof. apply or_dec; apply in_dec, form_eq_dec. Defined.

Lemma done_or Γ x A : ~ axiomatic Γ -> In (Fm x A) Γ -> done Γ x A \/
  (exists B C, A = And B C /\ relevant (S x) B /\ relevant (S x) C /\ ~ In (Fm x B) Γ /\ ~ In (Fm x C) Γ) \/
  (exists B C, A = Or B C /\ relevant (S x) B /\ relevant (S x) C /\ ~ (In (Fm x B) Γ /\ In (Fm x C) Γ)) \/
  (exists B y, A = Dia B /\ In (Rel x y) Γ /\ relevant (S y) B /\ ~ In (Fm y B) Γ).
Proof.
  intros HN Hi. destruct A as [a|a|A B|A B|A|A]; simpl; auto;
    try (destruct (relevant_dec (S x) A) as [HA|HA]; [|left; tauto];
         destruct (relevant_dec (S x) B) as [HB|HB]; [|left; tauto];
         destruct (fm_dec Γ x A), (fm_dec Γ x B); try (left; tauto); right).
  - left. exists A, B. auto.
  - right; left. exists A, B. tauto.
  - right; left. exists A, B. tauto.
  - right; left. exists A, B. tauto.
  - destruct (existsb_dec (fun y => In (Rel x y) Γ /\ relevant (S y) A /\ ~ In (Fm y A) Γ)
      (fun y => and_dec (in_dec item_eq_dec _ _) (and_dec (relevant_dec _ _) (not_dec (fm_dec Γ y A))))
      (labels Γ)) as [(y & Hy & Hr & HA & Hn)|H].
    + right; right; right. exists A, y. auto.
    + left. intros y Hr HA. destruct (fm_dec Γ y A) as [Hd|Hd]; auto. exfalso. apply H. exists y.
      split; [apply labels_spec; eauto|auto].
Qed.

Theorem ssat_exists Γ : exists L, ssat Γ L.
Proof.
  (* [U] contains everything that can be added *)
  pose (U := flat_map (fun x => map (Fm x) (S x ++ map neg (S x))) (labels Γ)).
  assert (HU : forall x A, In x (labels Γ) -> relevant (S x) A -> In (Fm x A) U).
  { intros x A Hx HA. apply in_flat_map. exists x. split; auto. apply in_map, in_app_iff.
    destruct HA as [HA|HA]; auto. right. rewrite <- (neg_neg A). now apply in_map. }
  pose (missing := fun Γ => length (dfilter (fun i => ~ In i Γ) (fun i => not_dec (in_dec item_eq_dec i Γ)) U)).
  assert (Hless : forall Γ l i, In i l -> In i U -> ~ In i Γ -> missing (l ++ Γ) < missing Γ).
  { intros Γ0 l i Hl Hi HN. unfold missing. apply dfilter_lt.
    - intros j _ Hj Hj'. apply Hj, in_app_iff. auto.
    - exists i. split; auto. split; auto. intros Hj. apply Hj, in_app_iff. auto. }
  assert (H : forall n Γ0, missing Γ0 <= n -> (forall x, In x (labels Γ0) -> In x (labels Γ)) -> exists L, ssat Γ0 L).
  { clearbody U. induction n as [n IH] using lt_wf_ind. intros Γ0 Hn Hlab.
    destruct (axiomatic_dec Γ0) as [Hax|Hax].
    { exists [Γ0]. split; [constructor|]. intros H [<-|[]]. auto. }
    assert (Hfm : forall x A, In (Fm x A) Γ0 -> In x (labels Γ0)) by (intros; apply labels_spec; eauto 6).
    assert (Hgo : forall x A l, In x (labels Γ0) -> relevant (S x) A -> ~ In (Fm x A) Γ0 -> In (Fm x A) l ->
              (forall i, In i l -> exists B, i = Fm x B) -> exists L, ssat (l ++ Γ0) L).
    { intros x A l Hx HA HN Hi Hl.
      pose proof (Hless Γ0 l (Fm x A) Hi (HU _ _ (Hlab _ Hx) HA) HN) as Hlt.
      apply (IH (missing (l ++ Γ0))); [lia|lia|]. intros y Hy. apply labels_app in Hy.
      destruct Hy as [Hy|Hy]; auto. apply Hlab. apply labels_spec in Hy.
      destruct Hy as [(z & Hy)|[(z & Hy)|(B & Hy)]]; destruct (Hl _ Hy) as (B' & E); try discriminate.
      injection E as -> _. exact Hx. }
    (* is every relevant formula decided? *)
    destruct (existsb_dec (fun i => match i with Fm x A => In x (labels Γ0) /\ relevant (S x) A /\ ~ In (Fm x A) Γ0 /\ ~ In (Fm x (neg A)) Γ0
                                    | _ => False end)
      (fun i => match i with Fm x A => and_dec (in_dec label_eq_dec _ _) (and_dec (relevant_dec _ _) (and_dec (not_dec (fm_dec _ _ _)) (not_dec (fm_dec _ _ _))))
                | _ => right (fun f => f) end) U) as [([u v|x A] & _ & H)|H]; [destruct H| |].
    { destruct H as (Hx & HA & H1 & H2).
      destruct (Hgo x A [Fm x A]) as (L & HL & HL'); simpl; auto; [intros i [<-|[]]; eauto|].
      destruct (Hgo x (neg A) [Fm x (neg A)]) as (L' & HL1 & HL1'); simpl; auto; [now apply relevant_neg|intros i [<-|[]]; eauto|].
      exists (L ++ L'). split.
      - apply (s_cut Γ0 x A); auto; rewrite same_add; auto.
      - intros Δ HM. apply in_app_iff in HM. destruct HM; auto. }
    assert (Hdec : forall x A, In x (labels Γ0) -> relevant (S x) A -> In (Fm x A) Γ0 \/ In (Fm x (neg A)) Γ0).
    { intros x A Hx HA. destruct (fm_dec Γ0 x A) as [Hi|Hi]; auto. destruct (fm_dec Γ0 x (neg A)) as [Hi'|Hi']; auto.
      exfalso. apply H. exists (Fm x A). split; [apply HU; auto|auto]. }
    (* is every formula happy? *)
    assert (Hd : (forall x A, In (Fm x A) Γ0 -> done Γ0 x A) \/ exists L, ssat Γ0 L).
    { assert (Hd : forall Γ', incl Γ' Γ0 -> (forall x A, In (Fm x A) Γ' -> done Γ0 x A) \/ exists L, ssat Γ0 L).
      { induction Γ' as [|i Γ' IH']; intros HI; [left; intros x A []|].
        destruct IH' as [IH'|IH']; [intros j Hj; apply HI; simpl; auto| |auto].
        destruct i as [u v|u D].
        - left. intros x A [E|Hi]; [discriminate|auto].
        - assert (Hi : In (Fm u D) Γ0) by (apply HI; simpl; auto). pose proof (Hfm _ _ Hi) as Hu.
          destruct (done_or Γ0 u D Hax Hi) as [Hd|[(A & B & -> & HA & HB & H1 & H2)|[(A & B & -> & HA & HB & H1)|(A & y & -> & Hr & HA & H1)]]].
          + left. intros x A [E|Hi']; [injection E as <- <-; auto|auto].
          + right. destruct (Hgo u A [Fm u A]) as (L & HL & HL'); simpl; auto; [intros i [<-|[]]; eauto|].
            destruct (Hgo u B [Fm u B]) as (L' & HL1 & HL1'); simpl; auto; [intros i [<-|[]]; eauto|].
            exists (L ++ L'). split.
            * apply (s_and Γ0 u A B); auto; rewrite same_add; auto.
            * intros Δ HM. apply in_app_iff in HM. destruct HM; auto.
          + right. assert (HL : exists L, ssat ([Fm u A; Fm u B] ++ Γ0) L).
            { destruct (fm_dec Γ0 u A) as [HA'|HA'].
              - apply (Hgo u B); simpl; auto. intros i [<-|[<-|[]]]; eauto.
              - apply (Hgo u A); simpl; auto. intros i [<-|[<-|[]]]; eauto. }
            destruct HL as (L & HL & HL'). exists L. split; auto.
            apply (s_or Γ0 u A B); auto. rewrite same_add2. exact H1.
          + right. assert (Hy : In y (labels Γ0)) by (apply labels_spec; eauto).
            destruct (Hgo y A [Fm y A]) as (L & HL & HL'); simpl; auto; [intros i [<-|[]]; eauto|].
            exists L. split; auto. apply (s_dia Γ0 u y A); auto. rewrite same_add. exact H1. }
      apply Hd, incl_refl. }
    destruct Hd as [Hd|Hd]; auto. exists [Γ0]. split; [constructor|]. intros Δ [<-|[]]. left. split; auto. }
  apply (H (missing Γ) Γ); auto.
Qed.

(** ** The formulas at one label form a type *)
Lemma type_of Γ y : semisat Γ -> ~ axiomatic Γ -> In y (labels Γ) -> closedp (S y) ->
  exists l, In l (types (S y)) /\ forall A, In A l <-> relevant (S y) A /\ In (Fm y A) Γ.
Proof.
  intros (H1 & H2) HN Hy Hc.
  set (f := fun A => if fm_dec Γ y A then true else false).
  set (l := map (fun A => if f A then A else neg A) (S y)).
  assert (Hl : forall A, In A l <-> relevant (S y) A /\ In (Fm y A) Γ).
  { intros A. unfold l. rewrite in_map_iff. split.
    - intros (B & <- & HB). unfold f. destruct (fm_dec Γ y B) as [HA|HA].
      + split; auto. now left.
      + split; [apply relevant_neg; now left|]. destruct (H1 y B Hy (or_introl HB)); [contradiction|auto].
    - intros ([HA|HA] & Hi).
      + exists A. split; auto. unfold f. now destruct (fm_dec Γ y A).
      + exists (neg A). split; auto. unfold f. destruct (fm_dec Γ y (neg A)) as [Ht|Ht]; [|apply neg_neg].
        exfalso. apply HN. exists y, A. auto. }
  exists l. split; auto. apply dfilter_In. split; [apply assigns_complete|].
  intros A Hp. apply Hl in Hp. destruct Hp as (HA & Hi). split.
  - pose proof (H2 _ _ Hi) as Hd. destruct A as [a|a|A B|A B|A|A]; simpl in *; auto; rewrite !Hl.
    + destruct (closedp_and _ _ _ Hc HA) as (HA' & HB'). specialize (Hd HA' HB'). tauto.
    + destruct (closedp_or _ _ _ Hc HA) as (HA' & HB'). specialize (Hd HA' HB'). tauto.
  - rewrite Hl. intros (_ & Hi'). apply HN. exists y, A. auto.
Qed.
End SemiSat.

(** ** The branch that is added in Γ+, before the formulas are added

    [bare k rb cs] is a path of length [k] without formulas to the tree with root formulas [rb]
    and children [cs]. *)
Fixpoint bare (k : nat) (rb : fset) (cs : list tree) : tree :=
  match k with 0 => Node rb cs | S k => Node [] [bare k rb cs] end.

(** The formulas that may be added at a label of this branch: only at the new labels
    v_1, ..., v_k and z. *)
Fixpoint newS (Ss : list (list form)) (Sz : list form) (b : label) : list form :=
  match Ss, b with
  | [], [] => Sz
  | S' :: _, [] => S'
  | S' :: Ss, 0 :: b => newS Ss Sz b
  | _, _ => []
  end.

Lemma ext_inv Sz rb cs Ss : forall l s, In s (ext l Ss Sz rb cs) ->
  coh l (root s) /\
  (forall b v, sub s b = Some v -> newS Ss Sz b = [] \/ In (root v) (types (newS Ss Sz b))) /\
  (forall b v i c, sub s b = Some v -> nth_error (kids v) i = Some c ->
     newS Ss Sz (b ++ [i]) = [] \/ coh (root v) (root c)) /\
  (forall b u, sub (bare (length Ss) rb cs) b = Some u -> exists v, sub s b = Some v /\ incl (root u) (root v)) /\
  (forall b v, sub s b = Some v -> exists u, sub (bare (length Ss) rb cs) b = Some u /\
     forall q, In q (root v) -> In q (root u) \/ relevant (newS Ss Sz b) q).
Proof.
  induction Ss as [|S' Ss IH]; intros l s H; simpl in H.
  - apply in_map_iff in H. destruct H as (lz & <- & H). apply dfilter_In in H.
    destruct H as (H1 & H2 & H3). split; [exact H2|split; [|split; [|split]]].
    + intros [|i b] v Hv; [right|left; auto]. simpl in Hv. injection Hv as <-. exact H1.
    + intros [|j b] v i c _ _; left; auto.
    + intros [|i b] u Hu; simpl in *; [injection Hu as <-; exists (Node lz cs); auto|].
      exists u. split; auto. apply incl_refl.
    + intros [|i b] v Hv; simpl in *; [injection Hv as <-; exists (Node rb cs); split; auto|].
      * intros A Hq. right. simpl in *. destruct (types_spec _ _ H1) as (_ & HS & _). eauto.
      * exists v. auto.
  - apply in_flat_map in H. destruct H as (l' & Hl' & H). apply dfilter_In in Hl'.
    destruct Hl' as (H1 & H2). apply in_map_iff in H. destruct H as (s' & <- & H).
    destruct (IH _ _ H) as (E1 & E2 & E3 & E4 & E5). split; [exact H2|split; [|split; [|split]]].
    + intros [|[|i] b] v Hv; simpl in *; [injection Hv as <-; auto|eauto|destruct i; discriminate].
    + intros [|[|j] b] v i c Hv Hc; simpl in *.
      * injection Hv as <-. simpl in Hc. destruct i as [|i]; [|destruct i; discriminate].
        injection Hc as <-. right. exact E1.
      * eauto.
      * destruct j; discriminate.
    + intros [|[|i] b] u Hu; simpl in *; [injection Hu as <-|eauto|destruct i; discriminate].
      eexists; split; eauto. intros q [].
    + intros [|[|i] b] v Hv; simpl in *; [injection Hv as <-|eauto|destruct i; discriminate].
      eexists; split; eauto. simpl. intros A Hq. right.
      destruct (types_spec _ _ H1) as (_ & HS & _). eauto.
Qed.

(** From a leaf to an element of [ext] *)
Lemma leaf_ext S Γ Δ Sz rb cs : extends S Γ Δ -> semisat S Δ -> ~ axiomatic Δ ->
  (forall A, In A rb -> relevant Sz A) ->
  forall Ss Sp y w l,
    (forall b, S (y ++ b) = newS Ss Sz b) -> mchain Sp Ss Sz ->
    In (Rel w y) Γ -> (forall A, In A l -> In (Fm w A) Δ /\ relevant Sp A) ->
    (forall b A, In (Fm (y ++ b) A) Γ <->
       exists u, sub (bare (length Ss) rb cs) b = Some u /\ In A (root u)) ->
    (forall b i, In (Rel (y ++ b) (y ++ b ++ [i])) Γ <-> exists u, sub (bare (length Ss) rb cs) (b ++ [i]) = Some u) ->
    exists s, In s (ext l Ss Sz rb cs) /\
      (forall b A, In (Fm (y ++ b) A) Δ <-> exists u, sub s b = Some u /\ In A (root u)).
Proof.
  intros (X1 & X2 & X3) Hs HN Hrb.
  assert (Hcoh : forall w y l l' Sp, In (Rel w y) Γ -> (forall A, In A l -> In (Fm w A) Δ /\ relevant Sp A) ->
            mok Sp (S y) -> (forall A, In A l' <-> relevant (S y) A /\ In (Fm y A) Δ) -> coh l l').
  { intros w y l l' Sp Hr Hl Hm Hl' A Hq. destruct (Hl _ Hq) as (H1 & H2).
    pose proof (proj2 Hs _ _ H1) as Hd. destruct A; simpl in *; auto. apply Hl'.
    assert (HA : relevant (S y) A) by (eapply mok_dia; eauto). auto. }
  induction Ss as [|S' Ss IH]; intros Sp y w l HS Hm Hr Hl HG HR.
  - destruct Hm as (Hc & Hm). pose proof (HS []) as HS0. rewrite app_nil_r in HS0. simpl in HS0.
    assert (Hy : In y (labels Δ)) by (apply labels_spec; right; left; exists w; auto).
    destruct (type_of S Δ y Hs HN Hy) as (lz & T1 & T2); [now rewrite HS0|]. rewrite HS0 in T1, T2.
    exists (Node lz cs). split.
    + simpl. apply in_map_iff. exists lz. split; auto. apply dfilter_In. split; auto. split.
      * eapply (Hcoh w y l lz Sp); eauto; now rewrite HS0.
      * intros A Hq. apply T2. split; [eauto|]. apply X1. specialize (HG [] A). rewrite app_nil_r in HG.
        apply HG. simpl. eexists; split; [reflexivity|exact Hq].
    + intros [|i b] A.
      * rewrite app_nil_r. simpl. split.
        -- intros Hi. exists (Node lz cs). split; auto. simpl. apply T2. split; auto.
           destruct (X3 _ _ Hi) as [Hi'|(_ & Hi')]; [|now rewrite HS0 in Hi'].
           specialize (HG [] A). rewrite app_nil_r in HG. apply HG in Hi'.
           destruct Hi' as (u & E & Hq). simpl in E. injection E as <-. eauto.
        -- intros (u & E & Hq). injection E as <-. apply T2 in Hq. tauto.
      * specialize (HG (i :: b) A). simpl in HG. simpl. rewrite <- HG. split; [|apply X1].
        intros Hi. destruct (X3 _ _ Hi) as [Hi'|(_ & Hi')]; auto. rewrite HS in Hi'. destruct Hi' as [[]|[]].
  - destruct Hm as (Hc & Hm & Hm'). pose proof (HS []) as HS0. rewrite app_nil_r in HS0. simpl in HS0.
    assert (Hy : In y (labels Δ)) by (apply labels_spec; right; left; exists w; auto).
    destruct (type_of S Δ y Hs HN Hy) as (l' & T1 & T2); [now rewrite HS0|]. rewrite HS0 in T1, T2.
    destruct (IH S' (y ++ [0]) y l') as (s' & Hs' & HF); auto.
    + intros b. rewrite <- app_assoc. simpl. now rewrite HS.
    + specialize (HR [] 0). rewrite app_nil_r in HR. simpl in HR. apply HR. eauto.
    + intros A Hq. apply T2 in Hq. tauto.
    + intros b A. rewrite <- app_assoc. simpl. rewrite HG. simpl. reflexivity.
    + intros b i. rewrite <- !app_assoc. simpl. specialize (HR (0 :: b) i). simpl in HR. exact HR.
    + exists (Node l' [s']). split.
      * simpl. apply in_flat_map. exists l'. split; [|now apply (in_map (fun t => Node l' [t]))].
        apply dfilter_In. split; auto. eapply (Hcoh w y l l' Sp); eauto; now rewrite HS0.
      * intros [|[|i] b] A.
        -- rewrite app_nil_r. simpl. split.
           ++ intros Hi. eexists; split; [reflexivity|]. simpl. apply T2. split; auto.
              destruct (X3 _ _ Hi) as [Hi'|(_ & Hi')]; [|now rewrite HS0 in Hi'].
              specialize (HG [] A). rewrite app_nil_r in HG. apply HG in Hi'.
              destruct Hi' as (u & E & Hq). simpl in E. injection E as <-. destruct Hq.
           ++ intros (u & E & Hq). injection E as <-. apply T2 in Hq. tauto.
        -- specialize (HF b A). rewrite <- app_assoc in HF. simpl in HF. simpl. exact HF.
        -- simpl. split.
           ++ intros Hi. exfalso. destruct (X3 _ _ Hi) as [Hi'|(_ & Hi')].
              ** apply HG in Hi'. destruct Hi' as (u & E & _). simpl in E. destruct i; discriminate.
              ** rewrite HS in Hi'. destruct Hi' as [[]|[]].
           ++ intros (u & E & _). destruct i; discriminate.
Qed.

(** ** Adding the branch to a sequent *)
Fixpoint strip (y a : label) : option label :=
  match y, a with
  | [], _ => Some a
  | i :: y, j :: a => if Nat.eq_dec i j then strip y a else None
  | _, [] => None
  end.

Lemma strip_app y b : strip y (y ++ b) = Some b.
Proof. induction y as [|i y IH]; simpl; auto. destruct (Nat.eq_dec i i); congruence. Qed.

Lemma strip_Some y : forall a b, strip y a = Some b -> a = y ++ b.
Proof.
  induction y as [|i y IH]; intros a b H; simpl in H; [destruct a; simpl in *; congruence|].
  destruct a as [|j a]; [discriminate|]. destruct (Nat.eq_dec i j) as [<-|]; [|discriminate].
  simpl. f_equal. auto.
Qed.

(** The formulas in [f b] may be added at the label y ++ b, and nothing at other labels. *)
Definition at_new (y : label) (f : label -> list form) (a : label) : list form :=
  match strip y a with Some b => f b | None => [] end.

Lemma graft_sub x : forall Γ u, sub Γ x = Some u -> forall a,
  (exists b, a = (x ++ [length (kids u)]) ++ b /\ forall s, sub (graft Γ x s) a = sub s b) \/
  (strip (x ++ [length (kids u)]) a = None /\
   forall s s', option_map root (sub (graft Γ x s) a) = option_map root (sub (graft Γ x s') a)).
Proof.
  induction x as [|i x IH]; intros Γ u Hu a; simpl in Hu.
  - injection Hu as <-. destruct a as [|j a]; [right; simpl; auto|]. simpl.
    destruct (Nat.eq_dec (length (kids Γ)) j) as [<-|Hn].
    + left. exists a. split; auto. intros s. rewrite nth_error_app2, Nat.sub_diag; auto.
    + right. split; auto. intros s s'. destruct (Nat.lt_ge_cases j (length (kids Γ))) as [Hl|Hl].
      * now rewrite !nth_error_app1.
      * assert (E : forall s, nth_error (kids Γ ++ [s]) j = None)
          by (intros; apply nth_error_None; rewrite length_app; simpl; lia). now rewrite !E.
  - destruct (nth_error (kids Γ) i) as [c|] eqn:E; [|discriminate].
    destruct a as [|j a]; [right; simpl; auto|]. simpl.
    destruct (Nat.eq_dec i j) as [<-|Hn].
    + destruct (IH c u Hu a) as [(b & -> & H)|(H1 & H2)].
      * left. exists b. split; auto. intros s. rewrite nth_upd_nth, E.
        destruct (Nat.eq_dec i i); [simpl; auto|congruence].
      * right. split; auto. intros s s'. rewrite !nth_upd_nth, E.
        destruct (Nat.eq_dec i i); [simpl; auto|congruence].
    + right. split; auto. intros s s'. rewrite !nth_upd_nth. destruct (Nat.eq_dec i j); [congruence|auto].
Qed.

Lemma label_sub t a : In a (labels (seqt t)) -> exists v, sub t a = Some v.
Proof.
  intros H. apply labels_spec in H. destruct H as [(y & H)|[(y & H)|(A & H)]].
  - apply seqt_rel in H. destruct H as (i & s & -> & H). rewrite sub_app in H.
    destruct (sub t a); [eauto|discriminate].
  - apply seqt_rel in H. destruct H as (i & s & _ & H). eauto.
  - apply seqt_fm in H. destruct H as (s & H & _). eauto.
Qed.

Section Link.
Variables (Γ : tree) (x : label) (u : tree).
Variables (Sp : list form) (Ss : list (list form)) (Sz : list form) (rb : fset) (cs : list tree).
Hypothesis Hu : sub Γ x = Some u.
Hypothesis Hm : mchain Sp Ss Sz.
Hypothesis Hl : forall A, In A (root u) -> relevant Sp A.
Hypothesis Hrb : forall A, In A rb -> relevant Sz A.

Notation y := (x ++ [length (kids u)]).
(** The sequent Γ+ of Definition 3.4 *)
Definition Gplus : sequent := seqt (graft Γ x (bare (length Ss) rb cs)).
Definition Snew : label -> list form := at_new y (newS Ss Sz).

Lemma Snew_app b : Snew (y ++ b) = newS Ss Sz b.
Proof. unfold Snew, at_new. now rewrite strip_app. Qed.

Lemma Snew_in a A : relevant (Snew a) A -> exists b, a = y ++ b /\ relevant (newS Ss Sz b) A.
Proof.
  unfold Snew, at_new. destruct (strip y a) as [b|] eqn:E; [|intros [[]|[]]].
  apply strip_Some in E. eauto.
Qed.

Lemma sub_new s b : sub (graft Γ x s) (y ++ b) = sub s b.
Proof. rewrite <- app_assoc. now apply sub_graft_new. Qed.

Lemma root_same a s s' v : (forall s s', option_map root (sub (graft Γ x s) a) = option_map root (sub (graft Γ x s') a)) ->
  sub (graft Γ x s) a = Some v -> exists v', sub (graft Γ x s') a = Some v' /\ root v' = root v.
Proof.
  intros H E. specialize (H s s'). rewrite E in H. simpl in H.
  destruct (sub (graft Γ x s') a) as [v'|]; [|discriminate]. injection H as H. eauto.
Qed.

Lemma Rel_xy s : In (Rel x y) (seqt (graft Γ x s)).
Proof.
  apply seqt_rel. exists (length (kids u)), s. split; auto.
  rewrite <- (app_nil_r y). now rewrite sub_new.
Qed.

Lemma Fm_x s A : In (Fm x A) (seqt (graft Γ x s)) <-> In A (root u).
Proof.
  rewrite seqt_fm, (sub_graft_at _ _ _ _ Hu). split.
  - intros (v & E & H). injection E as <-. exact H.
  - intros H. eexists; split; [reflexivity|exact H].
Qed.

Lemma Rel_iff s s' : (forall b v, sub s b = Some v -> exists v', sub s' b = Some v') ->
  forall a c, In (Rel a c) (seqt (graft Γ x s)) -> In (Rel a c) (seqt (graft Γ x s')).
Proof.
  intros H a c Hr. apply seqt_rel in Hr. destruct Hr as (i & v & E & Hv). apply seqt_rel. exists i.
  destruct (graft_sub x Γ u Hu c) as [(b & Eb & Hb)|(_ & Hb)].
  - rewrite Hb in Hv. destruct (H _ _ Hv) as (v' & Hv'). exists v'. rewrite Hb. auto.
  - destruct (root_same c s s' v Hb Hv) as (v' & Hv' & _). eauto.
Qed.

(** Every element of [ext] yields a semi-saturated sequent that extends Γ+. *)
Lemma ext_extends s : In s (ext (root u) Ss Sz rb cs) ->
  extends Snew Gplus (seqt (graft Γ x s)) /\ semisat Snew (seqt (graft Γ x s)).
Proof.
  intros Hs. destruct (ext_inv _ _ _ _ _ _ Hs) as (E1 & E2 & E3 & E4 & E5).
  assert (Hne : graft Γ x (bare (length Ss) rb cs) <> Node [] []).
  { intros E. pose proof (sub_new (bare (length Ss) rb cs) []) as H. rewrite E, app_nil_r in H.
    simpl in H. destruct x as [|i x']; simpl in H; [destruct (length (kids u)); discriminate|destruct i; discriminate]. }
  split; [split; [|split]|split].
  - intros [a c|a A] Hi.
    + revert Hi. apply Rel_iff. intros b v Hv. destruct (E4 b v Hv) as (v' & Hv' & _). eauto.
    + apply seqt_fm in Hi. destruct Hi as (v & Hv & Hp). apply seqt_fm.
      destruct (graft_sub x Γ u Hu a) as [(b & Eb & Hb)|(_ & Hb)].
      * rewrite Hb in Hv. destruct (E4 b v Hv) as (v' & Hv' & HI). exists v'. rewrite Hb. auto.
      * destruct (root_same a _ s v Hb Hv) as (v' & Hv' & Er). exists v'. rewrite Er. auto.
  - apply Rel_iff. intros b v Hv. destruct (E5 b v Hv) as (v' & Hv' & _). eauto.
  - intros a A Hi. apply seqt_fm in Hi. destruct Hi as (v & Hv & Hp).
    destruct (graft_sub x Γ u Hu a) as [(b & Eb & Hb)|(_ & Hb)].
    + rewrite Hb in Hv. destruct (E5 b v Hv) as (v' & Hv' & HI). destruct (HI _ Hp) as [Hp'|Hp'].
      * left. apply seqt_fm. exists v'. rewrite Hb. auto.
      * right. split; [|subst a; rewrite Snew_app; exact Hp'].
        apply seqt_label with v'; auto. now rewrite Hb.
    + left. apply seqt_fm. destruct (root_same a _ (bare (length Ss) rb cs) v Hb Hv) as (v' & Hv' & Er).
      exists v'. rewrite Er. auto.
  - intros a A Ha HA. apply Snew_in in HA. destruct HA as (b & -> & HA).
    apply label_sub in Ha. destruct Ha as (v & Hv). pose proof Hv as Hv'. rewrite sub_new in Hv.
    destruct (E2 b v Hv) as [E|HT]; [rewrite E in HA; destruct HA as [[]|[]]|].
    destruct (types_spec _ _ HT) as (HT' & _). destruct (HT' A HA); [left|right]; apply seqt_fm; eauto.
  - assert (Hbox : forall a A, In (Fm a A) (seqt (graft Γ x s)) -> forall c B, In (Rel a c) (seqt (graft Γ x s)) ->
              relevant (Snew c) B -> (forall l l', coh l l' -> In A l -> In B l') -> In (Fm c B) (seqt (graft Γ x s))).
    { intros a A Hi c B Hr HB Hc. apply Snew_in in HB. destruct HB as (b & -> & HB).
      apply seqt_rel in Hr. destruct Hr as (i & v & Ei & Hv). apply seqt_fm. exists v. split; auto.
      rewrite sub_new in Hv. destruct (exists_last (l := b)) as [(b' & j & Eb)|Eb] || destruct b as [|j0 b0] eqn:Eb.
      - rewrite app_nil_r in Ei. apply app_inj_tail in Ei. destruct Ei as (<- & _).
        simpl in Hv. injection Hv as <-. apply (Hc (root u) (root s) E1). now apply Fm_x in Hi.
      - destruct (exists_last (l := j0 :: b0)) as (b' & j & Eb'); [discriminate|]. rewrite Eb' in *.
        rewrite app_assoc in Ei. apply app_inj_tail in Ei. destruct Ei as (<- & <-).
        rewrite sub_app in Hv. destruct (sub s b') as [w|] eqn:Ew; [|discriminate]. simpl in Hv.
        destruct (nth_error (kids w) j) as [c|] eqn:Ec; [|discriminate]. injection Hv as ->.
        apply seqt_fm in Hi. destruct Hi as (w' & Ew' & Hp). rewrite sub_new, Ew in Ew'. injection Ew' as <-.
        destruct (E3 b' w j v Ew Ec) as [E|Hco]; [rewrite E in HB; destruct HB as [[]|[]]|]. eapply Hc; eauto. }
    assert (Hsat : forall a A, In (Fm a A) (seqt (graft Γ x s)) -> forall B, relevant (Snew a) B ->
              exists v, sub (graft Γ x s) a = Some v /\ sat_fm (root v) A).
    { intros a A Hi B HB. apply Snew_in in HB. destruct HB as (b & -> & HB).
      apply seqt_fm in Hi. destruct Hi as (v & Hv & Hp). exists v. split; auto. rewrite sub_new in Hv.
      destruct (E2 b v Hv) as [E|HT]; [rewrite E in HB; destruct HB as [[]|[]]|].
      destruct (types_spec _ _ HT) as (_ & _ & HT'). now apply HT'. }
    assert (Hv : forall a B v, sub (graft Γ x s) a = Some v -> In B (root v) ->
              In (Fm a B) (seqt (graft Γ x s))) by (intros; apply seqt_fm; eauto).
    intros a A Hi. pose proof (Hsat _ _ Hi) as HS.
    destruct A as [c|c|A B|A B|A|A]; simpl; auto;
      try (intros HA HB; destruct (HS _ HA) as (v & Ev & HS'); simpl in HS';
           first [destruct HS' as (HS1 & HS2); split; eauto | destruct HS' as [HS'|HS']; [left|right]; eauto]; fail).
    intros c Hr HA. (eapply Hbox; [exact Hi|exact Hr|exact HA|]). intros l l' Hco Hq; exact (Hco _ Hq).
Qed.

(** The leaves of every semi-saturation tree for Γ+ that are not axiomatic are exactly the
    elements of [ext], if we leave out those that are axiomatic. *)
Theorem leaves_ext L : ssat Snew Gplus L ->
  (forall Δ, In Δ L -> ~ axiomatic Δ ->
     exists s, In s (ext (root u) Ss Sz rb cs) /\ same Δ (seqt (graft Γ x s))) /\
  (forall s, In s (ext (root u) Ss Sz rb cs) -> ~ axiomatic (seqt (graft Γ x s)) ->
     exists Δ, In Δ L /\ same Δ (seqt (graft Γ x s))).
Proof.
  intros HL. split.
  - intros Δ HH HN. destruct (ssat_leaves _ _ _ HL Δ HH) as (HE & [HS|HS]); [|contradiction].
    destruct (leaf_ext Snew Gplus Δ Sz rb cs HE HS HN Hrb Ss Sp y x (root u)) as (s & Hs & HF); auto.
    + apply Snew_app.
    + apply Rel_xy.
    + intros A Hp. split; [|eauto]. apply HE. now apply Fm_x.
    + intros b A. unfold Gplus. rewrite seqt_fm. setoid_rewrite sub_new. reflexivity.
    + intros b i. unfold Gplus. rewrite seqt_rel. split.
      * intros (j & v & E & Hv). rewrite sub_new in Hv. eauto.
      * intros (v & Hv). exists i, v. rewrite app_assoc. split; auto. now rewrite <- app_assoc, sub_new.
    + exists s. split; auto. destruct (ext_inv _ _ _ _ _ _ Hs) as (_ & _ & _ & E4 & E5).
      destruct HE as (X1 & X2 & X3).
      assert (R1 : forall b v, sub (bare (length Ss) rb cs) b = Some v -> exists v', sub s b = Some v')
        by (intros b v Hv; destruct (E4 b v Hv) as (v' & Hv' & _); eauto).
      assert (R2 : forall b v, sub s b = Some v -> exists v', sub (bare (length Ss) rb cs) b = Some v')
        by (intros b v Hv; destruct (E5 b v Hv) as (v' & Hv' & _); eauto).
      split; intros [a c|a A] Hi.
      * apply X2 in Hi. revert Hi. now apply Rel_iff.
      * destruct (graft_sub x Γ u Hu a) as [(b & -> & Hb)|(Hst & Hb)].
        -- apply HF in Hi. apply seqt_fm. now setoid_rewrite sub_new.
        -- destruct (X3 _ _ Hi) as [Hi'|(_ & Hi')].
           ++ apply seqt_fm in Hi'. destruct Hi' as (v & Hv & Hp). apply seqt_fm.
              destruct (root_same a _ s v Hb Hv) as (v' & Hv' & Er). exists v'. rewrite Er. auto.
           ++ unfold Snew, at_new in Hi'. rewrite Hst in Hi'. destruct Hi' as [[]|[]].
      * apply X1. revert Hi. now apply Rel_iff.
      * destruct (graft_sub x Γ u Hu a) as [(b & -> & Hb)|(Hst & Hb)].
        -- apply HF. apply seqt_fm in Hi. now setoid_rewrite sub_new in Hi.
        -- apply X1. apply seqt_fm in Hi. destruct Hi as (v & Hv & Hp). apply seqt_fm.
           destruct (root_same a s (bare (length Ss) rb cs) v Hb Hv) as (v' & Hv' & Er). exists v'. rewrite Er. auto.
  - intros s Hs HN. destruct (ext_extends s Hs) as (HE & HS).
    destruct (minimal _ _ _ _ HL HE HS HN) as (Δ & HH & HI). eauto.
Qed.
End Link.

(** ** Formulas are only added at new labels

    In Definition 3.4, the rules may be applied at all labels of Γ+.  But at the labels of Γ
    and at their copies, every relevant formula is already decided, and the rules have already
    been applied.  So if a rule added its formulas at one of these labels, then one of its
    premises would be equal to its conclusion.  Here [S] says which formulas may be added in
    Definition 3.4, and [S'] is empty at the labels where nothing can happen. *)
Section OnlyNew.
Variables S S' : label -> list form.
Variable Γ0 : sequent.
Hypothesis Hsub : forall x A, relevant (S' x) A -> relevant (S x) A.

(** Every relevant formula is decided at [x]. *)
Definition settled (x : label) : Prop :=
  forall A, relevant (S x) A -> In (Fm x A) Γ0 \/ In (Fm x (neg A)) Γ0.
(** No rule can add a formula at [x]. *)
Definition finished (x : label) : Prop :=
  settled x /\
  (forall A, In (Fm x A) Γ0 -> match A with Dia _ => True | _ => done S Γ0 x A end) /\
  (forall w, In (Rel w x) Γ0 -> settled w /\
     forall A, In (Fm w (Dia A)) Γ0 -> relevant (S x) A -> In (Fm x A) Γ0).
Hypothesis Hold : forall x, In x (labels Γ0) -> S' x = S x \/ finished x.

Lemma extends_labels Γ x : extends S Γ0 Γ -> In x (labels Γ) -> In x (labels Γ0).
Proof.
  intros (H1 & H2 & H3) H. apply labels_spec in H. apply labels_spec.
  destruct H as [(y & H)|[(y & H)|(A & H)]]; eauto.
  destruct (H3 _ _ H) as [H'|(H' & _)]; [eauto|]. now apply labels_spec in H'.
Qed.

Lemma extends_step Γ x A : extends S Γ0 Γ -> In x (labels Γ0) -> relevant (S x) A -> extends S Γ0 (Fm x A :: Γ).
Proof.
  intros (H1 & H2 & H3) Hx HA. split; [|split].
  - intros i Hi. right. auto.
  - intros u v [E|Hi]; [discriminate|auto].
  - intros u B [E|Hi]; [injection E as <- <-; auto|auto].
Qed.

Lemma settled_old Γ x A : extends S Γ0 Γ -> ~ axiomatic Γ -> settled x -> In (Fm x A) Γ -> In (Fm x A) Γ0.
Proof.
  intros (H1 & _ & H3) HN Hx HA. destruct (H3 _ _ HA) as [H|(_ & H)]; auto.
  destruct (Hx A H) as [H'|H']; auto. exfalso. apply HN. exists x, A. auto.
Qed.

Lemma only_new_tree Γ L : sstree S Γ L -> extends S Γ0 Γ -> sstree S' Γ L.
Proof.
  intros HT. induction HT as [Γ|Γ x A B L L' HN Hi HA HB E1 E2 _ IH _ IH'|Γ x A B L HN Hi HA HB E1 _ IH
    |Γ x y A L HN Hr Hi HA E1 _ IH|Γ x A L L' HN Hx HA E1 E2 _ IH _ IH']; intros HE.
  - constructor.
  - assert (Hx : In x (labels Γ0)) by (eapply extends_labels; eauto; apply labels_spec; eauto 6).
    rewrite same_add in E1, E2. pose proof HE as (HI & _).
    destruct (Hold x Hx) as [HS|(Hs & Hd & _)].
    + apply (s_and S' Γ x A B); rewrite ?HS, ?same_add; auto using extends_step.
    + exfalso. pose proof (settled_old _ _ _ HE HN Hs Hi) as Hi'. specialize (Hd _ Hi'). simpl in Hd.
      destruct (Hd HA HB); auto.
  - assert (Hx : In x (labels Γ0)) by (eapply extends_labels; eauto; apply labels_spec; eauto 6).
    rewrite same_add2 in E1. pose proof HE as (HI & _).
    destruct (Hold x Hx) as [HS|(Hs & Hd & _)].
    + apply (s_or S' Γ x A B); rewrite ?HS, ?same_add2; auto using extends_step.
    + exfalso. pose proof (settled_old _ _ _ HE HN Hs Hi) as Hi'. specialize (Hd _ Hi'). simpl in Hd.
      destruct (Hd HA HB); auto.
  - pose proof HE as (HI & HR & _). rewrite same_add in E1.
    assert (Hy : In y (labels Γ0)) by (apply labels_spec; eauto).
    destruct (Hold y Hy) as [HS|(Hs & _ & Hd)].
    + apply (s_dia S' Γ x y A); rewrite ?HS, ?same_add; auto using extends_step.
    + exfalso. destruct (Hd x (HR _ _ Hr)) as (Hw & Hd'). apply E1, HI, Hd'; auto.
      exact (settled_old _ _ _ HE HN Hw Hi).
  - assert (Hx' : In x (labels Γ0)) by (eapply extends_labels; eauto). pose proof HE as (HI & _).
    rewrite same_add in E1, E2. destruct (Hold x Hx') as [HS|(Hs & _)].
    + apply (s_cut S' Γ x A); rewrite ?HS, ?same_add; auto.
      * apply IH. now apply extends_step.
      * apply IH'. apply extends_step; auto. now apply relevant_neg.
    + exfalso. destruct (Hs A HA); auto.
Qed.

Lemma semisat_mono Δ : semisat S Δ -> semisat S' Δ.
Proof.
  intros (H1 & H2). split; [auto|]. intros x A Hi. pose proof (H2 _ _ Hi) as Hd.
  destruct A; simpl in *; auto.
Qed.

Theorem only_new L : ssat S Γ0 L -> ssat S' Γ0 L.
Proof.
  intros (H1 & H2). split; [apply only_new_tree; auto using extends_refl|].
  intros H HH. destruct (H2 H HH); auto using semisat_mono.
Qed.
End OnlyNew.

Lemma graft_old Γ x u s a v : sub Γ x = Some u -> strip (x ++ [length (kids u)]) a = None ->
  sub (graft Γ x s) a = Some v -> exists v', sub Γ a = Some v' /\ root v' = root v.
Proof.
  intros Hu Hs Hv. destruct (sub_graft_inv _ _ _ _ _ _ Hu Hv) as [(w & Hw)|(c & -> & _)].
  - exists w. split; auto. destruct (sub_graft_old Γ x s u a w Hu Hw) as [(c & _ & H)|H]; rewrite H in Hv.
    + injection Hv as <-. now rewrite root_graft.
    + congruence.
  - exfalso. replace (x ++ length (kids u) :: c) with ((x ++ [length (kids u)]) ++ c) in Hs by (now rewrite <- app_assoc).
    now rewrite strip_app in Hs.
Qed.

Lemma graft_sub_old Γ x u s a v : sub Γ x = Some u -> sub Γ a = Some v ->
  exists v', sub (graft Γ x s) a = Some v' /\ root v' = root v.
Proof.
  intros Hu Hv. destruct (sub_graft_old Γ x s u a v Hu Hv) as [(c & _ & H)|H]; eexists; split; eauto using root_graft.
Qed.

(** The labels of [bare k rb cs]: the new labels, and the proper descendants of z *)
Lemma bare_labels k rb cs : forall b v, sub (bare k rb cs) b = Some v ->
  (exists i, i <= k /\ b = repeat 0 i) \/
  (exists b' j, b = repeat 0 k ++ b' ++ [j]).
Proof.
  induction k as [|k IH]; intros b v H; simpl.
  - destruct b as [|j b]; [left; exists 0; auto|right].
    destruct (exists_last (l := j :: b)) as (b' & i & E); [discriminate|]. exists b', i. exact E.
  - destruct b as [|j b]; [left; exists 0; split; [lia|auto]|]. simpl in H.
    destruct j as [|j]; [|destruct j; discriminate]. simpl in H.
    destruct (IH b v H) as [(i & Hi & ->)|(b' & j & ->)].
    + left. exists (S i). split; [lia|auto].
    + right. exists b', j. auto.
Qed.

Lemma sub_bare k rb cs b : sub (bare k rb cs) (repeat 0 k ++ b) = sub (Node rb cs) b.
Proof. induction k as [|k IH]; simpl; auto. Qed.

Lemma newS_new Ss Sz : forall b A, relevant (newS Ss Sz b) A -> exists i, i <= length Ss /\ b = repeat 0 i.
Proof.
  induction Ss as [|S' Ss IH]; intros b A H; simpl in H.
  - destruct b as [|j b]; [exists 0; auto|destruct H as [[]|[]]].
  - destruct b as [|[|j] b]; [exists 0; split; [lia|auto]| |destruct H as [[]|[]]].
    destruct (IH b A H) as (i & Hi & ->). exists (S i). simpl. split; [lia|auto].
Qed.

Section Link2.
Variables (Γ : tree) (x : label) (u : tree).
Variables (Ss : list (list form)) (Sz : list form) (rb : fset) (cs : list tree).
Variable S : label -> list form.
Hypothesis Hu : sub Γ x = Some u.
Hypothesis HK : Γ <> Node [] [].
Notation y := (x ++ [length (kids u)]).
Notation z := (y ++ repeat 0 (length Ss)).
Notation Gp := (Gplus Γ x Ss rb cs).
Notation Sn := (Snew x u Ss Sz).
(** Γ is semi-saturated, and so is the copy T(z), if it has more than one label. *)
Hypothesis H1 : semisat S (seqt Γ).
Hypothesis H3 : forall i, i <= length Ss -> newS Ss Sz (repeat 0 i) = S (y ++ repeat 0 i).
Hypothesis H2 : cs = [] \/ semisat (fun b => S (z ++ b)) (seqt (Node rb cs)).

Lemma Snew_new c A : relevant (Sn c) A -> relevant (S c) A.
Proof.
  intros H. apply Snew_in in H. destruct H as (b & -> & H). destruct (newS_new _ _ _ _ H) as (i & Hi & ->).
  now rewrite <- (H3 i Hi).
Qed.

Lemma Gplus_old a A : strip y a = None -> (In (Fm a A) Gp <-> In (Fm a A) (seqt Γ)).
Proof.
  intros Hs. unfold Gplus. rewrite !seqt_fm. split; intros (v & Hv & HA).
  - destruct (graft_old _ _ _ _ _ _ Hu Hs Hv) as (v' & Hv' & E). exists v'. now rewrite E.
  - destruct (graft_sub_old Γ x u (bare (length Ss) rb cs) a v Hu Hv) as (v' & Hv' & E). exists v'. now rewrite E.
Qed.
Lemma Gplus_copy b A : In (Fm (z ++ b) A) Gp <-> In (Fm b A) (seqt (Node rb cs)).
Proof. unfold Gplus. rewrite !seqt_fm, <- app_assoc, (sub_new Γ x u Hu), sub_bare. reflexivity. Qed.
Lemma Gplus_path i A : i < length Ss -> ~ In (Fm (y ++ repeat 0 i) A) Gp.
Proof.
  unfold Gplus. rewrite seqt_fm, (sub_new Γ x u Hu). intros Hi (v & Hv & HA).
  assert (E : forall k i, i < k -> exists w, sub (bare k rb cs) (repeat 0 i) = Some (Node [] [w])).
  { clear. induction k as [|k IH]; intros i Hi; [lia|]. destruct i as [|i]; simpl; [eauto|]. apply IH. lia. }
  destruct (E _ _ Hi) as (w & Hw). rewrite Hw in Hv. injection Hv as <-. destruct HA.
Qed.

(** The labels of T(z), without z *)
Lemma copy_label c b j v : c = z ++ b ++ [j] -> sub (graft Γ x (bare (length Ss) rb cs)) c = Some v ->
  semisat (fun b => S (z ++ b)) (seqt (Node rb cs)) /\
  In (Rel b (b ++ [j])) (seqt (Node rb cs)).
Proof.
  intros -> Hv. rewrite <- app_assoc, (sub_new Γ x u Hu), sub_bare in Hv. split.
  - destruct H2 as [E|H]; auto. subst cs. exfalso. destruct b as [|i b]; simpl in Hv; [destruct j|destruct i]; discriminate.
  - apply seqt_rel. eauto.
Qed.

Lemma only_new_premises L : ssat S Gp L -> ssat Sn Gp L.
Proof.
  intros HL. apply (only_new S Sn Gp); [| |exact HL]; clear HL.
  - exact Snew_new.
  - intros c Hc. apply label_sub in Hc. destruct Hc as (v & Hv).
    destruct (graft_sub x Γ u Hu c) as [(b & -> & Hb)|(Hs & _)].
    + pose proof Hv as Hv'. rewrite Hb in Hv. destruct (bare_labels _ _ _ _ _ Hv) as [(i & Hle & ->)|(b' & j & ->)].
      * left. now rewrite Snew_app, H3.
      * right. rewrite app_assoc in *. destruct (copy_label _ b' j v eq_refl Hv') as ((W1 & W2) & Wr).
        assert (Hset : forall b, In b (labels (seqt (Node rb cs))) -> settled S Gp (z ++ b)).
        { intros b Hbl A HA. rewrite !Gplus_copy. now apply W1. }
        split; [|split].
        -- apply Hset. apply labels_spec. eauto.
        -- intros A HA. rewrite Gplus_copy in HA. specialize (W2 _ _ HA). destruct A; simpl in *; auto; now rewrite !Gplus_copy.
        -- intros w Hw. apply seqt_rel in Hw. destruct Hw as (j' & v' & E & _). rewrite app_assoc in E.
           apply app_inj_tail in E. destruct E as (<- & <-). split.
           ++ apply Hset. apply labels_spec. eauto.
           ++ intros A HA HA'. rewrite Gplus_copy in *. apply (W2 _ _ HA); auto.
    + right.
      assert (Hset : forall a, strip y a = None -> (exists v, sub Γ a = Some v) -> settled S Gp a).
      { intros a Ha (w & Hw) A HA. rewrite !(Gplus_old _ _ Ha). apply H1; auto. eapply seqt_label; eauto. }
      destruct (graft_old _ _ _ _ _ _ Hu Hs Hv) as (vc & Hvc & _). split; [|split].
      * apply Hset; eauto.
      * intros A HA. rewrite Gplus_old in HA; auto. pose proof (proj2 H1 _ _ HA) as Hd. destruct A; simpl in *; auto; now rewrite !(Gplus_old _ _ Hs).
      * intros w Hw. apply seqt_rel in Hw. destruct Hw as (j & v' & -> & _).
        assert (Hs' : strip y w = None).
        { destruct (strip y w) as [b|] eqn:E; auto. apply strip_Some in E. subst w.
          rewrite <- app_assoc, strip_app in Hs. discriminate. }
        assert (Hr : In (Rel w (w ++ [j])) (seqt Γ)) by (apply seqt_rel; eauto). split.
        -- apply Hset; auto. rewrite sub_app in Hvc. destruct (sub Γ w); [eauto|discriminate].
        -- intros A HA HA'. rewrite Gplus_old in *; auto. apply (proj2 H1 _ _ HA); auto.
Qed.
End Link2.

(** ** The sequents of the algorithms are semi-saturated and not axiomatic *)
Lemma typed_semisat S t :
  (forall a v, sub t a = Some v -> In (root v) (types (S a))) ->
  (forall a v i c, sub t a = Some v -> nth_error (kids v) i = Some c -> coh (root v) (root c)) ->
  semisat S (seqt t) /\ ~ axiomatic (seqt t).
Proof.
  intros H1 H2. split; [split|].
  - intros x A Hx HA. apply label_sub in Hx. destruct Hx as (v & Hv).
    destruct (types_spec _ _ (H1 _ _ Hv)) as (HT & _). destruct (HT A HA); [left|right]; apply seqt_fm; eauto.
  - assert (Hv : forall a B v, sub t a = Some v -> In B (root v) -> In (Fm a B) (seqt t))
      by (intros; apply seqt_fm; eauto).
    assert (Hbox : forall a c v, sub t a = Some v -> In (Rel a c) (seqt t) ->
              exists w, sub t c = Some w /\ coh (root v) (root w)).
    { intros a c v Ha Hr. apply seqt_rel in Hr. destruct Hr as (i & w & -> & Hw). exists w. split; auto.
      apply sub_snoc in Hw. destruct Hw as (v' & Hv' & Hi). rewrite Ha in Hv'. injection Hv' as <-. eauto. }
    intros a A Hi. apply seqt_fm in Hi. destruct Hi as (v & Ev & Hp).
    destruct (types_spec _ _ (H1 _ _ Ev)) as (_ & _ & HT). pose proof (proj1 (HT _ Hp)) as HS.
    destruct A as [c|c|A B|A B|A|A]; simpl in *; auto; intros.
    + destruct HS as [HS|HS]; [left|right]; eauto.
    + destruct HS; split; eauto.
    + destruct (Hbox _ _ _ Ev H) as (w & Ew & Hco); exact (Hv _ _ _ Ew (Hco _ Hp)).
  - intros (x & A & HA & HB). apply seqt_fm in HB; destruct HB as (v & Ev & HB).
    destruct (types_spec _ _ (H1 _ _ Ev)) as (_ & _ & HT).
    apply seqt_fm in HA. destruct HA as (v' & Ev' & HA). rewrite Ev in Ev'. injection Ev' as <-.
    apply (HT _ HA). exact HB.
Qed.

(** Every sequent of the search in Section 3 is semi-saturated and not axiomatic. *)
Corollary good_semisat S0 t : good S0 t -> semisat (fun _ => S0) (seqt t) /\ ~ axiomatic (seqt t).
Proof.
  intros H. apply typed_semisat.
  - intros a v Hv. apply sub_Desc in Hv. apply (H _ _ Hv).
  - intros a v i c Hv Hc. apply sub_Desc in Hv. apply (H _ _ Hv). eauto using nth_error_In.
Qed.

(** The same for Section 7, where the allowed formulas depend on the level. *)
Corollary dgood_semisat F r t : dgood F r t ->
  semisat (fun x => al F (r - length x)) (seqt t) /\ ~ axiomatic (seqt t).
Proof.
  intros H. apply typed_semisat.
  - intros a v Hv. apply sub_Desc in Hv. destruct (dgood_Desc F _ _ _ _ H Hv) as (_ & Hg).
    now apply dgood_root in Hg.
  - intros a v i c Hv Hc. apply sub_Desc in Hv. destruct (dgood_Desc F _ _ _ _ H Hv) as (_ & Hg).
    destruct (dgood_kid F _ _ _ Hg (nth_error_In _ _ Hc)) as (r1 & _ & Hco & _). exact Hco.
Qed.

(** ** Definition 3.4 and the function [premises]

    For the premise sequents of Γ at the demand δ, the sequent Γ+ is [gplus Γ δ].  In
    Definition 3.4, the rules may add relevant formulas at all labels.  This is
    [ssat (fun _ => S0) (gplus Γ δ) L], where S0 is the set of subformulas of F, and L is the
    list of the premises.  But we show that nothing is added at the old labels and at their
    copies.  So the same leaves are obtained with [gnew S0 Γ δ] in place of [fun _ => S0].  This
    allows to add the relevant formulas at the new labels v_1, ..., v_(m-1), z (or y), and
    nothing at other labels. *)
Definition gplus (Γ : tree) (δ : demand) : sequent :=
  match δ with
  | DF x A => seqt (graft Γ x (Node [A] []))
  | DP m n x ys => match sub Γ (last ys x) with
                   | Some w => seqt (graft Γ x (bare (pred m) (root w) (kids w)))
                   | None => []
                   end
  end.
Definition width (Γ : tree) (x : label) : nat :=
  match sub Γ x with Some u => length (kids u) | None => 0 end.
Definition gnew (S0 : list form) (Γ : tree) (δ : demand) : label -> list form :=
  match δ with
  | DF x A => at_new (x ++ [width Γ x]) (newS [] S0)
  | DP m n x ys => at_new (x ++ [width Γ x]) (newS (repeat S0 (pred m)) S0)
  end.

(** The new labels are v_1, ..., v_(m-1), z. *)
Lemma newS_repeat S0 k : forall b A, In A (newS (repeat S0 k) S0 b) <-> In A S0 /\ exists i, i <= k /\ b = repeat 0 i.
Proof.
  induction k as [|k IH]; intros b A; simpl.
  - destruct b as [|j b]; split.
    + intros H. split; auto. exists 0. auto.
    + tauto.
    + intros [].
    + intros (_ & i & Hi & E). destruct i; [discriminate|lia].
  - destruct b as [|[|j] b].
    + split; [|tauto]. intros H. split; auto. exists 0. split; [lia|auto].
    + rewrite IH. split; intros (H & i & Hi & E); (split; [auto|]).
      * exists (S i). split; [lia|]. simpl. now f_equal.
      * destruct i as [|i]; [discriminate|]. injection E as ->. exists i. split; [lia|auto].
    + split; [intros []|]. intros (_ & i & _ & E). destruct i; discriminate.
Qed.

Lemma realpath_x Γ x ys w : realpath x ys -> sub Γ (last ys x) = Some w -> exists u, sub Γ x = Some u.
Proof.
  revert x. induction ys as [|z ys IH]; intros x H Hw; [simpl in Hw; eauto|].
  rewrite last_cons in Hw. destruct H as ((i & ->) & H). destruct (IH _ H Hw) as (u & Hu).
  apply sub_snoc in Hu. destruct Hu as (v & Hv & _). eauto.
Qed.

Lemma mchain_repeat S0 : closedp S0 -> mok S0 S0 -> forall k, mchain S0 (repeat S0 k) S0.
Proof. intros H1 H2. induction k; simpl; auto. Qed.

Lemma new_leaves X S0 Γ δ L : closedp S0 -> mok S0 S0 -> nice S0 Γ -> demand_in X Γ δ ->
  ssat (gnew S0 Γ δ) (gplus Γ δ) L ->
  (forall Λ, In Λ L -> ~ axiomatic Λ -> exists Δ, In Δ (premises S0 Γ δ) /\ same Λ (seqt Δ)) /\
  (forall Δ, In Δ (premises S0 Γ δ) -> ~ axiomatic (seqt Δ) -> exists Λ, In Λ L /\ same Λ (seqt Δ)).
Proof.
  intros Hc Hmk (_ & Hn) Hd HL.
  assert (Hr : forall a v, sub Γ a = Some v -> forall A, In A (root v) -> relevant S0 A)
    by (intros a v Hv; apply (Hn _ _ (sub_Desc _ _ _ Hv))).
  destruct δ as [x A|m n x ys]; simpl in Hd; unfold premises, gplus, gnew, width in *.
  - destruct Hd as (u & Hu & Hp). rewrite Hu in *.
    destruct (leaves_ext Γ x u S0 [] S0 [A] [] Hu) with (L := L) as (L1 & L2); eauto.
    + simpl. auto.
    + intros B [<-|[]]. apply (mok_box S0 S0 A Hmk). exact (Hr _ _ Hu _ Hp).
    + split.
      * intros Λ HH HN. destruct (L1 Λ HH HN) as (s & Hs & HE). exists (graft Γ x s). split; auto. now apply in_map.
      * intros Δ HM HN. apply in_map_iff in HM. destruct HM as (s & <- & Hs). auto.
  - destruct Hd as (Hmn & Hlen & Hp & w & Hw). destruct (realpath_x Γ x ys w Hp Hw) as (u & Hu).
    rewrite Hu, Hw in *.
    destruct (leaves_ext Γ x u S0 (repeat S0 (pred m)) S0 (root w) (kids w) Hu) with (L := L) as (L1 & L2); eauto.
    + now apply mchain_repeat.
    + unfold Snew, Gplus. rewrite repeat_length. exact HL.
    + split.
      * intros Λ HH HN. destruct (L1 Λ HH HN) as (s & Hs & HE). exists (graft Γ x s). split; auto. now apply in_map.
      * intros Δ HM HN. apply in_map_iff in HM. destruct HM as (s & <- & Hs). auto.
Qed.

Lemma semisat_sub S t a v : t <> Node [] [] -> sub t a = Some v -> semisat S (seqt t) ->
  semisat (fun b => S (a ++ b)) (seqt v).
Proof.
  intros Ht Ha (H1 & H2).
  assert (Hfm : forall b A, In (Fm b A) (seqt v) <-> In (Fm (a ++ b) A) (seqt t)).
  { intros b A. rewrite !seqt_fm, sub_app, Ha. reflexivity. }
  split.
  - intros b A Hb HA. rewrite !Hfm. apply H1; auto. apply label_sub in Hb. destruct Hb as (w & Hw).
    apply seqt_label with w; auto. now rewrite sub_app, Ha.
  - intros b A Hi. apply Hfm, H2 in Hi. destruct A; simpl in *; auto; rewrite ?Hfm; auto.
    intros c Hr HA. rewrite Hfm. apply Hi; auto. apply seqt_rel in Hr. destruct Hr as (i & w & -> & Hw).
    apply seqt_rel. exists i, w. rewrite app_assoc. split; auto. now rewrite <- app_assoc, sub_app, Ha.
Qed.

Lemma semisat_ext S S' Γ : (forall x, S x = S' x) -> semisat S Γ -> semisat S' Γ.
Proof. intros H. apply semisat_mono. intros x A. now rewrite H. Qed.

Lemma newS_repeat_eq S0 k : forall i, i <= k -> newS (repeat S0 k) S0 (repeat 0 i) = S0.
Proof.
  induction k as [|k IH]; intros i Hi; [now replace i with 0 by lia|].
  destruct i as [|i]; simpl; auto. apply IH. lia.
Qed.

(** In a semi-saturation of Γ+, formulas are only added at new labels. *)
Lemma premises_only_new X S0 Γ δ L : nice S0 Γ -> semisat (fun _ => S0) (seqt Γ) -> demand_in X Γ δ ->
  ssat (fun _ => S0) (gplus Γ δ) L -> ssat (gnew S0 Γ δ) (gplus Γ δ) L.
Proof.
  intros (HK & _) HS Hd HL. destruct δ as [x A|m n x ys]; simpl in Hd; unfold gplus, gnew, width in *.
  - destruct Hd as (u & Hu & _). rewrite Hu. apply (only_new_premises Γ x u [] S0 [A] [] (fun _ => S0)); auto.
    intros i Hi. simpl in Hi. now replace i with 0 by lia.
  - destruct Hd as (_ & _ & Hp & w & Hw). destruct (realpath_x Γ x ys w Hp Hw) as (u & Hu). rewrite Hu, Hw in *.
    assert (E : Gplus Γ x (repeat S0 (pred m)) (root w) (kids w) = seqt (graft Γ x (bare (pred m) (root w) (kids w))))
      by (unfold Gplus; now rewrite repeat_length).
    rewrite <- E in *.
    apply (only_new_premises Γ x u (repeat S0 (pred m)) S0 (root w) (kids w) (fun _ => S0)); auto.
    + intros i Hi. rewrite repeat_length in Hi. now apply newS_repeat_eq.
    + right. rewrite <- (tree_eta w). eapply (semisat_sub (fun _ => S0)); eauto.
Qed.

(** Definition 3.4: if Γ is semi-saturated, then the premises of s-sat for Γ+ that are not
    axiomatic are exactly the sequents computed by [premises]. *)
Theorem premises_leaves X S0 Γ δ L : closedp S0 -> mok S0 S0 -> nice S0 Γ ->
  semisat (fun _ => S0) (seqt Γ) -> demand_in X Γ δ ->
  ssat (fun _ => S0) (gplus Γ δ) L ->
  (forall Λ, In Λ L -> ~ axiomatic Λ -> exists Δ, In Δ (premises S0 Γ δ) /\ same Λ (seqt Δ)) /\
  (forall Δ, In Δ (premises S0 Γ δ) -> ~ axiomatic (seqt Δ) -> exists Λ, In Λ L /\ same Λ (seqt Δ)).
Proof. intros Hc Hmk Hn HS Hd HL. eapply new_leaves; eauto using premises_only_new. Qed.

(** Lemma 3.5.  For a path from x to x_n, the label z of Γ+ is [zlabel Γ x m]. *)
Definition zlabel (Γ : tree) (x : label) (m : nat) : label := (x ++ [width Γ x]) ++ repeat 0 (pred m).

Lemma label_not_new Γ x u a : sub Γ x = Some u -> (exists v, sub Γ a = Some v) ->
  strip (x ++ [length (kids u)]) a = None.
Proof.
  intros Hu (v & Hv). destruct (strip (x ++ [length (kids u)]) a) as [b|] eqn:E; auto. exfalso.
  apply strip_Some in E. subst a. rewrite <- app_assoc, sub_app, Hu in Hv. simpl in Hv.
  destruct (nth_error (kids u) (length (kids u))) eqn:E; [|discriminate].
  assert (length (kids u) < length (kids u)) by (apply nth_error_Some; congruence). lia.
Qed.

Theorem premise_same X S0 Γ δ L Δ : nice S0 Γ -> semisat (fun _ => S0) (seqt Γ) -> demand_in X Γ δ ->
  ssat (fun _ => S0) (gplus Γ δ) L -> In Δ L -> ~ axiomatic Δ ->
  semisat (fun _ => S0) Δ /\
  (forall x A, In x (labels (seqt Γ)) -> (In (Fm x A) Δ <-> In (Fm x A) (seqt Γ))) /\
  match δ with
  | DF _ _ => True
  | DP m n x ys => forall A, In (Fm (zlabel Γ x m) A) Δ <-> In (Fm (last ys x) A) (seqt Γ)
  end.
Proof.
  intros (HK & _) HS Hd HL HH HN. destruct (ssat_leaves _ _ _ HL Δ HH) as ((X1 & _ & X3) & Hsat).
  split; [destruct Hsat; [auto|contradiction]|].
  (* a label of Γ+ that has the same formulas as a label of Γ still has them in Δ *)
  assert (Hkeep : forall a b, In b (labels (seqt Γ)) ->
            (forall A, In (Fm a A) (gplus Γ δ) <-> In (Fm b A) (seqt Γ)) ->
            forall A, In (Fm a A) Δ <-> In (Fm b A) (seqt Γ)).
  { intros a b Hb E A. split.
    - intros Hi. destruct (X3 _ _ Hi) as [Hi'|(_ & HA)]; [now apply E|].
      destruct (proj1 HS b A Hb HA) as [Hi'|Hi']; auto. exfalso. apply HN. exists a, A.
      split; auto. now apply X1, E.
    - intros Hi. now apply X1, E. }
  destruct δ as [x A0|m n x ys]; simpl in Hd; unfold gplus, width in *.
  - destruct Hd as (u & Hu & _). split; [|auto]. intros a A Ha. apply Hkeep; auto.
    intros B. apply (Gplus_old Γ x u [] [A0] [] Hu). eapply label_not_new; eauto. now apply label_sub.
  - destruct Hd as (_ & _ & Hp & w & Hw). destruct (realpath_x Γ x ys w Hp Hw) as (u & Hu). rewrite Hw in *.
    assert (E : Gplus Γ x (repeat S0 (pred m)) (root w) (kids w) = seqt (graft Γ x (bare (pred m) (root w) (kids w))))
      by (unfold Gplus; now rewrite repeat_length).
    rewrite <- E in *. split.
    + intros a A Ha. apply Hkeep; auto. intros B. apply (Gplus_old Γ x u _ _ _ Hu).
      eapply label_not_new; eauto. now apply label_sub.
    + intros A. apply Hkeep; [eapply seqt_label; eauto|]. intros B. unfold zlabel, width. rewrite Hu.
      pose proof (Gplus_copy Γ x u (repeat S0 (pred m)) (root w) (kids w) Hu [] B) as Hz.
      rewrite app_nil_r, repeat_length in Hz. rewrite Hz, !seqt_fm. split.
      * intros (v & Hv & HB). injection Hv as <-. exists w. auto.
      * intros (v & Hv & HB). rewrite Hw in Hv. injection Hv as <-. eexists. split; [reflexivity|exact HB].
Qed.

(** The same for Section 7 *)
Definition dgplus (F : form) (t : tree) (δ : demand) : sequent :=
  let r := md F - length (dlabel δ) in
  match δ with
  | DF x A => seqt (graft t x (Node [A] []))
  | DP m n x ys =>
      if le_dec m r then let z := trunc (r - m) (T t (last ys x)) in seqt (graft t x (bare (pred m) (root z) (kids z)))
      else seqt (graft t x (bare (pred r) [] []))
  end.
Definition dgnew (F : form) (t : tree) (δ : demand) : label -> list form :=
  let r := md F - length (dlabel δ) in
  at_new (dlabel δ ++ [width t (dlabel δ)])
  match δ with
  | DF x A => newS [] (al F (pred r))
  | DP m n x ys => if le_dec m r then newS (down F (pred m) r) (al F (r - m)) else newS (down F (pred r) r) (al F 0)
  end.

Lemma dnew_leaves X F t δ L : (forall m n, In (m, n) X -> n < m) ->
  dok F t -> dis_demand X F t δ -> ~ ddhappy F t δ ->
  ssat (dgnew F t δ) (dgplus F t δ) L ->
  (forall Λ, In Λ L -> ~ axiomatic Λ -> exists Δ, In Δ (dpremises F t δ) /\ same Λ (seqt Δ)) /\
  (forall Δ, In Δ (dpremises F t δ) -> ~ axiomatic (seqt Δ) -> exists Λ, In Λ L /\ same Λ (seqt Δ)).
Proof.
  intros HD (Ht & _) Hd Hh HL.
  assert (Hx : islab t (dlabel δ)) by (apply addrs_islab; destruct δ; simpl in *; apply Hd).
  pose proof (islab_T _ _ Hx) as Hu. destruct (lab_level F t Ht _ Hx) as (Lx & Gx).
  assert (Hr : forall A, In A (root (T t (dlabel δ))) -> relevant (al F (md F - length (dlabel δ))) A).
  { destruct (types_spec _ _ (dgood_root F _ _ Gx)) as (_ & HT & _). exact HT. }
  assert (Hfin : forall ss, ((forall Λ, In Λ L -> ~ axiomatic Λ -> exists s, In s ss /\ same Λ (seqt (graft t (dlabel δ) s))) /\
       (forall s, In s ss -> ~ axiomatic (seqt (graft t (dlabel δ) s)) -> exists Λ, In Λ L /\ same Λ (seqt (graft t (dlabel δ) s)))) ->
     dbranch F (md F - length (dlabel δ)) (root (T t (dlabel δ))) δ t = ss ->
     (forall Λ, In Λ L -> ~ axiomatic Λ -> exists Δ, In Δ (dpremises F t δ) /\ same Λ (seqt Δ)) /\
     (forall Δ, In Δ (dpremises F t δ) -> ~ axiomatic (seqt Δ) -> exists Λ, In Λ L /\ same Λ (seqt Δ))).
  { intros ss (L1 & L2) E. unfold dpremises. rewrite E. split.
    - intros Λ HH HN. destruct (L1 Λ HH HN) as (s & Hs & HE). exists (graft t (dlabel δ) s). split; auto. now apply in_map.
    - intros Δ HM HN. apply in_map_iff in HM. destruct HM as (s & <- & Hs). auto. }
  unfold dgplus, dgnew, width in HL. rewrite Hu in HL.
  destruct δ as [x A|m n x ys]; cbn [dlabel dbranch] in *.
  - eapply Hfin; [|reflexivity]. set (r := md F - length x) in *.
    apply (leaves_ext t x (T t x) (al F r) [] (al F (pred r)) [A] []); auto.
    + split; [apply al_closed|apply al_modal].
    + intros B [<-|[]]. destruct Hd as (_ & Hp). apply Hr in Hp.
      exact (mok_box _ _ A (al_modal F r) Hp).
  - destruct Hd as (Hmn & Hxa & Hl & Hp). pose proof (HD _ _ Hmn) as Hlt.
    pose proof (top F t Ht m n x ys Hlt Hxa Hl Hp Hh) as Htop.
    set (r := md F - length x) in *. eapply Hfin; [|reflexivity]. destruct (le_dec m r) as [Hm|Hm].
    + set (z := trunc (r - m) (T t (last ys x))) in *.
      apply (leaves_ext t x (T t x) (al F r) (down F (pred m) r) (al F (r - m)) (root z) (kids z)); auto.
      * replace (r - m) with (pred (r - pred m)) by lia. apply mchain_down.
      * assert (Hzl : islab t (last ys x)) by (apply addrs_islab; eapply gpath_last; eauto).
        destruct (lab_level F t Ht _ Hzl) as (Lz & Gz).
        pose proof (gpath_level F t Ht ys x Hxa Hp) as Hlev.
        assert (Gt : dgood F (r - m) z) by (eapply trunc_good; [exact Gz|unfold r; lia]).
        destruct (types_spec _ _ (dgood_root F _ _ Gt)) as (_ & HT & _). exact HT.
      * unfold Snew, Gplus. rewrite length_down. exact HL.
    + apply (leaves_ext t x (T t x) (al F r) (down F (pred r) r) (al F 0) [] []); auto.
      * replace 0 with (pred (r - pred r)) by (unfold r in *; lia). apply mchain_down.
      * intros A [].
      * unfold Snew, Gplus. rewrite length_down. exact HL.
Qed.

Lemma newS_down F k : forall r i, i <= k -> newS (down F k r) (al F (r - S k)) (repeat 0 i) = al F (r - S i).
Proof.
  induction k as [|k IH]; intros r i Hi; [now replace i with 0 by lia|].
  destruct i as [|i]; simpl; [f_equal; lia|]. replace (r - S (S k)) with (pred r - S k) by lia.
  rewrite IH by lia. f_equal. lia.
Qed.

(** Here the formulas that may be added at a label x are those that are allowed at the level
    of x (Definition 7.1). *)
Definition allowed (F : form) (x : label) : list form := al F (md F - length x).

Lemma dpremises_only_new X F t δ L : (forall m n, In (m, n) X -> n < m) ->
  dok F t -> dis_demand X F t δ -> ~ ddhappy F t δ ->
  ssat (allowed F) (dgplus F t δ) L -> ssat (dgnew F t δ) (dgplus F t δ) L.
Proof.
  intros HD (Ht & _) Hd Hh HL.
  assert (Hx : islab t (dlabel δ)) by (apply addrs_islab; destruct δ; simpl in *; apply Hd).
  pose proof (islab_T _ _ Hx) as Hu. destruct (lab_level F t Ht _ Hx) as (Lx & Gx).
  destruct (dgood_semisat F (md F) t Ht) as (HS & _).
  assert (HK : t <> Node [] []).
  { intros ->. refine (types_ne' F (md F) (@nil form) _ (al_ne F _) eq_refl). exact (dgood_root F _ _ Ht). }
  unfold dgplus, dgnew, width in *. rewrite Hu.
  destruct δ as [x A|m n x ys]; cbn [dlabel] in *.
  - apply (only_new_premises t x (T t x) [] _ [A] [] (allowed F)); auto.
    intros i Hi. simpl in Hi. replace i with 0 by lia. unfold allowed. simpl. f_equal.
    rewrite app_nil_r, length_app. simpl. lia.
  - destruct Hd as (Hmn & Hxa & Hl & Hp). pose proof (HD _ _ Hmn) as Hlt.
    pose proof (top F t Ht m n x ys Hlt Hxa Hl Hp Hh) as Htop.
    set (r := md F - length x) in *. destruct (le_dec m r) as [Hm|Hm].
    + set (z := trunc (r - m) (T t (last ys x))) in *.
      assert (E : Gplus t x (down F (pred m) r) (root z) (kids z) = seqt (graft t x (bare (pred m) (root z) (kids z))))
        by (unfold Gplus; now rewrite length_down).
      rewrite <- E in *. apply (only_new_premises t x (T t x) (down F (pred m) r) _ (root z) (kids z) (allowed F)); auto.
      * intros i Hi. rewrite length_down in Hi. replace (r - m) with (r - S (pred m)) by lia.
        rewrite newS_down by lia. unfold allowed. f_equal. rewrite !length_app, repeat_length. simpl. unfold r. lia.
      * right. rewrite <- (tree_eta z), length_down.
        assert (Hzl : islab t (last ys x)) by (apply addrs_islab; eapply gpath_last; eauto).
        destruct (lab_level F t Ht _ Hzl) as (Lz & Gz).
        pose proof (gpath_level F t Ht ys x Hxa Hp) as Hlev.
        assert (Gt : dgood F (r - m) z) by (eapply trunc_good; [exact Gz|unfold r; lia]).
        destruct (dgood_semisat F _ _ Gt) as (Hz & _). eapply semisat_ext; [|exact Hz].
        intros b. unfold allowed. f_equal. rewrite !length_app, repeat_length. simpl. unfold r. lia.
    + assert (E : Gplus t x (down F (pred r) r) [] [] = seqt (graft t x (bare (pred r) [] [])))
        by (unfold Gplus; now rewrite length_down).
      rewrite <- E in *. apply (only_new_premises t x (T t x) (down F (pred r) r) _ [] [] (allowed F)); auto.
      intros i Hi. rewrite length_down in Hi. replace (al F 0) with (al F (r - S (pred r))) by (f_equal; unfold r in *; lia).
      rewrite newS_down by lia. unfold allowed. f_equal. rewrite !length_app, repeat_length. simpl. unfold r. lia.
Qed.

Theorem dpremises_leaves X F t δ L : (forall m n, In (m, n) X -> n < m) ->
  dok F t -> dis_demand X F t δ -> ~ ddhappy F t δ ->
  ssat (allowed F) (dgplus F t δ) L ->
  (forall Λ, In Λ L -> ~ axiomatic Λ -> exists Δ, In Δ (dpremises F t δ) /\ same Λ (seqt Δ)) /\
  (forall Δ, In Δ (dpremises F t δ) -> ~ axiomatic (seqt Δ) -> exists Λ, In Λ L /\ same Λ (seqt Δ)).
Proof. intros HD Ht Hd Hh HL. eapply dnew_leaves; eauto. eapply dpremises_only_new; eauto. Qed.

(** ** Step (1) of the algorithms: the semi-saturation of r:F *)
Lemma starts_leaves F (S0 : list form) L : closedp S0 -> In F S0 ->
  ssat (fun _ => S0) [Fm [] F] L ->
  (forall Δ, In Δ L -> ~ axiomatic Δ -> exists l, In l (types S0) /\ In F l /\ same Δ (seqt (Node l []))) /\
  (forall l, In l (types S0) -> In F l -> exists Δ, In Δ L /\ same Δ (seqt (Node l []))).
Proof.
  intros Hc HF HL.
  assert (Hfm : forall l x A, In (Fm x A) (seqt (Node l [])) <-> x = [] /\ In A l).
  { intros l x A. rewrite seqt_fm. split.
    - intros (v & Hv & Hp). destruct x as [|i x]; [|simpl in Hv; destruct i; discriminate].
      simpl in Hv. injection Hv as <-. auto.
    - intros (-> & Hp). exists (Node l []). auto. }
  assert (Hrel : forall l x y, ~ In (Rel x y) (seqt (Node l []))).
  { intros l x y Hr. apply seqt_rel in Hr. destruct Hr as (i & v & -> & Hv). apply sub_snoc in Hv.
    destruct Hv as (w & Hw & Hi). destruct x as [|j x]; [|simpl in Hw; destruct j; discriminate].
    simpl in Hw. injection Hw as <-. destruct i; discriminate. }
  split.
  - intros Δ HH HN. destruct (ssat_leaves _ _ _ HL Δ HH) as ((X1 & X2 & X3) & [HS|HS]); [|contradiction].
    assert (Hin : In (Fm [] F) Δ) by (apply X1; simpl; auto).
    destruct (type_of (fun _ => S0) Δ [] HS HN) as (l & T1 & T2); auto; [apply labels_spec; eauto 6|].
    exists l. split; [auto|split; [apply T2; split; [left|]; auto|]]. split.
    + intros [x y|x A] Hi; [destruct (X2 _ _ Hi) as [E|[]]; discriminate|].
      apply Hfm. destruct (X3 _ _ Hi) as [[E|[]]|([<-|[]] & HA)].
      * injection E as <- <-. split; auto. apply T2. split; [left|]; auto.
      * split; auto. apply T2. auto.
    + intros [x y|x A] Hi; [now apply Hrel in Hi|]. apply Hfm in Hi. destruct Hi as (-> & Hp). now apply T2.
  - intros l Hl Hin.
    assert (Hg : good S0 (Node l [])) by (apply good_make; simpl; auto; intros c []).
    destruct (good_semisat _ _ Hg) as (HS & HN).
    destruct (minimal (fun _ => S0) _ _ (seqt (Node l [])) HL) as (Δ & HH & HE); auto; [|eauto].
    split; [|split].
    + intros i [<-|[]]. apply Hfm. auto.
    + intros x y Hi. now apply Hrel in Hi.
    + intros x A Hi. apply Hfm in Hi. destruct Hi as (-> & Hp). right. split; [simpl; auto|].
      destruct (types_spec _ _ Hl) as (_ & HT & _). eauto.
Qed.

(** ** Lemma 6.3 and Remark 3.20

    A semi-saturation tree for Θ+ that adds formulas only at new labels is given by
    [sstree (gnew S0 Θ δ) (gplus Θ δ) L].  Its leaves need not be semi-saturated. *)
Section Smaller.
Variables (X : list (nat * nat)) (e : nat) (S0 : list form).
Hypothesis e_pos : 0 < e.
Hypothesis S0_closed : closedp S0.
Hypothesis S0_modal : mok S0 S0.

(** Definition 3.9 for labelled sequents: axiomatic, or there is a homomorphism from a learned
    sequent *)
Definition sblocked (P : list tree) (Λ : sequent) : Prop :=
  axiomatic Λ \/ exists Δ, same Λ (seqt Δ) /\ blocked e P Δ.

Lemma seqt_sim : forall Δ Δ', incl (seqt Δ) (seqt Δ') -> sim Δ Δ'.
Proof.
  intros Δ Δ' HI.
  assert (H : forall t a t', sub Δ a = Some t -> sub Δ' a = Some t' -> sim t t').
  { induction t as [l ts IH] using tree_ind'. intros a t' Ha Ha'. apply sim_make.
    - intros A HA. assert (Hi : In (Fm a A) (seqt Δ')) by (apply HI, seqt_fm; eauto).
      apply seqt_fm in Hi. destruct Hi as (v & Hv & Hi). congruence.
    - intros c Hc. pose proof Hc as Hc'. apply In_nth_error in Hc'. destruct Hc' as (i & Hi). simpl in Hi.
      assert (Hs : sub Δ (a ++ [i]) = Some c) by (apply sub_snoc; eauto).
      assert (Hr : In (Rel a (a ++ [i])) (seqt Δ')) by (apply HI, seqt_rel; eauto).
      apply seqt_rel in Hr. destruct Hr as (j & v & _ & Hv). exists v. split; [|eapply IH; eauto].
      apply sub_snoc in Hv. destruct Hv as (u & Hu & Hn). rewrite Ha' in Hu. injection Hu as <-.
      eapply nth_error_In; eauto. }
  apply (H Δ [] Δ'); reflexivity.
Qed.

Lemma sblocked_tree P Λ Δ : sblocked P Λ -> incl Λ (seqt Δ) -> ~ axiomatic (seqt Δ) -> blocked e P Δ.
Proof.
  intros [HA|(Δ' & (_ & H1) & Θ & HP & Hh)] HI HN; [exfalso; eauto using axiomatic_incl|].
  exists Θ. split; auto. eapply into_sim; [exact Hh|]. apply seqt_sim. eapply incl_tran; eauto.
Qed.

(** What [premises_leaves] needs in the case that Θ need not be semi-saturated *)
Lemma premises_ok Θ δ Δ : nice S0 Θ -> demand_in X Θ δ -> ~ axiomatic (seqt Θ) -> In Δ (premises S0 Θ δ) ->
  extends (gnew S0 Θ δ) (gplus Θ δ) (seqt Δ) /\ semisat (gnew S0 Θ δ) (seqt Δ) /\ ~ axiomatic (seqt Δ).
Proof.
  intros (_ & Hn) Hd HN HM.
  assert (Hr : forall a v, sub Θ a = Some v -> forall A, In A (root v) -> relevant S0 A)
    by (intros a v Hv; apply (Hn _ _ (sub_Desc _ _ _ Hv))).
  (* the new formulas form types, and everything else is copied from Θ *)
  assert (Hax : forall x u Ss rb cs s, sub Θ x = Some u ->
            In s (ext (root u) Ss S0 rb cs) ->
            (forall b v, newS Ss S0 b = [] -> sub (bare (length Ss) rb cs) b = Some v -> root v = [] \/ exists a, sub Θ a = Some v) ->
            ~ axiomatic (seqt (graft Θ x s))).
  { intros x u Ss rb cs s Hu Hs Hb (a & A & H1 & H2). apply seqt_fm in H1, H2.
    destruct H1 as (v & Hv & H1), H2 as (v' & Hv' & H2). rewrite Hv in Hv'. injection Hv' as <-.
    destruct (graft_sub x Θ u Hu a) as [(b & -> & E)|(E & _)].
    - rewrite E in Hv. destruct (ext_inv _ _ _ _ _ _ Hs) as (_ & E2 & _ & _ & E5).
      destruct (E2 b v Hv) as [En|HT].
      + destruct (E5 b v Hv) as (w & Hw & HI). rewrite En in HI.
        assert (HI' : incl (root v) (root w)) by (intros B HB; destruct (HI B HB) as [HB'|[[]|[]]]; auto).
        destruct (Hb b w En Hw) as [Er|(a' & Ha')]; [rewrite Er in HI'; destruct (HI' _ H1)|].
        apply HN. exists a', A. rewrite !seqt_fm. split; exists w; auto.
      + destruct (types_spec _ _ HT) as (_ & _ & HT'). exact (proj2 (HT' _ H1) H2).
    - destruct (graft_old _ _ _ _ _ _ Hu E Hv) as (w & Hw & Er). apply HN. exists a, A.
      rewrite !seqt_fm. rewrite <- Er in H1, H2. split; exists w; auto. }
  destruct δ as [x A|m n x ys]; simpl in Hd; unfold premises, gplus, gnew, width in *.
  - destruct Hd as (u & Hu & Hp). rewrite Hu in *. apply in_map_iff in HM. destruct HM as (s & <- & Hs).
    destruct (ext_extends Θ x u [] S0 [A] [] Hu s Hs) as (H1 & H2).
    split; [exact H1|split; [exact H2|]]. eapply (Hax x u [] [A] []); eauto.
    intros [|j b] v En Hv; [|destruct j; discriminate].
    exfalso. pose proof (Hr _ _ Hu _ Hp) as HA. simpl in En. subst S0. destruct HA as [[]|[]].
  - destruct Hd as (_ & _ & Hp & w & Hw). destruct (realpath_x Θ x ys w Hp Hw) as (u & Hu).
    rewrite Hu, Hw in *. apply in_map_iff in HM. destruct HM as (s & <- & Hs).
    destruct (ext_extends Θ x u (repeat S0 (pred m)) S0 (root w) (kids w) Hu s Hs) as (H1 & H2).
    unfold Snew, Gplus in H1. rewrite repeat_length in H1.
    split; [exact H1|split; [exact H2|]]. eapply (Hax x u (repeat S0 (pred m)) (root w) (kids w)); eauto.
    intros b v _ Hv. rewrite repeat_length in Hv. destruct (bare_labels _ _ _ _ _ Hv) as [(i & Hi & ->)|(b' & j & ->)].
    * clear -Hw Hv Hi. revert i Hi Hv. induction (pred m) as [|k IH]; intros i Hi Hv.
      -- replace i with 0 in Hv by lia. simpl in Hv. injection Hv as <-. right. exists (last ys x). now rewrite <- tree_eta.
      -- destruct i as [|i]; simpl in Hv; [injection Hv as <-; auto|]. apply (IH i); auto. lia.
    * rewrite sub_bare, <- tree_eta in Hv. right. exists (last ys x ++ b' ++ [j]). now rewrite sub_app, Hw.
Qed.

(** Remark 3.20: such a tree with blocked leaves exists if and only if all sequents computed by
    [premises] are blocked.  So the condition in [learnable] is the one in the paper. *)
Theorem blocked_tree P Θ δ : nice S0 Θ -> demand_in X Θ δ -> ~ axiomatic (seqt Θ) ->
  ((exists L, sstree (gnew S0 Θ δ) (gplus Θ δ) L /\ forall Λ, In Λ L -> sblocked P Λ) <->
   (forall Δ, In Δ (premises S0 Θ δ) -> blocked e P Δ)).
Proof.
  intros Hn Hd HN. split.
  - intros (L & HT & HL) Δ HM. destruct (premises_ok Θ δ Δ Hn Hd HN HM) as (H1 & H2 & H3).
    destruct (go_up _ _ _ _ HT H1 H2) as (Λ & HH & HE). apply (sblocked_tree P Λ); auto. apply HE.
  - intros HP. destruct (ssat_exists (gnew S0 Θ δ) (gplus Θ δ)) as (L & HL). exists L.
    split; [apply HL|]. intros Λ HH. destruct (axiomatic_dec Λ) as [HA|HA]; [now left|right].
    destruct (proj1 (new_leaves X S0 Θ δ L S0_closed S0_modal Hn Hd HL) Λ HH HA) as (Δ & HM & HE).
    exists Δ. auto.
Qed.

(** Every stretching of an axiomatic sequent is axiomatic. *)
Lemma axiomatic_strong Θ : axiomatic (seqt Θ) -> strong (of_list X) e Θ.
Proof.
  intros (a & A & H1 & H2) Θ' HK. apply seqt_fm in H1, H2.
  destruct H1 as (v & Hv & H1), H2 as (v' & Hv' & H2). rewrite Hv in Hv'. injection Hv' as <-.
  destruct (stretch_addr e a Θ Θ' v HK Hv) as (a' & u' & Ha' & Hu & _).
  destruct (stretch_inv _ _ _ Hu) as (Er & _). apply axiomatic_prov. exists a', A.
  rewrite !seqt_fm. rewrite <- Er in H1, H2. split; exists u'; auto.
Qed.
End Smaller.

(** Lemma 6.3, for a set of axioms as in Theorem 8.3 *)
Theorem deadend_tree X a b S0 P Θ δ L : In (a, b) X -> 1 <= a -> a < b ->
  (forall m n, In (m, n) X -> 1 <= m /\ (n = 0 \/ a <= m)) ->
  closedp S0 -> mok S0 S0 ->
  (forall Θ0, In Θ0 P -> strong (of_list X) (b - a) Θ0) ->
  nice S0 Θ -> demand_in X Θ δ ->
  sstree (gnew S0 Θ δ) (gplus Θ δ) L -> (forall Δ, In Δ L -> sblocked (b - a) P Δ) ->
  strong (of_list X) (b - a) Θ.
Proof.
  intros Hab Ha Hlt Hcond Hc Hm HP Hn Hd HT HL.
  destruct (axiomatic_dec (seqt Θ)) as [HA|HA]; [now apply axiomatic_strong|].
  eapply deadend; eauto. eapply blocked_tree; eauto.
Qed.

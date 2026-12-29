(** * The labelled proof systems labK_X, and cut elimination
    (Section 2.2 of the paper) *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax.
Import ListNotations.

(** ** Labelled sequents

    Labels are finite sequences of natural numbers.  This is just a countable
    set for which we can use the positions in a tree as labels later. *)
Definition label : Type := list nat.
Definition label_eq_dec : forall x y : label, {x = y} + {x <> y}.
Proof. decide equality. apply Nat.eq_dec. Defined.

Inductive item : Type :=
| Rel (x y : label)          (* relational atom xRy *)
| Fm (x : label) (A : form). (* labelled formula x:A *)

Definition item_eq_dec : forall i j : item, {i = j} + {i <> j}.
Proof. decide equality; auto using label_eq_dec, form_eq_dec. Defined.

(** A (one-sided) sequent is a finite set, read as a disjunction of its labelled
    formulas; we represent it by a list, and only use membership. *)
Definition sequent : Type := list item.

Definition labels (Γ : sequent) : list label :=
  flat_map (fun i => match i with Rel x y => [x; y] | Fm x _ => [x] end) Γ.
Definition fresh (x : label) (Γ : sequent) : Prop := ~ In x (labels Γ).
Definition edge (Γ : sequent) (x y : label) : Prop := In (Rel x y) Γ.

(** The atoms xRv_1, v_1Rv_2, ..., v_kRz *)
Fixpoint chain (x : label) (vs : list label) (z : label) : list item :=
  match vs with
  | [] => [Rel x z]
  | v :: vs => Rel x v :: chain v vs z
  end.

(** ** System labK_X (Figure 1)

    The rules are ax, ∧, ∨, □, ♢, and R^m_n for all (m,n) in X.  In the last one, [vs] is
    v_1, ..., v_{m-1}. *)
Inductive prov (X : axioms) : sequent -> Prop :=
| p_ax Γ x a :
    In (Fm x (Atom a)) Γ -> In (Fm x (NAtom a)) Γ -> prov X Γ
| p_and Γ x A B :
    In (Fm x (A ∧ B)) Γ ->
    prov X (Fm x A :: Γ) -> prov X (Fm x B :: Γ) -> prov X Γ
| p_or Γ x A B :
    In (Fm x (A ∨ B)) Γ ->
    prov X (Fm x A :: Fm x B :: Γ) -> prov X Γ
| p_box Γ x y A :
    In (Fm x (□A)) Γ -> fresh y Γ ->
    prov X (Rel x y :: Fm y A :: Γ) -> prov X Γ
| p_dia Γ x y A :
    In (Rel x y) Γ -> In (Fm x (♢A)) Γ ->
    prov X (Fm y A :: Γ) -> prov X Γ
| p_R Γ m n x z vs :
    X m n -> m = S (length vs) ->
    In x (labels Γ) -> rpath (edge Γ) n x z ->
    NoDup vs -> (forall v, In v vs -> fresh v Γ) ->
    prov X (chain x vs z ++ Γ) -> prov X Γ.

(** ** A version with heights, where all rules are treated uniformly *)

Inductive rule (X : axioms) (Γ : sequent) : list (list item) -> Prop :=
| r_ax x a : In (Fm x (Atom a)) Γ -> In (Fm x (NAtom a)) Γ -> rule X Γ []
| r_and x A B : In (Fm x (A ∧ B)) Γ -> rule X Γ [[Fm x A]; [Fm x B]]
| r_or x A B : In (Fm x (A ∨ B)) Γ -> rule X Γ [[Fm x A; Fm x B]]
| r_box x y A : In (Fm x (□A)) Γ -> fresh y Γ -> rule X Γ [[Rel x y; Fm y A]]
| r_dia x y A : In (Rel x y) Γ -> In (Fm x (♢A)) Γ -> rule X Γ [[Fm y A]]
| r_R m n x z vs : X m n -> m = S (length vs) -> In x (labels Γ) ->
    rpath (edge Γ) n x z -> NoDup vs -> (forall v, In v vs -> fresh v Γ) ->
    rule X Γ [chain x vs z].

Inductive hprov (X : axioms) : nat -> sequent -> Prop :=
| hp h Γ ps : rule X Γ ps -> (forall p, In p ps -> hprov X h (p ++ Γ)) -> hprov X (S h) Γ.

Lemma prov_rule X Γ ps :
  rule X Γ ps -> (forall p, In p ps -> prov X (p ++ Γ)) -> prov X Γ.
Proof.
  intros H Hp; destruct H; simpl in Hp.
  - eapply p_ax; eauto.
  - eapply p_and; eauto; [apply (Hp _ (or_introl eq_refl))|apply (Hp _ (or_intror (or_introl eq_refl)))].
  - eapply p_or; eauto. apply (Hp _ (or_introl eq_refl)).
  - eapply p_box; eauto. apply (Hp _ (or_introl eq_refl)).
  - eapply p_dia; eauto. apply (Hp _ (or_introl eq_refl)).
  - eapply p_R with (m := m); eauto.
Qed.

Lemma hprov_prov X h Γ : hprov X h Γ -> prov X Γ.
Proof. induction 1; eauto using prov_rule. Qed.

Lemma hprov_mono X h Γ : hprov X h Γ -> forall h', h <= h' -> hprov X h' Γ.
Proof.
  induction 1 as [h Γ ps Hr Hp IH]; intros [|h'] Hh; [lia|].
  econstructor; eauto. intros p Hin. apply IH; auto; lia.
Qed.

Lemma hprov_rule X Γ ps :
  rule X Γ ps -> (forall p, In p ps -> exists h, hprov X h (p ++ Γ)) -> exists h, hprov X h Γ.
Proof.
  intros Hr Hp.
  assert (H : exists h, forall p, In p ps -> hprov X h (p ++ Γ)).
  { clear Hr. induction ps as [|q ps IH].
    - exists 0; simpl; tauto.
    - destruct IH as (h1 & H1); [intros; apply Hp; simpl; auto|].
      destruct (Hp q) as (h2 & H2); [simpl; auto|].
      exists (Nat.max h1 h2). intros p [->|Hin].
      + eapply hprov_mono; eauto; lia.
      + eapply hprov_mono; [apply H1; auto|lia]. }
  destruct H as (h & H). exists (S h). econstructor; eauto.
Qed.

Lemma prov_hprov X Γ : prov X Γ -> exists h, hprov X h Γ.
Proof.
  induction 1.
  - eapply hprov_rule; [eapply r_ax; eauto|simpl; tauto].
  - eapply hprov_rule; [eapply r_and; eauto|intros p [<-|[<-|[]]]; auto].
  - eapply hprov_rule; [eapply r_or; eauto|intros p [<-|[]]; auto].
  - eapply hprov_rule; [eapply r_box; eauto|intros p [<-|[]]; auto].
  - eapply hprov_rule; [eapply r_dia; eauto|intros p [<-|[]]; auto].
  - eapply hprov_rule; [eapply r_R with (m := m); eauto|intros p [<-|[]]; auto].
Qed.

(** ** Substitution of labels (Lemma 2.4) *)

Definition isub (s : label -> label) (i : item) : item :=
  match i with Rel x y => Rel (s x) (s y) | Fm x A => Fm (s x) A end.

Lemma labels_spec Γ x :
  In x (labels Γ) <->
  (exists y, In (Rel x y) Γ) \/ (exists y, In (Rel y x) Γ) \/ (exists A, In (Fm x A) Γ).
Proof.
  unfold labels. rewrite in_flat_map. split.
  - intros ([u v|u A] & Hi & H); simpl in H.
    + destruct H as [<-|[<-|[]]]; eauto.
    + destruct H as [<-|[]]; eauto.
  - intros [(y & H)|[(y & H)|(A & H)]].
    + exists (Rel x y); simpl; auto.
    + exists (Rel y x); simpl; auto.
    + exists (Fm x A); simpl; auto.
Qed.

Lemma labels_app Γ Δ x : In x (labels (Γ ++ Δ)) <-> In x (labels Γ) \/ In x (labels Δ).
Proof. unfold labels. rewrite flat_map_app. apply in_app_iff. Qed.

Lemma labels_incl Γ Δ : incl Γ Δ -> incl (labels Γ) (labels Δ).
Proof.
  intros HI x Hx. apply labels_spec in Hx. apply labels_spec.
  destruct Hx as [(y & Hx)|[(y & Hx)|(A & Hx)]]; eauto 6.
Qed.

Lemma labels_sub s Γ x : In x (labels Γ) -> In (s x) (labels (map (isub s) Γ)).
Proof.
  rewrite !labels_spec. intros [(y & H)|[(y & H)|(A & H)]].
  - left; exists (s y). apply (in_map (isub s)) in H; auto.
  - right; left; exists (s y). apply (in_map (isub s)) in H; auto.
  - right; right; exists A. apply (in_map (isub s)) in H; auto.
Qed.

Lemma isub_ext s s' Γ : (forall x, In x (labels Γ) -> s x = s' x) ->
  map (isub s) Γ = map (isub s') Γ.
Proof.
  intros H. apply map_ext_in. intros [x y|x A] Hi; simpl.
  - rewrite !H; auto; apply labels_spec; eauto.
  - rewrite H; auto; apply labels_spec; eauto 6.
Qed.

Lemma NoDup_map_inj {A B} (f : A -> B) l : (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros Hf. induction 1 as [|x l Hx _ IH]; simpl; constructor; auto.
  intros H. apply in_map_iff in H. destruct H as (y & E & Hy). apply Hf in E. now subst.
Qed.

Lemma fresh_list (L : list label) k :
  exists vs, length vs = k /\ NoDup vs /\ forall v, In v vs -> ~ In v L.
Proof.
  assert (HN : exists N, forall v, In v L -> length v < N).
  { induction L as [|x L (N & HN)]; [exists 0; simpl; tauto|].
    exists (S (length x + N)). intros v [<-|Hv]; [lia|]. specialize (HN v Hv). lia. }
  destruct HN as (N & HN).
  exists (map (fun i => repeat 0 (N + i)) (seq 0 k)). split; [|split].
  - now rewrite length_map, length_seq.
  - apply NoDup_map_inj; [|apply seq_NoDup].
    intros i j E. apply (f_equal (@length nat)) in E. rewrite !repeat_length in E. lia.
  - intros v Hv HL. apply in_map_iff in Hv. destruct Hv as (i & <- & _).
    apply HN in HL. rewrite repeat_length in HL. lia.
Qed.

Lemma fresh_one (L : list label) : exists v, ~ In v L.
Proof.
  destruct (fresh_list L 1) as (vs & Hl & _ & H). destruct vs as [|v vs]; [discriminate|].
  exists v. apply H; simpl; auto.
Qed.

Fixpoint upd (s : label -> label) (vs ws : list label) (x : label) : label :=
  match vs, ws with
  | v :: vs, w :: ws => if label_eq_dec x v then w else upd s vs ws x
  | _, _ => s x
  end.

Lemma upd_other s vs ws x : ~ In x vs -> upd s vs ws x = s x.
Proof.
  revert ws; induction vs as [|v vs IH]; intros [|w ws] H; simpl; auto.
  destruct (label_eq_dec x v); [subst; simpl in H; tauto|]. apply IH; simpl in H; tauto.
Qed.

Lemma upd_map s vs ws : NoDup vs -> length vs = length ws -> map (upd s vs ws) vs = ws.
Proof.
  revert ws; induction vs as [|v vs IH]; intros [|w ws] Hn Hl; simpl in *; try discriminate; auto.
  inversion Hn; subst. destruct (label_eq_dec v v); [|congruence]. f_equal.
  etransitivity; [|apply (IH ws); auto]. apply map_ext_in. intros x Hx.
  destruct (label_eq_dec x v); [subst; tauto|auto].
Qed.

Lemma chain_sub s x vs z : map (isub s) (chain x vs z) = chain (s x) (map s vs) (s z).
Proof. revert x; induction vs as [|v vs IH]; intros x; simpl; auto. now rewrite IH. Qed.

Lemma rpath_edge_label Γ k x z : In x (labels Γ) -> rpath (edge Γ) k x z -> In z (labels Γ).
Proof.
  revert x; induction k as [|k IH]; simpl; intros x Hx H; [now subst|].
  destruct H as (y & Hy & H). apply (IH y); auto. apply labels_spec. eauto.
Qed.

Lemma rule_sub X Γ ps s Δ :
  rule X Γ ps -> incl (map (isub s) Γ) Δ ->
  exists s', (forall x, In x (labels Γ) -> s' x = s x) /\ rule X Δ (map (map (isub s')) ps).
Proof.
  intros Hr HI.
  assert (HF : forall x A, In (Fm x A) Γ -> In (Fm (s x) A) Δ)
    by (intros x A Hi; apply HI, (in_map (isub s) _ _ Hi)).
  assert (HE : forall x y, In (Rel x y) Γ -> In (Rel (s x) (s y)) Δ)
    by (intros x y Hi; apply HI, (in_map (isub s) _ _ Hi)).
  destruct Hr;
    try (exists s; split; [auto|]; simpl; eauto using r_ax, r_and, r_or, r_dia; fail).
  - (* □ *)
    destruct (fresh_one (labels Δ)) as (w & Hw).
    exists (upd s [y] [w]). split.
    + intros u Hu. apply upd_other. intros [->|[]]; auto.
    + simpl. destruct (label_eq_dec y y); [|congruence].
      destruct (label_eq_dec x y) as [->|_].
      * exfalso; apply H0. apply labels_spec; eauto 6.
      * apply r_box; auto.
  - (* R^m_n *)
    destruct (fresh_list (labels Δ) (length vs)) as (ws & Hl & Hn & Hf).
    assert (Ho : forall u, In u (labels Γ) -> upd s vs ws u = s u).
    { intros u Hu. apply upd_other. intros Hv. apply (H4 u); auto. }
    exists (upd s vs ws). split; auto.
    simpl. rewrite chain_sub, upd_map; auto.
    apply r_R with (m := m) (n := n); auto.
    + congruence.
    + rewrite Ho; auto. apply (labels_incl _ _ HI), labels_sub; auto.
    + rewrite !Ho; eauto using rpath_edge_label.
      apply (rpath_map s (edge Γ)).
      intros a b Hab. apply HE, Hab. auto.
Qed.

Lemma hprov_sub X h Γ : hprov X h Γ -> forall s H, incl (map (isub s) Γ) H -> hprov X h H.
Proof.
  induction 1 as [h Γ ps Hr Hp IH]; intros s H HI.
  destruct (rule_sub _ _ _ _ _ Hr HI) as (s' & Hs & Hr').
  econstructor; eauto. intros p' Hp'. apply in_map_iff in Hp'. destruct Hp' as (p & <- & Hin).
  apply (IH p Hin s'). rewrite map_app. apply incl_app_app; [apply incl_refl|].
  rewrite (isub_ext s' s Γ); auto.
Qed.

Theorem prov_sub X Γ s Δ : prov X Γ -> incl (map (isub s) Γ) Δ -> prov X Δ.
Proof.
  intros HG HI. apply prov_hprov in HG. destruct HG as (h & HG).
  eapply hprov_prov, hprov_sub; eauto.
Qed.

Lemma isub_id Γ : map (isub (fun x => x)) Γ = Γ.
Proof. rewrite <- (map_id Γ) at 2. apply map_ext. intros []; auto. Qed.

Lemma hprov_weak X h Γ Δ : hprov X h Γ -> incl Γ Δ -> hprov X h Δ.
Proof. intros HG HI. apply (hprov_sub _ _ _ HG (fun x => x)). now rewrite isub_id. Qed.

(** Weakening. *)
Lemma prov_weak X Γ Δ : prov X Γ -> incl Γ Δ -> prov X Δ.
Proof. intros HG HI. apply (prov_sub _ _ (fun x => x) _ HG). now rewrite isub_id. Qed.

Ltac incl_tac := let i := fresh "i" in let Hi := fresh "Hi" in
  intros i Hi; repeat (rewrite in_app_iff in * || simpl in * ); intuition (subst; auto).

(** ** Lemma 2.5 *)
Lemma gen_id X A : forall x Γ,
  In (Fm x A) Γ -> In (Fm x (neg A)) Γ -> prov X Γ.
Proof.
  assert (HB : forall A, (forall x Γ, In (Fm x A) Γ -> In (Fm x (neg A)) Γ -> prov X Γ) ->
             forall x Γ, In (Fm x (Box A)) Γ -> In (Fm x (Dia (neg A))) Γ -> prov X Γ).
  { clear A. intros A IH x Γ H1 H2. destruct (fresh_one (labels Γ)) as (y & Hy).
    eapply p_box; eauto. eapply p_dia with (x := x) (y := y); [simpl; auto|simpl; eauto|].
    apply (IH y); simpl; auto. }
  assert (HA : forall A B, (forall x Γ, In (Fm x A) Γ -> In (Fm x (neg A)) Γ -> prov X Γ) ->
             (forall x Γ, In (Fm x B) Γ -> In (Fm x (neg B)) Γ -> prov X Γ) ->
             forall x Γ, In (Fm x (And A B)) Γ -> In (Fm x (Or (neg A) (neg B))) Γ -> prov X Γ).
  { clear A. intros A B IHA IHB x Γ H1 H2.
    eapply p_or; eauto. eapply p_and; [simpl; eauto| |].
    + apply (IHA x); simpl; auto.
    + apply (IHB x); simpl; auto. }
  assert (HN : forall A, (forall x Γ, In (Fm x A) Γ -> In (Fm x (neg A)) Γ -> prov X Γ) ->
             forall x Γ, In (Fm x (neg A)) Γ -> In (Fm x (neg (neg A))) Γ -> prov X Γ).
  { clear A. intros A IH x Γ H1 H2. rewrite neg_neg in H2. eauto. }
  induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros x Γ H1 H2; simpl in H2.
  - eapply p_ax; eauto.
  - eapply p_ax; eauto.
  - apply (HA A B IHA IHB x); auto.
  - apply (HA (neg A) (neg B) (HN _ IHA) (HN _ IHB) x); auto. now rewrite !neg_neg.
  - apply (HB A IHA x); auto.
  - apply (HB (neg A) (HN _ IHA) x); auto. now rewrite neg_neg.
Qed.

(** ** Cut elimination (Theorem 2.6), syntactically, as in the paper

    We write [x], [A] for the cut formula, [D1] and [D2] for the proofs of [Γ, x:A] and
    [Γ, x:Ā].  The main induction is on [size A], the subinduction on the sum of the
    heights of [D1] and [D2]. *)

(** The cut formula is principal in the last rule, with premises [ps]. *)
Definition principal (x : label) (A : form) (Γ : sequent) (ps : list (list item)) : Prop :=
  match A with
  | Atom _ | NAtom _ => In (Fm x (neg A)) Γ
  | And A B => ps = [[Fm x A]; [Fm x B]]
  | Or A B => ps = [[Fm x A; Fm x B]]
  | Box A => exists y, fresh y Γ /\ ps = [[Rel x y; Fm y A]]
  | Dia A => exists y, In (Rel x y) Γ /\ ps = [[Fm y A]]
  end.

Lemma fresh_cons y i Γ : fresh y (i :: Γ) -> fresh y Γ.
Proof. intros H Hy; apply H. apply (labels_incl Γ); auto. intros j Hj; simpl; auto. Qed.

(** If it is not principal, then the same rule can be applied to [Γ] (Case (2)). *)
Lemma rule_inv X x A Γ ps :
  In x (labels Γ) -> rule X (Fm x A :: Γ) ps -> rule X Γ ps \/ principal x A Γ ps.
Proof.
  intros Hx Hr; destruct Hr;
    repeat match goal with H : In (Fm _ _) (_ :: _) |- _ =>
             destruct H as [H|H]; [injection H as; subst|] end;
    repeat match goal with H : In (Rel _ _) (_ :: _) |- _ =>
             destruct H as [H|H]; [discriminate|] end;
    try discriminate;
    try (right; simpl; eauto using fresh_cons; fail).
  all: try (left; econstructor; eauto using fresh_cons; fail).
  left. apply r_R with (m := m) (n := n); eauto using fresh_cons.
  - apply labels_spec in H1. destruct H1 as [(y & [E|H1])|[(y & [E|H1])|(B & [E|H1])]];
      try discriminate; try (injection E as; subst; auto; fail); apply labels_spec; eauto 6.
  - eapply rpath_mono; [|eauto]. intros u v [E|H']; [discriminate|auto].
Qed.

Lemma labels_more Γ Δ x : In x (labels Γ) -> incl Γ Δ -> In x (labels Δ).
Proof. intros H1 H2. apply (labels_incl _ _ H2); auto. Qed.

Lemma edge_label_r Γ x y : In (Rel x y) Γ -> In y (labels Γ).
Proof. intros H. apply labels_spec; eauto. Qed.

Definition cut_ok (X : axioms) (A : form) : Prop :=
  forall x Γ, In x (labels Γ) ->
    prov X (Fm x A :: Γ) -> prov X (Fm x (neg A) :: Γ) -> prov X Γ.

(** The two cases in which both formulas are principal. *)
Lemma cut_and X A B x Γ : cut_ok X A -> cut_ok X B -> In x (labels Γ) ->
  prov X (Fm x A :: Γ) -> prov X (Fm x B :: Γ) ->
  prov X (Fm x (neg A) :: Fm x (neg B) :: Γ) -> prov X Γ.
Proof.
  intros HA HB Hx D1 D2 D3. apply (HB x); auto. apply (HA x); auto.
  - eapply labels_more; eauto; incl_tac.
  - eapply prov_weak; [apply D1|]. incl_tac.
Qed.

Lemma cut_box X B x y z Γ : cut_ok X B -> In x (labels Γ) -> fresh y Γ -> In (Rel x z) Γ ->
  prov X (Rel x y :: Fm y B :: Γ) -> prov X (Fm z (neg B) :: Γ) -> prov X Γ.
Proof.
  intros HB Hx Hy Hz D1 D2. apply (HB z); auto; [eapply edge_label_r; eauto|].
  apply (prov_sub _ _ (upd (fun u => u) [y] [z]) _ D1).
  simpl. destruct (label_eq_dec y y); [|congruence].
  destruct (label_eq_dec x y) as [->|_]; [exfalso; apply Hy; auto|].
  rewrite (isub_ext _ (fun u => u) Γ), isub_id.
  - incl_tac.
  - intros u Hu. apply (upd_other (fun u => u) [y] [z]). intros [->|[]]; auto.
Qed.

Lemma cut_step X A :
  (forall B, size B < size A -> cut_ok X B) ->
  forall h h1 h2 x Γ, h1 + h2 <= h -> In x (labels Γ) ->
    hprov X h1 (Fm x A :: Γ) -> hprov X h2 (Fm x (neg A) :: Γ) -> prov X Γ.
Proof.
  intros IHA. induction h as [h IHh] using lt_wf_ind. intros h1 h2 x Γ Hh Hx D1 D2.
  inversion D1 as [k1 G1 ps1 Hr1 Hp1]; subst.
  inversion D2 as [k2 G2 ps2 Hr2 Hp2]; subst.
  (* The subinduction hypothesis removes the cut formula from the premises of the
     two last rules. *)
  assert (C1 : forall p, In p ps1 -> prov X (p ++ Γ)).
  { intros p Hp. apply (IHh (k1 + S k2)) with (h1 := k1) (h2 := S k2) (x := x); try lia.
    - eapply labels_more; eauto. incl_tac.
    - eapply hprov_weak; [apply Hp1, Hp|]. incl_tac.
    - eapply hprov_weak; [apply D2|]. incl_tac. }
  assert (C2 : forall p, In p ps2 -> prov X (p ++ Γ)).
  { intros p Hp. apply (IHh (S k1 + k2)) with (h1 := S k1) (h2 := k2) (x := x); try lia.
    - eapply labels_more; eauto. incl_tac.
    - eapply hprov_weak; [apply D1|]. incl_tac.
    - eapply hprov_weak; [apply Hp2, Hp|]. incl_tac. }
  (* Cases (1) and (2) *)
  apply rule_inv in Hr1; auto. destruct Hr1 as [Hr1|P1]; [eapply prov_rule; eauto|].
  apply rule_inv in Hr2; auto. destruct Hr2 as [Hr2|P2]; [eapply prov_rule; eauto|].
  (* Case (3) *)
  destruct A as [a|a|A B|A B|A|A]; simpl in P1, P2, IHA; subst.
  - eapply p_ax; eauto.
  - eapply p_ax; eauto.
  - apply (cut_and X A B x); auto; try (apply IHA; lia);
      [apply (C1 _ (or_introl eq_refl))|apply (C1 _ (or_intror (or_introl eq_refl)))
      |apply (C2 _ (or_introl eq_refl))].
  - apply (cut_and X (neg A) (neg B) x); auto; try (apply IHA; rewrite size_neg; lia);
      [apply (C2 _ (or_introl eq_refl))|apply (C2 _ (or_intror (or_introl eq_refl)))|].
    rewrite !neg_neg. apply (C1 _ (or_introl eq_refl)).
  - destruct P1 as (y & Hy & ->). destruct P2 as (z & Hz & ->).
    apply (cut_box X A x y z); auto; try (apply IHA; lia).
    + apply (C1 _ (or_introl eq_refl)).
    + apply (C2 _ (or_introl eq_refl)).
  - destruct P1 as (z & Hz & ->). destruct P2 as (y & Hy & ->).
    apply (cut_box X (neg A) x y z); auto; try (apply IHA; rewrite size_neg; lia).
    + apply (C2 _ (or_introl eq_refl)).
    + rewrite neg_neg. apply (C1 _ (or_introl eq_refl)).
Qed.

(** The cut rule is admissible. *)
Theorem cut X A : cut_ok X A.
Proof.
  remember (size A) as n eqn:En. revert A En.
  induction n as [n IH] using lt_wf_ind. intros A -> x Γ Hx D1 D2.
  apply prov_hprov in D1. apply prov_hprov in D2.
  destruct D1 as (h1 & D1). destruct D2 as (h2 & D2).
  eapply (cut_step X A) with (h1 := h1) (h2 := h2); eauto.
Qed.

(** * Models from sequents, and soundness of labK_X
    (Section 2.3 of the paper, and the soundness half of Theorem 2.7) *)
From Stdlib Require Import List Arith Lia Bool Eqdep_dec.
From PseudoK Require Import Syntax Labelled.
Import ListNotations.

(** ** Validity of sequents and soundness *)

(** [refutes M f Γ]: the map [f] sends the labels of [Γ] to worlds of [M], such that
    all relational atoms are true, and all labelled formulas are false. *)
Definition refutes (M : model) (f : label -> world M) (Γ : sequent) : Prop :=
  (forall x y, In (Rel x y) Γ -> acc M (f x) (f y)) /\
  (forall x A, In (Fm x A) Γ -> ~ force M (f x) A).

Definition valid (X : axioms) (Γ : sequent) : Prop :=
  forall M, model_for X M -> forall f, ~ refutes M f Γ.

Definition updf {T : Type} (f : label -> T) (y : label) (w : T) : label -> T :=
  fun x => if label_eq_dec x y then w else f x.

Lemma refutes_cons_fm M (f : label -> world M) Γ x A :
  refutes M f Γ -> ~ force M (f x) A -> refutes M f (Fm x A :: Γ).
Proof.
  intros (H1 & H2) H. split.
  - intros u v [E|Hi]; [discriminate|auto].
  - intros u B [E|Hi]; [injection E as; subst; auto|auto].
Qed.

Lemma refutes_cons_rel M (f : label -> world M) Γ x y :
  refutes M f Γ -> acc M (f x) (f y) -> refutes M f (Rel x y :: Γ).
Proof.
  intros (H1 & H2) H. split.
  - intros u v [E|Hi]; [injection E as; subst; auto|auto].
  - intros u B [E|Hi]; [discriminate|auto].
Qed.

Lemma refutes_ext M (f g : label -> world M) Γ : (forall x, In x (labels Γ) -> f x = g x) ->
  refutes M f Γ -> refutes M g Γ.
Proof.
  intros He (H1 & H2). split; intros.
  - rewrite <- !He; auto; apply labels_spec; eauto.
  - rewrite <- !He; auto; apply labels_spec; eauto 6.
Qed.

Lemma refutes_fresh M (f : label -> world M) Γ y w : fresh y Γ -> refutes M f Γ -> refutes M (updf f y w) Γ.
Proof.
  intros Hy. apply refutes_ext. intros x Hx. unfold updf.
  destruct (label_eq_dec x y); [subst; contradiction|auto].
Qed.

Lemma updf_same {T} (f : label -> T) y w : updf f y w y = w.
Proof. unfold updf. destruct (label_eq_dec y y); congruence. Qed.

Lemma updf_other {T} (f : label -> T) y w x : x <> y -> updf f y w x = f x.
Proof. unfold updf. destruct (label_eq_dec x y); congruence. Qed.

Lemma chain_rel x vs z i : In i (chain x vs z) -> exists a b, i = Rel a b.
Proof.
  revert x; induction vs as [|v vs IH]; simpl; intros x [<-|H]; eauto; contradiction.
Qed.

(** A chain of fresh labels can be interpreted along a path of the model. *)
Lemma chain_interp M : forall vs f x z u,
  ~ In x vs -> ~ In z vs -> NoDup vs ->
  acc M (f x) u -> rpath (acc M) (length vs) u (f z) ->
  exists g, (forall y, ~ In y vs -> g y = f y) /\
            forall a b, In (Rel a b) (chain x vs z) -> acc M (g a) (g b).
Proof.
  induction vs as [|v vs IH]; intros f x z u Hx Hz Hn Hu Hp; simpl in *.
  - subst. exists f. split; auto. intros a b [E|[]]. injection E as; subst; auto.
  - destruct Hp as (u' & Hu' & Hp). inversion Hn; subst.
    destruct (IH (updf f v u) v z u') as (g & Hg & Hr); auto.
    + now rewrite updf_same.
    + rewrite updf_other; auto.
    + exists g. split.
      * intros y Hy. rewrite Hg, updf_other; auto.
      * intros a b [E|H]; auto. injection E as; subst.
        rewrite !Hg, updf_same, updf_other; auto.
Qed.

(** The rules of labK_X are sound for all models in which forcing is decidable. *)
Theorem prov_sound X Γ : prov X Γ ->
  forall M, decides M -> model_for X M -> forall f, ~ refutes M f Γ.
Proof.
  intros HG M Hd HM. induction HG; intros f Hr; pose proof Hr as (R1 & R2).
  - apply (R2 _ _ H0). simpl. apply (R2 _ _ H).
  - destruct (Hd (f x) A) as [HA|HA]; [|apply (IHHG1 f); apply refutes_cons_fm; auto].
    destruct (Hd (f x) B) as [HB|HB]; [|apply (IHHG2 f); apply refutes_cons_fm; auto].
    apply (R2 _ _ H); simpl; auto.
  - pose proof (R2 _ _ H) as HN; simpl in HN.
    apply (IHHG f). repeat apply refutes_cons_fm; auto.
  - apply (R2 _ _ H). intros v Hv. destruct (Hd v A) as [HA|HA]; auto. exfalso.
    assert (Hxy : x <> y) by (intros ->; apply H0, labels_spec; eauto 6).
    apply (IHHG (updf f y v)). apply refutes_cons_rel.
    + apply refutes_cons_fm; [apply refutes_fresh; auto|]. now rewrite updf_same.
    + rewrite updf_same, updf_other; auto.
  - apply (IHHG f). apply refutes_cons_fm; auto. intros HA. apply (R2 _ _ H0).
    exists (f y); auto.
  - assert (Hz : In z (labels Γ)) by (eapply rpath_edge_label; eauto).
    assert (Hp : rpath (acc M) m (f x) (f z)).
    { apply (HM m n H). apply (rpath_map f (edge Γ)); auto. }
    subst m. destruct Hp as (u & Hu & Hp).
    destruct (chain_interp M vs f x z u) as (g & Hg & Hc); auto.
    + intros Hv; apply (H4 x); auto.
    + intros Hv; apply (H4 z); auto.
    + apply (IHHG g).
      assert (Hr' : refutes M g Γ).
      { apply (refutes_ext _ f); auto. intros y Hy. symmetry; apply Hg.
        intros Hv; apply (H4 y); auto. }
      destruct Hr' as (S1 & S2).
      split; intros a b Hi; apply in_app_iff in Hi; destruct Hi as [Hi|Hi]; auto.
      * apply chain_rel in Hi. destruct Hi as (? & ? & Hi); discriminate.
Qed.

(** ** The model of a sequent (Definition 2.8) *)

Definition memb (x : label) (L : list label) : bool :=
  if in_dec label_eq_dec x L then true else false.

Lemma memb_spec x L : memb x L = true <-> In x L.
Proof. unfold memb. destruct (in_dec label_eq_dec x L); split; auto; discriminate. Qed.

Definition worlds (Γ : sequent) : Type := { x : label | memb x (labels Γ) = true }.

Definition modelof (Γ : sequent) : model :=
  {| world := worlds Γ;
     acc := fun x y => In (Rel (proj1_sig x) (proj1_sig y)) Γ;
     val := fun x a => In (Fm (proj1_sig x) (NAtom a)) Γ |}.

Lemma world_eq Γ (x y : worlds Γ) : proj1_sig x = proj1_sig y -> x = y.
Proof.
  destruct x as (x & Hx), y as (y & Hy); simpl. intros ->. f_equal.
  apply UIP_dec, bool_dec.
Qed.

Lemma worlds_finite Γ : finite (worlds Γ).
Proof.
  assert (H : forall L, incl L (labels Γ) -> exists l : list (worlds Γ),
            forall x : worlds Γ, In (proj1_sig x) L -> In x l).
  { induction L as [|x L IH]; intros HL.
    - exists []; simpl; tauto.
    - destruct IH as (l & Hl); [intros y Hy; apply HL; simpl; auto|].
      assert (Hx : memb x (labels Γ) = true) by (apply memb_spec, HL; simpl; auto).
      exists (exist _ x Hx :: l). intros y [E|Hy]; [|right; auto].
      left. apply world_eq. simpl. auto. }
  destruct (H (labels Γ)) as (l & Hl); [apply incl_refl|].
  exists l. intros (x & Hx). apply Hl. simpl. now apply memb_spec.
Qed.

(** In a finite model with decidable accessibility relation and valuation,
    forcing is decidable. *)
Lemma finite_dec_ex {T} (P : T -> Prop) : finite T -> (forall x, P x \/ ~ P x) ->
  (exists x, P x) \/ (forall x, ~ P x).
Proof.
  intros (l & Hl) HP.
  assert (H : (exists x, In x l /\ P x) \/ (forall x, In x l -> ~ P x)).
  { clear Hl. induction l as [|x l IH]; [right; simpl; tauto|].
    destruct (HP x) as [Hx|Hx]; [left; exists x; simpl; auto|].
    destruct IH as [(y & Hy & HPy)|IH]; [left; exists y; simpl; auto|].
    right. intros y [<-|Hy]; auto. }
  destruct H as [(x & _ & Hx)|H]; [left; eauto|right; auto].
Qed.

Lemma finite_decides M : finite (world M) ->
  (forall x y, acc M x y \/ ~ acc M x y) -> (forall x a, val M x a \/ ~ val M x a) ->
  decides M.
Proof.
  intros Hf Ha Hv w A. revert w.
  induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros w; simpl; auto;
    try (destruct (IHA w), (IHB w); tauto).
  - destruct (Hv w a); tauto.
  - destruct (finite_dec_ex (fun v => acc M w v /\ ~ force M v A)) as [(v & H1 & H2)|H]; auto.
    + intros v. destruct (Ha w v), (IHA v); tauto.
    + left. intros v Hwv. destruct (IHA v); auto. exfalso; apply (H v); auto.
  - destruct (finite_dec_ex (fun v => acc M w v /\ force M v A)) as [H|H]; auto.
    + intros v. destruct (Ha w v), (IHA v); tauto.
    + right. intros (v & Hwv). apply (H v Hwv).
Qed.

Lemma finite_model_decides M : finite_model M -> decides M.
Proof. intros (H1 & H2 & H3). now apply finite_decides. Qed.

Lemma modelof_finite Γ : finite_model (modelof Γ).
Proof.
  split; [apply worlds_finite|split]; simpl; intros.
  - destruct (in_dec item_eq_dec (Rel (proj1_sig x) (proj1_sig y)) Γ); auto.
  - destruct (in_dec item_eq_dec (Fm (proj1_sig x) (NAtom a)) Γ); auto.
Qed.

(** ** Happy sequents (Definition 2.9) *)

Definition happy_fm (Γ : sequent) (x : label) (A : form) : Prop :=
  match A with
  | Atom a => ~ In (Fm x (NAtom a)) Γ
  | NAtom a => ~ In (Fm x (Atom a)) Γ
  | And A B => In (Fm x A) Γ \/ In (Fm x B) Γ
  | Or A B => In (Fm x A) Γ /\ In (Fm x B) Γ
  | Box A => exists y, In (Rel x y) Γ /\ In (Fm y A) Γ
  | Dia A => forall y, In (Rel x y) Γ -> In (Fm y A) Γ
  end.

(** A path of length [n] is happy iff there is a path of length [m] with the
    same endpoints. *)
Definition happy_path (Γ : sequent) (m : nat) (x z : label) : Prop :=
  rpath (edge Γ) m x z.

Definition happy (X : axioms) (Γ : sequent) : Prop :=
  (forall x A, In (Fm x A) Γ -> happy_fm Γ x A) /\
  (forall m n x z, X m n -> In x (labels Γ) -> rpath (edge Γ) n x z -> happy_path Γ m x z).

(** ** Theorem 2.10 *)
Lemma modelof_rpath Γ k : forall x y : worlds Γ,
  rpath (acc (modelof Γ)) k x y <-> rpath (edge Γ) k (proj1_sig x) (proj1_sig y).
Proof.
  induction k as [|k IH]; intros x y; simpl.
  - split; [intros ->; auto|apply world_eq].
  - split.
    + intros (z & Hz & H). exists (proj1_sig z). split; auto. now apply IH.
    + intros (z & Hz & H).
      assert (Hl : memb z (labels Γ) = true) by (apply memb_spec; eapply edge_label_r; eauto).
      exists (exist _ z Hl). split; auto. now apply IH.
Qed.

Theorem happy_model X Γ : happy X Γ -> model_for X (modelof Γ).
Proof.
  intros (_ & H) m n Hmn x y Hp. apply modelof_rpath. apply modelof_rpath in Hp.
  eapply H; eauto. apply memb_spec, (proj2_sig x).
Qed.

Theorem happy_force X Γ : happy X Γ -> forall A (x : worlds Γ),
  In (Fm (proj1_sig x) A) Γ -> ~ force (modelof Γ) x A.
Proof.
  intros (H & _). induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA];
    intros x Hi; pose proof (H _ _ Hi) as HH; simpl in *; auto.
  - intros (H1 & H2). destruct HH as [HH|HH]; [apply (IHA x) in HH|apply (IHB x) in HH]; auto.
  - destruct HH as (H1 & H2). apply (IHA x) in H1. apply (IHB x) in H2. tauto.
  - destruct HH as (y & Hy & HA). intros HB.
    assert (Hl : memb y (labels Γ) = true) by (apply memb_spec; eapply edge_label_r; eauto).
    apply (IHA (exist _ y Hl) HA). apply HB, Hy.
  - intros (y & Hy & HA). apply (IHA y); auto.
Qed.

(** So a happy sequent that contains x:F yields a finite countermodel. *)
Theorem happy_countermodel X Γ x F :
  happy X Γ -> In (Fm x F) Γ -> countermodel X F.
Proof.
  intros H Hi. exists (modelof Γ). split; [apply modelof_finite|]. split; [apply happy_model; auto|].
  assert (Hl : memb x (labels Γ) = true) by (apply memb_spec, labels_spec; eauto 6).
  exists (exist _ x Hl). apply (happy_force X); auto.
Qed.

(** Provability and countermodels exclude each other. *)
Theorem prov_no_countermodel X F x : prov X [Fm x F] -> ~ countermodel X F.
Proof.
  intros HP (M & Hf & HM & w & Hw). pose proof (finite_model_decides M Hf) as Hd.
  apply (prov_sound _ _ HP M Hd HM (fun _ => w)).
  split; intros ? ? [E|[]]; try discriminate. injection E as; subst; auto.
Qed.

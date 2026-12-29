(** * Labelled sequents with additional atoms (loops)

    The sequents Γ⋆ of Definitions 3.15 and 7.3 are given by a set [V] of labels with
    formulas [f x], and by a relation [A] that says which atoms xRy are present.
    We show that such a sequent is happy if and only if all its demands are happy. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Soundness.
Import ListNotations.

Section Star.
Variable X : list (nat * nat).
Variable f : label -> fset.
Variable A : label -> label -> Prop.
Variable Ad : forall x y, dec (A x y).
Variable V : list label.

Definition gstar : sequent :=
  flat_map (fun x => fms x (f x)) V ++
  flat_map (fun x => flat_map (fun y => if Ad x y then [Rel x y] else []) V) V.

Lemma gstar_fm x B : In (Fm x B) gstar <-> In x V /\ In B (f x).
Proof.
  unfold gstar. rewrite in_app_iff, !in_flat_map. split.
  - intros [(y & Hy & H)|(y & Hy & H)].
    + unfold fms in H. apply in_map_iff in H. destruct H as (C & E & H).
      injection E as; subst. auto.
    + apply in_flat_map in H. destruct H as (z & Hz & H).
      destruct (Ad y z); [destruct H as [E|[]]; discriminate|destruct H].
  - intros (Hx & H). left. exists x. split; auto. now apply fms_In.
Qed.

Lemma gstar_rel x y : In (Rel x y) gstar <-> In x V /\ In y V /\ A x y.
Proof.
  unfold gstar. rewrite in_app_iff, !in_flat_map. split.
  - intros [(z & Hz & H)|(z & Hz & H)].
    + unfold fms in H. apply in_map_iff in H. destruct H as (q & E & _). discriminate.
    + apply in_flat_map in H. destruct H as (u & Hu & H).
      destruct (Ad z u) as [Ha|]; [|destruct H].
      destruct H as [E|[]]. injection E as; subst; auto.
  - intros (Hx & Hy & H). right. exists x; split; auto. apply in_flat_map. exists y; split; auto.
    destruct (Ad x y); [simpl; auto|contradiction].
Qed.

Lemma gstar_labels x : In x (labels gstar) -> In x V.
Proof.
  intros H. apply labels_spec in H. destruct H as [(y & H)|[(y & H)|(B & H)]].
  - apply gstar_rel in H; tauto.
  - apply gstar_rel in H; tauto.
  - apply gstar_fm in H; tauto.
Qed.

(** ⟨x, y_1, ..., y_n⟩ is a path. *)
Fixpoint gpath (x : label) (ys : list label) : Prop :=
  match ys with [] => True | y :: ys => In y V /\ A x y /\ gpath y ys end.

Fixpoint gpaths (n : nat) (x : label) : list (list label) :=
  match n with
  | 0 => [[]]
  | S n => flat_map (fun y => if Ad x y then map (cons y) (gpaths n y) else []) V
  end.

Lemma gpaths_spec n : forall x ys, In ys (gpaths n x) <-> length ys = n /\ gpath x ys.
Proof.
  induction n as [|n IH]; intros x ys; simpl.
  - split; [intros [<-|[]]; simpl; auto|]. intros (H & _). destruct ys; [auto|discriminate].
  - rewrite in_flat_map. split.
    + intros (y & Hy & H). destruct (Ad x y) as [Ha|]; [|contradiction].
      apply in_map_iff in H. destruct H as (zs & <- & H). apply IH in H. simpl. intuition.
    + intros (Hl & H). destruct ys as [|y ys]; [discriminate|]. simpl in H. destruct H as (Hy & Ha & H).
      exists y; split; auto. destruct (Ad x y); [|contradiction].
      apply in_map, IH. split; auto.
Qed.

Definition gfm_demand (x : label) (C : form) : list demand :=
  match C with Box B => [DF x B] | _ => [] end.

(** All demands (Definition 3.16) *)
Definition gdemands : list demand :=
  flat_map (fun x => flat_map (gfm_demand x) (f x)) V ++
  flat_map (fun q => flat_map (fun x => map (DP (fst q) (snd q) x) (gpaths (snd q) x)) V) X.

Definition gis_demand (δ : demand) : Prop :=
  match δ with
  | DF x B => In x V /\ In (Box B) (f x)
  | DP m n x ys => In (m, n) X /\ In x V /\ length ys = n /\ gpath x ys
  end.

Lemma gdemands_spec δ : In δ gdemands <-> gis_demand δ.
Proof.
  unfold gdemands. rewrite in_app_iff, !in_flat_map. split.
  - intros [(x & Hx & H)|((m & n) & Hmn & H)]; apply in_flat_map in H.
    + destruct H as (B & Hp & H). destruct B; simpl in H; try contradiction;
        destruct H as [<-|[]]; simpl; auto.
    + destruct H as (x & Hx & H). simpl in H. apply in_map_iff in H. destruct H as (ys & <- & H).
      apply gpaths_spec in H. simpl. tauto.
  - destruct δ as [x B|m n x ys]; simpl.
    + intros (Hx & H). left. exists x; split; auto. apply in_flat_map. exists (Box B). split; auto.
      simpl; auto.
    + intros (Hmn & Hx & Hl & H). right. exists (m, n); split; auto. apply in_flat_map.
      exists x; split; auto. simpl. apply in_map. now apply gpaths_spec.
Qed.

(** A demand is happy (Definition 2.9). *)
Definition gdhappy (δ : demand) : Prop :=
  match δ with
  | DF x B => exists y, In y V /\ A x y /\ In B (f y)
  | DP m n x ys => rpath (edge gstar) m x (last ys x)
  end.

Lemma gpath_last ys : forall x, In x V -> gpath x ys -> In (last ys x) V.
Proof.
  induction ys as [|y ys IH]; intros x Hx H; auto. rewrite last_cons. apply IH; apply H.
Qed.

Lemma gpath_rpath ys : forall x, In x V -> gpath x ys -> rpath (edge gstar) (length ys) x (last ys x).
Proof.
  induction ys as [|y ys IH]; intros x Hx H; [reflexivity|].
  destruct H as (Hy & Ha & H). rewrite last_cons. simpl. exists y. split; auto.
  apply gstar_rel; auto.
Qed.

Lemma rpath_gpath n : forall x z, rpath (edge gstar) n x z ->
  exists ys, length ys = n /\ gpath x ys /\ last ys x = z.
Proof.
  induction n as [|n IH]; intros x z H; simpl in H.
  - exists []; simpl; auto.
  - destruct H as (y & Hy & H). destruct (IH _ _ H) as (ys & Hl & Hs & Hz).
    apply gstar_rel in Hy. exists (y :: ys). rewrite last_cons. simpl. intuition.
Qed.

(** We only have to take care of the demands. *)
Hypothesis f_sat : forall x, In x V -> lsat (f x).
Hypothesis f_ne : forall x, In x V -> f x <> [].
Hypothesis A_coh : forall x y, In x V -> In y V -> A x y -> coh (f x) (f y).

Theorem gstar_happy : happy (of_list X) gstar <-> forall δ, In δ gdemands -> gdhappy δ.
Proof.
  split.
  - intros (H1 & H2) δ Hd. apply gdemands_spec in Hd. destruct δ as [x B|m n x ys]; simpl in *.
    + destruct Hd as (Hx & Hp).
      assert (Hi : In (Fm x (Box B)) gstar) by now apply gstar_fm.
      specialize (H1 _ _ Hi). simpl in H1. destruct H1 as (y & Hy & HA).
      apply gstar_rel in Hy; apply gstar_fm in HA; exists y; tauto.
    + destruct Hd as (Hmn & Hx & Hl & Hp). apply (H2 m n x); auto.
      * destruct (f x) as [|B l] eqn:E; [destruct (f_ne x Hx E)|].
        apply labels_spec. right; right. exists B. apply gstar_fm. rewrite E. simpl; auto.
      * rewrite <- Hl. apply gpath_rpath; auto.
  - intros H. split.
    + intros x B Hi. pose proof Hi as Hi'. apply gstar_fm in Hi'. destruct Hi' as (Hx & Hp).
      destruct (f_sat x Hx _ Hp) as (Hs1 & Hs2).
      assert (Hf : forall C, In C (f x) -> In (Fm x C) gstar)
        by (intros; now apply gstar_fm).
      destruct B as [a|a|B C|B C|B|B]; simpl in *; auto; try (intuition auto; fail).
      * intros Ha. apply gstar_fm in Ha. tauto.
      * intros Ha. apply gstar_fm in Ha. tauto.
      * destruct (H (DF x B)) as (y & Hy & Ha & HA); [now apply gdemands_spec|].
        exists y. rewrite gstar_rel, gstar_fm. auto.
      * intros y Hy. apply gstar_rel in Hy. destruct Hy as (_ & Hy & Ha).
        apply gstar_fm. split; auto. apply (A_coh x y Hx Hy Ha _ Hp).
    + intros m n x z Hmn Hx Hp. apply gstar_labels in Hx.
      apply rpath_gpath in Hp. destruct Hp as (ys & Hl & Hs & <-).
      apply (H (DP m n x ys)). apply gdemands_spec. simpl. auto.
Qed.

(** Decidability *)
Definition grpath_dec (Γ : sequent) k : forall x y, dec (rpath (edge Γ) k x y).
Proof.
  induction k as [|k IH]; intros x y; simpl.
  - apply label_eq_dec.
  - destruct (list_exists_dec (fun z => In (Rel x z) Γ /\ rpath (edge Γ) k z y)
      (fun z => and_dec (in_dec item_eq_dec (Rel x z) Γ) (IH z y)) (labels Γ)) as [(z & _ & H)|H].
    + left. exists z. exact H.
    + right. intros (z & Hz & Hp). apply (H z); [apply labels_spec; eauto|auto].
Defined.

Definition gdhappy_dec δ : dec (gdhappy δ).
Proof.
  destruct δ as [x B|m n x ys]; simpl; [|apply grpath_dec].
  apply existsb_dec. intros y. apply and_dec; [apply Ad|apply mem_dec].
Defined.

End Star.

(** * The case m = 0 < n (Remark 2.3 of the paper) *)
From Stdlib Require Import List Arith Lia Bool Eqdep_dec PeanoNat.
From PseudoK Require Import Syntax Labelled Models Trees Premises Kruskal Dense Sets.
Import ListNotations.

(** Truth in all models where forcing is decidable.  If we assume excluded middle, then
    this is the same as [kvalid]. *)
Definition dvalid (X : axioms) (F : form) : Prop :=
  forall M, decides M -> model_for X M -> forall w, force M w F.

(** ** Paths as functions *)
Lemma rpath_fun {W} (R : W -> W -> Prop) k : forall x y, rpath R k x y ->
  exists f : nat -> W, f 0 = x /\ f k = y /\ forall i, i < k -> R (f i) (f (S i)).
Proof.
  induction k as [|k IH]; intros x y H; simpl in H.
  - subst. exists (fun _ => y). split; auto. split; auto. lia.
  - destruct H as (z & Hz & H). destruct (IH _ _ H) as (f & H1 & H2 & H3).
    exists (fun i => match i with 0 => x | S i => f i end). split; auto. split; auto.
    intros [|i] Hi; [congruence|]. apply H3. lia.
Qed.

Lemma fun_rpath {W} (R : W -> W -> Prop) (f : nat -> W) k : forall i,
  (forall j, i <= j < i + k -> R (f j) (f (S j))) -> rpath R k (f i) (f (i + k)).
Proof.
  induction k as [|k IH]; intros i H; simpl; [now rewrite Nat.add_0_r|].
  exists (f (S i)). split; [apply H; lia|]. replace (i + S k) with (S i + k) by lia.
  apply IH. intros j Hj. apply H. lia.
Qed.

(** ** The cycle of length [n] with a valuation *)
Section Cycle.
Variable n : nat.
Hypothesis Hn : 1 <= n.

Definition cworld : Type := { i : nat | (i <? n) = true }.
Definition cyc (i : nat) : nat := if S i =? n then 0 else S i.

Definition cycle (V : nat -> nat -> bool) : model :=
  {| world := cworld;
     acc := fun x y => proj1_sig y = cyc (proj1_sig x);
     val := fun x a => V (proj1_sig x) a = true |}.

Lemma cyc_lt i : cyc i < n \/ n <= S i.
Proof. unfold cyc. destruct (S i =? n) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; lia. Qed.

Lemma cyc_ok i : (i <? n) = true -> (cyc i <? n) = true.
Proof.
  rewrite !Nat.ltb_lt. unfold cyc. destruct (S i =? n) eqn:E;
    [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; lia.
Qed.

Lemma cworld_eq (x y : cworld) : proj1_sig x = proj1_sig y -> x = y.
Proof.
  destruct x as (x & Hx), y as (y & Hy); simpl. intros ->. f_equal. apply UIP_dec, bool_dec.
Qed.

(** After [k] steps from [i], we are at (i + k) modulo n. *)
Lemma cycle_path V k : forall x y, rpath (acc (cycle V)) k x y ->
  proj1_sig y = (proj1_sig x + k) mod n.
Proof.
  induction k as [|k IH]; intros x y H.
  - simpl in H. subst y. destruct x as (i & Hi); simpl. apply Nat.ltb_lt in Hi.
    rewrite Nat.add_0_r, Nat.mod_small; auto.
  - destruct H as (z & Hz & H). apply IH in H. rewrite H. simpl in Hz. rewrite Hz.
    destruct x as (i & Hi). simpl. unfold cyc. destruct (S i =? n) eqn:E.
    + apply Nat.eqb_eq in E. replace (i + S k) with (k + 1 * n) by lia.
      now rewrite Nat.Div0.mod_add.
    + f_equal. lia.
Qed.

Lemma cycle_model V : model_for (single 0 n) (cycle V).
Proof.
  intros m k (-> & ->) x y H. apply cycle_path in H. simpl. apply cworld_eq. rewrite H.
  replace (proj1_sig x + n) with (proj1_sig x + 1 * n) by lia. rewrite Nat.Div0.mod_add, Nat.mod_small; auto.
  destruct x as (i & Hi); simpl. now apply Nat.ltb_lt.
Qed.

Lemma cworld_finite : finite cworld.
Proof.
  assert (H : forall k, k <= n -> exists l : list cworld, forall x : cworld, proj1_sig x < k -> In x l).
  { induction k as [|k IH]; intros Hk; [exists []; lia|].
    destruct IH as (l & Hl); [lia|]. assert (Hk' : (k <? n) = true) by (apply Nat.ltb_lt; lia).
    exists (exist _ k Hk' :: l). intros x Hx. destruct (Nat.eq_dec (proj1_sig x) k) as [E|E].
    - left. apply cworld_eq. auto.
    - right. apply Hl. lia. }
  destruct (H n (le_n _)) as (l & Hl). exists l. intros (x & Hx). apply Hl. simpl. now apply Nat.ltb_lt.
Qed.

Lemma cycle_finite V : finite_model (cycle V).
Proof.
  split; [apply cworld_finite|split]; simpl; intros.
  - destruct (Nat.eq_dec (proj1_sig y) (cyc (proj1_sig x))); auto.
  - destruct (V (proj1_sig x) a); auto.
Qed.

(** Forcing in a cycle can be computed. *)
Fixpoint ceval (V : nat -> nat -> bool) (i : nat) (A : form) : bool :=
  match A with
  | Atom a => V i a
  | NAtom a => negb (V i a)
  | And A B => ceval V i A && ceval V i B
  | Or A B => ceval V i A || ceval V i B
  | Box A => ceval V (cyc i) A
  | Dia A => ceval V (cyc i) A
  end.

Lemma ceval_spec V A : forall x : cworld, force (cycle V) x A <-> ceval V (proj1_sig x) A = true.
Proof.
  induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros x; simpl.
  - tauto.
  - rewrite negb_true_iff, <- not_true_iff_false. tauto.
  - rewrite IHA, IHB, andb_true_iff. tauto.
  - rewrite IHA, IHB, orb_true_iff. tauto.
  - split.
    + intros H. apply (IHA (exist _ (cyc (proj1_sig x)) (cyc_ok _ (proj2_sig x)))). apply H. reflexivity.
    + intros H y Hy. apply IHA. now rewrite Hy.
  - split.
    + intros (y & Hy & H). apply IHA in H. now rewrite Hy in H.
    + intros H. exists (exist _ (cyc (proj1_sig x)) (cyc_ok _ (proj2_sig x))). split; [reflexivity|]. now apply IHA.
Qed.

(** Only the atoms of the formula matter. *)
Fixpoint atoms (A : form) : list nat :=
  match A with
  | Atom a | NAtom a => [a]
  | And A B | Or A B => atoms A ++ atoms B
  | Box A | Dia A => atoms A
  end.

Lemma ceval_ext V V' A : (forall i a, i < n -> In a (atoms A) -> V i a = V' i a) ->
  forall i, (i <? n) = true -> ceval V i A = ceval V' i A.
Proof.
  induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros H i Hi; simpl in *; auto;
    try (apply H; auto; now apply Nat.ltb_lt);
    try (rewrite H; auto; now apply Nat.ltb_lt);
    try (rewrite IHA, IHB; auto; intros; apply H; auto; apply in_app_iff; auto);
    try (apply IHA; auto using cyc_ok).
Qed.

(** A valuation from a finite set of pairs *)
Definition pair_dec (p q : nat * nat) : {p = q} + {p <> q}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition vof (l : list (nat * nat)) (i a : nat) : bool :=
  if in_dec pair_dec (i, a) l then true else false.
Definition vals (F : form) : list (list (nat * nat)) := sublists (list_prod (seq 0 n) (atoms F)).

Lemma vals_complete F V : exists l, In l (vals F) /\ forall i, i < n -> ceval V i F = ceval (vof l) i F.
Proof.
  exists (filter (fun p => V (fst p) (snd p)) (list_prod (seq 0 n) (atoms F))).
  split; [apply filter_sublists|]. intros i Hi. apply ceval_ext; [|now apply Nat.ltb_lt].
  intros j a Hj Ha. unfold vof.
  destruct (in_dec pair_dec (j, a) _) as [H|H]; rewrite filter_In in H; simpl in H.
  - apply H.
  - destruct (V j a) eqn:E; auto. exfalso. apply H. split; auto. apply in_prod; auto. apply in_seq. lia.
Qed.

(** Decide if [F] is true in all cycles of length [n]. *)
Definition cycles_true (F : form) : Prop := forall V i, i < n -> ceval V i F = true.

Definition cycles_dec F : {cycles_true F} + {exists V i, i < n /\ ceval V i F = false}.
Proof.
  destruct (list_exists_dec (fun l => exists i, In i (seq 0 n) /\ ceval (vof l) i F = false)
    (fun l => existsb_dec _ (fun i => bool_dec _ _) (seq 0 n)) (vals F)) as [(l & _ & H)|H].
  - right. exists (vof l). destruct H as (i & Hi & H). apply in_seq in Hi. exists i. split; [lia|auto].
  - left. intros V i Hi. destruct (vals_complete F V) as (l & Hl & E). rewrite E; auto.
    destruct (ceval (vof l) i F) eqn:E'; auto. exfalso. apply (H l Hl). exists i. split; auto. apply in_seq. lia.
Defined.

(** In a K^0_n-model, the part above a world with a path of length [n] looks like the cycle. *)
Lemma cycle_bisim M (f : nat -> world M) (V : nat -> nat -> bool) :
  model_for (single 0 n) M -> (forall i, i < n -> acc M (f i) (f (S i))) ->
  (forall i a, i < n -> (V i a = true <-> val M (f i) a)) ->
  forall A i, i < n -> (force M (f i) A <-> ceval V i A = true).
Proof.
  intros HM Hf HV.
  assert (H0 : f n = f 0).
  { symmetry. apply (HM 0 n (conj eq_refl eq_refl)). change (f n) with (f (0 + n)). apply fun_rpath.
    intros j Hj. apply Hf. lia. }
  assert (Hc : forall i, i < n -> f (S i) = f (cyc i)).
  { intros i Hi. unfold cyc. destruct (S i =? n) eqn:E; auto. apply Nat.eqb_eq in E. now rewrite E. }
  assert (Hcl : forall i, i < n -> cyc i < n).
  { intros i Hi. apply Nat.ltb_lt, cyc_ok, Nat.ltb_lt, Hi. }
  (* the successors are unique *)
  assert (Hu : forall i y, i < n -> acc M (f i) y -> y = f (cyc i)).
  { intros i y Hi Hy. rewrite <- Hc; auto. symmetry. apply (HM 0 n (conj eq_refl eq_refl)).
    replace n with ((n - S i) + (i + 1)) by lia. apply rpath_app with (f n).
    - replace (f n) with (f (S i + (n - S i))) by (f_equal; lia). apply fun_rpath. intros j Hj. apply Hf. lia.
    - rewrite H0. apply rpath_app with (f i).
      + change (f i) with (f (0 + i)). apply fun_rpath. intros j Hj. apply Hf. lia.
      + simpl. exists y; auto. }
  induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros i Hi; simpl.
  - symmetry. auto.
  - rewrite negb_true_iff, <- not_true_iff_false. rewrite HV; auto. tauto.
  - rewrite IHA, IHB, andb_true_iff; tauto.
  - rewrite IHA, IHB, orb_true_iff; tauto.
  - rewrite <- IHA; auto. split.
    + intros H. rewrite <- Hc; auto.
    + intros H y Hy. now rewrite (Hu i y Hi Hy).
  - rewrite <- IHA; auto. split.
    + intros (y & Hy & H). now rewrite <- (Hu i y Hi Hy).
    + intros H. exists (f (cyc i)). split; auto. rewrite <- Hc; auto.
Qed.
End Cycle.

(** ** Worlds without a path of length n *)

Lemma rpath_prefix {W} (R : W -> W -> Prop) k n x y : n <= k -> rpath R k x y -> exists z, rpath R n x z.
Proof.
  intros H Hp. replace k with (n + (k - n)) in Hp by lia. apply rpath_split in Hp.
  destruct Hp as (z & Hz & _). eauto.
Qed.

(** No path of length [n] starts at the world [x]. *)
Definition short (n : nat) (M : model) (x : world M) : Prop := forall y, ~ rpath (acc M) n x y.

(** This can be expressed by a formula: ♢^n (a ∨ ā) is true at r iff a path of length n starts
    at r. *)
Definition some_path (n a : nat) : form := dian n (Atom a ∨ NAtom a).

Lemma some_path_force n a M x : decides M -> (force M x (some_path n a) <-> exists y, rpath (acc M) n x y).
Proof.
  intros Hd. unfold some_path. rewrite force_dian. split.
  - intros (y & Hy & _). eauto.
  - intros (y & Hy). exists y. split; auto. simpl. exact (Hd y (Atom a)).
Qed.

Lemma short_dec n M x : decides M -> short n M x \/ exists y, rpath (acc M) n x y.
Proof.
  intros Hd. destruct (Hd x (some_path n 0)) as [H|H]; rewrite some_path_force in H; auto.
  left. intros y Hy. eauto.
Qed.

(** We remove all edges from the worlds where a path of length [n] starts. *)
Definition restrict (n : nat) (M : model) : model :=
  {| world := world M; acc := fun x y => short n M x /\ acc M x y; val := val M |}.

Lemma short_succ n M x y : short n M x -> acc M x y -> short n M y.
Proof.
  intros H Hy z Hz.
  destruct (rpath_prefix (acc M) (S n) n x z) as (u & Hu); [lia|simpl; eauto|]. exact (H u Hu).
Qed.

Lemma restrict_force n M A : forall x, short n M x ->
  (force (restrict n M) x A <-> force M x A).
Proof.
  induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros x Hx; simpl; try tauto;
    try (rewrite IHA, IHB; auto; tauto).
  - split; intros H y Hy.
    + apply IHA; [eapply short_succ; eauto|auto].
    + apply IHA; [eapply short_succ; eauto; tauto|apply H; tauto].
  - split; intros (y & Hy & H); exists y; (split; [tauto|]);
      (apply IHA; [eapply short_succ; eauto; tauto|auto]).
Qed.

Lemma restrict_model n M : 1 <= n -> model_for (single 0 n) (restrict n M).
Proof.
  intros Hn m k (-> & ->) x y Hp. exfalso.
  assert (Hp' : rpath (acc M) n x y) by (eapply rpath_mono; [|exact Hp]; simpl; tauto).
  destruct n as [|n]; [lia|]. destruct Hp as (z & (Hx & _) & _). exact (Hx y Hp').
Qed.

Lemma short_dec' n M x : decides M -> short n M x \/ ~ short n M x.
Proof. intros Hd. destruct (short_dec n M x Hd) as [H|(y & Hy)]; auto. right. intros H. exact (H y Hy). Qed.

Lemma restrict_finite n M : finite_model M -> finite_model (restrict n M).
Proof.
  intros H. pose proof (finite_model_decides M H) as Hd. destruct H as (H1 & H2 & H3).
  split; [exact H1|split; [|exact H3]]. simpl. intros x y.
  destruct (short_dec' n M x Hd), (H2 x y); tauto.
Qed.

(** ** Remark 2.3 *)

Lemma decides_stable M w F : decides M -> ~ ~ force M w F -> force M w F.
Proof. intros H HN. destruct (H w F); tauto. Qed.

(** If F is true in the cycles of length [n], and ♢^n (a ∨ ā) ∨ F is valid in K, then F
    is true in all K^0_n-models. *)
Lemma zero_valid n b F : 1 <= n -> cycles_true n F -> dvalid (of_list []) (Or (some_path n b) F) ->
  dvalid (single 0 n) F.
Proof.
  intros Hn Hc Hk M Hd HM w. assert (HM0 : model_for (of_list []) M) by (intros ? ? []).
  destruct (Hk M Hd HM0 w) as [Hb|Hb]; [|exact Hb].
  - apply some_path_force in Hb; auto. destruct Hb as (v & Hp).
    destruct (rpath_fun _ _ _ _ Hp) as (f & <- & H2 & H3).
    (* the valuation of the cycle, for the atoms of F *)
    assert (HV : exists V : nat -> nat -> bool, forall i a, In i (seq 0 n) -> In a (atoms F) ->
              (V i a = true <-> val M (f i) a)).
    { generalize (atoms F) as As, (seq 0 n) as Is. intros As Is. clear b Hk.
      assert (H : exists l, forall i a, In i Is -> In a As -> (In (i, a) l <-> val M (f i) a)).
      { assert (H : forall L : list (nat * nat), exists l, forall p, In p L ->
                  (In p l <-> val M (f (fst p)) (snd p))).
        { induction L as [|(i, a) L (l & Hl)]; [exists []; intros p []|].
          destruct (Hd (f i) (Atom a)) as [HA|HA]; simpl in HA.
          - exists ((i, a) :: l). intros p [<-|Hp']; simpl; [tauto|].
            destruct (pair_dec (i, a) p) as [<-|Hne]; simpl; [tauto|]. rewrite <- Hl; auto. tauto.
          - exists (filter (fun p => if pair_dec p (i, a) then false else true) l).
            intros p Hp'. rewrite filter_In. destruct (pair_dec p (i, a)) as [->|Hne]; simpl.
            + split; [intros (_ & E); discriminate|tauto].
            + destruct Hp' as [<-|Hp']; [congruence|]. rewrite <- Hl; auto. tauto. }
        destruct (H (list_prod Is As)) as (l & Hl). exists l. intros i a Hi Ha.
        apply (Hl (i, a)). now apply in_prod. }
      destruct H as (l & Hl). exists (vof l). intros i a Hi Ha. rewrite <- Hl; auto. unfold vof.
      destruct (in_dec pair_dec (i, a) l); split; auto; discriminate. }
    destruct HV as (V & HV).
    pose (M' := {| world := world M; acc := acc M;
                   val := fun x a => if in_dec Nat.eq_dec a (atoms F) then val M x a else False |}).
    assert (HM' : forall A, incl (atoms A) (atoms F) -> forall x, force M' x A <-> force M x A).
    { induction A as [a|a|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; intros HA x; simpl in *; try tauto;
        try (rewrite IHA, IHB; [tauto| |]; intros i Hi; apply HA, in_app_iff; auto).
      - destruct (in_dec Nat.eq_dec a (atoms F)) as [Ha|Ha]; [tauto|]. exfalso; apply Ha, HA; simpl; auto.
      - destruct (in_dec Nat.eq_dec a (atoms F)) as [Ha|Ha]; [tauto|]. exfalso; apply Ha, HA; simpl; auto.
      - split; intros H y Hy; apply IHA; auto.
      - split; intros (y & Hy & H); exists y; (split; [auto|apply IHA; auto]). }
    apply HM'; [apply incl_refl|].
    apply (cycle_bisim n Hn M' f (fun i a => if in_dec Nat.eq_dec a (atoms F) then V i a else false)); auto; try lia.
    + intros i a Hi. simpl. destruct (in_dec Nat.eq_dec a (atoms F)) as [Ha|Ha]; [|split; [discriminate|tauto]].
      apply HV; auto. apply in_seq. lia.
Qed.

Lemma cycle_countermodel n F V i : 1 <= n -> i < n -> ceval n V i F = false -> countermodel (single 0 n) F.
Proof.
  intros Hn Hi HF. assert (Hi' : (i <? n) = true) by now apply Nat.ltb_lt.
  exists (cycle n V). split; [now apply cycle_finite|]. split; [now apply cycle_model|].
  exists (exist _ i Hi'). rewrite ceval_spec; auto. simpl. rewrite HF. discriminate.
Qed.

Lemma short_countermodel n a F : 1 <= n -> countermodel (of_list []) (some_path n a ∨ F) ->
  countermodel (single 0 n) F.
Proof.
  intros Hn (M & Hf & _ & w & Hw). pose proof (finite_model_decides M Hf) as Hd.
  assert (Hb : short n M w).
  { intros y Hy. apply Hw. left. apply some_path_force; eauto. }
  exists (restrict n M). split; [now apply restrict_finite|]. split; [now apply restrict_model|].
  exists w. rewrite restrict_force; auto. intros HF. apply Hw. right. exact HF.
Qed.

Lemma valid_no_countermodel X F : dvalid X F -> ~ countermodel X F.
Proof. intros H (M & Hf & HM & w & Hw). apply Hw, H; auto. now apply finite_model_decides. Qed.

(** F is true at r in all K^0_n-models in which no path of length n starts at r, if and only if
    ♢^n (a ∨ ā) ∨ F is a theorem of K. *)
Theorem no_path n a F : 1 <= n ->
  ((forall M, decides M -> model_for (single 0 n) M -> forall r, short n M r -> force M r F) <->
   dvalid (of_list []) (some_path n a ∨ F)).
Proof.
  intros Hn. split.
  - intros H M Hd _ w. destruct (short_dec n M w Hd) as [Hb|Hb]; [right|left; now apply some_path_force].
    assert (H' : force (restrict n M) w F).
    { apply H; [|now apply restrict_model|].
      - clear - Hd.
        (* forcing is still decidable *)
        intros x A. destruct (short_dec' n M x Hd) as [Hx|Hx].
        + rewrite restrict_force; auto.
        + induction A as [b|b|A IHA B IHB|A IHA B IHB|A IHA|A IHA]; simpl;
            try (left; intros y (Hy & _); contradiction); try tauto.
          * apply (Hd x (Atom b)).
          * destruct (Hd x (Atom b)) as [Hb|Hb]; simpl in Hb; tauto.
          * right. intros (y & (Hy & _) & _). contradiction.
      - intros y Hy. assert (Hy' : rpath (acc M) n w y) by (eapply rpath_mono; [|exact Hy]; simpl; tauto). exact (Hb y Hy'). }
    now apply restrict_force in H'.
  - intros H M Hd HM r Hr. assert (HM0 : model_for (of_list []) M) by (intros ? ? []).
    destruct (H M Hd HM0 r) as [Hp|Hp]; [|exact Hp]. exfalso.
    apply some_path_force in Hp; auto. destruct Hp as (y & Hy). exact (Hr y Hy).
Qed.

(** F is a theorem of K^0_n iff it is true in all models that consist of one cycle of
    length n, and ♢^n (a ∨ ā) ∨ F is a theorem of K. *)
Theorem zero n a F : 1 <= n ->
  (dvalid (single 0 n) F <-> cycles_true n F /\ dvalid (of_list []) (some_path n a ∨ F)).
Proof.
  intros Hn. split; [|intros (H1 & H2); now apply (zero_valid n a)]. intros H.
  pose proof (valid_no_countermodel _ _ H) as HN. split.
  - intros V i Hi. destruct (ceval n V i F) eqn:E; auto. exfalso. apply HN. eapply cycle_countermodel; eauto.
  - apply no_path; auto.
Qed.

Lemma no_axiom m n : In (m, n) (@nil (nat * nat)) -> n < m.
Proof. intros []. Qed.

(** Hence we also have a decision procedure for m = 0. *)
Theorem decide_zero n F : 1 <= n -> {dvalid (single 0 n) F} + {countermodel (single 0 n) F}.
Proof.
  intros Hn. destruct (cycles_dec n Hn F) as [Hc|Hc].
  - destruct (setdense [] no_axiom (Or (some_path n 0) F)) as [Hp|Hk].
    + left. apply (zero_valid n 0); auto. intros M Hd HM w. apply decides_stable; auto. intros HN.
      apply (prov_sound _ _ Hp M Hd HM (fun _ => w)).
      split; intros ? ? [E|[]]; try discriminate. injection E as; subst; auto.
    + right. now apply (short_countermodel n 0).
  - right. destruct Hc as (V & i & Hi & E). eapply cycle_countermodel; eauto.
Defined.

(** ** All logics with one axiom ♢^m Ā ∨ □^n A, for arbitrary m and n *)
Theorem decide_one m n F : {dvalid (single m n) F} + {countermodel (single m n) F}.
Proof.
  destruct (Nat.eq_dec m 0) as [->|Hm].
  - destruct (Nat.eq_dec n 0) as [->|Hn].
    + destruct (setdense [] no_axiom F) as [Hp|Hk]; [left|right].
      * intros M Hd _ w. apply decides_stable; auto. intros HN.
        apply (prov_sound _ _ Hp M Hd) with (f := fun _ => w); [intros ? ? []|].
        split; intros ? ? [E|[]]; try discriminate. injection E as; subst; auto.
      * eapply countermodel_frames; [|exact Hk]. intros W R _ m n (-> & ->) x y H. exact H.
    + apply decide_zero. lia.
  - destruct (decide_single m n) with (F := F) as [Hp|Hk]; [lia| |auto]. left.
    intros M Hd HM w. apply decides_stable; auto. intros HN.
    apply (prov_sound _ _ Hp M Hd HM (fun _ => w)).
    split; intros ? ? [E|[]]; try discriminate. injection E as; subst; auto.
Defined.

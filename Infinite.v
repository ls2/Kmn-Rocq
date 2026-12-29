(** * Infinite sets of axioms (Proposition 8.5 of the paper)

    An arbitrary set of axioms is a predicate, and nothing can be computed from it.  So here
    we need excluded middle.  It is a hypothesis of the theorem, and not an axiom. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
From PseudoK Require Import Syntax Sets.
Import ListNotations.

Definition excluded_middle : Prop := forall P : Prop, P \/ ~ P.

Section Infinite.
Hypothesis EM : excluded_middle.

(** ** Dickson's Lemma for pairs of numbers, together with a remainder modulo [e] *)
Section Basis.
Variable T : Type.
Variables f g h : T -> nat.

Definition below (q p : T) : Prop := f q <= f p /\ g q <= g p /\ h q = h p.
Definition basis (P : T -> Prop) : Prop :=
  exists l, (forall q, In q l -> P q) /\ forall p, P p -> exists q, In q l /\ below q p.

Lemma basis_union k (Ps : nat -> T -> Prop) : (forall i, i < k -> basis (Ps i)) ->
  basis (fun p => exists i, i < k /\ Ps i p).
Proof.
  induction k as [|k IH]; intros H.
  - exists []. split; [intros q []|]. intros p (i & Hi & _). lia.
  - destruct IH as (l & H1 & H2); [intros; apply H; lia|]. destruct (H k) as (l' & H1' & H2'); [lia|].
    exists (l' ++ l). split.
    + intros q Hq. apply in_app_iff in Hq. destruct Hq as [Hq|Hq]; [exists k; auto|].
      destruct (H1 q Hq) as (i & Hi & HP). exists i. auto.
    + intros p (i & Hi & HP). destruct (Nat.eq_dec i k) as [->|Hn].
      * destruct (H2' p HP) as (q & Hq & Hb). exists q. rewrite in_app_iff. auto.
      * destruct (H2 p) as (q & Hq & Hb); [exists i; split; [lia|auto]|]. exists q. rewrite in_app_iff. auto.
Qed.

Lemma basis_ext P Q : (forall p, P p <-> Q p) -> basis P -> basis Q.
Proof.
  intros H (l & H1 & H2). exists l. split; [intros q Hq; apply H; auto|]. intros p Hp. apply H2, H, Hp.
Qed.

(** One of the numbers and the remainder are fixed. *)
Lemma basis_min (k : T -> nat) (P : T -> Prop) : (exists p, P p) -> exists p, P p /\ forall q, P q -> k p <= k q.
Proof.
  intros (p & Hp). remember (k p) as n eqn:E. revert p Hp E.
  induction n as [n IH] using lt_wf_ind. intros p Hp ->.
  destruct (EM (exists q, P q /\ k q < k p)) as [(q & Hq & Hl)|H]; [eapply IH; eauto|].
  exists p. split; auto. intros q Hq. destruct (Nat.le_gt_cases (k p) (k q)); auto. exfalso. eauto.
Qed.

Lemma basis_line P (a c : nat) : (forall p, P p -> f p = a /\ h p = c) \/ (forall p, P p -> g p = a /\ h p = c) ->
  basis P.
Proof.
  intros H. destruct (EM (exists p, P p)) as [Hp|Hp].
  - destruct H as [H|H].
    + destruct (basis_min g P Hp) as (p & Hp' & Hm). exists [p]. split; [intros q [<-|[]]; auto|].
      intros q Hq. exists p. split; [simpl; auto|]. destruct (H p Hp'), (H q Hq). pose proof (Hm q Hq).
      unfold below. lia.
    + destruct (basis_min f P Hp) as (p & Hp' & Hm). exists [p]. split; [intros q [<-|[]]; auto|].
      intros q Hq. exists p. split; [simpl; auto|]. destruct (H p Hp'), (H q Hq). pose proof (Hm q Hq).
      unfold below. lia.
  - exists []. split; [intros q []|]. intros p H'. exfalso; eauto.
Qed.

Lemma basis_plane P (c : nat) : (forall p, P p -> h p = c) -> basis P.
Proof.
  intros H. destruct (EM (exists p, P p)) as [(p0 & H0)|Hp].
  - destruct (basis_union (f p0) (fun i p => P p /\ f p = i)) as (l1 & L1 & L2).
    { intros i _. apply (basis_line _ i c). left. intros p (Hp & E). auto. }
    destruct (basis_union (g p0) (fun i p => P p /\ g p = i)) as (l2 & M1 & M2).
    { intros i _. apply (basis_line _ i c). right. intros p (Hp & E). auto. }
    exists (p0 :: l1 ++ l2). split.
    + intros q [<-|Hq]; auto. apply in_app_iff in Hq.
      destruct Hq as [Hq|Hq]; [destruct (L1 q Hq) as (? & _ & ? & _)|destruct (M1 q Hq) as (? & _ & ? & _)]; auto.
    + intros p Hp. destruct (Nat.lt_ge_cases (f p) (f p0)) as [Hf|Hf]; [|destruct (Nat.lt_ge_cases (g p) (g p0)) as [Hg|Hg]].
      * destruct (L2 p) as (q & Hq & Hb); [eauto|]. exists q. simpl. rewrite in_app_iff. auto.
      * destruct (M2 p) as (q & Hq & Hb); [eauto|]. exists q. simpl. rewrite in_app_iff. auto.
      * exists p0. split; [simpl; auto|]. unfold below. rewrite (H p Hp), (H p0 H0). auto.
  - exists []. split; [intros q []|]. intros p H'. exfalso; eauto.
Qed.

Lemma dickson P (e : nat) : (forall p, P p -> h p < e) -> basis P.
Proof.
  intros H. apply (basis_ext (fun p => exists c, c < e /\ (P p /\ h p = c))).
  - intros p. split; [intros (c & _ & HP & _); auto|]. intros HP. exists (h p). auto.
  - apply basis_union. intros c _. apply (basis_plane _ c). intros p (_ & E). auto.
Qed.
End Basis.

(** ** Making paths longer and shorter *)
Section Paths.
Context {W : Type} (R : W -> W -> Prop).

Lemma replace_path m n j x y : (forall x y, rpath R n x y -> rpath R m x y) ->
  rpath R (n + j) x y -> rpath R (m + j) x y.
Proof. intros H Hp. apply rpath_split in Hp. destruct Hp as (z & H1 & H2). eapply rpath_app; eauto. Qed.

(** An axiom with n <= m can be used [i] times for every path of length at least n. *)
Lemma longer m n i : n <= m -> (forall x y, rpath R n x y -> rpath R m x y) ->
  forall l x y, n <= l -> rpath R l x y -> rpath R (l + i * (m - n)) x y.
Proof.
  intros Hl H. induction i as [|i IH]; intros l x y Hnl Hp; simpl; [now rewrite Nat.add_0_r|].
  replace (l + (m - n + i * (m - n))) with (m + (l - n) + i * (m - n)) by lia. apply IH; [lia|].
  apply (replace_path m n (l - n)); auto. now replace (n + (l - n)) with l by lia.
Qed.

(** With an axiom (a,b) where a < b, paths can be made shorter by multiples of b - a. *)
Lemma shorter a b i : a < b -> (forall x y, rpath R b x y -> rpath R a x y) ->
  forall l x y, a <= l -> rpath R (l + i * (b - a)) x y -> rpath R l x y.
Proof.
  intros Hl H. induction i as [|i IH]; intros l x y Ha Hp; simpl in Hp; [now rewrite Nat.add_0_r in Hp|].
  apply IH; auto. replace (l + i * (b - a)) with (a + (l - a + i * (b - a))) by lia.
  apply (replace_path a b); auto.
  now replace (b + (l - a + i * (b - a))) with (l + (b - a + i * (b - a))) by lia.
Qed.
End Paths.

Lemma mod_eq_add a c e : 0 < e -> c <= a -> a mod e = c mod e -> exists i, a = c + i * e.
Proof.
  intros He Hc H. exists (a / e - c / e).
  pose proof (Nat.div_mod_eq a e) as E1. pose proof (Nat.div_mod_eq c e) as E2.
  assert (c / e <= a / e) by (apply Nat.Div0.div_le_mono; auto).
  rewrite Nat.mul_sub_distr_r. nia.
Qed.

(** ** Pseudo-dense axioms

    As in the paper, we take an axiom (m0,n0) with the smallest possible n0, and the remainders
    modulo m0 - n0. *)
Lemma dense_finite (X : axioms) : (forall m n, X m n -> n < m) ->
  exists l, (forall m n, In (m, n) l -> X m n) /\ frames_incl (of_list l) X.
Proof.
  intros Hd. destruct (EM (exists p : nat * nat, X (fst p) (snd p))) as [Hp|Hp].
  - destruct (basis_min _ snd _ Hp) as ((m0 & n0) & H0 & Hmin). simpl in *.
    pose proof (Hd _ _ H0) as Hl0. set (e := m0 - n0).
    destruct (dickson (nat * nat) snd (fun p => fst p - snd p) (fun p => (fst p - snd p) mod e)
                (fun p => X (fst p) (snd p)) e) as (l & L1 & L2).
    { intros p _. apply Nat.mod_upper_bound. unfold e. lia. }
    exists ((m0, n0) :: l). split.
    + intros m n [E|H]; [injection E as <- <-; auto|exact (L1 _ H)].
    + intros W R HR m n Hmn x y Hp'. destruct (L2 (m, n) Hmn) as ((m1 & n1) & Hq & Hb1 & Hb2 & Hb3).
      simpl in *. pose proof (L1 _ Hq) as H1. simpl in H1. pose proof (Hd _ _ H1). pose proof (Hd _ _ Hmn).
      pose proof (Hmin (m, n) Hmn) as Hn0. simpl in Hn0.
      destruct (mod_eq_add (m - n) (m1 - n1) e) as (i & Hi); [unfold e; lia|lia|auto|].
      replace m with (m1 + (n - n1) + i * (m0 - n0)) by (fold e; lia).
      apply longer; [lia| |lia|].
      * apply (HR m0 n0). left. auto.
      * apply (replace_path R m1 n1 (n - n1)); [apply (HR m1 n1); right; auto|].
        now replace (n1 + (n - n1)) with n by lia.
  - exists []. split; [intros m n []|]. intros W R _ m n Hmn. exfalso. apply Hp. exists (m, n). auto.
Qed.

(** ** Pseudo-transitive axioms, and pseudo-dense axioms that satisfy Condition (6) *)
Lemma trans_finite (X : axioms) a b : X a b -> a < b ->
  (forall m n, X m n -> m < n -> a <= m) ->
  (forall m n, X m n -> n < m -> 1 <= n -> a <= m) ->
  exists l, In (a, b) l /\ (forall m n, In (m, n) l -> X m n) /\ frames_incl (of_list l) X.
Proof.
  intros Hab Hl Hmin Hcond. set (e := b - a). assert (He : 0 < e) by (unfold e; lia).
  (* pseudo-transitive axioms *)
  destruct (dickson (nat * nat) fst (fun p => snd p - fst p) (fun p => (snd p - fst p) mod e)
              (fun p => X (fst p) (snd p) /\ fst p < snd p) e) as (l1 & L1 & L2).
  { intros p _. apply Nat.mod_upper_bound. lia. }
  (* pseudo-dense axioms with n >= 1 *)
  destruct (dickson (nat * nat) snd (fun _ => 0) (fun p => (fst p - snd p) mod e)
              (fun p => X (fst p) (snd p) /\ snd p < fst p /\ 1 <= snd p) e) as (l2 & M1 & M2).
  { intros p _. apply Nat.mod_upper_bound. lia. }
  (* the axioms (m,0) *)
  destruct (dense_finite (fun m n => X m n /\ n = 0 /\ 1 <= m)) as (l3 & N1 & N2).
  { intros m n (_ & -> & H). exact H. }
  exists ((a, b) :: l1 ++ l2 ++ l3). split; [left; auto|]. split.
  { intros m n [E|H]; [injection E as <- <-; auto|]. rewrite !in_app_iff in H.
    destruct H as [H|[H|H]]; [apply (L1 _ H)|apply (M1 _ H)|apply (N1 _ _ H)]. }
  intros W R HR m n Hmn.
  assert (Hr : forall x y, rpath R b x y -> rpath R a x y) by (apply (HR a b); left; auto).
  assert (Hin : forall m' n', In (m', n') (l1 ++ l2 ++ l3) -> forall x y, rpath R n' x y -> rpath R m' x y).
  { intros m' n' H. apply (HR m' n'). right. exact H. }
  destruct (Nat.eq_dec m n) as [<-|Hne]; [auto|].
  destruct (Nat.lt_ge_cases m n) as [Hlt|Hge].
  - intros x y Hp. destruct (L2 (m, n) (conj Hmn Hlt)) as ((m1 & n1) & Hq & Hb1 & Hb2 & Hb3). simpl in *.
    destruct (L1 _ Hq) as (H1 & H2). simpl in *.
    destruct (mod_eq_add (n - m) (n1 - m1) e) as (i & Hi); [auto|auto|auto|].
    pose proof (Hmin _ _ Hmn Hlt) as Ham.
    assert (Hp' : rpath R (m + (n1 - m1)) x y).
    { apply (shorter R a b i Hl Hr); [lia|]. fold e. now replace (m + (n1 - m1) + i * e) with n by lia. }
    replace m with (m1 + (m - m1)) by lia. apply (replace_path R m1 n1 (m - m1)).
    + apply Hin. apply in_app_iff; auto.
    + now replace (n1 + (m - m1)) with (m + (n1 - m1)) by lia.
  - destruct (Nat.eq_dec n 0) as [->|Hn0].
    + apply (N2 W R); [|split; [auto|split; [auto|lia]]]. intros m' n' H. apply Hin.
      rewrite !in_app_iff; auto.
    + intros x y Hp. assert (Hd : n < m) by lia. assert (H1n : 1 <= n) by lia.
      destruct (M2 (m, n) (conj Hmn (conj Hd H1n))) as ((m1 & n1) & Hq & Hb1 & _ & Hb3). simpl in *.
      destruct (M1 _ Hq) as (H1 & H2 & H3). simpl in *.
      (* use (m1,n1) exactly 1 + j * e times *)
      pose (j := m). assert (Hp' : rpath R (n + (1 + j * e) * (m1 - n1)) x y).
      { apply longer; [lia| |auto|exact Hp]. apply Hin. rewrite !in_app_iff; auto. }
      destruct (mod_eq_add (n + (1 + j * e) * (m1 - n1)) m e) as (i & Hi); [auto| | |].
      * unfold j. clearbody e. destruct (m1 - n1) as [|k] eqn:Ek; [lia|]. destruct e as [|e]; [lia|].
        assert (m <= m * S e) by (rewrite Nat.mul_succ_r; lia).
        assert (1 + m * S e <= (1 + m * S e) * S k) by (rewrite (Nat.mul_succ_r _ k); lia). lia.
      * replace (n + (1 + j * e) * (m1 - n1)) with ((n + (m1 - n1)) + (j * (m1 - n1)) * e) by lia.
        rewrite Nat.Div0.mod_add, <- Nat.Div0.add_mod_idemp_r, Hb3, Nat.Div0.add_mod_idemp_r. f_equal. lia.
      * apply (shorter R a b i Hl Hr); [eapply Hcond; eauto|]. fold e. now rewrite <- Hi.
Qed.

(** Proposition 8.5: such a set can be replaced by a finite subset of the same kind,
    without changing the frames.  The finite subset satisfies [covered]. *)
Theorem finite_subset (X : axioms) : (forall m n, X m n -> 1 <= m /\ m <> n) ->
  (forall m n, X m n -> n < m) \/
  (exists a b, X a b /\ a < b /\ (forall m n, X m n -> m < n -> a <= m) /\
               (forall m n, X m n -> n < m -> 1 <= n -> a <= m)) ->
  exists l, covered l /\ (forall m n, In (m, n) l -> X m n) /\
            frames_incl (of_list l) X /\ frames_incl X (of_list l).
Proof.
  intros Hpos H.
  assert (Hsub : forall l, (forall m n, In (m, n) l -> X m n) -> frames_incl X (of_list l)).
  { intros l Hl W R HR m n Hmn. apply HR, Hl, Hmn. }
  destruct H as [H|(a & b & H1 & H2 & H3 & H4)].
  - destruct (dense_finite X H) as (l & L1 & L2). exists l. split; [|auto]. split; [auto|]. left. auto.
  - destruct (trans_finite X a b H1 H2 H3 H4) as (l & L0 & L1 & L2). exists l. split; [|auto].
    split; [auto|]. right; left. exists a, b. split; [auto|split; [auto|split]].
    + intros m n Hi. apply H3; auto.
    + intros m n Hi. apply H4; auto.
Qed.
End Infinite.

(** * Kruskal's Theorem for homomorphisms (Lemma 4.4 of the paper), constructively

    Our homomorphisms need not be injective.  For this weaker notion of embedding there
    is a short constructive proof, for trees whose inner nodes have labels from a
    finite set, and whose leaves have labels from an arbitrary well-quasi-order. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Trees Premises Learned Soundness.
Import ListNotations.

(** ** Well-quasi-orders as an inductive definition

    [W R P]: every sequence of elements of [P] in which no element is above an earlier one
    is finite.  (For decidable relations, this is a constructive version of "R is a
    well-quasi-order on P".) *)
Inductive W {A : Type} (R : A -> A -> Prop) : (A -> Prop) -> Prop :=
| W_intro (P : A -> Prop) :
    (forall a, P a -> W R (fun b => P b /\ ~ R a b)) -> W R P.

Lemma W_mono {A} (R : A -> A -> Prop) P : W R P -> forall P' : A -> Prop, (forall a, P' a -> P a) -> W R P'.
Proof.
  induction 1 as [P H IH]. intros P' HP. constructor. intros a Ha.
  apply (IH a (HP a Ha)). intros b (Hb & HN). auto.
Qed.

Lemma W_union {A} (R : A -> A -> Prop) P : W R P -> forall P', W R P' -> W R (fun a => P a \/ P' a).
Proof.
  induction 1 as [P H IH]. induction 1 as [P' H' IH'].
  constructor. intros a [Ha|Ha].
  - eapply W_mono; [apply (IH a Ha P'); constructor; auto|]. simpl. tauto.
  - eapply W_mono; [apply (IH' a Ha)|]. simpl. tauto.
Qed.

Lemma W_empty {A} (R : A -> A -> Prop) P : (forall a, ~ P a) -> W R P.
Proof. intros H. constructor. intros a Ha. destruct (H a Ha). Qed.

Lemma W_list_union {A B} (R : A -> A -> Prop) (P : B -> A -> Prop) (l : list B) :
  (forall b, In b l -> W R (P b)) -> W R (fun a => exists b, In b l /\ P b a).
Proof.
  induction l as [|b l IH]; intros H.
  - apply W_empty. intros a (b & [] & _).
  - eapply W_mono; [apply (W_union R (P b)); [apply H; simpl; auto|apply IH; intros; apply H; simpl; auto]|].
    intros a (c & [<-|Hc] & HP); eauto.
Qed.

(** Pulling back along a map that reflects the relation. *)
Lemma W_pull {A B} (RA : A -> A -> Prop) (RB : B -> B -> Prop) (f : A -> B) PB : W RB PB ->
  forall PA : A -> Prop, (forall a, PA a -> PB (f a)) ->
    (forall a a', PA a -> PA a' -> RB (f a) (f a') -> RA a a') -> W RA PA.
Proof.
  induction 1 as [PB H IH]. intros PA HP HR. constructor. intros a Ha.
  apply (IH (f a) (HP a Ha)).
  - intros b (Hb & HN). split; auto.
  - intros b b' (Hb & _) (Hb' & _). auto.
Qed.

(** ** Trees over nodes labels [Q] and leaf labels [L] *)
Section KT.
Context {Q : Type}.
Variable Q_dec : forall p q : Q, {p = q} + {p <> q}.

Inductive ktree (L : Type) : Type :=
| KLeaf (x : L)
| KNode (q : Q) (ts : list (ktree L)).
Arguments KLeaf {L}. Arguments KNode {L}.

Fixpoint ktree_rectT {L} (P : ktree L -> Type) (H1 : forall x, P (KLeaf x))
    (H2 : forall q ts, AllT P ts -> P (KNode q ts)) (t : ktree L) : P t :=
  match t with
  | KLeaf x => H1 x
  | KNode q ts => H2 q ts ((fix go (ts : list (ktree L)) : AllT P ts :=
                              match ts with
                              | [] => AllT_nil P
                              | c :: ts => AllT_cons P c ts (ktree_rectT P H1 H2 c) (go ts)
                              end) ts)
  end.

Lemma ktree_ind' {L} (P : ktree L -> Prop) : (forall x, P (KLeaf x)) ->
  (forall q ts, (forall t, In t ts -> P t) -> P (KNode q ts)) -> forall t, P t.
Proof. intros H1 H2. apply ktree_rectT; auto. intros q ts HA. apply H2. apply AllT_In, HA. Qed.

Section Order.
Context {L : Type} (RL : L -> L -> Prop).

(** [part s t]: the tree [s] occurs in [t]. *)
Inductive part : ktree L -> ktree L -> Prop :=
| part_here t : part t t
| part_deep s q ts t : In t ts -> part s t -> part s (KNode q ts).

(** Embedding where the root goes to the root, and children go strictly above. *)
Inductive kle : ktree L -> ktree L -> Prop :=
| kle_leaf x y : RL x y -> kle (KLeaf x) (KLeaf y)
| kle_node q ts ts' :
    (forall t, In t ts -> exists u s, In u ts' /\ part s u /\ kle t s) ->
    kle (KNode q ts) (KNode q ts').

(** [occ t g]: the tree [t] embeds somewhere into the forest [g]. *)
Definition occ (t : ktree L) (g : list (ktree L)) : Prop :=
  exists u s, In u g /\ part s u /\ kle t s.
Definition fle (f g : list (ktree L)) : Prop := forall t, In t f -> occ t g.

Lemma kle_inv_node q ts s : kle (KNode q ts) s -> exists ts', s = KNode q ts' /\ fle ts ts'.
Proof. inversion 1; subst. eexists; split; eauto. Qed.

Lemma kle_node_iff q ts q' ts' : kle (KNode q ts) (KNode q' ts') <-> q = q' /\ fle ts ts'.
Proof.
  split.
  - intros H. apply kle_inv_node in H. destruct H as (ts'' & E & H). injection E as; subst; auto.
  - intros (<- & H). constructor. exact H.
Qed.

Fixpoint parts (t : ktree L) : list (ktree L) :=
  match t with KLeaf _ => [t] | KNode q ts => t :: flat_map parts ts end.

Lemma parts_spec t : forall s, In s (parts t) <-> part s t.
Proof.
  induction t as [x|q ts IH] using ktree_ind'; intros s; simpl.
  - split; [intros [<-|[]]; constructor|inversion 1; subst; auto].
  - rewrite in_flat_map. split.
    + intros [<-|(t & Ht & Hs)]; [constructor|]. apply part_deep with t; auto. now apply IH.
    + inversion 1; subst; auto. right. exists t; split; auto. now apply IH.
Qed.

Variable RL_dec : forall x y, dec (RL x y).

Definition occ_dec' (t : ktree L) (Ht : forall s, dec (kle t s)) g : dec (occ t g).
Proof.
  destruct (list_exists_dec (kle t) Ht (flat_map parts g)) as [(s & H1 & H2)|H]; [left|right].
  - apply in_flat_map in H1. destruct H1 as (u & Hu & Hs). exists u, s. rewrite <- parts_spec. auto.
  - intros (u & s & Hu & Hs & Hk). apply (H s); auto. apply in_flat_map. exists u.
    now rewrite parts_spec.
Defined.

Definition kle_dec : forall t s, dec (kle t s).
Proof.
  apply (ktree_rectT (fun t => forall s, dec (kle t s))).
  - intros x [y|q ts]; [|right; inversion 1].
    destruct (RL_dec x y) as [H|H]; [left; constructor; auto|right; inversion 1; auto].
  - intros q ts IH [y|q' ts']; [right; inversion 1|].
    destruct (Q_dec q q') as [<-|Hq]; [|right; rewrite kle_node_iff; tauto].
    destruct (AllT_forall_dec (fun t => occ t ts') ts) as [H|H].
    + induction IH as [|t ts Ht _ IHts]; constructor; auto using occ_dec'.
    + left. rewrite kle_node_iff. auto.
    + right. rewrite kle_node_iff. intros (_ & Hf). destruct H as (t & Ht & HN). auto.
Defined.

Definition occ_dec t g : dec (occ t g) := occ_dec' t (kle_dec t) g.

Lemma fle_dec f g : fle f g \/ exists t, In t f /\ ~ occ t g.
Proof. destruct (list_forall_dec (fun t => occ t g) (fun t => occ_dec t g) f); auto. Qed.

(** The trees with inner labels in [Qs] and leaf labels in [PL]. *)
Definition over (Qs : list Q) (PL : L -> Prop) (g : list (ktree L)) : Prop :=
  forall u s, In u g -> part s u -> match s with KLeaf x => PL x | KNode q _ => In q Qs end.

End Order.

Lemma part_trans {L} (s t : ktree L) : part s t -> forall u, part t u -> part s u.
Proof.
  intros Hs u Ht. induction Ht as [t|t q ts u Hu _ IH]; auto. eapply part_deep; eauto.
Qed.

(** ** Cutting a tree at the nodes with label [q]

    Every node with label [q] becomes a leaf, which carries the forest above it. *)
Section Cut.
Context {L : Type} (RL : L -> L -> Prop) (q : Q).

Fixpoint kcut (t : ktree L) : ktree (L + list (ktree L)) :=
  match t with
  | KLeaf x => KLeaf (inl x)
  | KNode p ts => if Q_dec p q then KLeaf (inr ts) else KNode p (map kcut ts)
  end.

Definition Rcut (x y : L + list (ktree L)) : Prop :=
  match x, y with
  | inl x, inl y => RL x y
  | inr f, inr g => fle RL f g
  | _, _ => False
  end.

Lemma part_kcut s' t : part s' (kcut t) -> exists s, part s t /\ s' = kcut s.
Proof.
  revert s'; induction t as [x|p ts IH] using ktree_ind'; intros s' H; simpl in H.
  - inversion H; subst. exists (KLeaf x); split; [constructor|auto].
  - destruct (Q_dec p q) as [->|Hp].
    + inversion H; subst. exists (KNode q ts); split; [constructor|].
      simpl. destruct (Q_dec q q); congruence.
    + inversion H; subst.
      * exists (KNode p ts); split; [constructor|]. simpl. destruct (Q_dec p q); congruence.
      * apply in_map_iff in H3. destruct H3 as (u & <- & Hu).
        destruct (IH u Hu _ H4) as (s & Hs & ->). exists s; split; auto.
        eapply part_deep; eauto.
Qed.

Lemma kle_kcut t : forall s, kle Rcut (kcut t) (kcut s) -> kle RL t s.
Proof.
  induction t as [x|p ts IH] using ktree_ind'; intros [y|p' ts'] H; simpl in H.
  - inversion H; subst. constructor; auto.
  - destruct (Q_dec p' q); inversion H; subst; simpl in *; contradiction.
  - destruct (Q_dec p q); inversion H; subst; simpl in *; contradiction.
  - destruct (Q_dec p q) as [->|Hp], (Q_dec p' q) as [->|Hp'].
    + inversion H; subst. simpl in *. now constructor.
    + inversion H.
    + inversion H.
    + apply kle_node_iff in H. destruct H as (<- & H). constructor. intros t Ht.
      destruct (H (kcut t)) as (u' & s' & Hu & Hs & Hk); [apply in_map; auto|].
      apply in_map_iff in Hu. destruct Hu as (u & <- & Hu).
      apply part_kcut in Hs. destruct Hs as (s & Hs & ->). exists u, s. auto.
Qed.

Lemma fle_kcut f g : fle Rcut (map kcut f) (map kcut g) -> fle RL f g.
Proof.
  intros H t Ht. destruct (H (kcut t)) as (u' & s' & Hu & Hs & Hk); [apply in_map; auto|].
  apply in_map_iff in Hu. destruct Hu as (u & <- & Hu).
  apply part_kcut in Hs. destruct Hs as (s & Hs & ->). exists u, s. auto using kle_kcut.
Qed.

End Cut.

Lemma W_sum {A B} (RA : A -> A -> Prop) (RB : B -> B -> Prop) PA PB : W RA PA -> W RB PB ->
  W (fun x y : A + B => match x, y with
                        | inl a, inl a' => RA a a' | inr b, inr b' => RB b b' | _, _ => False end)
    (fun x => match x with inl a => PA a | inr b => PB b end).
Proof.
  intros HA HB. set (R := fun x y : A + B => _).
  assert (H1 : W R (fun x => match x with inl a => PA a | inr _ => False end)).
  { clear HB. induction HA as [PA H IH]. constructor. intros [a|b] Ha; [|contradiction].
    eapply W_mono; [apply (IH a Ha)|]. intros [a'|b'] (H1 & H2); simpl in *; auto. }
  assert (H2 : W R (fun x => match x with inl _ => False | inr b => PB b end)).
  { clear HA H1. induction HB as [PB H IH]. constructor. intros [a|b] Hb; [contradiction|].
    eapply W_mono; [apply (IH b Hb)|]. intros [a'|b'] (H1 & H2); simpl in *; auto. }
  eapply W_mono; [apply (W_union _ _ H1 _ H2)|]. intros [a|b] H; auto.
Qed.

(** ** The theorem *)
Theorem kruskal n : forall (Qs : list Q), length Qs <= n ->
  forall (L : Type) (RL : L -> L -> Prop) (RL_dec : forall x y, dec (RL x y)) (PL : L -> Prop),
    W RL PL -> W (fle RL) (over Qs PL).
Proof.
  induction n as [n IHn] using lt_wf_ind. intros Qs HQ L RL RL_dec PL HPL.
  induction HPL as [PL HPL IHPL].
  (* It suffices to consider the forests that avoid a given tree. *)
  assert (Havoid : forall t, (forall s, part s t -> match s with KLeaf x => PL x | KNode q _ => In q Qs end) ->
            W (fle RL) (fun g => over Qs PL g /\ ~ occ RL t g)).
  { induction t as [x|q ts IHt] using ktree_ind'; intros Ht.
    - (* a leaf: all leaves avoid x *)
      assert (Hx : PL x) by (apply (Ht (KLeaf x)); constructor).
      eapply W_mono; [apply (IHPL x Hx)|]. intros g (Hg & HN) u s Hu Hs.
      pose proof (Hg u s Hu Hs) as H. destruct s as [y|p us]; auto. split; auto.
      intros HR. apply HN. exists u, (KLeaf y). split; [auto|split; auto]. constructor; auto.
    - (* a node: above each node with label q, the forest avoids ts *)
      assert (Hq : In q Qs) by (apply (Ht (KNode q ts)); constructor).
      set (H1 := fun g => exists t, In t ts /\ (over Qs PL g /\ ~ occ RL t g)).
      assert (HW : W (fle RL) H1).
      { apply W_list_union. intros t Hin. apply IHt; auto. intros s Hs. apply Ht.
        eapply part_deep; eauto. }
      pose proof (W_sum RL (fle RL) PL H1 (W_intro _ _ HPL) HW) as HWs.
      assert (Hlen : length (remove Q_dec q Qs) < n)
        by (pose proof (remove_length_lt Q_dec Qs q Hq); lia).
      assert (Hdec : forall x y, dec (Rcut RL x y)).
      { intros [x|f] [y|g]; simpl; auto; try (right; tauto).
        destruct (list_forall_dec (fun t => occ RL t g) (fun t => occ_dec RL RL_dec t g) f) as [H|H];
          [left; exact H|right]. intros H'. destruct H as (t & Hin & HN). apply HN, H', Hin. }
      pose proof (IHn _ Hlen (remove Q_dec q Qs) (le_n _) _ (Rcut RL) Hdec _ HWs) as HWc.
      eapply (W_pull (fle RL) _ (map (kcut q)) _ HWc).
      + intros g (Hg & HN) u' s' Hu Hs. apply in_map_iff in Hu. destruct Hu as (u & <- & Hu).
        apply part_kcut in Hs. destruct Hs as (s & Hs & ->).
        pose proof (Hg u s Hu Hs) as H. destruct s as [y|p us]; simpl; auto.
        destruct (Q_dec p q) as [->|Hp]; [|apply in_in_remove; auto].
        destruct (fle_dec RL RL_dec ts us) as [Hf|(t & Hin & Hno)].
        * exfalso. apply HN. exists u, (KNode q us). split; [auto|split; auto]. constructor; auto.
        * exists t. split; auto. split; auto. intros v s Hv Hsv. apply (Hg u s Hu).
          apply part_trans with (KNode q us); auto. eapply part_deep; eauto.
      + intros f g _ _. apply fle_kcut. }
  constructor. intros f Hf.
  eapply W_mono.
  - apply (W_list_union (fle RL) (fun t g => over Qs PL g /\ ~ occ RL t g) f).
    intros t Ht. apply Havoid. intros s Hs. apply (Hf t s Ht Hs).
  - intros g (Hg & HN). destruct (fle_dec RL RL_dec f g) as [H|(t & Ht & Hno)]; [contradiction|eauto].
Qed.

End KT.

(** ** Application to nice sequents (Lemma 4.4) *)
Section Trees.
Variable e : nat.
Hypothesis e_pos : 0 < e.
Variable S0 : list form.

Definition kq : Type := (list form * nat)%type.
Definition kq_dec : forall p q : kq, {p = q} + {p <> q}.
Proof. decide equality; [apply Nat.eq_dec|apply list_eq_dec, form_eq_dec]. Defined.

Definition univ : list form := flat_map (fun A => [A; neg A]) S0.

Lemma univ_In A : In A univ <-> relevant S0 A.
Proof.
  unfold univ. rewrite in_flat_map. split.
  - intros (B & HB & [<-|[<-|[]]]); [now left|right]. now rewrite neg_neg.
  - intros [H|H]; [exists A|exists (neg A)]; split; simpl; rewrite ?neg_neg; auto.
Qed.

Definition canon (l : fset) : list form := dfilter (fun q => In q l) (fun q => mem_dec q l) univ.

Fixpoint sublists {A} (l : list A) : list (list A) :=
  match l with [] => [[]] | a :: l => map (cons a) (sublists l) ++ sublists l end.

Lemma filter_sublists {A} (f : A -> bool) l : In (filter f l) (sublists l).
Proof.
  induction l as [|a l IH]; simpl; auto. apply in_app_iff.
  destruct (f a); [left; apply in_map; auto|right; auto].
Qed.

(** Each node is labelled with its formulas, and with its distance from the root modulo [e]. *)
Fixpoint enc (d : nat) (t : tree) : ktree Empty_set :=
  match t with Node l ts => KNode Empty_set (canon l, d mod e) (map (enc (S d)) ts) end.

Definition RE (x y : Empty_set) : Prop := False.

Lemma part_enc t : forall d s', part s' (enc d t) -> exists j s, Desc j t s /\ s' = enc (d + j) s.
Proof.
  induction t as [l ts IH] using tree_ind'; intros d s' H; simpl in H. inversion H; subst.
  - exists 0, (Node l ts). rewrite Nat.add_0_r. split; [constructor|auto].
  - match goal with HI : In _ (map _ _), HP : part s' _ |- _ => rename HI into H2; rename HP into H3 end.
    apply in_map_iff in H2. destruct H2 as (c & <- & Hc).
    destruct (IH c Hc (S d) s' H3) as (j & s & Hs & ->).
    exists (S j), s. split; [econstructor; eauto|f_equal; lia].
Qed.

Lemma enc_hits Θ : (forall d s, Desc d Θ s -> forall A, In A (root s) -> relevant S0 A) ->
  forall t d d', kle RE (enc d Θ) (enc d' t) -> cong e d d' /\ hits e Θ t.
Proof.
  induction Θ as [l ks IH] using tree_ind'; intros HΘ t d d' H. destruct t as [l' ts].
  simpl in H. apply kle_node_iff in H. destruct H as (E & H).
  assert (E1 : canon l = canon l') by congruence.
  assert (E2 : d mod e = d' mod e) by congruence.
  assert (Hc : cong e d d') by (apply cong_mod; auto).
  split; auto. constructor.
  - simpl. intros A Hp.
    assert (HA : relevant S0 A) by (apply (HΘ 0 _ (D0 _) A); auto).
    assert (Hin : In A (canon l)) by (apply dfilter_In; split; auto; now apply univ_In).
    rewrite E1 in Hin. apply dfilter_In in Hin. tauto.
  - intros k Hk. destruct (H (enc (S d) k)) as (u' & s' & Hu & Hs & Hkle); [apply in_map; auto|].
    apply in_map_iff in Hu. destruct Hu as (u & <- & Hu).
    apply part_enc in Hs. destruct Hs as (j & s & Hs & ->).
    destruct (IH k Hk) with (t := s) (d := S d) (d' := S d' + j) as (Hc' & Hh); auto.
    { intros d0 s0 Hd0. apply (HΘ (S d0)). econstructor; eauto. }
    exists j, s. split; [econstructor; eauto|]. split; auto.
    apply cong_cancel with d. apply cong_trans with (S d' + j).
    + replace (d + S j) with (S d + j) by lia. apply cong_add; [apply cong_S; auto|apply cong_refl].
    + replace (d + 1) with (S d) by lia. now apply cong_sym.
Qed.

Theorem nice_wqo : W (into e) (nice S0).
Proof.
  set (Qs := list_prod (sublists univ) (seq 0 e)).
  assert (HW : W (fle RE) (over Qs (fun _ => True))).
  { apply (kruskal kq_dec (length Qs)); auto; [intros []|]. constructor. intros []. }
  apply (W_pull (into e) (fle RE) (fun Θ => [enc 0 Θ]) _ HW).
  - intros Θ (_ & HΘ) u s [<-|[]] Hs. apply part_enc in Hs. destruct Hs as (j & s0 & Hs & ->).
    destruct s0 as [l ts]. simpl. apply in_prod.
    + apply filter_sublists.
    + apply in_seq. split; [lia|]. apply Nat.mod_upper_bound. lia.
  - intros Θ t (_ & HΘ) _ H. destruct (H (enc 0 Θ)) as (u & s' & [<-|[]] & Hs & Hk); [simpl; auto|].
    apply part_enc in Hs. destruct Hs as (j & s & Hs & ->).
    apply enc_hits in Hk; auto. exists j, s. tauto.
Qed.

(** Lemma 4.4 as stated in the paper: in every infinite sequence of nice sequents there are
    i < j such that Θ_i ⊑ Θ_j. *)
Corollary kruskal_seq (Θ : nat -> tree) : (forall i, nice S0 (Θ i)) ->
  exists i j, i < j /\ into e (Θ i) (Θ j).
Proof.
  intros HΘ.
  assert (H : forall P, W (into e) P -> forall n, P (Θ n) ->
    (forall j, n <= j -> (exists i, i < n /\ into e (Θ i) (Θ j)) \/ P (Θ j)) ->
    exists i j, i < j /\ into e (Θ i) (Θ j)).
  { induction 1 as [P H IH]. intros n Hn Hj.
    destruct (into_dec e e_pos (Θ n) (Θ (S n))) as [Hi|Hi]; [exists n, (S n); auto|].
    destruct (Hj (S n)) as [(i & Hlt & Hin)|HP]; [lia|exists i, (S n); split; auto|].
    apply (IH (Θ n) Hn (S n)); auto. intros j Hle.
    destruct (Hj j) as [(i & Hlt & Hin)|HPj]; [lia|left; exists i; auto|].
    destruct (into_dec e e_pos (Θ n) (Θ j)) as [Hin|Hno]; [left; exists n; auto|right; auto]. }
  apply (H _ nice_wqo 0); auto.
Qed.

(** ** Learning can be repeated only finitely often

    [learns P' P]: [P'] is [P] with a new nice sequent, which has no homomorphism from an
    earlier one. *)
Definition learns (P' P : list tree) : Prop :=
  exists Θ, P' = Θ :: P /\ nice S0 Θ /\ forall Θ0, In Θ0 P -> ~ into e Θ0 Θ.

Theorem learns_wf : forall P, Acc learns P.
Proof.
  assert (H : forall Q, W (into e) Q -> forall P,
    (forall Θ, nice S0 Θ -> (forall Θ0, In Θ0 P -> ~ into e Θ0 Θ) -> Q Θ) -> Acc learns P).
  { induction 1 as [Q _ IH]. intros P HP. constructor. intros P' (Θ & -> & HΘ & HN).
    apply (IH Θ (HP Θ HΘ HN)). intros Θ1 HK1 HN1. split.
    - apply HP; auto. intros Θ0 HK0. apply HN1; simpl; auto.
    - apply HN1; simpl; auto. }
  intros P. apply (H _ nice_wqo). auto.
Qed.

End Trees.

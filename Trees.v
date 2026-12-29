(** * Tree sequents

    A nice sequent (Definition 3.1) is a finite tree.  We represent it by a
    rose tree whose nodes carry sets of formulas.  The label of a node
    is its address, and [seqt t] is the labelled sequent given by the tree [t]. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled.
Import ListNotations.

Definition fset : Type := list form.

Inductive tree : Type := Node (l : fset) (ts : list tree).

Definition root (t : tree) : fset := match t with Node l _ => l end.
Definition kids (t : tree) : list tree := match t with Node _ ts => ts end.

Lemma tree_eta t : t = Node (root t) (kids t).
Proof. now destruct t. Qed.

(** Induction principles that know about the children. *)
Inductive AllT {A : Type} (P : A -> Type) : list A -> Type :=
| AllT_nil : AllT P []
| AllT_cons a l : P a -> AllT P l -> AllT P (a :: l).

Fixpoint tree_rectT (P : tree -> Type)
    (H : forall l ts, AllT P ts -> P (Node l ts)) (t : tree) : P t :=
  match t with
  | Node l ts => H l ts ((fix go (ts : list tree) : AllT P ts :=
                            match ts with
                            | [] => AllT_nil P
                            | c :: ts => AllT_cons P c ts (tree_rectT P H c) (go ts)
                            end) ts)
  end.

Lemma AllT_In {A} (P : A -> Prop) l : AllT P l -> forall a, In a l -> P a.
Proof. induction 1; simpl; [tauto|]. intros b [<-|Hb]; auto. Qed.

Lemma tree_ind' (P : tree -> Prop) :
  (forall l ts, (forall t, In t ts -> P t) -> P (Node l ts)) -> forall t, P t.
Proof. intros H. apply tree_rectT. intros l ts HA. apply H. apply AllT_In, HA. Qed.

Definition dec (P : Prop) : Type := {P} + {~ P}.

Lemma AllT_forall_dec {A} (Q : A -> Prop) l :
  AllT (fun a => dec (Q a)) l -> {forall a, In a l -> Q a} + {exists a, In a l /\ ~ Q a}.
Proof.
  induction 1 as [|a l [Ha|Ha] _ IH].
  - left; simpl; tauto.
  - destruct IH as [IH|IH].
    + left. intros b [<-|Hb]; auto.
    + right. destruct IH as (b & Hb & HQ). exists b; simpl; auto.
  - right. exists a; simpl; auto.
Defined.

Lemma list_forall_dec {A} (Q : A -> Prop) (Qd : forall a, dec (Q a)) l :
  {forall a, In a l -> Q a} + {exists a, In a l /\ ~ Q a}.
Proof.
  induction l as [|a l IH]; [left; simpl; tauto|].
  destruct (Qd a) as [Ha|Ha]; [|right; exists a; simpl; auto].
  destruct IH as [IH|IH].
  - left. intros b [<-|Hb]; auto.
  - right. destruct IH as (b & Hb & HQ). exists b; simpl; auto.
Defined.

Lemma list_exists_dec {A} (Q : A -> Prop) (Qd : forall a, dec (Q a)) l :
  {a | In a l /\ Q a} + {forall a, In a l -> ~ Q a}.
Proof.
  induction l as [|a l IH]; [right; simpl; tauto|].
  destruct (Qd a) as [Ha|Ha]; [left; exists a; simpl; auto|].
  destruct IH as [(b & Hb & HQ)|IH].
  - left. exists b; simpl; auto.
  - right. intros b [<-|Hb]; auto.
Defined.

Definition incl_dec (l l' : fset) : dec (incl l l').
Proof.
  destruct (list_forall_dec (fun x => In x l') (fun x => in_dec form_eq_dec x l') l) as [H|H].
  - left; exact H.
  - right. intros HI. destruct H as (a & Ha & HN). apply HN, HI, Ha.
Defined.

(** ** Descendants: [Desc d t s] means that [s] is the tree of a descendant of
    the root of [t], at distance [d]. *)
Inductive Desc : nat -> tree -> tree -> Prop :=
| D0 t : Desc 0 t t
| DS d t c s : In c (kids t) -> Desc d c s -> Desc (S d) t s.

Lemma Desc_trans d d' t s u : Desc d t s -> Desc d' s u -> Desc (d + d') t u.
Proof. induction 1; simpl; auto. intros; econstructor; eauto. Qed.

Lemma Desc_kid t c : In c (kids t) -> Desc 1 t c.
Proof. intros; econstructor; eauto using D0. Qed.

Lemma Desc_inv_S d t s : Desc (S d) t s -> exists c, In c (kids t) /\ Desc d c s.
Proof. inversion 1; subst; eauto. Qed.

Lemma Desc_inv_0 t s : Desc 0 t s -> s = t.
Proof. inversion 1; auto. Qed.

Fixpoint descs (t : tree) : list (nat * tree) :=
  match t with
  | Node l ts => (0, t) :: flat_map (fun c => map (fun q => (S (fst q), snd q)) (descs c)) ts
  end.

Lemma descs_spec t : forall d s, In (d, s) (descs t) <-> Desc d t s.
Proof.
  induction t as [l ts IH] using tree_ind'. intros d s. simpl. rewrite in_flat_map. split.
  - intros [E|(c & Hc & H)].
    + injection E as; subst; constructor.
    + apply in_map_iff in H. destruct H as ((d' & s') & E & H). simpl in E. injection E as; subst.
      apply IH in H; auto. econstructor; eauto.
  - inversion 1; subst; auto. right. simpl in *. exists c; split; auto.
    apply in_map_iff. exists (d0, s); split; auto. now apply IH.
Qed.

(** All subtrees. *)
Definition subtrees (t : tree) : list tree := map snd (descs t).

Lemma subtrees_spec t s : In s (subtrees t) <-> exists d, Desc d t s.
Proof.
  unfold subtrees. rewrite in_map_iff. split.
  - intros ((d & s') & E & H). simpl in E; subst. exists d. now apply descs_spec.
  - intros (d & H). exists (d, s); split; auto. now apply descs_spec.
Qed.

(** ** Addresses *)
Fixpoint sub (t : tree) (a : label) : option tree :=
  match a with
  | [] => Some t
  | i :: a => match nth_error (kids t) i with Some c => sub c a | None => None end
  end.

Lemma sub_app t a b : sub t (a ++ b) = match sub t a with Some s => sub s b | None => None end.
Proof.
  revert t; induction a as [|i a IH]; intros t; simpl; auto.
  destruct (nth_error (kids t) i); auto.
Qed.

Lemma sub_snoc t a i s :
  sub t (a ++ [i]) = Some s <-> exists u, sub t a = Some u /\ nth_error (kids u) i = Some s.
Proof.
  rewrite sub_app. destruct (sub t a) as [u|]; simpl.
  - destruct (nth_error (kids u) i) as [c|] eqn:E; split.
    + intros H; injection H as; subst; eauto.
    + intros (v & H1 & H2). congruence.
    + discriminate.
    + intros (v & H1 & H2). congruence.
  - split; [discriminate|intros (v & H & _); discriminate].
Qed.

Lemma sub_Desc t a s : sub t a = Some s -> Desc (length a) t s.
Proof.
  revert t; induction a as [|i a IH]; intros t; simpl.
  - intros E; injection E as; subst; constructor.
  - destruct (nth_error (kids t) i) as [c|] eqn:E; [|discriminate].
    intros H. econstructor; eauto using nth_error_In.
Qed.

Lemma Desc_sub d t s : Desc d t s -> exists a, length a = d /\ sub t a = Some s.
Proof.
  induction 1 as [t|d t c s Hc _ (a & Ha & Hs)].
  - exists []; auto.
  - apply In_nth_error in Hc. destruct Hc as (i & Hi). exists (i :: a); simpl.
    rewrite Hi. auto.
Qed.

Fixpoint addrs (t : tree) : list label :=
  match t with
  | Node l ts =>
      [] :: (fix go (i : nat) (ts : list tree) : list label :=
               match ts with
               | [] => []
               | c :: ts => map (cons i) (addrs c) ++ go (S i) ts
               end) 0 ts
  end.

Definition addrs_list : nat -> list tree -> list label :=
  fix go (i : nat) (ts : list tree) : list label :=
    match ts with
    | [] => []
    | c :: ts => map (cons i) (addrs c) ++ go (S i) ts
    end.

Lemma addrs_spec t : forall a, In a (addrs t) <-> exists s, sub t a = Some s.
Proof.
  induction t as [l ts IH] using tree_ind'. intros a.
  change (addrs (Node l ts)) with ([] :: addrs_list 0 ts).
  assert (H : forall n, In a (addrs_list n ts) <->
            exists i b c s, a = (n + i) :: b /\ nth_error ts i = Some c /\ sub c b = Some s).
  { induction ts as [|c ts IHts]; intros n; simpl.
    - split; [tauto|]. intros (i & b & c & s & _ & H & _). destruct i; discriminate.
    - rewrite in_app_iff, in_map_iff. rewrite IHts; [|intros; apply IH; simpl; auto]. split.
      + intros [(b & <- & Hb)|(i & b & c' & s & -> & Hi & Hs)].
        * apply IH in Hb; [|simpl; auto]. destruct Hb as (s & Hs).
          exists 0, b, c, s. rewrite Nat.add_0_r; auto.
        * exists (S i), b, c', s. split; [f_equal; lia|auto].
      + intros (i & b & c' & s & -> & Hi & Hs). destruct i as [|i]; simpl in Hi.
        * injection Hi as; subst. left. exists b. split; [f_equal; lia|].
          apply IH; simpl; eauto.
        * right. exists i, b, c', s. split; [f_equal; lia|auto]. }
  simpl In. rewrite H. split.
  - intros [<-|(i & b & c & s & -> & Hi & Hs)]; simpl; eauto. rewrite Hi; eauto.
  - intros (s & Hs). destruct a as [|i b]; auto. right. simpl in Hs.
    destruct (nth_error ts i) as [c|] eqn:Hi; [|discriminate]. exists i, b, c, s; auto.
Qed.

(** ** The labelled sequent of a tree *)
Definition node_items (t : tree) (a : label) : list item :=
  match sub t a with
  | Some s => map (Fm a) (root s) ++
              map (fun i => Rel a (a ++ [i])) (seq 0 (length (kids s)))
  | None => []
  end.

Definition seqt (t : tree) : sequent := flat_map (node_items t) (addrs t).

Lemma seqt_fm t a A :
  In (Fm a A) (seqt t) <-> exists s, sub t a = Some s /\ In A (root s).
Proof.
  unfold seqt. rewrite in_flat_map. split.
  - intros (b & Hb & H). unfold node_items in H. destruct (sub t b) as [s|] eqn:E; [|contradiction].
    apply in_app_iff in H. destruct H as [H|H]; apply in_map_iff in H.
    + destruct H as (B & Hq & H). injection Hq as; subst. eauto.
    + destruct H as (i & Hi & _); discriminate.
  - intros (s & Hs & H). exists a. split; [apply addrs_spec; eauto|].
    unfold node_items. rewrite Hs. apply in_app_iff. left. now apply in_map.
Qed.

Lemma seqt_rel t a b :
  In (Rel a b) (seqt t) <-> exists i s, b = a ++ [i] /\ sub t b = Some s.
Proof.
  unfold seqt. rewrite in_flat_map. split.
  - intros (c & Hc & H). unfold node_items in H. destruct (sub t c) as [s|] eqn:E; [|contradiction].
    apply in_app_iff in H. destruct H as [H|H]; apply in_map_iff in H.
    + destruct H as (q & Hq & _); discriminate.
    + destruct H as (i & Hi & H). injection Hi as; subst. apply in_seq in H.
      destruct (nth_error (kids s) i) as [u|] eqn:Eu.
      * exists i, u; split; auto. apply sub_snoc; eauto.
      * apply nth_error_None in Eu. lia.
  - intros (i & s & -> & Hs). apply sub_snoc in Hs. destruct Hs as (u & Hu & Hi).
    exists a. split; [apply addrs_spec; eauto|]. unfold node_items. rewrite Hu.
    apply in_app_iff. right. apply in_map_iff. exists i; split; auto. apply in_seq.
    split; [lia|]. simpl. apply nth_error_Some. congruence.
Qed.

(** Every label that is in the sequent is an address, and vice versa unless the
    sequent is empty. *)
Lemma seqt_label t a s : sub t a = Some s -> t <> Node [] [] -> In a (labels (seqt t)).
Proof.
  intros Hs Ht. apply labels_spec. destruct s as [l ts] eqn:Es.
  destruct l as [|A l].
  - destruct ts as [|c ts].
    + destruct (exists_last (l := a)) as (b & i & ->).
      { intros ->. simpl in Hs. injection Hs as; subst; auto. }
      right; left. exists b. apply seqt_rel; eauto.
    + left. exists (a ++ [0]). apply seqt_rel. exists 0, c; split; auto.
      apply sub_snoc. eexists; split; eauto.
  - right; right. exists A. apply seqt_fm. eexists; split; eauto. simpl; auto.
Qed.

Lemma seqt_path t : forall c a u s,
  sub t a = Some u -> sub u c = Some s -> rpath (edge (seqt t)) (length c) a (a ++ c).
Proof.
  induction c as [|i c IH]; intros a u s Hu Hs; simpl.
  - now rewrite app_nil_r.
  - simpl in Hs. destruct (nth_error (kids u) i) as [v|] eqn:E; [|discriminate].
    assert (Hv : sub t (a ++ [i]) = Some v) by (apply sub_snoc; eauto).
    exists (a ++ [i]). split.
    + apply seqt_rel; eauto.
    + change (i :: c) with ([i] ++ c). rewrite app_assoc. eauto.
Qed.

(** ** Mapping a tree into a labelled sequent, child to child *)
Inductive maps (Γ : sequent) : tree -> label -> Prop :=
| maps_intro l ts x :
    (forall A, In A l -> In (Fm x A) Γ) ->
    (forall t, In t ts -> exists y, In (Rel x y) Γ /\ maps Γ t y) ->
    maps Γ (Node l ts) x.

Lemma maps_mono Γ Δ t x : incl Γ Δ -> maps Γ t x -> maps Δ t x.
Proof.
  intros HI. revert x; induction t as [l ts IH] using tree_ind'; intros x HM.
  inversion HM as [l' ts' x' H1 H2]; subst. constructor; auto.
  intros t Ht. destruct (H2 t Ht) as (y & Hy & Hm). exists y; split; auto.
Qed.

Lemma maps_seqt t Γ : incl (seqt t) Γ -> forall s a, sub t a = Some s -> maps Γ s a.
Proof.
  intros HI. induction s as [l ts IH] using tree_ind'; intros a Ha. constructor.
  - intros A Hp. apply HI, seqt_fm. eauto.
  - intros c Hc. apply In_nth_error in Hc. destruct Hc as (i & Hi).
    assert (Hs : sub t (a ++ [i]) = Some c) by (apply sub_snoc; eauto).
    exists (a ++ [i]). split; [apply HI, seqt_rel; eauto|].
    apply IH; eauto using nth_error_In.
Qed.

Lemma finite_choice {B : Type} (d : B) (P : nat -> B -> Prop) n :
  (forall i, i < n -> exists b, P i b) -> exists f, forall i, i < n -> P i (f i).
Proof.
  induction n as [|n IH]; intros H.
  - exists (fun _ => d). lia.
  - destruct IH as (f & Hf); [intros; apply H; lia|]. destruct (H n) as (b & Hb); [lia|].
    exists (fun i => if Nat.eq_dec i n then b else f i). intros i Hi.
    destruct (Nat.eq_dec i n); [subst; auto|apply Hf; lia].
Qed.

Lemma maps_sub Γ t x : maps Γ t x ->
  exists s, s [] = x /\
    (forall a u A, sub t a = Some u -> In A (root u) -> In (Fm (s a) A) Γ) /\
    (forall a i u, sub t (a ++ [i]) = Some u -> In (Rel (s a) (s (a ++ [i]))) Γ).
Proof.
  revert x; induction t as [l ts IH] using tree_ind'; intros x HM.
  inversion HM as [l' ts' x' H1 H2]; subst.
  pose (P := fun i (s : label -> label) => forall c, nth_error ts i = Some c ->
    In (Rel x (s [])) Γ /\
    (forall a u A, sub c a = Some u -> In A (root u) -> In (Fm (s a) A) Γ) /\
    (forall a i u, sub c (a ++ [i]) = Some u -> In (Rel (s a) (s (a ++ [i]))) Γ)).
  destruct (finite_choice (fun a : label => a) P (length ts)) as (f & Hf).
  { intros i Hi. destruct (nth_error ts i) as [c|] eqn:Ei.
    - assert (Hc : In c ts) by eauto using nth_error_In.
      destruct (H2 c Hc) as (y & Hy & Hm).
      destruct (IH c Hc y Hm) as (s & Hs & Ha & Hb). exists s.
      intros c' Hc'. assert (c' = c) as -> by congruence. rewrite Hs; auto.
    - exists (fun a => a). intros c Hc. congruence. }
  assert (Hf' : forall i c, nth_error ts i = Some c -> P i (f i)).
  { intros i c Hc. apply Hf. apply nth_error_Some. congruence. }
  exists (fun a => match a with [] => x | i :: a => f i a end). split; [auto|split].
  - intros [|i a] u A Hu Hp; simpl in Hu.
    + injection Hu as; subst. auto.
    + destruct (nth_error ts i) as [c|] eqn:Ei; [|discriminate].
      destruct (Hf' i c Ei c Ei) as (_ & Ha & _). eauto.
  - intros [|j a] i u Hu; simpl in Hu; simpl.
    + destruct (nth_error ts i) as [c|] eqn:Ei; [|discriminate].
      destruct (Hf' i c Ei c Ei) as (Hr & _). auto.
    + destruct (nth_error ts j) as [c|] eqn:Ei; [|discriminate].
      destruct (Hf' j c Ei c Ei) as (_ & _ & Hb). eauto.
Qed.

(** Lemma 2.4 for trees. *)
Theorem maps_prov X t Γ x : maps Γ t x -> prov X (seqt t) -> prov X Γ.
Proof.
  intros HM HP. destruct (maps_sub _ _ _ HM) as (s & _ & Ha & Hb).
  apply (prov_sub _ _ s _ HP). intros i Hi. apply in_map_iff in Hi. destruct Hi as (j & <- & Hj).
  destruct j as [a b|a A]; simpl.
  - apply seqt_rel in Hj. destruct Hj as (i & u & -> & Hu). eauto.
  - apply seqt_fm in Hj. destruct Hj as (u & Hu & Hp). eauto.
Qed.

(** ** Adding a new branch: [graft t a s] adds [s] as a new last child of [a] *)
Fixpoint upd_nth {A : Type} (i : nat) (f : A -> A) (l : list A) : list A :=
  match l, i with
  | [], _ => []
  | x :: l, 0 => f x :: l
  | x :: l, S i => x :: upd_nth i f l
  end.

Lemma nth_upd_nth {A} (f : A -> A) i l j :
  nth_error (upd_nth i f l) j =
  if Nat.eq_dec i j then option_map f (nth_error l j) else nth_error l j.
Proof.
  revert i j; induction l as [|x l IH]; intros [|i] [|j]; cbn [upd_nth nth_error option_map];
    try (destruct (Nat.eq_dec _ _); auto; lia).
  rewrite IH. destruct (Nat.eq_dec i j), (Nat.eq_dec (S i) (S j)); auto; lia.
Qed.

Lemma length_upd_nth {A} (f : A -> A) i l : length (upd_nth i f l) = length l.
Proof. revert i; induction l as [|x l IH]; intros [|i]; simpl; auto. Qed.

Fixpoint graft (t : tree) (a : label) (s : tree) : tree :=
  match a with
  | [] => Node (root t) (kids t ++ [s])
  | i :: a => Node (root t) (upd_nth i (fun c => graft c a s) (kids t))
  end.

Lemma root_graft t a s : root (graft t a s) = root t.
Proof. destruct a; auto. Qed.

(** The labels of [t] are still there, and their trees are extended. *)
Lemma sub_graft_at t a s u : sub t a = Some u ->
  sub (graft t a s) a = Some (Node (root u) (kids u ++ [s])).
Proof.
  revert t; induction a as [|i a IH]; intros t; simpl.
  - intros E; injection E as; subst; auto.
  - destruct (nth_error (kids t) i) as [c|] eqn:E; [|discriminate]. intros H.
    rewrite nth_upd_nth, E. destruct (Nat.eq_dec i i); [simpl; auto|congruence].
Qed.

Lemma sub_graft_new t a s u b : sub t a = Some u ->
  sub (graft t a s) (a ++ length (kids u) :: b) = sub s b.
Proof.
  intros H. rewrite sub_app, (sub_graft_at _ _ _ _ H). simpl.
  rewrite nth_error_app2, Nat.sub_diag; auto.
Qed.

(** What happens at an old address [b]. *)
Lemma sub_graft_old t a s u b v : sub t a = Some u -> sub t b = Some v ->
  (exists c, a = b ++ c /\ sub (graft t a s) b = Some (graft v c s)) \/
  sub (graft t a s) b = Some v.
Proof.
  revert t b; induction a as [|i a IH]; intros t b Ha Hb; simpl in Ha.
  - injection Ha as; subst. destruct b as [|j b]; simpl in *.
    + injection Hb as; subst. left; exists []; auto.
    + right. destruct (nth_error (kids u) j) as [c|] eqn:E; [|discriminate].
      rewrite nth_error_app1, E; auto. apply nth_error_Some; congruence.
  - destruct (nth_error (kids t) i) as [c|] eqn:E; [|discriminate].
    destruct b as [|j b].
    + simpl in Hb. injection Hb as; subst. left. exists (i :: a); auto.
    + cbn [sub graft kids] in *. rewrite nth_upd_nth. destruct (Nat.eq_dec i j) as [->|Hn].
      * rewrite E in *. cbn [option_map]. destruct (IH c b Ha Hb) as [(d & -> & H)|H]; auto.
        left. exists d; auto.
      * destruct (nth_error (kids t) j) as [c'|]; auto.
Qed.

Lemma sub_graft_inv t a s u b v : sub t a = Some u -> sub (graft t a s) b = Some v ->
  (exists w, sub t b = Some w) \/ (exists c, b = a ++ length (kids u) :: c /\ sub s c = Some v).
Proof.
  revert t b; induction a as [|i a IH]; intros t b Ha Hb; simpl in Ha.
  - injection Ha as; subst. destruct b as [|j b]; simpl in *; [left; eauto|].
    destruct (nth_error (kids u) j) as [c|] eqn:E.
    + left. rewrite nth_error_app1, E in Hb; eauto. apply nth_error_Some; congruence.
    + right. apply nth_error_None in E. rewrite nth_error_app2 in Hb; auto.
      destruct (j - length (kids u)) as [|k] eqn:Ek; simpl in Hb; [|destruct k; discriminate].
      exists b. split; auto. f_equal; lia.
  - destruct (nth_error (kids t) i) as [c|] eqn:E; [|discriminate].
    destruct b as [|j b]; [left; simpl; eauto|].
    cbn [sub graft kids] in *. rewrite nth_upd_nth in Hb. destruct (Nat.eq_dec i j) as [->|Hn].
    + rewrite E in *. cbn [option_map] in Hb. destruct (IH c b Ha Hb) as [?|(d & -> & H)]; auto.
      right. exists d; auto.
    + destruct (nth_error (kids t) j) as [c'|]; [eauto|discriminate].
Qed.

(** If [Γ] contains the sequent of [t], and also a branch that looks like [s] on
    top of [a], then [graft t a s] can be mapped into [Γ]. *)
Lemma maps_graft t Γ a u s y : incl (seqt t) Γ -> sub t a = Some u ->
  In (Rel a y) Γ -> maps Γ s y -> maps Γ (graft t a s) [].
Proof.
  intros HI Ha Hy Hs.
  assert (H : forall a2 a1 v, sub t a1 = Some v -> a = a1 ++ a2 -> maps Γ (graft v a2 s) a1).
  { induction a2 as [|i a2 IH]; intros a1 v Hv ->; simpl.
    - rewrite app_nil_r in *. constructor.
      + intros A Hp. apply HI, seqt_fm; eauto.
      + intros c Hc. apply in_app_iff in Hc. destruct Hc as [Hc|[<-|[]]]; [|eauto].
        apply In_nth_error in Hc. destruct Hc as (i & Hi).
        assert (Hc : sub t (a1 ++ [i]) = Some c) by (apply sub_snoc; eauto).
        exists (a1 ++ [i]). split; [apply HI, seqt_rel; eauto|eapply maps_seqt; eauto].
    - constructor.
      + intros A Hp. apply HI, seqt_fm; eauto.
      + intros c Hc. apply In_nth_error in Hc. destruct Hc as (j & Hj).
        rewrite nth_upd_nth in Hj. destruct (Nat.eq_dec i j) as [->|Hn].
        * destruct (nth_error (kids v) j) as [c'|] eqn:E; [|discriminate].
          simpl in Hj. injection Hj as; subst.
          assert (Hc : sub t (a1 ++ [j]) = Some c') by (apply sub_snoc; eauto).
          exists (a1 ++ [j]). split; [apply HI, seqt_rel; eauto|].
          apply IH; auto. now rewrite <- app_assoc.
        * assert (Hc : sub t (a1 ++ [j]) = Some c) by (apply sub_snoc; eauto).
          exists (a1 ++ [j]). split; [apply HI, seqt_rel; eauto|eapply maps_seqt; eauto]. }
  apply (H a []); auto.
Qed.

(** ** Simulations: the root goes to the root, and children go to children *)
Inductive sim : tree -> tree -> Prop :=
| sim_intro l ts l' ts' : incl l l' ->
    (forall t, In t ts -> exists t', In t' ts' /\ sim t t') -> sim (Node l ts) (Node l' ts').

Lemma sim_refl t : sim t t.
Proof.
  induction t as [l ts IH] using tree_ind'. constructor; [apply incl_refl|]. eauto.
Qed.

Lemma sim_inv t t' : sim t t' ->
  incl (root t) (root t') /\ forall c, In c (kids t) -> exists c', In c' (kids t') /\ sim c c'.
Proof. inversion 1; subst; auto. Qed.

Lemma sim_make t t' : incl (root t) (root t') ->
  (forall c, In c (kids t) -> exists c', In c' (kids t') /\ sim c c') -> sim t t'.
Proof. destruct t, t'; simpl; intros; constructor; auto. Qed.

Lemma sim_trans t : forall t' t'', sim t t' -> sim t' t'' -> sim t t''.
Proof.
  induction t as [l ts IH] using tree_ind'; intros t' t'' H1 H2.
  apply sim_inv in H1. apply sim_inv in H2. destruct H1 as (A1 & B1), H2 as (A2 & B2).
  apply sim_make; [eapply incl_tran; eauto|]. intros c Hc.
  destruct (B1 c Hc) as (c' & Hc' & H'). destruct (B2 c' Hc') as (c'' & Hc'' & H'').
  exists c''; split; eauto.
Qed.

Lemma sim_Desc d t s : Desc d t s -> forall t', sim t t' -> exists s', Desc d t' s' /\ sim s s'.
Proof.
  induction 1 as [t|d t c s Hc _ IH]; intros t' Hs.
  - exists t'; split; auto. constructor.
  - apply sim_inv in Hs. destruct Hs as (_ & Hk). destruct (Hk c Hc) as (c' & Hc' & Hs).
    destruct (IH c' Hs) as (s' & Hd & Hs'). exists s'; split; auto. econstructor; eauto.
Qed.

Definition sim_dec : forall t t', dec (sim t t').
Proof.
  apply (tree_rectT (fun t => forall t', dec (sim t t'))). intros l ts IH [l' ts'].
  destruct (incl_dec l l') as [HI|HI]; [|right; inversion 1; auto].
  destruct (AllT_forall_dec (fun t => exists t', In t' ts' /\ sim t t') ts) as [H|H].
  - induction IH as [|t ts Ht _ IHts]; constructor; auto.
    destruct (list_exists_dec (sim t) Ht ts') as [(t' & H1 & H2)|H]; [left; eauto|right].
    intros (t' & H1 & H2). apply (H t'); auto.
  - left; constructor; auto.
  - right. inversion 1; subst. destruct H as (a & Ha & HN). auto.
Defined.

Lemma sim_graft t a s : sim t (graft t a s).
Proof.
  revert t; induction a as [|i a IH]; intros t; apply sim_make; simpl; try apply incl_refl.
  - intros c Hc. exists c. rewrite in_app_iff. auto using sim_refl.
  - intros c Hc. apply In_nth_error in Hc. destruct Hc as (j & Hj).
    destruct (Nat.eq_dec i j) as [->|Hn].
    + exists (graft c a s); split; auto.
      apply nth_error_In with j. rewrite nth_upd_nth, Hj.
      destruct (Nat.eq_dec j j); [auto|congruence].
    + exists c; split; auto using sim_refl. apply nth_error_In with j. rewrite nth_upd_nth, Hj.
      destruct (Nat.eq_dec i j); [congruence|auto].
Qed.

(** Adding the same branch after another one. *)
Lemma sim_graft_graft t a s b : sim (graft t a s) (graft (graft t a b) a s).
Proof.
  revert t; induction a as [|i a IH]; intros t; apply sim_make; simpl; try apply incl_refl.
  - intros c Hc. exists c. rewrite !in_app_iff in *. simpl in *. intuition auto using sim_refl.
  - intros c Hc. apply In_nth_error in Hc. destruct Hc as (j & Hj). rewrite nth_upd_nth in Hj.
    destruct (Nat.eq_dec i j) as [->|Hn].
    + destruct (nth_error (kids t) j) as [c'|] eqn:E; [|discriminate]. simpl in Hj.
      injection Hj as; subst. exists (graft (graft c' a b) a s). split; auto.
      apply nth_error_In with j. rewrite !nth_upd_nth, E.
      destruct (Nat.eq_dec j j); [auto|congruence].
    + exists c; split; auto using sim_refl. apply nth_error_In with j.
      rewrite !nth_upd_nth. destruct (Nat.eq_dec i j); [congruence|auto].
Qed.

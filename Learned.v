(** * Homomorphisms, stretchings, loops, and the Copy Lemma
    (Sections 3.3 and 3.4 of the paper, and Lemma 6.2) *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Trees Premises.
Import ListNotations.

(** ** Congruence modulo [e]: this is ≡ in the paper, with e = n - m, or e = b - a in Section 8. *)
Definition cong (e i j : nat) : Prop := exists x y, i + x * e = j + y * e.

Lemma cong_refl e i : cong e i i.
Proof. exists 0, 0; auto. Qed.
Lemma cong_sym e i j : cong e i j -> cong e j i.
Proof. intros (x & y & H). exists y, x; auto. Qed.
Lemma cong_trans e i j k : cong e i j -> cong e j k -> cong e i k.
Proof. intros (x & y & H) (u & v & H'). exists (x + u), (y + v). lia. Qed.
Lemma cong_add e i j k l : cong e i j -> cong e k l -> cong e (i + k) (j + l).
Proof. intros (x & y & H) (u & v & H'). exists (x + u), (y + v). lia. Qed.
Lemma cong_S e i j : cong e i j -> cong e (S i) (S j).
Proof. intros (x & y & H). exists x, y. lia. Qed.
Lemma cong_cancel e i j k : cong e (k + i) (k + j) -> cong e i j.
Proof. intros (x & y & H). exists x, y. lia. Qed.

Lemma cong_mod e i j : 0 < e -> (cong e i j <-> i mod e = j mod e).
Proof.
  intros He. split.
  - intros (x & y & H). rewrite <- (Nat.Div0.mod_add i x e), <- (Nat.Div0.mod_add j y e).
    now rewrite H.
  - intros H. exists (j / e), (i / e).
    rewrite (Nat.div_mod_eq i e) at 1. rewrite (Nat.div_mod_eq j e) at 2. rewrite H. lia.
Qed.

Definition cong_dec e (He : 0 < e) i j : dec (cong e i j).
Proof.
  destruct (Nat.eq_dec (i mod e) (j mod e)) as [H|H]; [left|right]; rewrite cong_mod; auto.
Defined.

(** ** Homomorphisms (Definition 3.7)

    [hits e Θ t]: there is a homomorphism from the tree [Θ] to [t] that maps the root of
    [Θ] to the root of [t].  Children go to proper descendants, at a distance
    congruent to 1. *)
Inductive hits (e : nat) : tree -> tree -> Prop :=
| hits_intro l ks t :
    incl l (root t) ->
    (forall k, In k ks -> exists d s, Desc (S d) t s /\ cong e (S d) 1 /\ hits e k s) ->
    hits e (Node l ks) t.

(** Notation 3.10: if [s] is T(v) and [t] is T(x), then [emb e s i t] is T(v) ⊑_i T(x), and
    [embp e s i t] is T(v) ⊑_i T⁺(x), where v is mapped to a proper descendant of x. *)
Definition emb (e : nat) (Θ : tree) (i : nat) (t : tree) : Prop :=
  exists d s, Desc d t s /\ cong e d i /\ hits e Θ s.
Definition embp (e : nat) (Θ : tree) (i : nat) (t : tree) : Prop :=
  exists d s, Desc (S d) t s /\ cong e (S d) i /\ hits e Θ s.

(** [into e Θ t] is Θ ⊑ Γ, if [t] is the tree of Γ. *)
Definition into (e : nat) (Θ t : tree) : Prop := exists d s, Desc d t s /\ hits e Θ s.

Lemma hits_inv e Θ t : hits e Θ t -> incl (root Θ) (root t) /\
  forall k, In k (kids Θ) -> embp e k 1 t.
Proof. inversion 1; subst; split; auto. Qed.

Lemma hits_make e Θ t : incl (root Θ) (root t) ->
  (forall k, In k (kids Θ) -> embp e k 1 t) -> hits e Θ t.
Proof. destruct Θ; simpl; intros; constructor; auto. Qed.

Lemma hits_sim e Θ : forall t t', hits e Θ t -> sim t t' -> hits e Θ t'.
Proof.
  induction Θ as [l ks IH] using tree_ind'; intros t t' H Hs.
  apply hits_inv in H. destruct H as (H1 & H2). simpl in *.
  constructor; [eapply incl_tran; [apply H1|apply (sim_inv _ _ Hs)]|].
  intros k Hk. destruct (H2 k Hk) as (d & s & Hd & Hc & H).
  destruct (sim_Desc _ _ _ Hd _ Hs) as (s' & Hd' & Hs'). eauto 6.
Qed.

Lemma hits_refl e Θ : hits e Θ Θ.
Proof.
  induction Θ as [l ks IH] using tree_ind'. constructor; [apply incl_refl|].
  intros k Hk. exists 0, k. split; [apply Desc_kid; auto|]. split; auto using cong_refl.
Qed.

Lemma hits_Desc e Θ t : hits e Θ t -> forall d k, Desc d Θ k ->
  exists d' s, Desc d' t s /\ cong e d' d /\ (d = 0 -> d' = 0) /\ (d' = 0 -> d = 0) /\ hits e k s.
Proof.
  intros H d k Hd. revert t H. induction Hd as [Θ|d Θ c k Hc _ IH]; intros t H.
  - exists 0, t. split; [constructor|]. auto using cong_refl.
  - apply hits_inv in H. destruct H as (_ & H). destruct (H c Hc) as (j & s & Hj & Hcg & Hh).
    destruct (IH s Hh) as (d' & s' & Hd' & Hcg' & _ & _ & Hh').
    exists (S j + d'), s'. split; [eapply Desc_trans; eauto|].
    split; [apply (cong_add e (S j) 1 d' d); auto|]. split; [lia|split; [lia|auto]].
Qed.

(** Homomorphisms can be composed. *)
Lemma hits_trans e Θ : forall t u, hits e Θ t -> hits e t u -> hits e Θ u.
Proof.
  induction Θ as [l ks IH] using tree_ind'; intros t u H1 H2.
  apply hits_inv in H1. destruct H1 as (A1 & B1). simpl in *.
  constructor; [eapply incl_tran; [apply A1|apply (hits_inv _ _ _ H2)]|].
  intros k Hk. destruct (B1 k Hk) as (d & s & Hd & Hc & H).
  destruct (hits_Desc _ _ _ H2 _ _ Hd) as (d' & s' & Hd' & Hc' & _ & H0 & H').
  destruct d' as [|d']; [lia|]. exists d', s'. split; [auto|split; eauto using cong_trans].
Qed.

Lemma into_trans e Θ t u : into e Θ t -> into e t u -> into e Θ u.
Proof.
  intros (d & s & Hd & H) (d' & s' & Hd' & H').
  destruct (hits_Desc _ _ _ H' _ _ Hd) as (d'' & s'' & Hd'' & _ & _ & _ & H'').
  exists (d' + d''), s''. split; [eapply Desc_trans; eauto|eapply hits_trans; eauto].
Qed.

Lemma into_refl e Θ : into e Θ Θ.
Proof. exists 0, Θ. split; [constructor|apply hits_refl]. Qed.

Lemma into_sim e Θ t t' : into e Θ t -> sim t t' -> into e Θ t'.
Proof.
  intros (d & s & Hd & H) Hs. destruct (sim_Desc _ _ _ Hd _ Hs) as (s' & Hd' & Hs').
  exists d, s'. split; eauto using hits_sim.
Qed.

Lemma emb_sim e Θ i t t' : emb e Θ i t -> sim t t' -> emb e Θ i t'.
Proof.
  intros (d & s & Hd & Hc & H) Hs. destruct (sim_Desc _ _ _ Hd _ Hs) as (s' & Hd' & Hs').
  exists d, s'. split; eauto using hits_sim.
Qed.

Lemma embp_sim e Θ i t t' : embp e Θ i t -> sim t t' -> embp e Θ i t'.
Proof.
  intros (d & s & Hd & Hc & H) Hs. destruct (sim_Desc _ _ _ Hd _ Hs) as (s' & Hd' & Hs').
  exists d, s'. split; eauto using hits_sim.
Qed.

Lemma embp_kid e Θ i t c : In c (kids t) -> emb e Θ i c -> embp e Θ (S i) t.
Proof.
  intros Hc (d & s & Hd & Hcg & H). exists d, s. split; [econstructor; eauto|].
  split; auto using cong_S.
Qed.

Lemma embp_emb e Θ i t : embp e Θ i t -> emb e Θ i t.
Proof. intros (d & s & H). exists (S d), s; auto. Qed.

(** What it means to be a descendant of [t], in terms of what is a proper descendant of [t]
    (see the proof of Lemma 4.2). *)
Lemma emb_split e Θ i t : emb e Θ i t <-> embp e Θ i t \/ (cong e 0 i /\ hits e Θ t).
Proof.
  split.
  - intros ([|d] & s & Hd & Hc & H).
    + apply Desc_inv_0 in Hd; subst. auto.
    + left. exists d, s; auto.
  - intros [H|(Hc & H)]; [now apply embp_emb|]. exists 0, t. split; [constructor|auto].
Qed.

(** ** Stretchings (Definition 3.8)

    A stretched atom is a path whose inner labels do not carry any formulas.
    So the stretching of a tree is again a tree. *)
Fixpoint pad (j : nat) (t : tree) : tree :=
  match j with 0 => t | S j => Node [] [pad j t] end.

Inductive stretch (e : nat) : tree -> tree -> Prop :=
| stretch_intro l ts ts' :
    Forall2 (fun c c' => exists j d, cong e (S j) 1 /\ stretch e c d /\ c' = pad j d) ts ts' ->
    stretch e (Node l ts) (Node l ts').

(** Strongly provable: all stretchings are provable. *)
Definition strong (X : axioms) (e : nat) (Θ : tree) : Prop :=
  forall Θ', stretch e Θ Θ' -> prov X (seqt Θ').

Lemma stretch_inv e t t' : stretch e t t' -> root t' = root t /\
  Forall2 (fun c c' => exists j d, cong e (S j) 1 /\ stretch e c d /\ c' = pad j d) (kids t) (kids t').
Proof. inversion 1; subst; auto. Qed.

Lemma stretch_make e l ts ts' :
  Forall2 (fun c c' => exists j d, cong e (S j) 1 /\ stretch e c d /\ c' = pad j d) ts ts' ->
  stretch e (Node l ts) (Node l ts').
Proof. apply stretch_intro. Qed.

Lemma stretch_refl e t : stretch e t t.
Proof.
  induction t as [l ts IH] using tree_ind'. constructor.
  induction ts as [|t ts IHts]; constructor.
  - exists 0, t. split; [apply cong_refl|]. split; [apply IH; simpl; auto|auto].
  - apply IHts. intros; apply IH; simpl; auto.
Qed.

Lemma Forall2_nth {A B} (R : A -> B -> Prop) l l' : Forall2 R l l' ->
  forall i a, nth_error l i = Some a -> exists b, nth_error l' i = Some b /\ R a b.
Proof.
  induction 1; intros [|i] a; simpl; try discriminate; eauto.
  intros E; injection E as; subst; eauto.
Qed.

Lemma Forall2_upd {A B} (R : A -> B -> Prop) (f : A -> A) (g : B -> B) l l' : Forall2 R l l' ->
  forall i, (forall a b, nth_error l i = Some a -> nth_error l' i = Some b -> R a b -> R (f a) (g b)) ->
  Forall2 R (upd_nth i f l) (upd_nth i g l').
Proof.
  induction 1 as [|a b l l' HR H IH]; intros i Hi; [destruct i; constructor|].
  destruct i as [|i]; simpl; constructor; auto.
Qed.

Lemma sub_pad j d a : sub (pad j d) (repeat 0 j ++ a) = sub d a.
Proof. induction j; simpl; auto. Qed.

Lemma graft_pad j d a s : graft (pad j d) (repeat 0 j ++ a) s = pad j (graft d a s).
Proof. induction j as [|j IH]; simpl; auto. now rewrite IH. Qed.

(** For every label of [t] there is the same label in the stretching, and a new
    branch can be added at both. *)
Lemma stretch_addr e : forall a t t' u, stretch e t t' -> sub t a = Some u ->
  exists a' u', sub t' a' = Some u' /\ stretch e u u' /\
    length a <= length a' /\ cong e (length a') (length a) /\ (a = [] -> a' = []) /\
    forall s s', stretch e s s' -> stretch e (graft t a s) (graft t' a' s').
Proof.
  induction a as [|i a IH]; intros t t' u Hs Hu; simpl in Hu.
  - injection Hu as; subst. exists [], t'. simpl. split; [auto|]. split; [auto|].
    split; [auto|]. split; [apply cong_refl|]. split; [auto|].
    intros s s' Hss. apply stretch_inv in Hs. destruct Hs as (-> & Hk). constructor.
    apply Forall2_app; auto. constructor; [|constructor]. exists 0, s'.
    split; [apply cong_refl|auto].
  - destruct (nth_error (kids t) i) as [c|] eqn:Ei; [|discriminate].
    apply stretch_inv in Hs. destruct Hs as (Hr & Hk).
    destruct (Forall2_nth _ _ _ Hk _ _ Ei) as (c' & Hc' & j & d & Hj & Hd & ->).
    destruct (IH c d u Hd Hu) as (a' & u' & Ha & Hu' & Hl & Hcg & _ & Hg).
    exists (i :: repeat 0 j ++ a'), u'. simpl. rewrite Hc', sub_pad.
    split; [auto|]. split; [auto|]. rewrite length_app, repeat_length.
    split; [lia|]. split.
    { apply (cong_add e (S j) 1 (length a') (length a)); auto. }
    split; [discriminate|]. intros s s' Hss. rewrite Hr. constructor.
    apply Forall2_upd; auto. intros x y Hx Hy _.
    assert (x = c) as -> by congruence. assert (y = pad j d) as -> by congruence.
    exists j, (graft d a' s'). rewrite graft_pad. auto.
Qed.

(** ** Transfer (Lemma 6.2) *)

(** Some stretching of [t] can be mapped into [Γ]. *)
Definition smaps (e : nat) (Γ : sequent) (t : tree) (x : label) : Prop :=
  exists t', stretch e t t' /\ maps Γ t' x.

Lemma strong_smaps X e Θ Γ x : strong X e Θ -> smaps e Γ Θ x -> prov X Γ.
Proof. intros HΘ (Θ' & Hs & Hm). eapply maps_prov; eauto. Qed.

Lemma maps_pad T Γ k : incl (seqt T) Γ -> forall c a u s, sub T a = Some u -> sub u c = Some s ->
  forall j, length c = S j -> maps Γ k (a ++ c) ->
  exists y, In (Rel a y) Γ /\ maps Γ (pad j k) y.
Proof.
  intros HI. induction c as [|i c IH]; intros a u s Hu Hs j Hj Hm; [discriminate|].
  simpl in Hs. destruct (nth_error (kids u) i) as [v|] eqn:E; [|discriminate].
  assert (Hv : sub T (a ++ [i]) = Some v) by (apply sub_snoc; eauto).
  assert (Hr : In (Rel a (a ++ [i])) Γ) by (apply HI, seqt_rel; eauto).
  exists (a ++ [i]). split; auto.
  change (i :: c) with ([i] ++ c) in Hm. rewrite app_assoc in Hm.
  simpl in Hj. injection Hj as Hj. destruct j as [|j].
  - destruct c; [|discriminate]. rewrite app_nil_r in Hm. auto.
  - destruct (IH (a ++ [i]) v s Hv Hs j Hj Hm) as (y & Hy & Hmy).
    simpl. constructor; [simpl; tauto|]. intros t [<-|[]]. eauto.
Qed.

Lemma Forall2_choice {A B} (R : A -> B -> Prop) (Q : B -> Prop) l :
  (forall a, In a l -> exists b, R a b /\ Q b) ->
  exists l', Forall2 R l l' /\ forall b, In b l' -> Q b.
Proof.
  induction l as [|a l IH]; intros H.
  - exists []; split; [constructor|simpl; tauto].
  - destruct IH as (l' & H1 & H2); [intros; apply H; simpl; auto|].
    destruct (H a) as (b & Hb & Hq); [simpl; auto|]. exists (b :: l'). split; [constructor; auto|].
    intros c [<-|Hc]; auto.
Qed.

Lemma hits_smaps e T' Γ : incl (seqt T') Γ -> forall Θ t t' a, hits e Θ t -> stretch e t t' ->
  sub T' a = Some t' -> smaps e Γ Θ a.
Proof.
  intros HI. induction Θ as [l ks IH] using tree_ind'; intros t t' a Hh Hs Ha.
  apply hits_inv in Hh. destruct Hh as (H1 & H2). simpl in *.
  destruct (Forall2_choice
    (fun c c' => exists j d, cong e (S j) 1 /\ stretch e c d /\ c' = pad j d)
    (fun c' => exists y, In (Rel a y) Γ /\ maps Γ c' y) ks) as (ks' & Hf & Hm).
  - intros k Hk. destruct (H2 k Hk) as (d & s & Hd & Hc & Hh).
    destruct (Desc_sub _ _ _ Hd) as (b & Hlb & Hb).
    destruct (stretch_addr e b t t' s Hs Hb) as (b' & s' & Hb' & Hs' & Hl & Hcg & _ & _).
    assert (Hab : sub T' (a ++ b') = Some s') by (rewrite sub_app, Ha; auto).
    destruct (IH k Hk s s' (a ++ b') Hh Hs' Hab) as (k' & Hk' & Hmk).
    destruct (length b') as [|j] eqn:Ej; [lia|].
    destruct (maps_pad T' Γ k' HI b' a t' s' Ha Hb' j Ej Hmk) as (y & Hy & Hmy).
    exists (pad j k'). split; [|eauto]. exists j, k'. split; auto.
    rewrite Hlb in Hcg. eauto using cong_trans.
  - exists (Node l ks'). split; [constructor; auto|]. constructor; auto.
    intros A Hp. apply HI, seqt_fm. exists t'. split; auto.
    destruct (stretch_inv _ _ _ Hs) as (-> & _). auto.
Qed.

Theorem transfer X e Θ Δ : strong X e Θ -> into e Θ Δ -> strong X e Δ.
Proof.
  intros HΘ (d & s & Hd & Hh) Δ' HM.
  destruct (Desc_sub _ _ _ Hd) as (a & _ & Ha).
  destruct (stretch_addr e a Δ Δ' s HM Ha) as (a' & s' & Ha' & Hs' & _).
  apply (strong_smaps X e Θ (seqt Δ') a'); auto.
  eapply hits_smaps; eauto using incl_refl.
Qed.

(** ** Learned sequents, blocked and open sequents (Definition 3.9) *)
Section Search.
Variable e : nat.            (* the modulus *)
Variable S0 : list form.     (* the subformulas of F *)

(** Semi-saturated and not axiomatic (see SemiSat.v).  So for such a sequent, blocked means
    that there is a homomorphism from a learned sequent. *)
Definition good (t : tree) : Prop :=
  forall d s, Desc d t s -> In (root s) (types S0) /\ forall c, In c (kids s) -> coh (root s) (root c).

Definition blocked (P : list tree) (t : tree) : Prop := exists Θ, In Θ P /\ into e Θ t.
Definition open (P : list tree) (t : tree) : Prop := good t /\ ~ blocked P t.

Lemma good_Desc t d s : good t -> Desc d t s -> good s.
Proof. intros H Hd d' s' Hd'. apply (H (d + d')). eapply Desc_trans; eauto. Qed.

Lemma good_make t : In (root t) (types S0) -> (forall c, In c (kids t) -> coh (root t) (root c) /\ good c) ->
  good t.
Proof.
  intros H1 H2 d s Hd. inversion Hd as [|d' ? c ? Hc Hd']; subst.
  - split; auto. intros c Hc. apply H2; auto.
  - apply (H2 c Hc) in Hd'. auto.
Qed.

Lemma good_inv t : good t -> In (root t) (types S0) /\ forall c, In c (kids t) -> coh (root t) (root c) /\ good c.
Proof.
  intros H. destruct (H 0 t (D0 t)) as (H1 & H2). split; auto. intros c Hc. split; auto.
  eapply good_Desc; eauto using Desc_kid.
Qed.

(** ** Loops (Notation 3.10 and Definition 3.11)

    [LX P] contains T(v) for all v ∈ X_P, i.e., for all labels v of learned sequents.
    [pdesc P s t] is x ◁_P y (y could be a child of x), if [s] is T(x) and [t] is T(y).  This
    only depends on these two trees. *)
Definition LX (P : list tree) : list tree := flat_map subtrees P.

Definition pdesc (P : list tree) (s t : tree) : Prop :=
  coh (root s) (root t) /\                                                   (* (P1) *)
  forall v, In v (LX P) -> forall i, emb e v i t -> embp e v (S i) s.        (* (P2) *)

Lemma LX_kids P v w : In v (LX P) -> In w (kids v) -> In w (LX P).
Proof.
  unfold LX. rewrite !in_flat_map. intros (Θ & HΘ & Hv) Hw. exists Θ; split; auto.
  apply subtrees_spec in Hv. apply subtrees_spec. destruct Hv as (d & Hd).
  exists (d + 1). eapply Desc_trans; eauto using Desc_kid.
Qed.

Lemma LX_root P Θ : In Θ P -> In Θ (LX P).
Proof.
  intros H. apply in_flat_map. exists Θ; split; auto. apply subtrees_spec. exists 0; constructor.
Qed.

(** Lemma 3.12 *)
Lemma pdesc_child P s c : good s -> In c (kids s) -> pdesc P s c.
Proof.
  intros H Hc. split; [apply (good_inv _ H); auto|]. intros v _ i. now apply embp_kid.
Qed.

(** ** The Copy Lemma (Lemma 3.14)

    [copies P Δ s s']: every label of the tree [s] is a copy of a label of [Δ], such that
    the root is a copy of the root of [s'], and the children respect ◁_P. *)
Inductive copies (P : list tree) (Δ : tree) : tree -> tree -> Prop :=
| copies_intro s s' :
    (exists d, Desc d Δ s') ->
    root s = root s' ->                                                        (* (C1) *)
    (forall c, In c (kids s) -> exists c', copies P Δ c c' /\ pdesc P s' c') ->  (* (C2) *)
    copies P Δ s s'.

(** Claim 2 in the proof of the Copy Lemma *)
Lemma copies_emb P Δ : forall v, In v (LX P) -> forall d s s' u,
  copies P Δ s s' -> Desc d s u -> hits e v u -> emb e v d s'.
Proof.
  induction v as [l ws IHv] using tree_ind'. intros Hv.
  induction d as [|d IHd]; intros s s' u Hc Hd Hh.
  - (* v is mapped to the root *)
    apply Desc_inv_0 in Hd; subst u. apply emb_split. right. split; [apply cong_refl|].
    apply hits_inv in Hh. destruct Hh as (H1 & H2). inversion Hc as [? ? _ Hr Hk]; subst.
    apply hits_make; simpl in *; [now rewrite <- Hr|].
    intros w Hw. destruct (H2 w Hw) as (j & u & Hj & Hcg & Hh).
    apply Desc_inv_S in Hj. destruct Hj as (c & Hc1 & Hc2).
    destruct (Hk c Hc1) as (c' & Hcc & _ & Ha).
    assert (Hw' : In w (LX P)) by (eapply LX_kids; eauto).
    assert (Hemb : emb e w j c') by (eapply IHv; eauto).
    destruct (Ha w Hw' j Hemb) as (d' & u' & Hd' & Hcg' & Hh').
    exists d', u'. eauto using cong_trans.
  - (* v is mapped to a proper descendant *)
    apply Desc_inv_S in Hd. destruct Hd as (c & Hc1 & Hc2).
    inversion Hc as [? ? _ Hr Hk]; subst.
    destruct (Hk c Hc1) as (c' & Hcc & _ & Ha).
    apply embp_emb, Ha; auto. eapply IHd; eauto.
Qed.

Lemma copies_good P Δ : good Δ -> forall s s', copies P Δ s s' -> good s.
Proof.
  intros HM. induction s as [l ts IH] using tree_ind'; intros s' Hc.
  inversion Hc as [? ? (d & Hd) Hr Hk]; subst. simpl in *. apply good_make; simpl.
  - rewrite Hr. apply (HM _ _ Hd).
  - intros c Hc'. destruct (Hk c Hc') as (c' & Hcc & (H1 & _)). split; [|eauto].
    rewrite Hr. inversion Hcc as [? ? _ Hr' _]; subst. now rewrite Hr'.
Qed.

Theorem copy_lemma P Δ Λ Δ' : open P Δ -> copies P Δ Λ Δ' -> open P Λ.
Proof.
  intros (HM & HB) Hc. split; [eapply copies_good; eauto|].
  intros (Θ & HΘ & d & s & Hd & Hh). apply HB. exists Θ; split; auto.
  assert (He : emb e Θ d Δ') by (eapply copies_emb; eauto using LX_root).
  destruct He as (d' & s' & Hd' & _ & Hh'). inversion Hc as [? ? (d0 & Hd0) _ _]; subst.
  exists (d0 + d'), s'. split; auto. eapply Desc_trans; eauto.
Qed.

(** The Copy Lemma as it is stated in the paper, with a map from labels to labels. *)
Corollary copy_lemma_map P Δ Λ (m : label -> label) :
  open P Δ ->
  (forall a s, sub Λ a = Some s -> exists s', sub Δ (m a) = Some s' /\ root s = root s') ->
  (forall a i s s' t', sub Λ (a ++ [i]) = Some s -> sub Δ (m a) = Some s' ->
     sub Δ (m (a ++ [i])) = Some t' -> pdesc P s' t') ->
  open P Λ.
Proof.
  intros HM C1 C2.
  assert (H : forall s a, sub Λ a = Some s -> exists s', sub Δ (m a) = Some s' /\ copies P Δ s s').
  { induction s as [l ts IH] using tree_ind'; intros a Ha.
    destruct (C1 a _ Ha) as (s' & Hs' & Hr). exists s'. split; auto.
    constructor; auto.
    - eexists; eapply sub_Desc; eauto.
    - intros c Hc. simpl in Hc. pose proof Hc as Hc'. apply In_nth_error in Hc. destruct Hc as (i & Hi).
      assert (Hai : sub Λ (a ++ [i]) = Some c) by (apply sub_snoc; eauto).
      destruct (IH c Hc' _ Hai) as (c' & Hsc & Hcc). exists c'. split; auto. eapply C2; eauto. }
  destruct (H Λ []) as (s' & _ & Hc); auto. eapply copy_lemma; eauto.
Qed.

(** ** Everything is decidable *)
Hypothesis e_pos : 0 < e.

Definition desc_ex_dec (t : tree) (Q : nat -> tree -> Prop) (Qd : forall d s, dec (Q d s)) :
  dec (exists d s, Desc d t s /\ Q d s).
Proof.
  destruct (list_exists_dec (fun q => Q (fst q) (snd q)) (fun q => Qd (fst q) (snd q)) (descs t))
    as [((d & s) & H1 & H2)|H]; [left|right].
  - exists d, s. split; auto. now apply descs_spec.
  - intros (d & s & H1 & H2). apply (H (d, s)); auto. now apply descs_spec.
Defined.

Definition desc_exS_dec (t : tree) (Q : nat -> tree -> Prop) (Qd : forall d s, dec (Q d s)) :
  dec (exists d s, Desc (S d) t s /\ Q (S d) s).
Proof.
  destruct (desc_ex_dec t (fun d s => d <> 0 /\ Q d s)) as [H|H].
  - intros d s. apply and_dec; auto. destruct d; [right; lia|left; lia].
  - left. destruct H as ([|d] & s & H1 & H2 & H3); [lia|eauto].
  - right. intros (d & s & H1 & H2). apply H. exists (S d), s; auto.
Defined.

Definition hits_dec : forall Θ t, dec (hits e Θ t).
Proof.
  apply (tree_rectT (fun Θ => forall t, dec (hits e Θ t))). intros l ks IH t.
  destruct (incl_dec l (root t)) as [H1|H1]; [|right; intros H; apply hits_inv in H; tauto].
  destruct (AllT_forall_dec (fun k => embp e k 1 t) ks) as [H2|H2].
  - induction IH as [|k ks Hk _ IHks]; constructor; auto.
    apply (desc_exS_dec t (fun d s => cong e d 1 /\ hits e k s)).
    intros d s. apply and_dec; auto. apply cong_dec; auto.
  - left. constructor; auto.
  - right. intros H. apply hits_inv in H. destruct H as (_ & H).
    destruct H2 as (k & Hk & HN). apply HN, H, Hk.
Defined.

Definition emb_dec Θ i t : dec (emb e Θ i t).
Proof.
  apply (desc_ex_dec t (fun d s => cong e d i /\ hits e Θ s)).
  intros d s. apply and_dec; [apply cong_dec; auto|apply hits_dec].
Defined.

Definition embp_dec Θ i t : dec (embp e Θ i t).
Proof.
  apply (desc_exS_dec t (fun d s => cong e d i /\ hits e Θ s)).
  intros d s. apply and_dec; [apply cong_dec; auto|apply hits_dec].
Defined.

Definition into_dec Θ t : dec (into e Θ t).
Proof. apply (desc_ex_dec t (fun d s => hits e Θ s)). intros d s. apply hits_dec. Defined.

Definition blocked_dec P t : dec (blocked P t).
Proof. apply existsb_dec. intros Θ. apply into_dec. Defined.

Lemma emb_cong Θ i j t : cong e i j -> emb e Θ i t -> emb e Θ j t.
Proof. intros H (d & s & H1 & H2 & H3). exists d, s; eauto using cong_trans. Qed.
Lemma embp_cong Θ i j t : cong e i j -> embp e Θ i t -> embp e Θ j t.
Proof. intros H (d & s & H1 & H2 & H3). exists d, s; eauto using cong_trans. Qed.

Lemma cong_small i : exists j, j < e /\ cong e i j.
Proof.
  exists (i mod e). split; [apply Nat.mod_upper_bound; lia|].
  apply cong_mod; auto. now rewrite Nat.Div0.mod_mod.
Qed.

Definition pdesc_dec P s t : dec (pdesc P s t).
Proof.
  apply and_dec; [apply coh_dec|].
  destruct (forallb_dec (fun v => forall i, In i (seq 0 e) -> emb e v i t -> embp e v (S i) s)
    (fun v => forallb_dec _ (fun i => imp_dec (emb_dec v i t) (embp_dec v (S i) s)) (seq 0 e))
    (LX P)) as [H|H]; [left|right].
  - intros v Hv i Hi. destruct (cong_small i) as (j & Hj & Hc).
    apply (embp_cong v (S j)); [apply cong_S, cong_sym, Hc|].
    apply H; auto; [apply in_seq; lia|]. eapply emb_cong; eauto.
  - intros H'. apply H. intros v Hv i _. apply H'; auto.
Defined.

End Search.

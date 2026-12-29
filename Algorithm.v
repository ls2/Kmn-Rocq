(** * The proof search algorithm for pseudo-transitive logics (Algorithm 3.19),
    its termination (Theorem 4.5), completeness (Theorem 5.1) and soundness (Theorem 6.4)

    This is done for a finite set [X] of axioms as in Section 8.2, that contains a
    pseudo-transitive axiom (a,b), such that m >= a for all (m,n) in [X] with n >= 1.
    Sections 3 to 6 are the case X = {(m,n)} with a = m and b = n. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Learned Soundness
  Kruskal Star Search Termination.
Import ListNotations.

(** The subformulas of [F], without repetitions. *)
Definition sf (F : form) : list form := nodup form_eq_dec (subf F).

Lemma sf_In F A : In A (sf F) <-> In A (subf F).
Proof. apply nodup_In. Qed.

Lemma sf_closed F : closedp (sf F).
Proof.
  intros A HA. apply sf_In in HA. destruct A; auto; rewrite !sf_In; split;
    (eapply subf_trans; [|exact HA]); simpl; right; apply in_app_iff; auto using subf_refl.
Qed.

Lemma sf_modal F : mok (sf F) (sf F).
Proof.
  intros A [HA|HA]; rewrite sf_In in *; (eapply subf_trans; [|exact HA]); simpl; right; apply subf_refl.
Qed.

Lemma sf_ne F : sf F <> [].
Proof. intros E. assert (H : In F (sf F)) by (apply sf_In, subf_refl). rewrite E in H. destruct H. Qed.

(** The smallest number with a decidable property. *)
Lemma least (Q : nat -> Prop) (Qd : forall k, dec (Q k)) n : Q n ->
  { k | k <= n /\ Q k /\ forall k', k' < k -> ~ Q k' }.
Proof.
  revert Q Qd; induction n as [|n IH]; intros Q Qd H.
  - exists 0. split; [auto|split; [auto|lia]].
  - destruct (Qd 0) as [H0|H0]; [exists 0; split; [lia|split; [auto|lia]]|].
    destruct (IH (fun k => Q (S k)) (fun k => Qd (S k)) H) as (k & H1 & H2 & H3).
    exists (S k). split; [lia|split; [auto|]]. intros [|k'] Hk; [auto|apply H3; lia].
Defined.

Section Algorithm.
Variable X : list (nat * nat).
Variables a b : nat.
Hypothesis Hab : In (a, b) X.
Hypothesis Ha : 1 <= a.
Hypothesis Hlt : a < b.
Hypothesis Hcond : forall m n, In (m, n) X -> 1 <= m /\ (n = 0 \/ a <= m).
Variable F : form.

Notation e := (b - a).
Notation X' := (of_list X).
Notation S0 := (sf F).

Lemma e_pos : 0 < e.
Proof. lia. Qed.
Lemma X_pos m n : In (m, n) X -> 1 <= m.
Proof. intros H. apply (Hcond m n H). Qed.

(** ** Algorithm 3.19

    A state consists of the learned sequents, and of the current sequent together with
    all its earlier versions.  The empty list means that we are in Step (1). *)
Definition state : Type := list tree * list sq.

(** The semi-saturation of r:F, without the axiomatic sequents. *)
Definition starts : list tree :=
  map (fun l => Node l []) (dfilter (In F) (mem_dec F) (types S0)).

(** Step (4), second part: undo the last extensions until the sequent is open again. *)
Fixpoint undo (P : list tree) (h : list sq) : list sq :=
  match h with
  | [] => []
  | st :: h' => if blocked_dec e e_pos P (fst st) then undo P h' else h
  end.

(** What can be learned at a dead end.  Step (4) in the paper takes Γ_δ, and Remark 3.20 allows
    to remove formulas and labels from it.  Here, [Θ] can be any nice sequent with Θ ⊑ Γ_δ that
    is itself a dead end for some δ'.  This is the condition of Remark 3.20, see [blocked_tree]
    in SemiSat.v. *)
Definition learnable (P : list tree) (t : tree) (δ : demand) (Θ : tree) : Prop :=
  nice S0 Θ /\ into e Θ (fst (unloop t δ)) /\
  exists δ', demand_in X Θ δ' /\ forall Δ, In Δ (premises S0 Θ δ') -> blocked e P Δ.

Inductive astep : state -> state -> Prop :=
| a_start P Δ :                                          (* Step (1) *)
    In Δ starts -> open e S0 P Δ ->
    astep (P, []) (P, [(Δ, [[]])])
| a_extend P st h st' :                                  (* Step (3) *)
    extend X e e_pos S0 P st st' ->
    astep (P, st :: h) (P, st' :: st :: h)
| a_learn P st h k δ Θ :                                 (* Step (4) *)
    ~ stop X e e_pos P st ->
    pick X e e_pos P (fst st) (snd st) k δ ->
    (forall Δ, In Δ (premises S0 (fst st) δ) -> blocked e P Δ) ->
    learnable P (fst st) δ Θ ->
    astep (P, st :: h) (Θ :: P, undo (Θ :: P) (st :: h)).

(** The two ways to terminate. *)
Definition ends_provable (s : state) : Prop :=           (* in Step (1) *)
  snd s = [] /\ forall Δ, In Δ starts -> blocked e (fst s) Δ.
Definition ends_countermodel (s : state) : Prop :=       (* in Step (2) *)
  exists st h, snd s = st :: h /\ stop X e e_pos (fst s) st.

(** ** Invariants *)
Definition sq_ok (st : sq) : Prop :=
  good S0 (fst st) /\ enumerates (fst st) (snd st) /\ (exists o, snd st = [] :: o) /\
  In F (root (fst st)).

Definition AInv (s : state) : Prop :=
  (forall Θ, In Θ (fst s) -> strong X' e Θ) /\
  (forall st, In st (snd s) -> sq_ok st) /\
  match snd s with [] => True | st :: _ => ~ blocked e (fst s) (fst st) end.

Lemma AInv_Inv P st h : AInv (P, st :: h) -> Inv e S0 P st.
Proof.
  intros (_ & H1 & H2). destruct (H1 st) as (G1 & G2 & G3 & _); [simpl; auto|].
  split; [split; auto|auto].
Qed.

Lemma undo_ok P h : (forall st, In st h -> sq_ok st) ->
  (forall st, In st (undo P h) -> sq_ok st) /\
  match undo P h with [] => True | st :: _ => ~ blocked e P (fst st) end.
Proof.
  induction h as [|st h IH]; intros H; simpl; [auto|].
  destruct (blocked_dec e e_pos P (fst st)) as [Hb|Hb]; [apply IH; intros; apply H; simpl; auto|auto].
Qed.

(** Dead ends *)
Lemma pick_demand P t o k δ : pick X e e_pos P t o k δ -> is_demand X e P t (firstn k o) δ.
Proof. intros (_ & H & _). now apply demands_spec in H. Qed.

Lemma firstn_islab t o k x : enumerates t o -> In x (firstn k o) -> islab t x.
Proof. intros He Hx. apply He. rewrite <- (firstn_skipn k o). apply in_app_iff; auto. Qed.

(** Theorem 6.4, first part: everything that is learned is strongly provable. *)
Lemma learnable_strong P t δ Θ : (forall Θ0, In Θ0 P -> strong X' e Θ0) -> learnable P t δ Θ ->
  strong X' e Θ.
Proof.
  intros HP (H1 & _ & δ' & H2 & H3).
  eapply (deadend X a b Hab Ha Hlt Hcond S0 (sf_closed F) (sf_modal F)); eauto.
Qed.

(** Every learned sequent is new. *)
Lemma learnable_learns P st h k δ Θ : AInv (P, st :: h) ->
  pick X e e_pos P (fst st) (snd st) k δ -> learnable P (fst st) δ Θ -> learns e S0 (Θ :: P) P.
Proof.
  intros HA Hp (H1 & H2 & _). exists Θ. split; [auto|split; auto].
  intros Θ0 HK0 Hi. destruct (AInv_Inv _ _ _ HA) as (Ho & He & _).
  assert (Hu : open e S0 P (fst (unloop (fst st) δ))).
  { apply (unloop_open X e S0 P (fst st) (firstn k (snd st)) δ); auto.
    - intros x Hx. eapply firstn_islab; eauto.
    - eapply pick_demand; eauto. }
  apply (proj2 Hu). exists Θ0. split; auto. eapply into_trans; eauto.
Qed.

Lemma starts_good Δ : In Δ starts -> good S0 Δ /\ In F (root Δ) /\ kids Δ = [].
Proof.
  unfold starts. intros H. apply in_map_iff in H. destruct H as (l & <- & H).
  apply dfilter_In in H. destruct H as (H1 & H2). split; [|auto].
  apply good_make; simpl; auto. intros c [].
Qed.

Theorem astep_AInv s s' : AInv s -> astep s s' -> AInv s'.
Proof.
  intros HA Hs. destruct Hs as [P Δ HM Ho|P st h st' He|P st h k δ Θ Hns Hp Hd Hl].
  - destruct HA as (H1 & _ & _). split; [auto|split]; simpl; [|apply Ho].
    intros st [<-|[]]. destruct (starts_good _ HM) as (G1 & G2 & G3). split; [auto|split; [|split]]; simpl; eauto.
    intros x. simpl. split.
    + intros [<-|[]]. exists Δ; auto.
    + intros (s & Hx). destruct x as [|i x]; auto. simpl in Hx. rewrite G3 in Hx. destruct i; discriminate.
  - pose proof (extend_Inv _ _ _ _ _ _ _ (AInv_Inv _ _ _ HA) He) as (I1 & I2 & I3).
    pose proof (extend_grows _ _ _ _ _ _ _ He) as (_ & Hr & _).
    destruct HA as (H1 & H2 & H3). split; [auto|split]; simpl; [|apply I1].
    intros st1 [<-|Hin]; [|auto]. split; [apply I1|split; [auto|split; [auto|]]].
    rewrite Hr. apply (H2 st). simpl; auto.
  - pose proof HA as (H1 & H2 & H3).
    destruct (undo_ok (Θ :: P) (st :: h) H2) as (U1 & U2).
    split; [|split; [exact U1|exact U2]].
    intros Θ1 [<-|HK1]; [|auto]. eapply learnable_strong; eauto.
Qed.

(** ** Termination (Theorem 4.5): there is no infinite run, whatever choices are made *)
Theorem astep_terminates : forall s, AInv s -> Acc (fun s' s => astep s s') s.
Proof.
  intros (P & h). revert h.
  induction (learns_wf e e_pos S0 P) as [P _ IHP]. intros h.
  assert (HL : forall st, Acc (fun st' st => extend X e e_pos S0 P st st') st ->
            forall h, AInv (P, st :: h) -> Acc (fun s' s => astep s s') (P, st :: h)).
  { induction 1 as [st _ IH]. clear h. intros h HA. constructor. intros s' Hs.
    pose proof (astep_AInv _ _ HA Hs) as HA'.
    inversion Hs as [|? ? ? st' He|? ? ? k δ Θ Hns Hp Hd Hl]; subst.
    - apply IH; auto.
    - apply IHP; auto. eapply learnable_learns; eauto. }
  intros HA. destruct h as [|st h].
  - constructor. intros s' Hs. pose proof (astep_AInv _ _ HA Hs) as HA'.
    inversion Hs; subst. apply HL; auto.
    apply (extend_wf X X_pos e e_pos S0 (sf_ne F)). eapply AInv_Inv; eauto.
  - apply HL; auto. apply (extend_wf X X_pos e e_pos S0 (sf_ne F)). eapply AInv_Inv; eauto.
Qed.

(** ** Completeness (Theorem 5.1) *)
Theorem stop_countermodel s : AInv s -> ends_countermodel s -> countermodel X' F.
Proof.
  intros (_ & H & _) (st & h & E & k & Hk & Hh). destruct (H st) as (G1 & G2 & (o & G3) & G4).
  { rewrite E; simpl; auto. }
  apply (happy_countermodel _ _ [] F Hh). apply star_fm. rewrite G3.
  destruct k as [|k]; [lia|]. simpl. auto.
Qed.

(** ** Soundness (Theorem 6.4) *)
Theorem start_provable s : AInv s -> ends_provable s -> prov X' [Fm [] F].
Proof.
  intros (HP & _) (_ & H).
  apply (cut_all X' [] S0); [simpl; auto|]. intros l Hl.
  assert (Hin : forall A, In A l -> In (Fm [] A) (fms [] l ++ [Fm [] F])).
  { intros A Hp. apply in_app_iff. left. now apply fms_In. }
  destruct (lsat_dec l) as [Hs|Hs]; [|eapply bad_prov; eauto using sf_closed].
  destruct (mem_dec F l) as [HF|HF].
  - destruct (H (Node l [])) as (Θ & HΘ & Hi).
    { unfold starts. apply in_map_iff. exists l. split; auto. apply dfilter_In. split; auto.
      apply dfilter_In; auto. }
    pose proof (transfer _ _ _ _ (HP Θ HΘ) Hi _ (stretch_refl _ _)) as Hprov.
    eapply prov_weak; [exact Hprov|]. intros i Hi'. unfold seqt, node_items in Hi'. simpl in Hi'.
    rewrite !app_nil_r in Hi'. apply in_app_iff. left. exact Hi'.
  - destruct (assigns_spec _ _ Hl) as (H1 & _).
    destruct (H1 F) as [HF'|HF']; [left; apply sf_In, subf_refl|contradiction|].
    apply (gen_id X' F []); auto. apply in_app_iff; simpl; auto.
Qed.

(** ** Progress: as long as we have not terminated, there is a next step *)

Lemma ext_good Ss : (forall S, In S Ss -> S = S0) -> forall l rb cs s,
  (forall lz, In lz (types S0) -> incl rb lz -> forall c, In c cs -> coh lz (root c) /\ good S0 c) ->
  In s (ext l Ss S0 rb cs) -> coh l (root s) /\ good S0 s.
Proof.
  induction Ss as [|S' Ss IH]; intros HS l rb cs s Hcs H; simpl in H.
  - apply in_map_iff in H. destruct H as (lz & <- & H). apply dfilter_In in H.
    destruct H as (H1 & H2 & H3). split; auto. apply good_make; simpl; auto.
  - apply in_flat_map in H. destruct H as (l' & Hl' & H). apply dfilter_In in Hl'.
    destruct Hl' as (H1 & H2). rewrite (HS S') in H1 by (simpl; auto).
    apply in_map_iff in H. destruct H as (s' & <- & H).
    destruct (IH (fun S HS' => HS S (or_intror HS')) _ _ _ _ Hcs H) as (G1 & G2).
    split; auto. apply good_make; simpl; auto. intros c [<-|[]]; auto.
Qed.

Lemma good_graft s : good S0 s -> forall x t u, good S0 t -> sub t x = Some u ->
  coh (root u) (root s) -> good S0 (graft t x s).
Proof.
  intros Hs. induction x as [|i x IH]; intros t u Ht Hu Hc; simpl in *.
  - injection Hu as <-. destruct (good_inv S0 _ Ht) as (H1 & H2). apply good_make; simpl; auto.
    intros c Hc'. apply in_app_iff in Hc'. destruct Hc' as [Hc'|[<-|[]]]; auto.
  - destruct (nth_error (kids t) i) as [c0|] eqn:E; [|discriminate].
    destruct (good_inv S0 _ Ht) as (H1 & H2). apply good_make; simpl; auto.
    intros c Hc'. apply In_nth_error in Hc'. destruct Hc' as (j & Hj). rewrite nth_upd_nth in Hj.
    destruct (Nat.eq_dec i j) as [<-|Hn].
    + rewrite E in Hj. simpl in Hj. injection Hj as <-. rewrite root_graft.
      destruct (H2 c0) as (G1 & G2); [eauto using nth_error_In|]. split; eauto.
    + apply H2. eauto using nth_error_In.
Qed.

(** Lemma 3.5: premise sequents are semi-saturated. *)
Lemma premises_good t δ Δ : good S0 t -> In Δ (premises S0 t δ) -> good S0 Δ.
Proof.
  intros Ht. destruct δ as [x A|m n x ys]; cbn [premises].
  - destruct (sub t x) as [u|] eqn:E; [|intros []]. intros H. apply in_map_iff in H.
    destruct H as (s & <- & H). apply ext_good in H.
    + eapply good_graft; eauto; apply H.
    + intros S [].
    + intros lz _ _ c [].
  - destruct (sub t x) as [u|] eqn:E; [|intros []].
    destruct (sub t (last ys x)) as [w|] eqn:Ew; [|intros []]. intros H. apply in_map_iff in H.
    destruct H as (s & <- & H). apply ext_good in H.
    + eapply good_graft; eauto; apply H.
    + intros S HS. eapply repeat_spec; eauto.
    + assert (Hw : good S0 w) by (eapply good_Desc; eauto using sub_Desc).
      destruct (good_inv S0 _ Hw) as (G1 & G2). intros lz Hlz Hi c Hc.
      rewrite <- (types_incl_eq _ _ _ G1 Hlz Hi). auto.
Qed.

Definition kdem_ok (P : list tree) (st : sq) (k : nat) : Prop :=
  forall δ, In δ (demands X e e_pos P (fst st) (firstn k (snd st))) ->
    dhappy e e_pos P (fst st) (firstn k (snd st)) δ.

Definition stop_dec P st : sq_ok st -> dec (stop X e e_pos P st).
Proof.
  intros Hok.
  assert (Hiff : forall k, happy (of_list X) (star e e_pos P (fst st) (firstn k (snd st))) <-> kdem_ok P st k).
  { destruct Hok as (Hg & He & _). intros k. apply (happy_star X e e_pos S0 (sf_ne F)); auto.
    intros x Hx. eapply firstn_islab; eauto. }
  assert (Hne : 1 <= length (snd st)) by (destruct Hok as (_ & _ & (o & ->) & _); simpl; lia).
  destruct (existsb_dec (kdem_ok P st) (fun k => forallb_dec _ (fun δ => dhappy_dec e e_pos P _ _ δ) _)
    (seq 1 (length (snd st)))) as [H|H]; [left|right].
  - destruct H as (k & Hk & H). apply in_seq in Hk. exists k. split; [lia|]. now apply Hiff.
  - intros (k & Hk & Hh). apply H. apply Hiff in Hh.
    destruct (Nat.le_gt_cases k (length (snd st))) as [Hle|Hgt].
    + exists k. split; auto. apply in_seq. lia.
    + exists (length (snd st)). split; [apply in_seq; lia|].
      unfold kdem_ok in *. rewrite firstn_all. rewrite firstn_all2 in Hh; auto. lia.
Defined.

(** In Step (3), there is always a demand as required. *)
Definition find_demand P st : Inv e S0 P st -> ~ stop X e e_pos P st ->
  { q : nat * demand | pick X e e_pos P (fst st) (snd st) (fst q) (snd q) }.
Proof.
  intros HI Hns.
  pose (Q := fun k => exists δ, In δ (demands X e e_pos P (fst st) (firstn k (snd st))) /\
       (~ dhappy e e_pos P (fst st) (firstn k (snd st)) δ /\ ~ attached e P (fst st) δ)).
  assert (Qd : forall k, dec (Q k)).
  { intros k. apply existsb_dec. intros δ. apply and_dec; apply not_dec;
      [apply dhappy_dec|apply attached_dec; auto using e_pos]. }
  assert (HQ : Q (length (snd st))).
  { destruct HI as (Ho & He & (o & Eo)).
    destruct (Qd (length (snd st))) as [H|H]; auto. exfalso. apply Hns.
    exists (length (snd st)). split; [rewrite Eo; simpl; lia|]. rewrite firstn_all.
    assert (Hl : forall x, In x (snd st) -> islab (fst st) x) by (intros x Hx; now apply He).
    apply (happy_star X e e_pos S0 (sf_ne F)); auto; [apply Ho|]. intros δ Hd.
    destruct (dhappy_dec e e_pos P (fst st) (snd st) δ) as [Hh|Hh]; auto. exfalso.
    destruct (attached_dec e e_pos P (fst st) δ) as [Hat|Hat].
    - apply Hh. apply demands_spec in Hd.
      apply (covered_happy X e e_pos S0 P (fst st) (snd st) (snd st) δ); auto; [apply Ho| |].
      + intros x Hx. exists x; auto.
      + apply attached_B; auto. destruct δ; simpl in Hd; apply Hl; tauto.
    - apply H. exists δ. rewrite firstn_all. auto. }
  destruct (least Q Qd _ HQ) as (k & H1 & H2 & H3).
  destruct (list_exists_dec (fun δ => ~ dhappy e e_pos P (fst st) (firstn k (snd st)) δ /\ ~ attached e P (fst st) δ)
    (fun δ => and_dec (not_dec (dhappy_dec _ _ _ _ _ _)) (not_dec (attached_dec e e_pos P (fst st) δ)))
    (demands X e e_pos P (fst st) (firstn k (snd st)))) as [(δ & Hd & Hd1 & Hd2)|H].
  - exists (k, δ). split; [auto|split; [auto|split; [auto|split; [auto|]]]].
    simpl. intros k' Hk' δ' Hd'.
    destruct (dhappy_dec e e_pos P (fst st) (firstn k' (snd st)) δ') as [Hh|Hh]; [auto|right].
    destruct (attached_dec e e_pos P (fst st) δ') as [Hat|Hat]; [auto|exfalso].
    apply (H3 k' Hk'). exists δ'; auto.
  - exfalso. destruct H2 as (δ & Hd & H2). exact (H δ Hd H2).
Defined.

(** The labels of [t], where those in [o] come first. *)
Definition enum_new (t : tree) (o : list label) : list label :=
  dfilter (fun x => ~ In x o) (fun x => not_dec (in_dec label_eq_dec x o)) (addrs t).

Lemma good_nice t : good S0 t -> nice S0 t.
Proof.
  intros H. split.
  - intros ->. destruct (good_inv S0 _ H) as (H1 & _). simpl in H1.
    destruct (types_ne S0 (sf_ne F) _ H1) as (A & []).
  - intros d s Hd A Hp. destruct (H _ _ Hd) as (H1 & _). apply types_spec in H1.
    destruct H1 as (_ & H1 & _). eauto.
Qed.

(** One step of the algorithm. *)
Definition next (s : state) : AInv s ->
  { s' | astep s s' } + {ends_provable s} + {ends_countermodel s}.
Proof.
  destruct s as (P & [|st h]); intros HA.
  - left. destruct (list_exists_dec (fun Δ => ~ blocked e P Δ) (fun Δ => not_dec (blocked_dec e e_pos P Δ)) starts)
      as [(Δ & H1 & H2)|H]; [left|right].
    + exists (P, [(Δ, [[]])]). constructor; auto. split; auto. now apply starts_good.
    + split; auto. intros Δ HM. destruct (blocked_dec e e_pos P Δ); auto. exfalso; eapply H; eauto.
  - assert (Hok : sq_ok st) by (apply HA; simpl; auto).
    pose proof (AInv_Inv _ _ _ HA) as HI.
    destruct (stop_dec P st Hok) as [Hs|Hns]; [right; exists st, h; auto|left; left].
    destruct (find_demand P st HI Hns) as ((k & δ) & Hp). simpl in Hp.
    destruct (list_exists_dec (fun Δ => ~ blocked e P Δ) (fun Δ => not_dec (blocked_dec e e_pos P Δ))
      (premises S0 (fst st) δ)) as [(Δ & H1 & H2)|H].
    + exists (P, (Δ, snd st ++ enum_new Δ (snd st)) :: st :: h). constructor. split; auto.
      exists k, δ, (enum_new Δ (snd st)). split; [auto|split; [auto|split; [|split; [auto|]]]].
      * split; auto. eapply premises_good; eauto. apply HI.
      * simpl. intros x. rewrite in_app_iff. unfold enum_new. rewrite dfilter_In, addrs_spec.
        fold (islab Δ x). split; [|destruct (in_dec label_eq_dec x (snd st)); auto].
        intros [Hx|Hx]; [|tauto]. apply premises_graft in H1. destruct H1 as (y & s & -> & Hy).
        apply (grows_graft _ y s Hy). now apply HI.
    + exists (fst (unloop (fst st) δ) :: P, undo (fst (unloop (fst st) δ) :: P) (st :: h)).
      apply a_learn with (k := k) (δ := δ); auto.
      * intros Δ HM. destruct (blocked_dec e e_pos P Δ); auto. exfalso; eapply H; eauto.
      * assert (Hl : forall x, In x (firstn k (snd st)) -> islab (fst st) x)
          by (intros x Hx; eapply firstn_islab; eauto; apply HI).
        pose proof (pick_demand _ _ _ _ _ Hp) as Hd.
        assert (Ho : open e S0 P (fst (unloop (fst st) δ))).
        { apply (unloop_open X e S0 P (fst st) (firstn k (snd st)) δ); auto. apply HI. }
        split; [apply good_nice, Ho|split; [apply into_refl|]].
        exists (snd (unloop (fst st) δ)). split.
        -- apply (unloop_demand X e S0 P (fst st) (firstn k (snd st)) δ); auto. apply HI.
        -- apply (unloop_dead X e S0 P (fst st) (firstn k (snd st)) δ); auto; [apply HI|].
           intros Δ HM. destruct (blocked_dec e e_pos P Δ); auto. exfalso; eapply H; eauto.
Defined.

Lemma AInv_init : AInv ([], []).
Proof. split; [intros Θ []|split; [intros st []|exact I]]. Qed.

(** ** The decision procedure (Theorem 6.5 and Theorem 8.3) *)
Definition run : forall s, AInv s -> Acc (fun s' s => astep s s') s ->
  {prov X' [Fm [] F]} + {countermodel X' F}.
Proof.
  fix run 3. intros s HA HAcc. destruct (next s HA) as [[(s' & Hs)|Hp]|Hc].
  - apply (run s').
    + exact (astep_AInv _ _ HA Hs).
    + exact (Acc_inv HAcc Hs).
  - left. exact (start_provable s HA Hp).
  - right. exact (stop_countermodel s HA Hc).
Defined.

Theorem decide_trans : {prov X' [Fm [] F]} + {countermodel X' F}.
Proof. exact (run ([], []) AInv_init (astep_terminates _ AInv_init)). Defined.

End Algorithm.

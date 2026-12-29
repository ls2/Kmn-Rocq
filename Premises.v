(** * Semi-saturated labels and premise sequents, computed

    A semi-saturated sequent that is not axiomatic has exactly one of A and Ā
    for every formula A that is relevant at a label (Definition 3.2).
    [types S] lists these sets of formulas, for a finite set [S] of formulas.
    [ext] computes the new branches in the premise sequents of Definition 3.4.
    That this agrees with the derivation trees of Definitions 3.2 and 3.4 is shown
    in SemiSat.v. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Trees.
Import ListNotations.

(** ** Types *)

Fixpoint assigns (S : list form) : list fset :=
  match S with
  | [] => [[]]
  | A :: S' => map (cons A) (assigns S') ++ map (cons (neg A)) (assigns S')
  end.

(** Local happiness: everything except the modal formulas, and not axiomatic. *)
Definition sat_fm (l : fset) (A : form) : Prop :=
  match A with
  | And A B => In A l \/ In B l
  | Or A B => In A l /\ In B l
  | _ => True
  end.

Definition lsat (l : fset) : Prop :=
  forall A, In A l -> sat_fm l A /\ ~ In (neg A) l.

Definition mem_dec (A : form) (l : fset) : dec (In A l) := in_dec form_eq_dec A l.

Definition and_dec {P Q} (HP : dec P) (HQ : dec Q) : dec (P /\ Q).
Proof. destruct HP, HQ; [left|right|right|right]; tauto. Defined.
Definition or_dec {P Q} (HP : dec P) (HQ : dec Q) : dec (P \/ Q).
Proof. destruct HP, HQ; [left|left|left|right]; tauto. Defined.
Definition not_dec {P} (HP : dec P) : dec (~ P).
Proof. destruct HP; [right|left]; tauto. Defined.
Definition imp_dec {P Q : Prop} (HP : dec P) (HQ : dec Q) : dec (P -> Q).
Proof. destruct HP, HQ; [left|right|left|left]; tauto. Defined.

Definition sat_fm_dec l A : dec (sat_fm l A).
Proof.
  destruct A as [a|a|A B|A B|A|A]; simpl; try (left; exact I);
    [apply or_dec; apply mem_dec|apply and_dec; apply mem_dec].
Defined.

Definition forallb_dec {A} (Q : A -> Prop) (Qd : forall a, dec (Q a)) l :
  dec (forall a, In a l -> Q a).
Proof.
  destruct (list_forall_dec Q Qd l) as [H|H]; [left; exact H|right].
  destruct H as (a & Ha & HN). auto.
Defined.

Definition existsb_dec {A} (Q : A -> Prop) (Qd : forall a, dec (Q a)) l :
  dec (exists a, In a l /\ Q a).
Proof.
  destruct (list_exists_dec Q Qd l) as [(a & Ha & HQ)|H]; [left; eauto|right].
  intros (a & Ha & HQ). exact (H a Ha HQ).
Defined.

Definition lsat_dec l : dec (lsat l).
Proof.
  apply forallb_dec. intros q. apply and_dec; [apply sat_fm_dec|apply not_dec, mem_dec].
Defined.

Definition dfilter {A} (Q : A -> Prop) (Qd : forall a, dec (Q a)) (l : list A) : list A :=
  filter (fun a => if Qd a then true else false) l.

Lemma dfilter_In {A} (Q : A -> Prop) Qd l a : In a (dfilter Q Qd l) <-> In a l /\ Q a.
Proof.
  unfold dfilter. rewrite filter_In. destruct (Qd a); intuition discriminate.
Qed.

Definition types (S : list form) : list fset := dfilter lsat lsat_dec (assigns S).

Lemma assigns_spec S l : In l (assigns S) ->
  (forall A, relevant S A -> In A l \/ In (neg A) l) /\ (forall A, In A l -> relevant S A).
Proof.
  assert (H : In l (assigns S) -> (forall A, In A S -> In A l \/ In (neg A) l) /\
                                  (forall A, In A l -> relevant S A)).
  { revert l; induction S as [|A S IH]; simpl; intros l H.
    - destruct H as [<-|[]]. split; simpl; tauto.
    - unfold relevant in *. simpl.
      apply in_app_iff in H. destruct H as [H|H]; apply in_map_iff in H;
        destruct H as (l' & <- & H); destruct (IH _ H) as (H1 & H2); split.
      + intros B [<-|HB]; simpl; auto. destruct (H1 B HB); auto.
      + intros B [E|HB]; [subst; auto|]. destruct (H2 _ HB); auto.
      + intros B [<-|HB]; simpl; auto. destruct (H1 B HB); auto.
      + intros B [E|HB]; [subst B; rewrite neg_neg; auto|]. destruct (H2 _ HB); auto. }
  intros Hl. destruct (H Hl) as (H1 & H2). split; auto.
  intros A [HA|HA]; auto. destruct (H1 _ HA) as [HB|HB]; auto. rewrite neg_neg in HB. auto.
Qed.

(** Every choice between A and Ā is in [assigns S]. *)
Lemma assigns_complete S (f : form -> bool) :
  In (map (fun A => if f A then A else neg A) S) (assigns S).
Proof.
  induction S as [|A S IH]; simpl; auto. apply in_app_iff.
  destruct (f A); [left|right]; apply in_map; auto.
Qed.

Lemma types_spec S l : In l (types S) ->
  (forall A, relevant S A -> In A l \/ In (neg A) l) /\
  (forall A, In A l -> relevant S A) /\ lsat l.
Proof.
  unfold types. rewrite dfilter_In. intros (H1 & H2). apply assigns_spec in H1. tauto.
Qed.

(** Two types for the same formulas are equal if one contains the other. *)
Lemma types_incl_eq S l l' : In l (types S) -> In l' (types S) -> incl l l' -> l = l'.
Proof.
  unfold types. rewrite !dfilter_In. intros (H1 & _) (H2 & H3) HI.
  assert (Hc : forall A, In A l -> In A l' /\ ~ In (neg A) l').
  { intros A Hp. split; auto. apply H3. auto. }
  assert (Γ : forall S l l' k, In l (assigns S) -> In l' (assigns S) ->
    (forall A, In A l -> In A k /\ ~ In (neg A) k) -> incl l' k -> l = l');
    [|eapply Γ; eauto using incl_refl].
  clear. induction S as [|A S IH]; simpl; intros l l' k H1 H2 Hc Hs.
  - destruct H1 as [<-|[]], H2 as [<-|[]]; auto.
  - apply in_app_iff in H1. apply in_app_iff in H2. rewrite !in_map_iff in H1, H2.
    assert (E : exists B B' m m', l = B :: m /\ l' = B' :: m' /\ (B = A \/ B = neg A) /\
                (B' = A \/ B' = neg A) /\ In m (assigns S) /\ In m' (assigns S)).
    { destruct H1 as [(m & <- & Hm)|(m & <- & Hm)], H2 as [(m' & <- & Hm')|(m' & <- & Hm')];
        do 4 eexists; repeat split; eauto. }
    destruct E as (B & B' & m & m' & -> & -> & HB & HB' & Hm & Hm').
    assert (B = B') as <-.
    { destruct (Hc B) as (H4 & HN); [simpl; auto|].
      assert (Hp' : In B' k) by (apply Hs; simpl; auto).
      destruct HB as [-> | ->], HB' as [-> | ->]; auto; exfalso; apply HN; rewrite ?neg_neg; auto. }
    f_equal. apply (IH m m' k); auto.
    + intros C Hq. apply Hc. simpl; auto.
    + intros C Hq. apply Hs. simpl; auto.
Qed.

(** ** The condition (P1) for a child *)
Definition coh_fm (l' : fset) (A : form) : Prop :=
  match A with Dia A => In A l' | _ => True end.
Definition coh (l l' : fset) : Prop := forall A, In A l -> coh_fm l' A.

Definition coh_fm_dec l' A : dec (coh_fm l' A).
Proof.
  destruct A as [a|a|A B|A B|A|A]; simpl; try (left; exact I); apply mem_dec.
Defined.
Definition coh_dec l l' : dec (coh l l').
Proof. apply forallb_dec. apply coh_fm_dec. Defined.

(** ** The new branches in premise sequents *)

(** [ext l Ss Sz rb cs]: all chains v_1, ..., v_k, z on top of a label with the formulas [l],
    where [v_i] gets a type for the i-th element of [Ss], and [z] gets a type for [Sz]
    that contains [rb], and has the children [cs]. *)
Fixpoint ext (l : fset) (Ss : list (list form)) (Sz : list form) (rb : fset) (cs : list tree)
  : list tree :=
  match Ss with
  | [] => map (fun lz => Node lz cs)
            (dfilter (fun lz => coh l lz /\ incl rb lz)
                     (fun lz => and_dec (coh_dec l lz) (incl_dec rb lz)) (types Sz))
  | S' :: Ss => flat_map (fun l' => map (fun t => Node l' [t]) (ext l' Ss Sz rb cs))
                  (dfilter (coh l) (coh_dec l) (types S'))
  end.

(** ** Provability from all types *)

(** [S] is closed under the immediate subformulas for the propositional connectives. *)
Definition closedp (S : list form) : Prop :=
  forall A, In A S -> match A with
                      | And A B | Or A B => In A S /\ In B S
                      | _ => True
                      end.
(** The formulas below the modalities of [S] are in [S']. *)
Definition mok (S S' : list form) : Prop :=
  forall A, In (Box A) S \/ In (Dia A) S -> In A S'.

Lemma closedp_and S A B : closedp S -> relevant S (And A B) -> relevant S A /\ relevant S B.
Proof.
  intros HS [H|H]; apply HS in H; simpl in H; unfold relevant; tauto.
Qed.

Lemma closedp_or S A B : closedp S -> relevant S (Or A B) -> relevant S A /\ relevant S B.
Proof.
  intros HS [H|H]; apply HS in H; simpl in H; unfold relevant; tauto.
Qed.

Lemma mok_box S S' A : mok S S' -> relevant S (Box A) -> relevant S' A.
Proof. intros HS [H|H]; unfold relevant; simpl in H; auto. Qed.

Lemma mok_dia S S' A : mok S S' -> relevant S (Dia A) -> relevant S' A.
Proof. intros HS [H|H]; unfold relevant; simpl in H; auto. Qed.

Definition fms (x : label) (l : fset) : list item := map (Fm x) l.

Lemma fms_In x l A : In (Fm x A) (fms x l) <-> In A l.
Proof.
  unfold fms. rewrite in_map_iff. split.
  - intros (B & E & H). injection E as; subst; auto.
  - eauto.
Qed.

(** Cut on all formulas in [S]. *)
Lemma cut_all X x S : forall Γ, In x (labels Γ) ->
  (forall l, In l (assigns S) -> prov X (fms x l ++ Γ)) -> prov X Γ.
Proof.
  induction S as [|A S IH]; intros Γ Hx H.
  - apply (H []). simpl; auto.
  - apply (cut X A x); auto; apply IH; try (apply labels_spec; simpl; eauto 7; fail).
    + intros l Hl. eapply prov_weak; [apply (H (A :: l))|].
      * simpl. apply in_app_iff. left. apply in_map; auto.
      * incl_tac.
    + intros l Hl. eapply prov_weak; [apply (H (neg A :: l))|].
      * simpl. apply in_app_iff. right. apply in_map; auto.
      * incl_tac.
Qed.

(** If the formulas at a label are not a type, then we can close the branch. *)
Lemma bad_prov X x S l Γ : closedp S -> In l (assigns S) -> ~ lsat l ->
  (forall A, In A l -> In (Fm x A) Γ) -> prov X Γ.
Proof.
  intros HS Hl HN HG. destruct (assigns_spec _ _ Hl) as (H1 & H2).
  destruct (list_forall_dec (fun A => sat_fm l A /\ ~ In (neg A) l)
     (fun A => and_dec (sat_fm_dec l A) (not_dec (mem_dec _ l))) l) as [H|H]; [contradiction|].
  destruct H as (A & HA & Hq).
  destruct (mem_dec (neg A) l) as [Hn|Hn]; [apply (gen_id X A x); auto|].
  assert (HN' : ~ sat_fm l A) by tauto. clear Hq HN Hn.
  pose proof (H2 _ HA) as Hr.
  assert (Hneg : forall B, relevant S B -> ~ In B l -> In (Fm x (neg B)) Γ).
  { intros B HB Hq. apply HG. destruct (H1 B HB); tauto. }
  destruct A as [a|a|A B|A B|A|A]; simpl in HN'; try tauto.
  - apply (closedp_and _ _ _ HS) in Hr. eapply p_and; eauto.
    + apply (gen_id X A x); simpl; auto. right. apply Hneg; tauto.
    + apply (gen_id X B x); simpl; auto. right. apply Hneg; tauto.
  - apply (closedp_or _ _ _ HS) in Hr. eapply p_or; eauto. destruct (mem_dec A l) as [HAl|HAl].
    + apply (gen_id X B x); simpl; auto. right; right. apply Hneg; tauto.
    + apply (gen_id X A x); simpl; auto. right; right. apply Hneg; tauto.
Qed.

(** The same if the condition (P1) is violated for xRy. *)
Lemma incoh_prov X x y Sx Sy l l' Γ : mok Sx Sy ->
  (forall A, In A l -> relevant Sx A) -> In l' (assigns Sy) -> ~ coh l l' ->
  (forall A, In A l -> In (Fm x A) Γ) ->
  (forall A, In A l' -> In (Fm y A) Γ) -> In (Rel x y) Γ -> prov X Γ.
Proof.
  intros Hm Hl Hl' HN H1 H2 Hr. destruct (assigns_spec _ _ Hl') as (H3 & H4).
  destruct (list_forall_dec (coh_fm l') (coh_fm_dec l') l) as [H|H]; [contradiction|].
  destruct H as (A & Hp & Hq). pose proof (Hl _ Hp) as HA.
  destruct A as [a|a|A B|A B|A|A]; simpl in Hq; try tauto.
  eapply p_dia; eauto. apply (gen_id X A y); simpl; auto. right. apply H2.
  destruct (H3 A); [eapply mok_dia; eauto|tauto|auto].
Qed.

(** The sets of formulas along the new branch fit together. *)
Fixpoint mchain (S : list form) (Ss : list (list form)) (Sz : list form) : Prop :=
  match Ss with
  | [] => closedp Sz /\ mok S Sz
  | S' :: Ss => closedp S' /\ mok S S' /\ mchain S' Ss Sz
  end.

(** If the sequent [Γ] contains a chain x, v_1, ..., v_k, z, then in order to prove it,
    we only have to consider the branches in [ext]. *)
Lemma ext_prov X (Q : tree -> label -> sequent -> Prop) z Sz rb cs Γ0 :
  (forall l' t v y Γ, (forall A, In A l' -> In (Fm v A) Γ) ->
     In (Rel v y) Γ -> Q t y Γ -> Q (Node l' [t]) v Γ) ->
  (forall l' Γ, incl Γ0 Γ -> (forall A, In A l' -> In (Fm z A) Γ) ->
     Q (Node l' cs) z Γ) ->
  (forall A, In A rb -> In (Fm z A) Γ0 /\ relevant Sz A) ->
  forall Ss S l x vs Γ, length vs = length Ss -> mchain S Ss Sz ->
    incl Γ0 Γ -> incl (chain x vs z) Γ ->
    (forall A, In A l -> In (Fm x A) Γ /\ relevant S A) ->
    (forall t y Γ', In t (ext l Ss Sz rb cs) -> incl Γ Γ' -> In (Rel x y) Γ' -> Q t y Γ' ->
       prov X Γ') ->
    prov X Γ.
Proof.
  intros HQ1 HQ2 Hrb. induction Ss as [|S' Ss IH]; intros S l x vs Γ Hlen Hm H0 Hc Hl H;
    destruct vs as [|v vs]; try discriminate.
  - simpl in Hm. destruct Hm as (Hcl & Hmk).
    assert (Hr : In (Rel x z) Γ) by (apply Hc; simpl; auto).
    apply (cut_all X z Sz); [apply labels_spec; eauto|]. intros lz Hlz.
    assert (HG' : incl Γ (fms z lz ++ Γ)) by (intros i Hi; apply in_app_iff; auto).
    assert (Hz : forall A, In A lz -> In (Fm z A) (fms z lz ++ Γ)).
    { intros A Hp. apply in_app_iff. left. now apply fms_In. }
    destruct (lsat_dec lz) as [Hs|Hs]; [|eapply (bad_prov X z Sz lz); eauto].
    destruct (coh_dec l lz) as [Hco|Hco].
    2: { eapply (incoh_prov X x z S Sz l lz); eauto; intros A Hp; [apply (Hl A Hp)|].
         apply HG', (Hl A Hp). }
    destruct (list_forall_dec (fun q => In q lz) (fun q => mem_dec q lz) rb) as [Hi|Hi].
    + apply (H (Node lz cs) z).
      * simpl. apply in_map_iff. exists lz. split; auto. apply dfilter_In.
        split; [apply dfilter_In; auto|split; auto].
      * exact HG'.
      * apply HG', Hr.
      * apply HQ2; auto. intros i Hj. apply HG', H0, Hj.
    + destruct Hi as (A & Hp & Hn). destruct (Hrb _ Hp) as (Hr1 & Hr2).
      destruct (assigns_spec _ _ Hlz) as (H1 & _).
      destruct (H1 A Hr2) as [HA|HA]; [contradiction|].
      apply (gen_id X A z); auto.
  - simpl in Hm. destruct Hm as (Hcl & Hmk & Hm). simpl in Hc.
    assert (Hr : In (Rel x v) Γ) by (apply Hc; simpl; auto).
    apply (cut_all X v S'); [apply labels_spec; eauto|]. intros lv Hlv.
    assert (HG' : incl Γ (fms v lv ++ Γ)) by (intros i Hi; apply in_app_iff; auto).
    assert (Hz : forall A, In A lv -> In (Fm v A) (fms v lv ++ Γ)).
    { intros A Hp. apply in_app_iff. left. now apply fms_In. }
    destruct (lsat_dec lv) as [Hs|Hs]; [|eapply (bad_prov X v S' lv); eauto].
    destruct (coh_dec l lv) as [Hco|Hco].
    2: { eapply (incoh_prov X x v S S' l lv); eauto; intros A Hp; [apply (Hl A Hp)|].
         apply HG', (Hl A Hp). }
    apply (IH S' lv v vs); auto.
    + intros i Hi. apply HG', H0, Hi.
    + intros i Hi. apply HG', Hc. simpl; auto.
    + intros A Hp. split; auto. destruct (assigns_spec _ _ Hlv) as (_ & H2). eauto.
    + intros t y Γ' Ht HI Hy Hq. apply (H (Node lv [t]) v Γ').
      * simpl. apply in_flat_map. exists lv. split.
        -- apply dfilter_In. split; auto. apply dfilter_In; auto.
        -- apply in_map_iff. eauto.
      * intros i Hi. auto.
      * auto.
      * apply HQ1 with (y := y); auto.
Qed.

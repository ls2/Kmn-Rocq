(** * Examples from the paper, checked by computation

    Here we apply the functions of the other files to the sequent after Definition 3.8, and to
    Examples 3.23, 3.24, 3.25 and 7.9, with Figures 3 to 6.  There is also an example for
    Remark 3.22.  This is a test that the definitions say what they are supposed to say. *)
From Stdlib Require Import List Arith Lia Bool.
From PseudoK Require Import Syntax Labelled Models Trees Premises Learned Soundness Star Search
  Termination Algorithm Dense.
Import ListNotations.

Definition yes {P : Prop} (d : dec P) : bool := if d then true else false.
Lemma yes_true {P} (d : dec P) : yes d = true -> P.
Proof. destruct d; [auto|discriminate]. Qed.
Lemma yes_false {P} (d : dec P) : yes d = false -> ~ P.
Proof. destruct d; [discriminate|auto]. Qed.
Ltac by_yes d := apply (yes_true d); vm_compute; reflexivity.
Ltac by_no d := apply (yes_false d); vm_compute; reflexivity.

(** The set of formulas in [types S] that contains [l].  (In all examples it is unique.) *)
Definition ty (S : list form) (l : fset) : fset :=
  hd [] (filter (fun t => yes (incl_dec l t)) (types S)).
Definition unique (S : list form) (l : fset) : bool :=
  length (filter (fun t => yes (incl_dec l t)) (types S)) =? 1.

Definition all_dec {A} (P : A -> Prop) (Pd : forall x, dec (P x)) (l : list A) :
  dec (forall x, In x l -> P x) := forallb_dec P Pd l.

(** A decision procedure for [good] *)
Fixpoint goodb (S : list form) (t : tree) : bool :=
  match t with
  | Node l ts => yes (in_dec (list_eq_dec form_eq_dec) l (types S)) &&
                 forallb (fun c => yes (coh_dec l (root c)) && goodb S c) ts
  end.
Lemma goodb_good S t : goodb S t = true -> good S t.
Proof.
  induction t as [l ts IH] using tree_ind'. simpl. intros H. apply andb_true_iff in H.
  destruct H as (H1 & H2). apply good_make; simpl; [now apply yes_true in H1|].
  intros c Hc. rewrite forallb_forall in H2. specialize (H2 c Hc). apply andb_true_iff in H2.
  destruct H2 as (H2 & H3). split; [now apply yes_true in H2|auto].
Qed.

(** The same for [nice] *)
Fixpoint niceb (S : list form) (t : tree) : bool :=
  match t with
  | Node l ts => forallb (fun A => yes (or_dec (mem_dec A S) (mem_dec (neg A) S))) l &&
                 forallb (niceb S) ts
  end.
Lemma niceb_nice S t : t <> Node [] [] -> niceb S t = true -> nice S t.
Proof.
  intros H0 H. split; [exact H0|]. clear H0. induction t as [l ts IH] using tree_ind'.
  simpl in H. apply andb_true_iff in H. destruct H as (H1 & H2). rewrite forallb_forall in H1, H2.
  intros d s Hs A HA. inversion Hs; subst; simpl in *.
  - specialize (H1 A HA). now apply yes_true in H1.
  - eapply (IH _ H); eauto.
Qed.

(** Equality of trees *)
Definition tree_eq_dec : forall s t : tree, {s = t} + {s <> t}.
Proof.
  fix IH 1. intros [l ss] [l' ts].
  destruct (list_eq_dec form_eq_dec l l') as [<-|H]; [|right; congruence].
  destruct (list_eq_dec IH ss ts) as [<-|H]; [left; reflexivity|right; congruence].
Defined.
Notation a := (Atom 0).
Notation ā := (NAtom 0).
Notation b := (Atom 1).
Lemma e1 : 0 < 1. Proof. exact (le_n 1). Defined.

(** Is the part of Γ⋆ with the labels in [V] happy, and which demands are not happy? *)
Definition unhappy (X : list (nat * nat)) (P : list tree) (t : tree) (V : list label) : list demand :=
  filter (fun δ => negb (yes (dhappy_dec 1 e1 P t V δ))) (demands X 1 e1 P t V).

(** All pairs with x ◁_P y, and the loops among them (Definition 3.13) *)
Definition arrows (P : list tree) (t : tree) (V : list label) : list (label * label) :=
  filter (fun p => yes (lpdesc_dec 1 e1 P t (fst p) (snd p))) (list_prod V V).
Definition no_atom (t : tree) (p : label * label) : bool :=
  negb (yes (in_dec item_eq_dec (Rel (fst p) (snd p)) (seqt t))).
Definition loops (P : list tree) (t : tree) (V : list label) : list (label * label) :=
  filter (no_atom t) (arrows P t V).
Lemma loops_spec P t V x y : (forall z, In z V <-> islab t z) ->
  (In (x, y) (loops P t V) <-> loop 1 P t x y).
Proof.
  intros HV. unfold loops, arrows, loop, no_atom, yes. rewrite !filter_In, in_prod_iff, !HV. simpl.
  destruct (lpdesc_dec 1 e1 P t x y), (in_dec item_eq_dec (Rel x y) (seqt t)); simpl;
    intuition congruence.
Qed.
Definition blockedb (P : list tree) (t : tree) : bool := yes (blocked_dec 1 e1 P t).

(** Are all premise sequents of [t] at [δ] axiomatic or blocked? *)
Definition deadb (S0 : list form) (P : list tree) (t : tree) (δ : demand) : bool :=
  forallb (blockedb P) (premises S0 t δ).
Lemma deadb_dead S0 P t δ : deadb S0 P t δ = true ->
  forall Δ, In Δ (premises S0 t δ) -> blocked 1 P Δ.
Proof. intros H Δ HD. unfold deadb in H. rewrite forallb_forall in H. exact (yes_true _ (H Δ HD)). Qed.

(** Proof that a sequent can be learned, where [d'] is the demand δ' in this sequent *)
Ltac learn d' :=
  split; [apply niceb_nice; [discriminate|vm_compute; reflexivity]|split];
  [match goal with |- into _ ?K0 ?u => by_yes (into_dec 1 e1 K0 u) end|
   exists d'; split;
   [first [solve [split; [simpl; auto|split; [reflexivity|split; [vm_compute; eauto 20|eexists; reflexivity]]]]
          |solve [hnf; eexists; split; [vm_compute; reflexivity|vm_compute; auto]]]
   |apply deadb_dead; vm_compute; reflexivity]].

(** The labels of a chain *)
Definition l1 : label := [].
Definition l2 : label := [0].
Definition l3 : label := [0;0].
Definition l4 : label := [0;0;0].

(** ** The example after Definition 3.8: xRy, x:♢ā, y:a is provable, but not strongly
    provable if n = m + 1 and m >= 2. *)
Module E38.
Definition K := Node [♢ā] [Node [a] []].
Inductive W := w0 | w1 | w2.
Definition M : model := Model W
  (fun u v => match u, v with w0, w1 | w1, w2 => True | _, _ => False end)
  (fun u _ => u = w1).

Lemma K_provable X : prov X (seqt K).
Proof.
  apply (p_dia X _ [] [0] ā); [simpl; auto|simpl; auto|].
  apply (p_ax X _ [0] 0); simpl; auto.
Qed.
Lemma stretching_not_provable m : 2 <= m ->
  ~ prov (single m (S m)) (seqt (Node [♢ā] [Node [] [Node [a] []]])).
Proof.
  intros Hm H.
  assert (Hd : decides M).
  { apply finite_model_decides. split; [|split].
    - exists [w0; w1; w2]. intros []; simpl; auto.
    - intros [] []; simpl; auto.
    - intros [] x; simpl; auto; right; discriminate. }
  refine (prov_sound _ _ H M Hd _ (fun x => match length x with 0 => w0 | 1 => w1 | _ => w2 end) _).
  - intros m' n' (-> & ->) x y Hp. exfalso. destruct m as [|[|m]]; [lia|lia|].
    simpl in Hp. destruct Hp as (y1 & H1 & y2 & H2 & y3 & H3 & _).
    destruct x, y1, y2, y3; simpl in *; auto.
  - split.
    + intros x y Hr. simpl in Hr. intuition; try discriminate;
        match goal with E : _ = _ |- _ => injection E as <- <- end; simpl; exact I.
    + intros x A Hr. simpl in Hr. intuition; try discriminate;
        match goal with E : _ = _ |- _ => injection E as <- <- end; simpl in *; try discriminate.
      match goal with E : exists _, _ |- _ => destruct E as ([] & E1 & E2) end; simpl in *; auto.
Qed.
End E38.

(** ** An example for Remark 3.22

    The paper does not give an example for this remark.  Here is a small one: m = 1, n = 2, and
    F = □a. *)
Module R322.
Definition X := [(1, 2)].
Definition F := □a.
Definition S0 := sf F.
Definition Γ := Node (ty S0 [□a; ā]) [Node (ty S0 [♢ā; a]) []].
Definition Θ1 := Node [] [Node [♢ā] [Node [] [Node [a] []]]].
Definition V := [l1; l2].

Lemma Γ_good : good S0 Γ.
Proof. apply goodb_good. vm_compute. reflexivity. Qed.

(** For P = ∅ we have the loops from 1 to 1 and from 2 to 1.  The only unhappy demand is the path
    ⟨2,1,2⟩. *)
Lemma loops1 : loops [] Γ V = [(l1,l1); (l2,l1)].
Proof. vm_compute. reflexivity. Qed.
Lemma unhappy1 : unhappy X [] Γ V = [DP 1 2 l2 [l1; l2]].
Proof. vm_compute. reflexivity. Qed.
(** This is a dead end, since all premise sequents are axiomatic. *)
Lemma deadend1 : premises S0 Γ (DP 1 2 l2 [l1; l2]) = [].
Proof. vm_compute. reflexivity. Qed.
(** Θ1 can be learned.  Then Γ_δ is blocked, but not Γ. *)
Lemma learn1 : learnable X 1 2 F [] Γ (DP 1 2 l2 [l1; l2]) Θ1.
Proof. learn (DP 1 2 [0] [[0;0]; [0;0;0]]). Qed.
Lemma blocked1 : blockedb [Θ1] (fst (unloop Γ (DP 1 2 l2 [l1; l2]))) = true /\ blockedb [Θ1] Γ = false.
Proof. vm_compute. auto. Qed.
(** Now there are no loops any more, and Γ⋆ is happy.  So the algorithm must go to Step (2), and
    not to Step (3). *)
Lemma loops2 : loops [Θ1] Γ V = [].
Proof. vm_compute. reflexivity. Qed.
Lemma unhappy2 : unhappy X [Θ1] Γ V = [].
Proof. vm_compute. reflexivity. Qed.
End R322.

(** ** Example 3.23 (A small countermodel): m = 2 and n = 3, F = ♢ā ∨ □□a *)
Module E323.
Definition X := [(2, 3)].
Definition F := ♢ā ∨ □□a.
Definition S0 := sf F.
Definition Γ := Node (ty S0 [F; ♢ā; □□a; a]) [Node (ty S0 [ā; □a; □□a]) []].
Definition V := [l1; l2].

Lemma Γ_good : good S0 Γ.
Proof. apply goodb_good. vm_compute. reflexivity. Qed.
(** 1 ◁ 2 and 2 ◁ 1 and 2 ◁ 2, but not 1 ◁ 1 *)
Lemma arrows1 : arrows [] Γ V = [(l1,l2); (l2,l1); (l2,l2)].
Proof. vm_compute. reflexivity. Qed.
Lemma loops1 : loops [] Γ V = [(l2,l1); (l2,l2)].
Proof. vm_compute. reflexivity. Qed.
(** The remark after Definition 4.1: 1 ◁ 2 and 2 ◁ 1, but not 1 ≈ 2; and 1 ≈ 1, but not 1 ◁ 1 *)
Lemma not_equiv : cls 1 e1 [] (T Γ l1) <> cls 1 e1 [] (T Γ l2).
Proof. vm_compute. discriminate. Qed.
Lemma equiv : cls 1 e1 [] (T Γ l1) = cls 1 e1 [] (T Γ l1) /\ ~ lpdesc 1 [] Γ l1 l1.
Proof. split; [reflexivity|by_no (lpdesc_dec 1 e1 [] Γ l1 l1)]. Qed.
Lemma unhappy1 : unhappy X [] Γ V = [].
Proof. vm_compute. reflexivity. Qed.
(** So we have a countermodel with two worlds. *)
Lemma Γ_happy : happy (of_list X) (star 1 e1 [] Γ V).
Proof.
  apply (happy_star X 1 e1 S0); [vm_compute; discriminate|exact Γ_good| |].
  - intros x [<-|[<-|[]]]; eexists; reflexivity.
  - intros δ Hd. apply (yes_true (dhappy_dec 1 e1 [] Γ V δ)).
    destruct (yes (dhappy_dec 1 e1 [] Γ V δ)) eqn:E; auto. exfalso.
    assert (H : In δ (unhappy X [] Γ V)) by (apply filter_In; split; [exact Hd|now rewrite E]).
    rewrite unhappy1 in H. destruct H.
Qed.
End E323.

(** ** Example 3.24 (An axiom): m = 2 and n = 3, F = ♢♢ā ∨ □□□a, with the run in Figure 3 and
    the proof in Figure 4 *)
Module E324.
Definition X := [(2, 3)].
Definition F := ♢♢ā ∨ □□□a.
Definition S0 := sf F.
Definition n1 := ty S0 [F; ♢♢ā; ♢ā; ā; □□□a].
Definition n2 := ty S0 [♢ā; ā; □□a; □□□a].
Definition n3 := ty S0 [ā; □a; □□a; □□□a].
Definition n4 := ty S0 [a; □a; □□a; □□□a].
(** Γ in the four lines of Figure 3 *)
Definition Γ1 := Node n1 [Node n2 [Node n3 [Node n4 []]]].
Definition Γ2 := Node n1 [Node n2 [Node n3 []]].
Definition Γ3 := Node n1 [Node n2 []].
Definition Γ4 := Node n1 [].
(** The learned sequents Θ1, ..., Θ4 *)
Definition Θ1 := Node [♢♢ā] [Node [] [Node [] [Node [a] []]]].
Definition Θ2 := Node [♢♢ā] [Node [] [Node [□a] []]].
Definition Θ3 := Node [♢♢ā] [Node [□□a] []].
Definition Θ4 := Node [♢♢ā; □□□a] [].

Lemma n_unique : forallb (unique S0) [[F; ♢♢ā; ♢ā; ā; □□□a];
  [♢ā; ā; □□a; □□□a]; [ā; □a; □□a; □□□a];
  [a; □a; □□a; □□□a]] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Γ1_good : good S0 Γ1.
Proof. apply goodb_good. vm_compute. reflexivity. Qed.

(** Γ is constructed with Step (3): start with 1, then always take an unhappy formula. *)
Lemma start1 : In Γ4 (starts F) /\ blockedb [] Γ4 = false.
Proof. split; [by_yes (in_dec tree_eq_dec Γ4 (starts F))|vm_compute; reflexivity]. Qed.
Lemma step1 : In (DF l1 (□□a)) (unhappy X [] Γ4 [l1]) /\
  In Γ3 (premises S0 Γ4 (DF l1 (□□a))) /\ blockedb [] Γ3 = false.
Proof.
  split; [|split]; [vm_compute; auto|by_yes (in_dec tree_eq_dec Γ3 (premises S0 Γ4 (DF l1 (□□a))))|].
  vm_compute; reflexivity.
Qed.
Lemma step2 : In (DF l2 (□a)) (unhappy X [] Γ3 [l1; l2]) /\
  In Γ2 (premises S0 Γ3 (DF l2 (□a))) /\ blockedb [] Γ2 = false.
Proof.
  split; [|split]; [vm_compute; auto|by_yes (in_dec tree_eq_dec Γ2 (premises S0 Γ3 (DF l2 (□a))))|].
  vm_compute; reflexivity.
Qed.
Lemma step3 : In (DF l3 a) (unhappy X [] Γ2 [l1; l2; l3]) /\
  In Γ1 (premises S0 Γ2 (DF l3 a)) /\ blockedb [] Γ1 = false.
Proof.
  split; [|split]; [vm_compute; auto|by_yes (in_dec tree_eq_dec Γ1 (premises S0 Γ2 (DF l3 a)))|].
  vm_compute; reflexivity.
Qed.

(** Line 1: all formulas are happy, but the path ⟨1,2,3,4⟩ is unhappy, and all premise sequents
    are axiomatic.  We learn Θ1. *)
Definition d1 := DP 2 3 l1 [l2; l3; l4].
Lemma unhappy1 : forallb (fun δ => match δ with DF _ _ => false | DP _ _ _ _ => true end)
    (unhappy X [] Γ1 [l1; l2; l3; l4]) = true /\ In d1 (unhappy X [] Γ1 [l1; l2; l3; l4]).
Proof. split; [vm_compute; reflexivity|vm_compute; auto 20]. Qed.
Lemma deadend1 : premises S0 Γ1 d1 = [].
Proof. vm_compute. reflexivity. Qed.
Lemma learn1 : learnable X 2 3 F [] Γ1 d1 Θ1.
Proof. learn d1. Qed.
Lemma undo1 : blockedb [Θ1] Γ1 = true /\ blockedb [Θ1] Γ2 = false.
Proof. vm_compute. auto. Qed.

(** Line 2: 3:□a is unhappy, and all premise sequents are axiomatic or blocked by Θ1. *)
Lemma unhappy2 : In (DF l3 a) (unhappy X [Θ1] Γ2 [l1; l2; l3]).
Proof. vm_compute. auto. Qed.
Lemma learn2 : deadb S0 [Θ1] Γ2 (DF l3 a) = true /\ learnable X 2 3 F [Θ1] Γ2 (DF l3 a) Θ2.
Proof. split; [vm_compute; reflexivity|learn (DF l3 a)]. Qed.
Lemma undo2 : blockedb [Θ2; Θ1] Γ2 = true /\ blockedb [Θ2; Θ1] Γ3 = false.
Proof. vm_compute. auto. Qed.

(** Line 3: 2:□□a is unhappy, and we learn Θ3. *)
Lemma unhappy3 : In (DF l2 (□a)) (unhappy X [Θ2; Θ1] Γ3 [l1; l2]).
Proof. vm_compute. auto. Qed.
Lemma learn3 : deadb S0 [Θ2; Θ1] Γ3 (DF l2 (□a)) = true /\
  learnable X 2 3 F [Θ2; Θ1] Γ3 (DF l2 (□a)) Θ3.
Proof. split; [vm_compute; reflexivity|learn (DF l2 (□a))]. Qed.
Lemma undo3 : blockedb [Θ3; Θ2; Θ1] Γ3 = true /\ blockedb [Θ3; Θ2; Θ1] Γ4 = false.
Proof. vm_compute. auto. Qed.

(** Line 4: 1:□□□a is unhappy, and we learn Θ4. *)
Lemma unhappy4 : In (DF l1 (□□a)) (unhappy X [Θ3; Θ2; Θ1] Γ4 [l1]).
Proof. vm_compute. auto. Qed.
Lemma learn4 : deadb S0 [Θ3; Θ2; Θ1] Γ4 (DF l1 (□□a)) = true /\
  learnable X 2 3 F [Θ3; Θ2; Θ1] Γ4 (DF l1 (□□a)) Θ4.
Proof. split; [vm_compute; reflexivity|learn (DF l1 (□□a))]. Qed.
(** Now all sequents in the semi-saturation of r:F are axiomatic or blocked by Θ4. *)
Lemma all_blocked : forallb (blockedb [Θ4]) (starts F) = true.
Proof. vm_compute. reflexivity. Qed.

(** The proof in Figure 4, from the bottom to the top.  The labels r, y, z, u, v of the figure are
    [], [0], [0;0], [0;0;0] and [1]. *)
Lemma figure4 : prov (single 2 3) [Fm [] F].
Proof.
  apply (p_or _ _ [] (♢♢ā) (□□□a)); [simpl; auto|].
  apply (p_box _ _ [] [0] (□□a)); [simpl; auto|vm_compute; intuition discriminate|].      (* Θ4 *)
  apply (p_box _ _ [0] [0;0] (□a)); [simpl; auto|vm_compute; intuition discriminate|].     (* Θ3 *)
  apply (p_box _ _ [0;0] [0;0;0] a); [simpl; auto|vm_compute; intuition discriminate|].    (* Θ2 *)
  apply (p_R _ _ 2 3 [] [0;0;0] [[1]]);                                                    (* Θ1 *)
    [split; reflexivity|reflexivity|simpl; auto 20| |repeat constructor; simpl; tauto| |].
  - exists [0]. split; [red; simpl; auto 10|]. exists [0;0]. split; [red; simpl; auto 10|].
    exists [0;0;0]. split; [red; simpl; auto 10|reflexivity].
  - intros v [<-|[]]. vm_compute. intuition discriminate.
  - apply (p_dia _ _ [] [1] (♢ā)); [simpl; auto|simpl; auto 20|].
    apply (p_dia _ _ [1] [0;0;0] ā); [simpl; auto 20|simpl; auto|].
    apply (p_ax _ _ [0;0;0] 0); simpl; auto 20.
Qed.
End E324.

(** ** Example 3.25 (A wrong loop): m = 2 and n = 3, F = ♢♢ā ∨ (a ∨ □□b), with Figure 5 *)
Module E325.
Definition X := [(2, 3)].
Definition F := ♢♢ā ∨ (a ∨ □□b).
Definition S0 := sf F.
Definition bs := [b; □b; □□b].
Definition n1 := ty S0 (F :: ♢♢ā :: ♢ā :: a :: bs).
Definition n2 := ty S0 (♢ā :: ā :: □□a :: bs).
Definition n3 := ty S0 (ā :: □a :: □□a :: bs).
Definition n2' := ty S0 (♢♢ā :: ♢ā :: ā :: bs).
Definition Γ := Node n1 [Node n2 [Node n3 []]].
Definition Γ' := Node n1 [Node n2' []].
Definition V := [l1; l2; l3].
(** Θ1, Θ2 and Θ3 are the same as in Example 3.24. *)
Definition Θ1 := E324.Θ1.
Definition Θ2 := E324.Θ2.
Definition Θ3 := E324.Θ3.

Lemma Γ_good : good S0 Γ.
Proof. apply goodb_good. vm_compute. reflexivity. Qed.
Lemma Γ'_good : good S0 Γ'.
Proof. apply goodb_good. vm_compute. reflexivity. Qed.

(** The loops on the left in Figure 5, with the wrong loop from 3 to 1.  Only the path
    ⟨1,2,3,1⟩ is unhappy, and it is a dead end, because all premise sequents are axiomatic. *)
Lemma loops1 : loops [] Γ V = [(l2,l2); (l3,l1); (l3,l2); (l3,l3)].
Proof. vm_compute. reflexivity. Qed.
Lemma unhappy1 : unhappy X [] Γ V = [DP 2 3 l1 [l2; l3; l1]].
Proof. vm_compute. reflexivity. Qed.
Lemma deadend1 : premises S0 Γ (DP 2 3 l1 [l2; l3; l1]) = [].
Proof. vm_compute. reflexivity. Qed.
(** Γ_δ is the sequent in the middle: the new branch consists of y1, y2, y3 and copies of 2 and 3. *)
Lemma unloop1 : unloop Γ (DP 2 3 l1 [l2; l3; l1]) =
  (Node n1 [Node n2 [Node n3 []]; Node n2 [Node n3 [Node n1 [Node n2 [Node n3 []]]]]],
   DP 2 3 l1 [[1]; [1;0]; [1;0;0]]).
Proof. vm_compute. reflexivity. Qed.
Lemma learn1 : learnable X 2 3 F [] Γ (DP 2 3 l1 [l2; l3; l1]) Θ1.
Proof. learn (DP 2 3 l1 [l2; l3; l4]). Qed.
(** Now Γ is still open, but Γ_δ is blocked.  The wrong loop is gone, and 3:□a is unhappy. *)
Lemma blocked1 : blockedb [Θ1] (fst (unloop Γ (DP 2 3 l1 [l2; l3; l1]))) = true /\ blockedb [Θ1] Γ = false.
Proof. vm_compute. auto. Qed.
Lemma loops2 : loops [Θ1] Γ V = [(l2,l2); (l3,l2); (l3,l3)].
Proof. vm_compute. reflexivity. Qed.
Lemma unhappy2 : unhappy X [Θ1] Γ V = [DF l3 a].
Proof. vm_compute. reflexivity. Qed.
(** The dead ends 2 and 3 from Figure 3 *)
Lemma learn2 : deadb S0 [Θ1] Γ (DF l3 a) = true /\ learnable X 2 3 F [Θ1] Γ (DF l3 a) Θ2.
Proof. split; [vm_compute; reflexivity|learn (DF l3 a)]. Qed.
Lemma undo2 : blockedb [Θ2; Θ1] Γ = true /\ blockedb [Θ2; Θ1] (Node n1 [Node n2 []]) = false.
Proof. vm_compute. auto. Qed.
Lemma learn3 : deadb S0 [Θ2; Θ1] (Node n1 [Node n2 []]) (DF l2 (□a)) = true /\
  learnable X 2 3 F [Θ2; Θ1] (Node n1 [Node n2 []]) (DF l2 (□a)) Θ3.
Proof. split; [vm_compute; reflexivity|learn (DF l2 (□a))]. Qed.
Lemma undo3 : blockedb [Θ3; Θ2; Θ1] (Node n1 [Node n2 []]) = true /\
  blockedb [Θ3; Θ2; Θ1] (Node n1 []) = false.
Proof. vm_compute. auto. Qed.
(** The countermodel on the right in Figure 5 *)
Lemma step4 : In Γ' (premises S0 (Node n1 []) (DF l1 (□b))) /\ blockedb [Θ3; Θ2; Θ1] Γ' = false.
Proof.
  split; [by_yes (in_dec tree_eq_dec Γ' (premises S0 (Node n1 []) (DF l1 (□b))))|vm_compute; reflexivity].
Qed.
Lemma loops3 : loops [Θ3; Θ2; Θ1] Γ' [l1; l2] = [(l2,l2)].
Proof. vm_compute. reflexivity. Qed.
Lemma unhappy3 : unhappy X [Θ3; Θ2; Θ1] Γ' [l1; l2] = [].
Proof. vm_compute. reflexivity. Qed.
End E325.

(** ** Example 7.9: m = 2, n = 1, F = ♢ā ∨ □□a *)
Module E79.
Definition X := [(2, 1)].
Definition F := ♢ā ∨ □□a.
Definition n1 := ty (al F 2) [F; ♢ā; ā; □□a].
Definition n2 := ty (al F 1) [ā; □a].
Definition n3 := ty (al F 0) [a].
Definition n4 := ty (al F 1) [ā; ♢ā].
Definition n5 := ty (al F 0) [ā].
Definition Γ := Node n1 [Node n2 [Node n3 []]].
Definition Γ' := Node n1 [Node n2 [Node n3 []]; Node n4 [Node n5 []]].
Definition dunhappy t := filter (fun δ => negb (yes (gdhappy_dec (frm t) (ddesc F t) (ddesc_dec F t) (addrs t) δ))) (ddemands X F t).
Definition dloops t := filter (fun p => yes (ddesc_dec F t (fst p) (snd p))) (list_prod (addrs t) (addrs t)).
Definition k1 : label := [].
Definition k2 : label := [0].
Definition k3 : label := [0;0].
Definition k4 : label := [1].
Definition k5 : label := [1;0].

(** On the left in Figure 6, only the path ⟨1,2⟩ is unhappy. *)
Lemma loops1 : dloops Γ = [(k1,k2); (k2,k3); (k3,k1); (k3,k2); (k3,k3)].
Proof. vm_compute. reflexivity. Qed.
Lemma unhappy1 : dunhappy Γ = [DP 2 1 k1 [k2]].
Proof. vm_compute. reflexivity. Qed.
(** The sequent on the right in Figure 6 is one of the premise sequents, and it is folded. *)
Lemma premise1 : In Γ' (dpremises F Γ (DP 2 1 k1 [k2])).
Proof. by_yes (in_dec tree_eq_dec Γ' (dpremises F Γ (DP 2 1 k1 [k2]))). Qed.
Lemma folded1 : fold Γ' = Γ'.
Proof. vm_compute. reflexivity. Qed.
(** The arrows in this figure, and everybody is happy. *)
Lemma loops2 : dloops Γ' =
  [(k1,k1); (k1,k2); (k1,k4); (k2,k3);
   (k3,k1); (k3,k2); (k3,k3); (k3,k4); (k3,k5);
   (k4,k1); (k4,k2); (k4,k4); (k4,k5);
   (k5,k1); (k5,k2); (k5,k3); (k5,k4); (k5,k5)].
Proof. vm_compute. reflexivity. Qed.
Lemma unhappy2 : dunhappy Γ' = [].
Proof. vm_compute. reflexivity. Qed.
End E79.

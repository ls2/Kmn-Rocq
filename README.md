# Kmn-Rocq

This is a formalization in Rocq of Sections 2 to 8 of the paper "A
Proof Search based Decision Procedure for Pseudo-transitive and
Pseudo-dense Modal Logics" <https://arxiv.org/pdf/2612.48662>. All
numbers of definitions, lemmas, examples, and figures, here and in the
comments of the code, are those of the paper. All 20 files
compile. There is no `Admitted` and no `Axiom`, and `Print
Assumptions` says "Closed under the global context" for all theorems
in the tables below.

## How to compile

You need Rocq 9.3.1 with Stdlib 9.2.0, and no other libraries. It takes about one minute.

    rocq makefile -f _CoqProject -o Makefile
    make

## Main results

| What | Name | File |
|---|---|---|
| Cut elimination | `cut` | Labelled.v |
| r:F is provable in labK_X iff F is a theorem | `lab_complete` | Main.v |
| Algorithm 3.19 terminates, whatever choices are made | `astep_terminates` | Algorithm.v |
| It yields a proof or a finite countermodel | `decide_trans` | Algorithm.v |
| The same for Algorithm 7.8 | `dstep_terminates`, `decide_dense` | Dense.v |
| Decision for the sets of axioms in lines 1 to 3 of Figure 7 | `decide_set` | Sets.v |
| Decidability of the logic, for one axiom with arbitrary m and n | `decidable_all` | Main.v |
| Finite model property, for the sets in lines 1 to 3 of Figure 7 | `finite_model_property` | Main.v |

## Notation

| Paper | Code |
|---|---|
| a, ā, A ∧ B, A ∨ B, □A, ♢A | `Atom a`, `NAtom a`, `A ∧ B`, `A ∨ B`, `□A`, `♢A` (the last four stand for `And`, `Or`, `Box`, `Dia`) |
| Ā | `neg A` |
| ♢^m Ā ∨ □^n A | `ax m n A` |
| the set X of axioms, K_X, labK_X | `X`, `theorem X`, `prov X`; for a single axiom `X` is `single m n`, for a finite set `of_list X` |
| the rules ax, ∧, ∨, □, ♢, R^m_n | `p_ax`, `p_and`, `p_or`, `p_box`, `p_dia`, `p_R` |
| xRy, x:A | `Rel x y`, `Fm x A` |
| sequents Γ, Δ, and Θ for learned sequents | `Γ`, `Δ`, `Θ`; the current sequent of a search is a tree `t`, and `seqt t` is its labelled sequent |
| T(x) | `T t x` |
| modulus n - m, or b - a in Section 8; i ≡ j | `e`; `cong e i j` |
| Θ ⊑ Γ | `into e Θ Γ` |
| T(v) ⊑_i T(x), T(v) ⊑_i T⁺(x) | `emb e v i s`, `embp e v i s`, where `v` and `s` are the trees T(v) and T(x) |
| the learned sequents, and their labels X_P | `P`, `LX P` |
| x ◁_P y ("y could be a child of x") | `lpdesc e P t x y`, or `pdesc e P s s'` for the trees `s` and `s'` of x and y |
| Γ⋆, and Γ⋆_k | `star e e_pos P t V`, where `V` contains all labels, or the first k labels |
| demands δ: x:□A, and a path ⟨x,y_1,...,y_n⟩ | `DF x A`, and `DP m n x [y_1; ...; y_n]` |
| Γ_δ together with δ' | `unloop t δ` |
| Γ+ in Definition 3.4 | `gplus Γ δ` |
| x ≈_P y | the trees of x and y have the same `cls e e_pos P` |

## From the paper to the code

### Section 2

| Paper | Name | File |
|---|---|---|
| formulas, negation, axiom (1) | `form`, `neg`, `ax` | Syntax.v |
| 2.1 Frame, model | `frame_for`, `model`, `model_for`, `force` | Syntax.v |
| the logic (Hilbert system) | `theorem` | Syntax.v |
| 2.2 Completeness | `kripke` (m >= 1), `kripke_all` (all m) | Hilbert.v |
| 2.3 The case m = 0 | `some_path_force`, `no_path`, `zero`, `decide_zero` | Zero.v |
| Figure 1, system labK | `prov`, `hprov` (with height) | Labelled.v |
| 2.4 Substitution | `hprov_sub`, `prov_sub` | Labelled.v |
| 2.5 | `gen_id` | Labelled.v |
| 2.6 Cut elimination | `cut` | Labelled.v |
| 2.7 Soundness and completeness | `prov_sound`, `theorem_lab`, `lab_complete` | Models.v, Main.v |
| 2.8 Model of a sequent | `modelof` | Models.v |
| 2.9 Happy | `happy_fm`, `happy_path`, `happy` | Models.v |
| 2.10 | `happy_model`, `happy_force` | Models.v |
| 2.11 Axiomatic | `axiomatic`, `axiomatic_prov` | SemiSat.v |

### Section 3

| Paper | Name | File |
|---|---|---|
| 3.1 Nice sequent, relevant formula, T(x) | `tree`, `seqt`, `nice`, `relevant`, `T` | Trees.v, Soundness.v, Syntax.v, Search.v |
| 3.2 Semi-saturated, semi-saturation tree, rule s-sat | `semisat`, `sstree`, `ssat` | SemiSat.v |
| s-sat is sound, and every sequent has a semi-saturation | `ssat_sound`, `ssat_exists` | SemiSat.v |
| 3.3 | `minimal` | SemiSat.v |
| 3.4 Premise sequents | `gplus`, `premises`, `premises_leaves` | SemiSat.v, Soundness.v |
| after 3.4: formulas are only added at new labels | `only_new_premises`, `premises_only_new` | SemiSat.v |
| 3.5 | `premise_same`, `premises_good`, `good_semisat` | SemiSat.v, Algorithm.v |
| 3.7 Homomorphism | `hits`, `into` | Learned.v |
| 3.8 Stretching, strongly provable | `stretch`, `strong` | Learned.v |
| 3.9 Blocked, open | `blocked`, `open`, `sblocked` | Learned.v, SemiSat.v |
| 3.10 Notation | `emb`, `embp` | Learned.v |
| 3.11 "y could be a child of x" | `pdesc`, `lpdesc` | Learned.v, Search.v |
| 3.12 | `pdesc_child` | Learned.v |
| 3.13 Loop | `loop` | Search.v |
| 3.14 Copy Lemma | `copy_lemma_map`, `copy_lemma` | Learned.v |
| 3.15 Γ⋆ and Γ⋆_k | `star`, `star_loops` | Search.v |
| 3.16 Demand, attached witness | `demands`, `attached` | Search.v |
| 3.17 The sequent Γ_δ | `unloop` | Search.v |
| 3.18 | `unloop_open`, `unloop_dead` | Search.v |
| 3.19 Algorithm | `astep`, `ends_provable`, `ends_countermodel`, `stop`, `pick`, `extend`, `undo` | Algorithm.v, Termination.v |
| after 3.19: Step (3) always finds a demand | `find_demand`, `next` | Algorithm.v |
| 3.20 Learning smaller sequents | `learnable`, `blocked_tree` | Algorithm.v, SemiSat.v |
| example after 3.8, and Examples 3.23, 3.24, 3.25 | modules `E38`, `E323`, `E324`, `E325` | Examples.v |
| an example for Remark 3.22 (not in the paper) | module `R322` | Examples.v |

### Sections 4 to 6

| Paper | Name | File |
|---|---|---|
| 4.1 x ≈_P y | `cls` | Termination.v |
| after 4.1: ≈_P in Example 3.23 | `not_equiv`, `equiv` in module `E323` | Examples.v |
| 4.2 | `cls_pdesc` | Termination.v |
| 4.3 | `extend_wf` | Termination.v |
| 4.4 Kruskal's Theorem | `kruskal`, `kruskal_seq` | Kruskal.v |
| 4.5 Termination | `astep_terminates` | Algorithm.v |
| 5.1 Completeness | `stop_countermodel` | Algorithm.v |
| 6.1 Shortening | `shorten` | Soundness.v |
| 6.2 Transfer | `transfer` | Learned.v |
| 6.3 | `deadend_tree`, and `deadend` for premise sequents | SemiSat.v, Soundness.v |
| 6.4 Soundness | `learnable_strong`, `astep_AInv`, `start_provable` | Algorithm.v |
| 6.5 Decision procedure | `decide_trans` | Algorithm.v |

### Section 7 (all in Dense.v, except where it is mentioned)

| Paper | Name |
|---|---|
| 7.1 Level, nice sequent, allowed formulas | `al`, `dgood` |
| 7.2 Copy at level j, homomorphism | `trunc`, `sim` (Trees.v) |
| 7.3 x ◁ y, and Γ⋆ | `ddesc`, `dstar` |
| 7.4 | `ddesc_coh`, `dstar_happy` |
| 7.5 | `real` |
| 7.6 | `top` |
| premise sequents in Section 7 | `dpremises`, `dpremises_leaves` (SemiSat.v) |
| 7.7 Folded | `folded`, `fold` |
| 7.8 Algorithm | `dchild`, `dstep` |
| 7.9 Example | module `E79` (Examples.v) |
| 7.10 (a), (b) | `folded_rigid`, `cands_complete` |
| 7.11 | `grow` |
| 7.12 | `dstep_terminates`, `dcountermodel`, `dsound`, `decide_dense` |

### Section 8

| Paper | Name | File |
|---|---|---|
| 8.1 Only pseudo-dense axioms | `setdense` | Sets.v |
| 8.2 | `shorten` | Soundness.v |
| 8.3 With Condition (6) | `settrans` | Sets.v |
| 8.4 With reflexivity | `reflexive` | Sets.v |
| Figure 7, lines 1 to 3 | `covered`, `decide_set` | Sets.v |
| 8.5 Infinite sets | `finite_subset`, `infinite_set` | Infinite.v, Main.v |

Sections 3 to 6 are proved directly for the sets of axioms in Theorem 8.3. One axiom is a special case.

Not formalized: Example 9.1 (the open case).

## What was found about the paper

- There is no gap or error in the statements and proofs of Sections 2 to 8 that are listed above.
- Cut elimination, Theorem 2.7, the Copy Lemma, and Lemma 7.10(a) are proved as in the paper.
- The examples were checked by computation: the loops in Figures 5 and 6, every step of the run in
  Figure 3 with the learned sequents Θ1, ..., Θ4, and the learned sequents in Figure 5. The proof in
  Figure 4 is a proof in labK.

## Where the code differs from the paper

- **Sequents.** A nice sequent is a tree whose nodes carry lists of formulas, and `seqt` turns it into a
  labelled sequent. A label is a list of numbers, the address of a node in the tree.
- **Semi-saturation.** The algorithms compute the premise sequents directly, and leave out the axiomatic
  ones. SemiSat.v proves that these are the leaves of the semi-saturation trees in Definitions 3.2 and 3.4.
  Therefore, `blocked` only speaks about homomorphisms, and `sblocked` is Definition 3.9, which also
  includes the axiomatic sequents.
- **Learning.** `learnable` is Step (4) with Remark 3.20: every nice Θ with Θ ⊑ Γ_δ that is itself a dead
  end for some δ' can be learned. Θ must not be a single label without formulas, because this would be the
  empty sequent. In the paper this case cannot happen, since the empty sequent is not provable.
- **Termination.** The proofs are constructive (well-founded relations in place of infinite sequences).
- **Kruskal's Theorem.** It is not quoted but proved, for homomorphisms that need not be injective. This
  is all that Lemma 4.4 needs.
- **Finitely many sequents in 7.10(b).** The code counts nice sequents up to homomorphisms in both
  directions, and not folded sequents up to renaming.
- **Proofs as output.** `decide_trans` and `decide_dense` say whether there is a proof in labK or a finite
  countermodel, and prove that this is correct. They do not return the proof as a data structure.
- **Classical logic.** Excluded middle is an explicit hypothesis, and not an axiom, of the theorems about
  arbitrary Kripke models (`kripke`, `lab_complete` from left to right), of those about infinite sets of
  axioms, and of those that follow from them. `kripke_all` and `decidable_all`, which include m = 0, also
  assume that sets of formulas with the same elements are equal. The algorithms, their termination, and
  the correctness of their answers with respect to labK and finite models do not need this.

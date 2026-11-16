(** * Edges, and the worked examples

    The remaining pieces of Section 3 of "Quantum Couplings as Graphs":
    the position basis and its partial traces (Definition 3, equation
    (18)), layers supported on one or two edges (Section 3.2, equation
    (19)), and the worked examples of Section 3.5 that are stated for a
    general dimension: (a) classical transport, (b) the maximally
    entangled coupling and (f) the star. The example of Section 2.6 is
    here as well. The examples with fixed small dimension are in
    [GraphExamplesSmall.v]. *)

From QOT Require Export LayeredGraphs.
From QOT Require Export GraphOperations.
From QOT Require Export GraphBases.
From QOT Require Export GraphCost.
From QOT Require Export GraphOptimality.
From QOT Require Export Vectorisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Section Edges.

Variable d : nat.

(** ** The position basis (Definition 3)

    The position of the edge [e_ij] is [|p> = |x_i> ⊗ |y_j>], the standard
    basis vector at the composite index [mxvec_index i j]; it is the ket
    of the Dirac layer on [e_ij]. *)
Lemma lket_delta (i j : 'I_d) :
  lket (delta_mx i j : 'M[C]_d) = delta_mx (mxvec_index i j) ord0.
Proof.
apply/matrixP => p q; rewrite ord1; case/mxvec_indexP: p => a b.
by rewrite lketE !mxE Tensor.mxvec_index_inj eqxx andbT.
Qed.

(** [|p><q|] for two positions. *)
Definition pos_op (i j i' j' : 'I_d) : 'M[C]_(d * d) :=
  delta_mx (mxvec_index i j) (mxvec_index i' j').

Lemma pos_opE (i j i' j' : 'I_d) :
  pos_op i j i' j' =
  lket (delta_mx i j : 'M[C]_d) *m (lket (delta_mx i' j' : 'M[C]_d))^t*.
Proof. by rewrite !lket_delta trmx_delta map_delta_mx mul_delta_mx. Qed.

(** Equation (18): the partial traces on the position basis. *)
Lemma ptraceR_pos (i j i' j' : 'I_d) :
  ptraceR (pos_op i j i' j') = (j == j')%:R *: delta_mx i i'.
Proof.
apply/matrixP => a b; rewrite !mxE (bigD1 j) //= big1 ?addr0 => [|k nk].
  rewrite !mxE !Tensor.mxvec_index_inj eqxx andbT -natrM mulnb.
  by case: (a == i); case: (b == i'); case: (j == j').
by rewrite !mxE !Tensor.mxvec_index_inj (negbTE nk) andbF.
Qed.

Lemma ptraceL_pos (i j i' j' : 'I_d) :
  ptraceL (pos_op i j i' j') = (i == i')%:R *: delta_mx j j'.
Proof.
apply/matrixP => a b; rewrite !mxE (bigD1 i) //= big1 ?addr0 => [|k nk].
  rewrite !mxE !Tensor.mxvec_index_inj eqxx /= -natrM mulnb.
  by case: (a == j); case: (b == j'); case: (i == i').
by rewrite !mxE !Tensor.mxvec_index_inj (negbTE nk).
Qed.

(** ** Edges carry amplitudes (Section 3.2) *)

(** A layer supported on the single edge [e_ij] with amplitude [c]
    denotes [|c|^2 |x_i y_j><x_i y_j|]: transport of mass [|c|^2] from
    [u_i] to [v_j], the classical edge. *)
Lemma linterp_edge (c : C) (i j : 'I_d) :
  linterp (c *: delta_mx i j) = `|c| ^+ 2 *: pos_op i j i j.
Proof. by rewrite linterpZ pos_opE. Qed.

(** Equation (19): a layer supported on two edges [e_p] and [e_q] denotes
    a transport part and a coherence part. Coherence between edges is a
    consequence of sharing a layer. *)
Lemma linterp_two_edges (a b : C) (i j i' j' : 'I_d) :
  linterp (a *: delta_mx i j + b *: delta_mx i' j') =
  (`|a| ^+ 2 *: pos_op i j i j + `|b| ^+ 2 *: pos_op i' j' i' j') +
  ((a * conjC b) *: pos_op i j i' j' + (b * conjC a) *: pos_op i' j' i j).
Proof.
rewrite /linterp vecD !lketZ trmxC_add !trmxC_scale mulmxDl !mulmxDr.
rewrite -!scalemxAl -!scalemxAr !scalerA -!pos_opE !normCK.
by rewrite [X in _ + X]addrC addrACA.
Qed.

End Edges.

(** ** Worked example (a): classical transport

    A classical transport plan [s >= 0] with [\sum_ij s_ij = 1], in any
    dimension: one layer per edge, layer [(i, j)] carrying the single
    amplitude [√s_ij]. The layered graph transports the diagonal state of
    the row sums of [s] to the diagonal state of its column sums, and
    its interpretation is diagonal in the position basis: every
    classical transport plan is a layered graph. *)
Section ClassicalTransport.

Variable d : nat.
Variable s : 'I_d -> 'I_d -> C.
Hypothesis s_ge0 : forall i j, 0 <= s i j.
Hypothesis s_sum1 : \sum_i \sum_j s i j = 1.

Definition classical_graph : lgraph d :=
  [seq sqrtC (s ij.1 ij.2) *: delta_mx ij.1 ij.2 | ij : 'I_d * 'I_d].

Lemma big_classical (V : nmodType) (F : 'M[C]_d -> V) :
  \sum_(L <- classical_graph) F L =
  \sum_i \sum_j F (sqrtC (s i j) *: delta_mx i j).
Proof.
rewrite big_map big_enum /= [RHS]pair_bigA /=.
by apply: eq_bigr => -[i j].
Qed.

Lemma classical_lgraph : is_lgraph classical_graph.
Proof.
rewrite /is_lgraph /gmass big_classical -[RHS]s_sum1.
apply: eq_bigr => i _; apply: eq_bigr => j _.
by rewrite lmassZ lmass_delta mulr1 sqrtC_normsq.
Qed.

Lemma ginterp_classical :
  ginterp classical_graph = \sum_i \sum_j s i j *: pos_op i j i j.
Proof.
rewrite /ginterp big_classical.
apply: eq_bigr => i _; apply: eq_bigr => j _.
by rewrite linterp_edge sqrtC_normsq.
Qed.

Lemma margL_classical :
  margL classical_graph = diag_mx (\row_i \sum_j s i j).
Proof.
rewrite /margL ginterp_classical diag_mx_sum_delta.
rewrite (big_morph _ (@ptraceRD d) (@ptraceR0 d)); apply: eq_bigr => i _.
rewrite (big_morph _ (@ptraceRD d) (@ptraceR0 d)) mxE scaler_suml.
by apply: eq_bigr => j _; rewrite ptraceR_scale ptraceR_pos eqxx scale1r.
Qed.

Lemma margR_classical :
  margR classical_graph = diag_mx (\row_j \sum_i s i j).
Proof.
rewrite /margR ginterp_classical diag_mx_sum_delta exchange_big /=.
rewrite (big_morph _ (@ptraceLD d) (@ptraceL0 d)); apply: eq_bigr => j _.
rewrite (big_morph _ (@ptraceLD d) (@ptraceL0 d)) mxE scaler_suml.
by apply: eq_bigr => i _; rewrite ptraceL_scale ptraceL_pos eqxx scale1r.
Qed.

Theorem classical_transports :
  transports classical_graph
    (diag_mx (\row_i \sum_j s i j)) (diag_mx (\row_j \sum_i s i j)).
Proof.
split; [exact: classical_lgraph | exact: margL_classical | exact: margR_classical].
Qed.

(** The statement [s ∈ Π(a, b)] recovered as a quantum coupling. *)
Corollary classical_coupling :
  QCouplings (diag_mx (\row_i \sum_j s i j)) (diag_mx (\row_j \sum_i s i j))
    (\sum_i \sum_j s i j *: pos_op i j i j).
Proof.
by rewrite -ginterp_classical; apply: transports_coupling classical_transports.
Qed.

End ClassicalTransport.

(** ** The example of Section 2.6

    For probability vectors [p] and [q], the family indexed by pairs
    [(a, b)] with [V_ab = √(d p_a q_b) |a><b|], equation (17), satisfies
    both constraints of (16) for the diagonal states of [p] and [q]. The
    running example is the instance [d = 4], [p = (0.3, 0.2, 0.3, 0.2)],
    [q = (0.4, 0.1, 0.1, 0.4)]. *)
Section ProductFamily.

Variable d : nat.
Variables p q : 'I_d -> C.
Hypotheses (p_ge0 : forall a, 0 <= p a) (q_ge0 : forall b, 0 <= q b).
Hypotheses (p_sum1 : \sum_a p a = 1) (q_sum1 : \sum_b q b = 1).

Definition product_family : seq 'M[C]_d :=
  [seq sqrtC (d%:R * p ab.1 * q ab.2) *: delta_mx ab.1 ab.2 | ab : 'I_d * 'I_d].

Let w_ge0 (a b : 'I_d) : 0 <= d%:R * p a * q b.
Proof. by rewrite !mulr_ge0 // ler0n. Qed.

Lemma edge_mul_adj (w : C) (a b : 'I_d) :
  0 <= w ->
  (sqrtC w *: delta_mx a b) *m (sqrtC w *: delta_mx a b)^t* = w *: delta_mx a a.
Proof.
move=> w_ge0'; rewrite trmxC_scale -scalemxAl -scalemxAr scalerA -normCK.
by rewrite sqrtC_normsq // delta_trmxC mul_delta_mx.
Qed.

Lemma edge_adj_mul (w : C) (a b : 'I_d) :
  0 <= w ->
  (sqrtC w *: delta_mx a b)^t* *m (sqrtC w *: delta_mx a b) = w *: delta_mx b b.
Proof.
move=> w_ge0'; rewrite trmxC_scale -scalemxAl -scalemxAr scalerA mulrC -normCK.
by rewrite sqrtC_normsq // delta_trmxC mul_delta_mx.
Qed.

Lemma product_family_couples :
  kraus_couples product_family (diag_mx (\row_a p a)) (diag_mx (\row_b q b)).
Proof.
split.
- rewrite big_map big_enum /= diag_mx_sum_delta scaler_sumr.
  rewrite -(pair_bigA _ (fun a b =>
    (sqrtC (d%:R * p a * q b) *: delta_mx a b) *m
    (sqrtC (d%:R * p a * q b) *: delta_mx a b)^t*)) /=.
  apply: eq_bigr => a _; rewrite mxE scalerA.
  under eq_bigr => b _ do rewrite edge_mul_adj //.
  by rewrite -scaler_suml -mulr_sumr q_sum1 mulr1.
- rewrite big_map big_enum /= tr_diag_mx diag_mx_sum_delta scaler_sumr.
  rewrite -(pair_bigA _ (fun a b =>
    (sqrtC (d%:R * p a * q b) *: delta_mx a b)^t* *m
    (sqrtC (d%:R * p a * q b) *: delta_mx a b))) /= exchange_big /=.
  apply: eq_bigr => b _; rewrite mxE scalerA.
  under eq_bigr => a _ do rewrite edge_adj_mul // mulrAC.
  by rewrite -scaler_suml -mulr_sumr p_sum1 mulr1.
Qed.

End ProductFamily.

(** ** Worked example (b): a maximally entangled coupling

    One layer with [λ_ii = 1/√d] on every self-loop, in any dimension
    [d > 0] (the notes take [d = 2]). Every vertex has exactly one
    incident edge; the graph transports the maximally mixed state to
    itself, [⟦G⟧ = |ψ_d><ψ_d|] is not diagonal in the position basis, and
    its antisymmetric cost vanishes. *)
Section MaximallyEntangled.

Variable d : nat.
Hypothesis d_gt0 : (0 < d)%N.

Let d_neq0 : d%:R != 0 :> C. Proof. by rewrite pnatr_eq0 -lt0n. Qed.

Definition entangled_layer : 'M[C]_d := (sqrtC d%:R)^-1 *: 1%:M.

Definition entangled_graph : lgraph d := atom entangled_layer.

Lemma entangled_lgraph : is_lgraph entangled_graph.
Proof.
rewrite /is_lgraph gmass_atom lmassZ lmass1 normsq_sqrtCV ?ler0n //.
by rewrite mulVf.
Qed.

Lemma ginterp_entangled : ginterp entangled_graph = psi_d d *m (psi_d d)^t*.
Proof. by rewrite ginterp_atom /linterp lketZ. Qed.

Lemma margL_entangled : margL entangled_graph = d%:R^-1 *: 1%:M.
Proof.
rewrite margL_mx big_seq1 trmxC_scale -scalemxAl -scalemxAr scalerA -normCK.
by rewrite trmxC1 mulmx1 normsq_sqrtCV ?ler0n.
Qed.

Lemma margR_entangled : margR entangled_graph = d%:R^-1 *: 1%:M.
Proof.
rewrite margR_mx big_seq1 trmxC_scale -scalemxAl -scalemxAr scalerA mulrC -normCK.
by rewrite trmxC1 mulmx1 normsq_sqrtCV ?ler0n // linearZ /= trmx1.
Qed.

Theorem entangled_transports :
  transports entangled_graph (d%:R^-1 *: 1%:M) (d%:R^-1 *: 1%:M).
Proof.
split; [exact: entangled_lgraph | exact: margL_entangled | exact: margR_entangled].
Qed.

(** Every edge is a self-loop, so the layer is free. *)
Lemma cost_entangled : \tr (ginterp entangled_graph *m Pasym d) = 0.
Proof.
by rewrite ginterp_atom cost_symmetric_layer // /entangled_layer linearZ /= trmx1.
Qed.

End MaximallyEntangled.

(** ** Worked example (f): a star

    General [d > 0], one layer, carrying all of the mass out of the source
    vertex [u] and spreading it evenly over every target vertex:
    [λ_uj = 1/√d]. The graph transports the pure state [|x_u><x_u|] to the
    pure state [|w><w|] of the uniform superposition of the targets,
    [1/d J] with [J] the all-ones matrix, and its interpretation is the
    only coupling of that pair. *)
Section Star.

Variable d : nat.
Hypothesis d_gt0 : (0 < d)%N.
Variable u : 'I_d.

Let d_neq0 : d%:R != 0 :> C. Proof. by rewrite pnatr_eq0 -lt0n. Qed.

Definition star_layer : 'M[C]_d :=
  (sqrtC d%:R)^-1 *: \matrix_(i, j) (i == u)%:R.

Definition star_graph : lgraph d := atom star_layer.

Lemma margL_star : margL star_graph = delta_mx u u.
Proof.
rewrite margL_mx big_seq1 trmxC_scale -scalemxAl -scalemxAr scalerA -normCK.
rewrite normsq_sqrtCV ?ler0n //; apply/matrixP => a b; rewrite !mxE.
under eq_bigr => j _ do rewrite !mxE conjC_nat.
rewrite sumr_const card_ord -[(_ * _) *+ d]mulr_natr mulrCA mulVf // mulr1.
by rewrite -natrM mulnb.
Qed.

Lemma margR_star : margR star_graph = d%:R^-1 *: const_mx 1.
Proof.
rewrite margR_mx big_seq1 trmxC_scale -scalemxAl -scalemxAr scalerA mulrC -normCK.
rewrite normsq_sqrtCV ?ler0n //; apply/matrixP => a b; rewrite !mxE.
congr (_ * _); rewrite (bigD1 u) //= !mxE eqxx conjC_nat mulr1 big1 ?addr0 //.
by move=> i ne; rewrite !mxE (negbTE ne) mulr0.
Qed.

Lemma star_lgraph : is_lgraph star_graph.
Proof.
rewrite /is_lgraph gmass_tr -ptraceR_trace -/(margL _) margL_star.
rewrite /mxtrace (bigD1 u) //= mxE !eqxx big1 ?addr0 // => i ne.
by rewrite mxE (negbTE ne).
Qed.

Theorem star_transports :
  transports star_graph (delta_mx u u) (d%:R^-1 *: const_mx 1).
Proof. split; [exact: star_lgraph | exact: margL_star | exact: margR_star]. Qed.

(** Equation (25): the layer factors, [⟦G⟧ = |x_u><x_u| ⊗ |w><w|]. *)
Lemma ginterp_star :
  ginterp star_graph = delta_mx u u *t* (d%:R^-1 *: const_mx 1).
Proof.
apply: coupling_pure_left; rewrite -margL_star -margR_star.
exact: graph_soundness star_lgraph.
Qed.

(** A coupling with a pure marginal is a product:
    [C(ρ, σ) = { ⟦G⟧ }]. *)
Theorem star_unique (Gam : 'M[C]_(d * d)) :
  QCouplings (delta_mx u u) (d%:R^-1 *: const_mx 1) Gam ->
  Gam = ginterp star_graph.
Proof. by move=> /coupling_pure_left ->; rewrite ginterp_star. Qed.

Corollary star_optimal (W : forall d, 'M[C]_(d * d)) : optimal W star_graph.
Proof.
apply: optimal_unique; last exact: star_lgraph.
by rewrite margL_star margR_star; exact: star_unique.
Qed.

End Star.

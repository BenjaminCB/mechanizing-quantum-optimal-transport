(** * The cost of a layered graph

    Section 7 of "Quantum Couplings as Graphs": the antisymmetric cost
    [Tr(P_asym ⟦G⟧)] read off the amplitudes of a layered graph. In a
    common basis this is the mirror rule (Lemma 4); for differing bases it
    is the generalised mirror rule (Theorem 3), obtained by relabelling
    the source side in the target basis ([GraphBases.relabel], Lemma 5).

    The swap [S] of the notes is [flipmx d], and the cost of a bipartite
    operator [tau] is written [\tr (tau *m Pasym d)] as in [Cost.Tc]. *)

From QOT Require Export LayeredGraphs.
From QOT Require Export GraphOperations.
From QOT Require Export GraphBases.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Section MirrorSums.

Variable d : nat.

(** Folding the two triangles of the index square together: a double sum
    whose diagonal vanishes is a sum over the pairs [i < j] of each cell
    and its mirror cell. *)
Lemma sum_mirror (f : 'I_d -> 'I_d -> C) :
  (forall i, f i i = 0) ->
  \sum_i \sum_j f i j = \sum_(i < d) \sum_(j < d | (i < j)%N) (f i j + f j i).
Proof.
move=> fdiag.
have -> : \sum_i \sum_j f i j =
    \sum_(i < d) \sum_(j < d | (i < j)%N) f i j + \sum_(i < d) \sum_(j < d | (j < i)%N) f i j.
  rewrite -big_split /=; apply: eq_bigr => i _.
  rewrite (bigID (fun j : 'I_d => (i < j)%N)) /=; congr (_ + _).
  rewrite big_mkcond [RHS]big_mkcond /=; apply: eq_bigr => j _.
  rewrite -leqNgt leq_eqVlt.
  have [/val_inj ->|_] /= := eqVneq (j : nat) i; last by [].
  by rewrite ltnn fdiag.
have -> : \sum_(i < d) \sum_(j < d | (j < i)%N) f i j = \sum_(i < d) \sum_(j < d | (i < j)%N) f j i.
  under eq_bigr => i _ do rewrite big_mkcond /=.
  rewrite exchange_big /=; apply: eq_bigr => i _.
  by rewrite [RHS]big_mkcond.
rewrite -big_split /=; apply: eq_bigr => i _.
by rewrite -big_split.
Qed.

(** One mirror difference: cell [(i, j)] plus its mirror cell [(j, i)]. *)
Lemma mirror_cell (a b : C) :
  conjC a * (a - b) + conjC b * (b - a) = `|a - b| ^+ 2.
Proof.
rewrite normCK rmorphB /= -[b - a]opprB mulrN -mulrBl.
by rewrite mulrC.
Qed.

End MirrorSums.

Section MirrorRule.

Variable d : nat.

Implicit Types (L : 'M[C]_d) (G : lgraph d).

(** The entrywise conjugate [Λ̄] (no transpose). *)
Definition conjmx L : 'M[C]_d := map_mx conjC L.

(** [Tr(Λ̄ Λ) = \sum_ij conj(λ_ij) λ_ji]: the bar conjugates each entry
    and the trace does the mirroring. *)
Lemma tr_conjmx_mul L : \tr (conjmx L *m L) = \sum_i \sum_j conjC (L i j) * L j i.
Proof.
by apply: eq_bigr => i _; rewrite mxE; apply: eq_bigr => j _; rewrite mxE.
Qed.

(** ** Lemma 4 (Mirror rule) *)

(** Equation (30): the swap reverses every edge, [S|φ_λ> = |φ_λᵀ>]. *)
Lemma flip_lket L : flipmx d *m lket L = lket L^T.
Proof.
apply/matrixP => p q; rewrite ord1; case/mxvec_indexP: p => i j.
by rewrite flip_mul_row !lketE mxE.
Qed.

Lemma lket_dot L L' :
  ((lket L)^t* *m lket L') ord0 ord0 = \sum_i \sum_j conjC (L i j) * L' i j.
Proof.
rewrite mxE sum_position; apply: eq_bigr => i _; apply: eq_bigr => j _.
by rewrite !mxE !mxvecE.
Qed.

(** Equation (31): [<φ_λ|S|φ_λ> = \sum_ij conj(λ_ij) λ_ji]. *)
Lemma lket_flip_dot L :
  ((lket L)^t* *m flipmx d *m lket L) ord0 ord0 =
  \sum_i \sum_j conjC (L i j) * L j i.
Proof.
rewrite -mulmxA flip_lket lket_dot.
by apply: eq_bigr => i _; apply: eq_bigr => j _; rewrite mxE.
Qed.

Lemma lket_dot_mass L : ((lket L)^t* *m lket L) ord0 ord0 = lmass L.
Proof.
rewrite lket_dot; apply: eq_bigr => i _; apply: eq_bigr => j _.
by rewrite normCK mulrC.
Qed.

(** [Tr(P_asym |φ><φ|) = <φ|P_asym|φ>], for any cost operator. *)
Lemma tr_linterp_mul L (W : 'M[C]_(d * d)) :
  \tr (linterp L *m W) = ((lket L)^t* *m W *m lket L) ord0 ord0.
Proof.
rewrite /linterp -mulmxA mxtrace_mulC.
by rewrite /mxtrace big_ord1.
Qed.

(** The cost of a layer as half the mass minus the mirror overlap: the
    second form of (35), and the display preceding the cell matrices in
    the proof of Lemma 4. *)
Lemma cost_layer_overlap L :
  \tr (linterp L *m Pasym d) = 2^-1 * (lmass L - \tr (conjmx L *m L)).
Proof.
rewrite tr_linterp_mul /Pasym -scalemxAr -scalemxAl mxE; congr (_ * _).
rewrite mulmxBr mulmx1 mulmxBl mxE; congr (_ + _); first exact: lket_dot_mass.
by rewrite mxE lket_flip_dot tr_conjmx_mul.
Qed.

Lemma mirror_overlap L :
  lmass L - \tr (conjmx L *m L) =
  \sum_(i < d) \sum_(j < d | (i < j)%N) `|L i j - L j i| ^+ 2.
Proof.
rewrite tr_conjmx_mul.
have -> : lmass L - \sum_i \sum_j conjC (L i j) * L j i =
    \sum_i \sum_j conjC (L i j) * (L i j - L j i).
  rewrite /lmass -sumrB; apply: eq_bigr => i _.
  rewrite -sumrB; apply: eq_bigr => j _.
  by rewrite normCK mulrBr [L i j * _]mulrC.
rewrite sum_mirror; last by move=> i; rewrite subrr mulr0.
apply: eq_bigr => i _; apply: eq_bigr => j _.
exact: mirror_cell.
Qed.

(** Equation (32): a self-loop costs nothing, and an edge that is not a
    self-loop is only ever compared with its mirror, in its own layer. *)
Theorem mirror_rule L :
  \tr (linterp L *m Pasym d) =
  2^-1 * \sum_(i < d) \sum_(j < d | (i < j)%N) `|L i j - L j i| ^+ 2.
Proof. by rewrite cost_layer_overlap mirror_overlap. Qed.

(** Remark 1, equation (40): the two terms collect into one trace. *)
Lemma cost_layer_trace L :
  \tr (linterp L *m Pasym d) = 2^-1 * \tr ((L^t* - conjmx L) *m L).
Proof.
by rewrite cost_layer_overlap mulmxBl linearB /= lmass_trmx mxtrace_mulC.
Qed.

(** Equation (33): summing over the layers of a layered graph. *)
Lemma tr_ginterp_mul G (W : 'M[C]_(d * d)) :
  \tr (ginterp G *m W) = \sum_(L <- G) \tr (linterp L *m W).
Proof. by rewrite /ginterp mulmx_suml raddf_sum. Qed.

Theorem mirror_rule_graph G :
  \tr (ginterp G *m Pasym d) =
  \sum_(L <- G) 2^-1 * \sum_(i < d) \sum_(j < d | (i < j)%N) `|L i j - L j i| ^+ 2.
Proof.
by rewrite tr_ginterp_mul; apply: eq_bigr => L _; rewrite mirror_rule.
Qed.

(** A symmetric layer -- every edge agreeing with its mirror -- is free. *)
Corollary cost_symmetric_layer L : L^T = L -> \tr (linterp L *m Pasym d) = 0.
Proof.
move=> Lsym; rewrite mirror_rule big1 ?mulr0 // => i _; rewrite big1 // => j _.
by rewrite -{2}Lsym mxE subrr normr0 expr0n.
Qed.

End MirrorRule.

(** ** Theorem 3 (Generalised mirror rule)

    The source side is labelled by the columns of [X] and the target side
    by the columns of [Y]. With [Λ~ = relabel X Y Λ] the matrix of
    Lemma 5,

      [Tr(P_asym ⟦λ⟧) = 1/2 \sum_(i<j) |λ~_ij - λ~_ji|^2
                      = 1/2 (m(λ) - Tr(conj(Λ~) Λ~))].

    The notes evaluate [|| (1 - S)|φ_λ> ||^2] in the antisymmetrised
    position basis of [{|y_i>}]. Here the same step is the invariance of
    [P_asym] under [Y ⊗ Y] ([SymAsym.Pasym_kron_unitary_inv]), which
    moves the computation to the coordinates of [{|y_i>}], where it is
    the mirror rule. *)
Section GeneralisedMirrorRule.

Variable d : nat.
Variables X Y : 'M[C]_d.
Hypotheses (HX : X \is unitarymx) (HY : Y \is unitarymx).

Implicit Types (L : 'M[C]_d) (G : lgraph d).

(** In a common basis [Y], the cost does not see the basis. *)
Lemma cost_common_basis (tau : 'M[C]_(d * d)) :
  \tr ((Y *t* Y) *m tau *m (Y *t* Y)^t* *m Pasym d) = \tr (tau *m Pasym d).
Proof.
rewrite -[in RHS](Pasym_kron_unitary_inv HY).
by rewrite -!mulmxA mxtrace_mulC !mulmxA.
Qed.

Lemma cost_blinterp L :
  \tr (blinterp X Y L *m Pasym d) =
  \tr (linterp (relabel X Y L) *m Pasym d).
Proof. by rewrite (blinterp_relabel _ HY) blinterpE cost_common_basis. Qed.

Lemma generalised_cost_overlap L :
  \tr (blinterp X Y L *m Pasym d) =
  2^-1 * (lmass L - \tr (conjmx (relabel X Y L) *m relabel X Y L)).
Proof. by rewrite cost_blinterp cost_layer_overlap (lmass_relabel HX HY). Qed.

Theorem generalised_mirror_rule L :
  let L' := relabel X Y L in
  \tr (blinterp X Y L *m Pasym d) =
    2^-1 * \sum_(i < d) \sum_(j < d | (i < j)%N) `|L' i j - L' j i| ^+ 2 /\
  \tr (blinterp X Y L *m Pasym d) =
    2^-1 * (lmass L - \tr (conjmx L' *m L')).
Proof.
move=> L'; rewrite cost_blinterp; split; first exact: mirror_rule.
by rewrite cost_layer_overlap (lmass_relabel HX HY).
Qed.

(** Remark 1, equation (40), for differing bases. *)
Lemma generalised_cost_trace L :
  let L' := relabel X Y L in
  \tr (blinterp X Y L *m Pasym d) = 2^-1 * \tr ((L'^t* - conjmx L') *m L').
Proof. by move=> L'; rewrite cost_blinterp cost_layer_trace. Qed.

(** Equation (39): summing over the layers. The relabelling is the same
    for every layer. *)
Theorem generalised_mirror_rule_graph G :
  \tr (binterp X Y G *m Pasym d) =
  \sum_(L <- G) 2^-1 *
    \sum_(i < d) \sum_(j < d | (i < j)%N)
      `|relabel X Y L i j - relabel X Y L j i| ^+ 2.
Proof.
rewrite binterp_sum mulmx_suml raddf_sum /=.
by apply: eq_bigr => L _; have [-> _] := generalised_mirror_rule L.
Qed.

End GeneralisedMirrorRule.

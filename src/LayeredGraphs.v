(** * Layered graphs: a graphical calculus for couplings

    Sections 3-5 of "Quantum Couplings as Graphs" (working notes): layers,
    layered graphs, their interpretation as bipartite operators, the
    marginals they compute (Lemma 1), and the correspondence with couplings
    -- soundness (Theorem 1), completeness (Lemma 2, Theorem 2) and their
    combination (Corollary 1).

    Conventions. The notes fix orthonormal bases [{|x_i>}] of [H_1] and
    [{|y_j>}] of [H_2] to label the vertices. Here both are the standard
    basis of [ℂ^d], i.e. everything is written in the coordinates those two
    bases provide; arbitrary pairs of bases are recovered in
    [GraphBases.v] by conjugating with the unitaries whose columns are the
    basis vectors. The position [p = (i, j)] is the composite index
    [mxvec_index i j], the same identification [kronmx], [ptraceR] and
    [ptraceL] use, so that the position basis vector [|x_i y_j>] is the
    standard basis vector at [mxvec_index i j].

    The notes write [tr_2] for the partial trace over the second factor;
    that is [ptraceR] here (it leaves the marginal on the first factor),
    and [tr_1] is [ptraceL]. *)

From QOT Require Export Prelude.
From QOT Require Export Tensor.
From QOT Require Export QuantumStates.
From QOT Require Export PSD.
From QOT Require Export SymAsym.
From QOT Require Export Cost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Additivity of the partial traces and of the predicates of a state

    [Tensor.v] and [PSD.v] state these for sums indexed by an ordinal; a
    layered graph is a sequence of layers, so the binary versions are
    needed to push them through [\sum_(L <- G)]. *)

Lemma ptraceR0 (d : nat) : ptraceR (0 : 'M[C]_(d * d)) = 0.
Proof. by apply/matrixP => i j; rewrite !mxE big1 // => k _; rewrite mxE. Qed.

Lemma ptraceL0 (d : nat) : ptraceL (0 : 'M[C]_(d * d)) = 0.
Proof. by apply/matrixP => i j; rewrite !mxE big1 // => k _; rewrite mxE. Qed.

Lemma ptraceRD (d : nat) (A B : 'M[C]_(d * d)) :
  ptraceR (A + B) = ptraceR A + ptraceR B.
Proof.
apply/matrixP => i j; rewrite !mxE -big_split /=.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptraceLD (d : nat) (A B : 'M[C]_(d * d)) :
  ptraceL (A + B) = ptraceL A + ptraceL B.
Proof.
apply/matrixP => i j; rewrite !mxE -big_split /=.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma psd0 (n : nat) : psdmx (0 : 'M[C]_n).
Proof. by move=> v; rewrite mulmx0 mul0mx mxE. Qed.

Lemma psdD (n : nat) (A B : 'M[C]_n) : psdmx A -> psdmx B -> psdmx (A + B).
Proof.
move=> HA HB v; rewrite mulmxDr mulmxDl mxE.
by apply: addr_ge0; [exact: HA | exact: HB].
Qed.

Lemma herm0 (n : nat) : (0 : 'M[C]_n) \is hermsymmx.
Proof. by rewrite herm_eq; apply/eqP/matrixP => i j; rewrite !mxE conjC0. Qed.

Lemma hermD (n : nat) (A B : 'M[C]_n) :
  A \is hermsymmx -> B \is hermsymmx -> A + B \is hermsymmx.
Proof.
rewrite !herm_eq => /eqP HA /eqP HB.
by rewrite trmxC_add -HA -HB.
Qed.

Section Layers.

Variable d : nat.

(** ** Layers (Definition 4)

    A layer assigns a complex amplitude to every edge [e_ij]; it is the
    matrix [Λ] of the notes, with an absent edge being a zero entry. *)

(** [|φ_λ> = \sum_ij λ_ij |x_i> ⊗ |y_j>], as a column vector. *)
Definition lket (L : 'M[C]_d) : 'cV[C]_(d * d) := (mxvec L)^T.

(** [⟦λ⟧ = |φ_λ><φ_λ|]. *)
Definition linterp (L : 'M[C]_d) : 'M[C]_(d * d) := lket L *m (lket L)^t*.

(** [m(λ) = \sum_ij |λ_ij|^2]. *)
Definition lmass (L : 'M[C]_d) : C := \sum_i \sum_j `|L i j| ^+ 2.

Lemma lketE (L : 'M[C]_d) (i j : 'I_d) : lket L (mxvec_index i j) ord0 = L i j.
Proof. by rewrite mxE mxvecE. Qed.

Lemma linterpE (L : 'M[C]_d) (i j i' j' : 'I_d) :
  linterp L (mxvec_index i j) (mxvec_index i' j') = L i j * conjC (L i' j').
Proof. by rewrite mxE big_ord1 !mxE !mxvecE. Qed.

Lemma linterp_herm (L : 'M[C]_d) : linterp L \is hermsymmx.
Proof. by rewrite herm_eq /linterp trmxC_mul trmxCK. Qed.

Lemma linterp_psd (L : 'M[C]_d) : psdmx (linterp L).
Proof.
have -> : linterp L = ((lket L)^t*)^t* *m (lket L)^t* by rewrite trmxCK.
exact: rv_outer_psd.
Qed.

(** A sum over all positions is a double sum over the two endpoints. *)
Lemma sum_position (F : 'I_(d * d) -> C) :
  \sum_p F p = \sum_i \sum_j F (mxvec_index i j).
Proof.
rewrite (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
by rewrite pair_bigA /=; apply: eq_bigr => -[i j].
Qed.

(** [m(λ) = <φ_λ|φ_λ> = tr ⟦λ⟧]. *)
Lemma lmass_tr (L : 'M[C]_d) : lmass L = \tr (linterp L).
Proof.
rewrite /mxtrace sum_position; apply: eq_bigr => i _; apply: eq_bigr => j _.
by rewrite linterpE normCK.
Qed.

Lemma lmass_ge0 (L : 'M[C]_d) : 0 <= lmass L.
Proof. by rewrite /lmass; do 2!apply: sumr_ge0 => ? _; rewrite exprn_ge0. Qed.

(** The mass is a complex number only because [`|_|] on [C] lands in [C];
    it is always real, so taking its real part loses nothing. This is what
    justifies the [complex.Re (lmass L)] weights in [GraphOptimality.v]:
    there [complex.Re] is only a typecast from [C] to [R]. *)
Lemma lmass_real (L : 'M[C]_d) : (complex.Re (lmass L))%:C = lmass L.
Proof. exact/Re_real_id/geC0_conj/lmass_ge0. Qed.

(** The two partial traces of a single layer: the one-layer case of
    Lemma 1, in its matrix form (23). *)
Lemma ptraceR_linterp (L : 'M[C]_d) : ptraceR (linterp L) = L *m L^t*.
Proof.
apply/matrixP => i i'; rewrite !mxE; apply: eq_bigr => j _.
by rewrite linterpE !mxE.
Qed.

Lemma ptraceL_linterp (L : 'M[C]_d) : ptraceL (linterp L) = (L^t* *m L)^T.
Proof.
apply/matrixP => j j'; rewrite !mxE; apply: eq_bigr => i _.
by rewrite linterpE !mxE mulrC.
Qed.

(** [m(λ) = Tr(Λ Λ†)]. *)
Lemma lmass_trmx (L : 'M[C]_d) : lmass L = \tr (L *m L^t*).
Proof. by rewrite lmass_tr -ptraceR_linterp ptraceR_trace. Qed.

Lemma lmass_eq0 (L : 'M[C]_d) : (lmass L == 0) = (L == 0).
Proof.
apply/eqP/eqP => [m0 | ->]; last first.
  by rewrite /lmass big1 // => i _; rewrite big1 // => j _; rewrite mxE normr0 expr0n.
apply/matrixP => i j; rewrite mxE.
have ge0 (a : 'I_d) : 0 <= \sum_b `|L a b| ^+ 2 by apply: sumr_ge0 => ? _; rewrite exprn_ge0.
have /eqP := m0; rewrite /lmass psumr_eq0 // => /allP /(_ i).
rewrite mem_index_enum /= => /(_ isT).
rewrite psumr_eq0; last by move=> ? _; rewrite exprn_ge0.
move=> /allP /(_ j); rewrite mem_index_enum /= => /(_ isT).
by rewrite expf_eq0 /= normr_eq0 => /eqP.
Qed.

(** ** Layered graphs (Definition 5)

    A layered graph is a finite family of layers of total mass one. The
    family is a sequence here; [is_lgraph] is the mass condition. Zero
    layers contribute nothing to the interpretation and "are dropped
    silently": [lg_K] counts the remaining ones. *)

Definition lgraph := seq 'M[C]_d.

Definition gmass (G : lgraph) : C := \sum_(L <- G) lmass L.

Definition is_lgraph (G : lgraph) : Prop := gmass G = 1.

(** [⟦G⟧ = \sum_k |φ_k><φ_k|], equation (20). *)
Definition ginterp (G : lgraph) : 'M[C]_(d * d) := \sum_(L <- G) linterp L.

(** [K(G)], the number of non-zero layers. *)
Definition lg_K (G : lgraph) : nat := count (fun L => L != 0) G.

(** An atom is a layered graph with a single layer. *)
Definition atom (L : 'M[C]_d) : lgraph := [:: L].

Lemma ginterp_nil : ginterp [::] = 0.
Proof. by rewrite /ginterp big_nil. Qed.

Lemma ginterp_cons (L : 'M[C]_d) (G : lgraph) :
  ginterp (L :: G) = linterp L + ginterp G.
Proof. by rewrite /ginterp big_cons. Qed.

Lemma ginterp_cat (G G' : lgraph) : ginterp (G ++ G') = ginterp G + ginterp G'.
Proof. by rewrite /ginterp big_cat. Qed.

Lemma ginterp_atom (L : 'M[C]_d) : ginterp (atom L) = linterp L.
Proof. by rewrite /ginterp big_seq1. Qed.

Lemma gmass_cons (L : 'M[C]_d) (G : lgraph) : gmass (L :: G) = lmass L + gmass G.
Proof. by rewrite /gmass big_cons. Qed.

Lemma gmass_cat (G G' : lgraph) : gmass (G ++ G') = gmass G + gmass G'.
Proof. by rewrite /gmass big_cat. Qed.

Lemma gmass_atom (L : 'M[C]_d) : gmass (atom L) = lmass L.
Proof. by rewrite /gmass big_seq1. Qed.

Lemma gmass_ge0 (G : lgraph) : 0 <= gmass G.
Proof. by rewrite /gmass big_seq; apply: sumr_ge0 => L _; exact: lmass_ge0. Qed.

(** As for [lmass_real]: [complex.Re (gmass G)] is the mass itself, for
    every [G]. Justifies the weights of Lemma 6 in [GraphOptimality.v]. *)
Lemma gmass_real (G : lgraph) : (complex.Re (gmass G))%:C = gmass G.
Proof. exact/Re_real_id/geC0_conj/gmass_ge0. Qed.

(** The order of the layers is irrelevant. *)
Lemma ginterp_perm (G G' : lgraph) : perm_eq G G' -> ginterp G = ginterp G'.
Proof. by move=> eqG; rewrite /ginterp (perm_big _ eqG). Qed.

Lemma gmass_perm (G G' : lgraph) : perm_eq G G' -> gmass G = gmass G'.
Proof. by move=> eqG; rewrite /gmass (perm_big _ eqG). Qed.

(** Total mass one says exactly that [tr ⟦G⟧ = 1]. *)
Lemma gmass_tr (G : lgraph) : gmass G = \tr (ginterp G).
Proof.
rewrite /gmass /ginterp raddf_sum /=.
by apply: eq_bigr => L _; rewrite lmass_tr.
Qed.

Lemma ginterp_herm (G : lgraph) : ginterp G \is hermsymmx.
Proof.
rewrite /ginterp; elim/big_ind: _ => [|A B HA HB|L _]; first exact: herm0.
- exact: hermD.
- exact: linterp_herm.
Qed.

(** Every layered graph denotes a positive semidefinite matrix: a sum of
    squares. *)
Lemma ginterp_psd (G : lgraph) : psdmx (ginterp G).
Proof.
rewrite /ginterp; elim/big_ind: _ => [|A B HA HB|L _]; first exact: psd0.
- exact: psdD.
- exact: linterp_psd.
Qed.

(** ** Marginals (Definition 6)

    The left (source) and right (target) marginals are computed, not
    prescribed: [L(G) = tr_2 ⟦G⟧] and [R(G) = tr_1 ⟦G⟧]. *)

Definition margL (G : lgraph) : 'M[C]_d := ptraceR (ginterp G).
Definition margR (G : lgraph) : 'M[C]_d := ptraceL (ginterp G).

(** [G : ρ ⤳ σ]: the layered graph [G] transports [ρ] to [σ]. *)
Definition transports (G : lgraph) (rho sigma : 'M[C]_d) : Prop :=
  [/\ is_lgraph G, margL G = rho & margR G = sigma].

(** *** Lemma 1 (Marginals from amplitudes)

    The matrix form (23) first, then the entrywise form (22): every entry
    of either marginal is a sum over the edges of the graph, layer by
    layer. *)
Lemma margL_mx (G : lgraph) : margL G = \sum_(L <- G) L *m L^t*.
Proof.
rewrite /margL /ginterp (big_morph _ (@ptraceRD d) (@ptraceR0 d)).
by apply: eq_bigr => L _; rewrite ptraceR_linterp.
Qed.

Lemma margR_mx (G : lgraph) : margR G = (\sum_(L <- G) L^t* *m L)^T.
Proof.
rewrite /margR /ginterp (big_morph _ (@ptraceLD d) (@ptraceL0 d)).
rewrite raddf_sum /=.
by apply: eq_bigr => L _; rewrite ptraceL_linterp.
Qed.

Lemma margLE (G : lgraph) (i i' : 'I_d) :
  margL G i i' = \sum_(L <- G) \sum_j L i j * conjC (L i' j).
Proof.
rewrite margL_mx summxE; apply: eq_bigr => L _.
by rewrite mxE; apply: eq_bigr => j _; rewrite !mxE.
Qed.

Lemma margRE (G : lgraph) (j j' : 'I_d) :
  margR G j j' = \sum_(L <- G) \sum_i L i j * conjC (L i j').
Proof.
rewrite margR_mx mxE summxE; apply: eq_bigr => L _.
by rewrite mxE; apply: eq_bigr => i _; rewrite !mxE mulrC.
Qed.

(** ** Theorem 1 (Soundness)

    [⟦G⟧ ∈ C(L(G), R(G))] for every layered graph [G]: positivity is the
    sum-of-squares shape of the interpretation, unit trace is the mass
    condition, and the marginal clauses hold by definition. *)
Lemma ginterp_density (G : lgraph) : is_lgraph G -> is_density (ginterp G).
Proof.
move=> HG; split; first exact: ginterp_herm.
by split; [exact: ginterp_psd | rewrite -gmass_tr].
Qed.

Theorem graph_soundness (G : lgraph) :
  is_lgraph G -> QCouplings (margL G) (margR G) (ginterp G).
Proof. by move=> HG; split; first exact: ginterp_density. Qed.

Corollary transports_coupling (G : lgraph) (rho sigma : 'M[C]_d) :
  transports G rho sigma -> QCouplings rho sigma (ginterp G).
Proof. by case=> HG <- <-; exact: graph_soundness. Qed.

End Layers.

(** ** Completeness (Section 5) *)

Section Completeness.

Variable d : nat.

Lemma linterp0 : linterp (0 : 'M[C]_d) = 0.
Proof. by rewrite /linterp /lket linear0 trmx0 mul0mx. Qed.

Lemma lmass0 : lmass (0 : 'M[C]_d) = 0.
Proof. by apply/eqP; rewrite lmass_eq0. Qed.

(** Dropping the zero layers, as the notes do silently, changes neither
    the interpretation nor the mass. *)
Definition nonzero_layers (G : lgraph d) : lgraph d := [seq L <- G | L != 0].

Lemma ginterp_nonzero (G : lgraph d) : ginterp (nonzero_layers G) = ginterp G.
Proof.
rewrite /ginterp big_filter big_mkcond /=; apply: eq_bigr => L _.
by case: eqP => //= ->; rewrite linterp0.
Qed.

Lemma gmass_nonzero (G : lgraph d) : gmass (nonzero_layers G) = gmass G.
Proof.
rewrite /gmass big_filter big_mkcond /=; apply: eq_bigr => L _.
by case: eqP => //= ->; rewrite lmass0.
Qed.

Lemma nonzero_layers_all (G : lgraph d) :
  all (fun L => L != 0) (nonzero_layers G).
Proof. exact: filter_all. Qed.

Lemma lg_K_nonzero (G : lgraph d) : lg_K (nonzero_layers G) = lg_K G.
Proof. by rewrite /lg_K count_filter; apply: eq_count => L /=; rewrite andbb. Qed.

Lemma lg_K_size (G : lgraph d) : (lg_K G <= size G)%N.
Proof. exact: count_size. Qed.

Lemma lg_K_all (G : lgraph d) : all (fun L => L != 0) G -> lg_K G = size G.
Proof. by rewrite all_count => /eqP. Qed.

(** *** Lemma 2 (Layers from a positive operator)

    Following the notes: the spectral theorem writes [Γ = \sum_k w_k
    |ψ_k><ψ_k|] with [w_k >= 0], and layer [k] is [√w_k |ψ_k>] expanded in
    the position basis, equation (26). [spectralmx Γ] has the [<ψ_k|] as
    its rows. *)
Definition spec_layer (Gam : 'M[C]_(d * d)) (k : 'I_(d * d)) : 'M[C]_d :=
  vec_mx (sqrtC (spectral_diag Gam ord0 k) *: ((row k (spectralmx Gam))^t*)^T).

Definition spec_graph (Gam : 'M[C]_(d * d)) : lgraph d :=
  nonzero_layers [seq spec_layer Gam k | k <- enum 'I_(d * d)].

Lemma linterp_spec_layer (Gam : 'M[C]_(d * d)) (k : 'I_(d * d)) :
  0 <= spectral_diag Gam ord0 k ->
  linterp (spec_layer Gam k) =
  spectral_diag Gam ord0 k *:
    ((row k (spectralmx Gam))^t* *m row k (spectralmx Gam)).
Proof.
move=> w_ge0.
rewrite /linterp /lket /spec_layer vec_mxK linearZ /= trmxK.
rewrite trmxC_scale trmxCK -scalemxAl -scalemxAr scalerA.
by rewrite conj_Creal ?sqrtC_real // -expr2 sqrtCK.
Qed.

Lemma spec_graph_interp (Gam : 'M[C]_(d * d)) :
  Gam \is hermsymmx -> psdmx Gam -> ginterp (spec_graph Gam) = Gam.
Proof.
move=> Hherm Hpsd.
rewrite ginterp_nonzero /ginterp big_map big_enum /=.
rewrite [RHS](spectral_decomp Hherm) spectral_sum_eq.
apply: eq_bigr => k _; apply: linterp_spec_layer.
exact: spectral_diag_nonneg.
Qed.

Lemma spec_graph_size (Gam : 'M[C]_(d * d)) : (size (spec_graph Gam) <= d * d)%N.
Proof.
rewrite /spec_graph /nonzero_layers size_filter.
by apply: leq_trans (count_size _ _) _; rewrite size_map size_enum_ord.
Qed.

Lemma layers_of_density (Gam : 'M[C]_(d * d)) :
  is_density Gam ->
  [/\ is_lgraph (spec_graph Gam), ginterp (spec_graph Gam) = Gam,
      all (fun L => L != 0) (spec_graph Gam) &
      (lg_K (spec_graph Gam) <= d * d)%N].
Proof.
case=> Hherm [Hpsd Htr].
have HG : ginterp (spec_graph Gam) = Gam by exact: spec_graph_interp.
split=> //; first by rewrite /is_lgraph gmass_tr HG.
- exact: nonzero_layers_all.
- by apply: leq_trans (lg_K_size _) _; exact: spec_graph_size.
Qed.

(** *** Theorem 2 (Completeness)

    For every [Γ ∈ C(ρ, σ)] there is a layered graph [G] with [⟦G⟧ = Γ],
    [G : ρ ⤳ σ] and at most [d^2] layers, none of them zero. No assumption
    of diagonality is made on [ρ] and [σ]. *)
Theorem graph_completeness (rho sigma : 'M[C]_d) (Gam : 'M[C]_(d * d)) :
  QCouplings rho sigma Gam ->
  exists G : lgraph d,
    [/\ ginterp G = Gam, transports G rho sigma,
        all (fun L => L != 0) G & (lg_K G <= d * d)%N].
Proof.
case=> Hdens [HR HL].
have [HG Hinterp Hnz HK] := layers_of_density Hdens.
exists (spec_graph Gam); split=> //.
by split=> //; rewrite /margL /margR Hinterp.
Qed.

(** *** Corollary 1 (Equivalence)

    Layered graphs and couplings are the same thing:
    [C(ρ, σ) = { ⟦G⟧ : G a layered graph with G : ρ ⤳ σ }]. *)
Corollary couplings_are_graphs (rho sigma : 'M[C]_d) :
  QCouplings rho sigma =
  [set ginterp G | G in [set G : lgraph d | transports G rho sigma]].
Proof.
rewrite eqEsubset; split=> [Gam HGam | Gam [G HG <-]].
- have [G [Hinterp HG _ _]] := graph_completeness HGam.
  by exists G.
- exact: transports_coupling.
Qed.

End Completeness.

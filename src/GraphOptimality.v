(** * Optimality under splitting

    Section 8 of "Quantum Couplings as Graphs": optimal layered graphs
    (Definition 9), optimality passes from a layered graph to the pieces
    it splits into (Lemma 6) and down to its atoms (Corollary 3), but not
    back: the convex sum only satisfies the joint-convexity inequality
    (42), and Proposition 2 exhibits two optimal Dirac graphs whose convex
    sum is not optimal.

    The cost operator is a Hermitian cost operator scheme [W : CostScheme] as in
    [Cost.Tc]; nothing in Lemma 6 or Corollary 3 needs it to be positive.
    Proposition 2 is for [W = Pasym_scheme]. *)

From QOT Require Export LayeredGraphs.
From QOT Require Export GraphOperations.
From QOT Require Export GraphBases.
From QOT Require Export GraphCost.
From QOT Require Export QuantumOptimalTransport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Real parts of nonnegative scalars *)

Lemma Re_D (x y : C) : complex.Re (x + y) = complex.Re x + complex.Re y.
Proof. by case: x => ? ?; case: y. Qed.

Lemma Re_mul_nneg (c z : C) :
  0 <= c -> complex.Re (c * z) = complex.Re c * complex.Re z.
Proof. by move=> /geC0_conj; exact: Re_mul_realL. Qed.

Lemma Re_ge0 (c : C) : 0 <= c -> 0 <= complex.Re c.
Proof. by rewrite lecE => /andP[]. Qed.

Lemma Re_gt0 (c : C) : 0 < c -> 0 < complex.Re c.
Proof. by rewrite ltcE => /andP[]. Qed.

(** A convex combination of two states is a state. *)
Lemma density_convex (n : nat) (a b : C) (A B : 'M[C]_n) :
  0 <= a -> 0 <= b -> a + b = 1 -> is_density A -> is_density B ->
  is_density (a *: A + b *: B).
Proof.
move=> a_ge0 b_ge0 ab1 [HAh [HAp HAt]] [HBh [HBp HBt]]; split; [|split].
- by apply: hermD; apply: herm_scale_real => //; exact: geC0_conj.
- by apply: psdD; exact: psd_scale.
- by rewrite linearD /= !mxtraceZ HAt HBt !mulr1.
Qed.

Section Optimality.

Variable W : CostScheme.
Variable d : nat.

Implicit Types (L : 'M[C]_d) (G A B : lgraph d) (tau : 'M[C]_(d * d)).

(** The cost [Tr(C tau)] of a Hermitian bipartite operator, built like
    [Cost.real_cost]: a real number packed with the proof that embedding
    it into [C] gives the trace exactly, written in the notes' order
    [Tr(C tau)]. The value is [real_cost]'s, so [qcost] can only be
    applied to an operator together with a proof that it is Hermitian. *)
Lemma qcost_sound tau (Htau : tau \is hermsymmx) :
  (sval (real_cost W Htau))%:C = \tr (W d *m tau).
Proof. by rewrite (proj2_sig (real_cost W Htau)) mxtrace_mulC. Qed.

Definition qcost tau (Htau : tau \is hermsymmx) :
    {x : R | x%:C = \tr (W d *m tau)} :=
  exist _ (sval (real_cost W Htau)) (qcost_sound Htau).

(** The value of [qcost], read off as a real part: the working form for
    computing with it. It does not depend on the Hermiticity proof. *)
Lemma qcostRe tau (Htau : tau \is hermsymmx) :
  sval (qcost Htau) = complex.Re (\tr (tau *m W d)).
Proof. by []. Qed.

Lemma qcost_eq tau tau' (Htau : tau \is hermsymmx) (Htau' : tau' \is hermsymmx) :
  tau = tau' -> sval (qcost Htau) = sval (qcost Htau').
Proof. by move=> E; rewrite !qcostRe E. Qed.

(** The cost [Tr(C ⟦G⟧)] of a layered graph: [⟦G⟧] is Hermitian for
    every [G] ([ginterp_herm]), so no hypothesis on [G] is needed. *)
Definition gcost G : R := sval (qcost (ginterp_herm G)).

Lemma gcostE G : (gcost G)%:C = \tr (W d *m ginterp G).
Proof. exact: (proj2_sig (qcost (ginterp_herm G))). Qed.

Lemma gcostRe G : gcost G = complex.Re (\tr (ginterp G *m W d)).
Proof. by []. Qed.

(** [gcost G] is the cost of any Hermitian operator equal to [⟦G⟧]. *)
Lemma gcost_eq G tau (Htau : tau \is hermsymmx) :
  ginterp G = tau -> gcost G = sval (qcost Htau).
Proof. exact: qcost_eq. Qed.

(** ** Definition 9 (Optimal layered graph)

    A layered graph computes its own pair of marginals, so it is optimal
    or not with respect to that pair:
    [Tr(C ⟦G⟧) = T_C(L(G), R(G))]. *)
Definition optimal G : Prop := (gcost G)%:E = Tc W (margL G) (margR G).

Lemma qcost_convex (a b : C) (tauA tauB : 'M[C]_(d * d))
    (HA : tauA \is hermsymmx) (HB : tauB \is hermsymmx)
    (H : a *: tauA + b *: tauB \is hermsymmx) :
  0 <= a -> 0 <= b ->
  sval (qcost H) =
  complex.Re a * sval (qcost HA) + complex.Re b * sval (qcost HB).
Proof.
move=> a_ge0 b_ge0; rewrite !qcostRe.
by rewrite mulmxDl linearD /= Re_D -!scalemxAl !mxtraceZ !Re_mul_nneg.
Qed.

Lemma qcost_sum (m : seq 'M[C]_d) (c : 'M[C]_d -> C)
    (F : 'M[C]_d -> 'M[C]_(d * d)) (HF : forall L, F L \is hermsymmx)
    (H : \sum_(L <- m) c L *: F L \is hermsymmx) :
  (forall L, 0 <= c L) ->
  sval (qcost H) = \sum_(L <- m) complex.Re (c L) * sval (qcost (HF L)).
Proof.
move=> c_ge0; rewrite qcostRe; under [RHS]eq_bigr => L _ do rewrite qcostRe.
elim: m {H} => [|L m IH]; first by rewrite !big_nil mul0mx mxtrace0.
rewrite !big_cons -IH mulmxDl linearD /= Re_D.
by rewrite -scalemxAl mxtraceZ Re_mul_nneg.
Qed.

(** A layered graph computing a convex combination costs the combination
    of the costs. *)
Lemma gcost_convex G (a b : C) (tauA tauB : 'M[C]_(d * d))
    (HA : tauA \is hermsymmx) (HB : tauB \is hermsymmx) :
  0 <= a -> 0 <= b -> ginterp G = a *: tauA + b *: tauB ->
  gcost G = complex.Re a * sval (qcost HA) + complex.Re b * sval (qcost HB).
Proof.
move=> a_ge0 b_ge0 E.
have H : a *: tauA + b *: tauB \is hermsymmx by rewrite -E; exact: ginterp_herm.
by rewrite (gcost_eq H E) qcost_convex.
Qed.

(** Any coupling bounds the transport cost from above ... *)
Lemma Tc_le_qcost (rho sigma : 'M[C]_d) tau (Htau : tau \is hermsymmx) :
  QCouplings rho sigma tau -> (Tc W rho sigma <= (sval (qcost Htau))%:E)%E.
Proof.
by move=> Hc; rewrite qcostRe TcE; apply: ereal_inf_lbound; exists tau.
Qed.

(** ... in particular, by soundness, [Tr(C ⟦G⟧) >= T_C(L(G), R(G))]
    always holds, and optimality asks for equality. *)
Lemma Tc_le_gcost G :
  is_lgraph G -> (Tc W (margL G) (margR G) <= (gcost G)%:E)%E.
Proof. by move=> HG; apply: Tc_le_qcost; exact: graph_soundness. Qed.

Lemma optimal_perm G G' : perm_eq G G' -> optimal G -> optimal G'.
Proof.
by move=> eqG; rewrite /optimal !gcostRe /margL /margR (ginterp_perm eqG).
Qed.

(** If no coupling of the pair [G] computes differs from [⟦G⟧], then [G]
    is optimal, for any cost. *)
Lemma optimal_unique G :
  (forall tau, QCouplings (margL G) (margR G) tau -> tau = ginterp G) ->
  is_lgraph G -> optimal G.
Proof.
move=> Huniq HG; apply/eqP; rewrite eq_le Tc_le_gcost // andbT.
by rewrite TcE gcostRe; apply/ereal_infP => y [tau /Huniq -> <-].
Qed.

(** ** Lemma 6 (Pieces of optimal layered graphs are optimal)

    The heart of the argument, for bipartite states: if a convex
    combination [a tauA + b tauB] with [a > 0] is an optimal coupling of
    its own marginals, so is [tauA]. A cheaper coupling [Γ_A] of the
    marginals of [tauA] would make [a Γ_A + b tauB] a cheaper coupling of
    the marginals of the combination. *)
Lemma optimal_piece (a b : C) (tauA tauB : 'M[C]_(d * d)) :
  0 < a -> 0 <= b -> a + b = 1 -> is_density tauA -> is_density tauB ->
  let tau := a *: tauA + b *: tauB in
  forall (Htau : tau \is hermsymmx) (HtauA : tauA \is hermsymmx),
  (sval (qcost Htau))%:E = Tc W (ptraceR tau) (ptraceL tau) ->
  (sval (qcost HtauA))%:E = Tc W (ptraceR tauA) (ptraceL tauA).
Proof.
move=> a_gt0 b_ge0 ab1 HA HB tau Htau HtauA Hopt.
have a_ge0 := ltW a_gt0.
apply/eqP; rewrite eq_le; apply/andP; split; last by apply: Tc_le_qcost; split.
rewrite TcE; apply/ereal_infP => y [Gam [HGam [HGR HGL]] <-].
rewrite lee_fin.
pose Gam' := a *: Gam + b *: tauB.
have HGam' : QCouplings (ptraceR tau) (ptraceL tau) Gam'.
  split; first exact: density_convex.
  by rewrite /Gam' /tau !ptraceRD !ptraceLD !ptraceR_scale !ptraceL_scale HGR HGL.
have := Tc_le_qcost (proj1 (proj1 HGam')) HGam'; rewrite -Hopt lee_fin.
rewrite (qcost_convex (proj1 HGam) (proj1 HB)) // (qcost_convex HtauA (proj1 HB)) //.
rewrite !qcostRe lerD2r ler_pM2l //.
exact: Re_gt0.
Qed.

Lemma optimal_split A B :
  is_lgraph (A ++ B) -> gmass A != 0 -> gmass B != 0 -> optimal (A ++ B) ->
  [/\ optimal (grestrict A), optimal (grestrict B) &
      Tc W (margL (A ++ B)) (margR (A ++ B)) =
      ((complex.Re (gmass A))%:E * Tc W (margL (grestrict A)) (margR (grestrict A)) +
       (complex.Re (gmass B))%:E * Tc W (margL (grestrict B)) (margR (grestrict B)))%E].
Proof.
move=> HG mA_neq0 mB_neq0 Hopt.
have Hsplit := ginterp_split mA_neq0 mB_neq0.
have HsplitC : ginterp (A ++ B) =
    gmass B *: ginterp (grestrict B) + gmass A *: ginterp (grestrict A).
  by rewrite Hsplit addrC.
have mA_gt0 : 0 < gmass A by rewrite lt_def mA_neq0 gmass_ge0.
have mB_gt0 : 0 < gmass B by rewrite lt_def mB_neq0 gmass_ge0.
have mAB : gmass A + gmass B = 1 by rewrite -gmass_cat.
have HdA : is_density (ginterp (grestrict A)).
  by apply: ginterp_density; exact: grestrict_lgraph.
have HdB : is_density (ginterp (grestrict B)).
  by apply: ginterp_density; exact: grestrict_lgraph.
have Htau : gmass A *: ginterp (grestrict A) + gmass B *: ginterp (grestrict B)
    \is hermsymmx by rewrite -Hsplit; exact: ginterp_herm.
have HtauC : gmass B *: ginterp (grestrict B) + gmass A *: ginterp (grestrict A)
    \is hermsymmx by rewrite -HsplitC; exact: ginterp_herm.
have HA : optimal (grestrict A).
  have Hopt' := Hopt; rewrite /optimal (gcost_eq Htau Hsplit) in Hopt'.
  rewrite /margL /margR Hsplit in Hopt'.
  rewrite /optimal /gcost /margL /margR.
  exact: (optimal_piece mA_gt0 (ltW mB_gt0) mAB HdA HdB (ginterp_herm _) Hopt').
have HB : optimal (grestrict B).
  have Hopt' := Hopt; rewrite /optimal (gcost_eq HtauC HsplitC) in Hopt'.
  rewrite /margL /margR HsplitC in Hopt'.
  rewrite /optimal /gcost /margL /margR.
  by apply: (optimal_piece mB_gt0 (ltW mA_gt0) _ HdB HdA (ginterp_herm _) Hopt'); rewrite addrC.
split=> //.
rewrite -Hopt -HA -HB.
rewrite (gcost_convex (ginterp_herm _) (ginterp_herm _) (ltW mA_gt0) (ltW mB_gt0) Hsplit).
by rewrite EFinD !EFinM.
Qed.

(** Lemma 6 as stated in the notes: [A] a nonempty proper set of the
    layers of [G], picked out by a predicate, and [B] its complement.
    The weights [complex.Re (gmass A)] are the masses [m_A], [m_B] of the
    notes: a mass is real, so [complex.Re] only casts it from [C] to [R]
    ([gmass_real]). *)
Lemma optimal_split_pred (P : pred 'M[C]_d) G :
  let A := [seq L <- G | P L] in
  let B := [seq L <- G | ~~ P L] in
  is_lgraph G -> all (fun L => L != 0) G -> has P G -> ~~ all P G ->
  optimal G ->
  [/\ optimal (grestrict A), optimal (grestrict B) &
      Tc W (margL G) (margR G) =
      ((complex.Re (gmass A))%:E * Tc W (margL (grestrict A)) (margR (grestrict A)) +
       (complex.Re (gmass B))%:E * Tc W (margL (grestrict B)) (margR (grestrict B)))%E].
Proof.
move=> A B HG G_nz hasP nallP Hopt.
have permG : perm_eq (A ++ B) G by rewrite perm_filterC.
have HAB : is_lgraph (A ++ B) by rewrite /is_lgraph (gmass_perm permG).
have AB_nz : all (fun L => L != 0) (A ++ B) by rewrite (perm_all _ permG).
have A_ne : A != [::] by rewrite -has_filter.
have B_ne : B != [::] by rewrite -has_filter has_predC.
move: (AB_nz); rewrite all_cat => /andP[A_nz B_nz].
have mA_neq0 : gmass A != 0 by rewrite gt_eqF // gmass_gt0.
have mB_neq0 : gmass B != 0 by rewrite gt_eqF // gmass_gt0.
have Hopt' : optimal (A ++ B) by apply: optimal_perm Hopt; rewrite perm_sym.
have [HA HB <-] := optimal_split HAB mA_neq0 mB_neq0 Hopt'.
by split=> //; rewrite /margL /margR (ginterp_perm permG).
Qed.

(** ** Corollary 3 (The atoms of an optimal layered graph are optimal)

    As in Lemma 6, the weights [complex.Re (lmass L)] are the masses of
    the layers themselves ([lmass_real]). *)
Corollary optimal_atoms G :
  is_lgraph G -> all (fun L => L != 0) G -> optimal G ->
  (forall L, L \in G -> optimal (atom (normalize L))) /\
  Tc W (margL G) (margR G) =
  (\sum_(L <- G) (complex.Re (lmass L))%:E *
     Tc W (margL (atom (normalize L))) (margR (atom (normalize L))))%E.
Proof.
move=> HG G_nz Hopt.
have Hatoms L : L \in G -> optimal (atom (normalize L)).
  move=> LG; have permG := perm_to_rem LG.
  set B := rem L G in permG.
  have HG' : is_lgraph (atom L ++ B) by rewrite /is_lgraph -(gmass_perm permG).
  have Hopt' : optimal (atom L ++ B) := optimal_perm permG Hopt.
  have L_nz : L != 0 := allP G_nz _ LG.
  have mL_neq0 : gmass (atom L) != 0 by rewrite gmass_atom lmass_eq0.
  have B_nz : all (fun L => L != 0) B.
    by apply/allP => M /mem_rem; exact: (allP G_nz).
  have [mB0|mB_neq0] := eqVneq (gmass B) 0; last first.
    have [HA _ _] := optimal_split HG' mL_neq0 mB_neq0 Hopt'.
    by rewrite grestrict_atom in HA.
  have /eqP B_nil : B == [::].
    by apply/negPn/negP => /(gmass_gt0 B_nz); rewrite mB0 ltxx.
  have lm1 : lmass L = 1.
    by move: HG'; rewrite /is_lgraph gmass_cat gmass_atom mB0 addr0.
  have -> : normalize L = L by rewrite /normalize lm1 sqrtC1 invr1 scale1r.
  by move: Hopt'; rewrite B_nil cats0.
split=> //.
have Hsum : \sum_(L <- G) lmass L *: ginterp (atom (normalize L)) \is hermsymmx.
  by rewrite -ginterp_atoms; exact: ginterp_herm.
rewrite -Hopt (gcost_eq Hsum (ginterp_atoms G)).
rewrite (qcost_sum (fun L => ginterp_herm (atom (normalize L)))); last first.
  by move=> L; exact: lmass_ge0.
rewrite -sumEFin big_seq [RHS]big_seq; apply: eq_bigr => L LG.
by rewrite EFinM -(Hatoms L LG).
Qed.

(** ** Convex sums do not preserve optimality (Section 8.3) *)

(** Equation (42): the convex sum is a coupling of the mixed pair, which
    only gives the joint convexity of [T_C]. The weight [p] is real, as in
    the notes; the convex sum itself is taken at [p%:C], since [csum]
    scales the layers by [√p]. *)
Lemma Tc_csum_le (p : R) G G' :
  0 <= p -> p <= 1 -> is_lgraph G -> is_lgraph G' ->
  (Tc W (margL (csum p%:C G G')) (margR (csum p%:C G G')) <=
   (p * gcost G + (1 - p) * gcost G')%:E)%E.
Proof.
move=> p_ge0 p_le1 HG HG'.
have pC_ge0 : 0 <= p%:C by rewrite lecE /= eqxx p_ge0.
have pC_le1 : p%:C <= 1 by rewrite lecE /= eqxx p_le1.
have qC_ge0 : 0 <= (1 - p)%:C by rewrite lecE /= eqxx subr_ge0 p_le1.
have E : ginterp (csum p%:C G G') = p%:C *: ginterp G + (1 - p)%:C *: ginterp G'.
  by rewrite ginterp_csum // rmorphB rmorph1.
have := Tc_le_gcost (csum_lgraph pC_ge0 pC_le1 HG HG').
by rewrite (gcost_convex (ginterp_herm G) (ginterp_herm G') pC_ge0 qC_ge0 E).
Qed.

Lemma Tc_csum_le_optimal (p : R) G G' :
  0 <= p -> p <= 1 -> is_lgraph G -> is_lgraph G' ->
  optimal G -> optimal G' ->
  (Tc W (margL (csum p%:C G G')) (margR (csum p%:C G G')) <=
   p%:E * Tc W (margL G) (margR G) + (1 - p)%:E * Tc W (margL G') (margR G'))%E.
Proof.
move=> p_ge0 p_le1 HG HG' <- <-.
by rewrite -!EFinM -EFinD; exact: Tc_csum_le.
Qed.

End Optimality.

(** ** Couplings with a pure marginal

    The argument closing worked example (f): a coupling whose first
    marginal is the pure state [|x_i><x_i|] is a product. Its diagonal
    entries [<x_a y_b|Γ|x_a y_b>] with [a != i] are nonnegative and sum to
    [<x_a|ρ|x_a> = 0], so they vanish; a positive operator with a zero
    diagonal entry has the whole row and column through it zero, so [Γ] is
    supported on [|x_i> ⊗ H_2], and its second marginal determines it. *)
Section PureMarginal.

Variable d : nat.

Lemma coupling_pure_left (i : 'I_d) (sigma : 'M[C]_d) (Gam : 'M[C]_(d * d)) :
  QCouplings (delta_mx i i) sigma Gam -> Gam = delta_mx i i *t* sigma.
Proof.
case=> [[Hh [Hp Ht]] [HR HL]].
have diag0 (a b : 'I_d) : a != i -> Gam (mxvec_index a b) (mxvec_index a b) = 0.
  move=> a_ne.
  have : ptraceR Gam a a = 0 by rewrite HR mxE (negbTE a_ne).
  rewrite mxE => /eqP; rewrite psumr_eq0; last by move=> k _; exact: mx_diag_ge0.
  by move=> /allP /(_ b); rewrite mem_index_enum /= => /(_ isT) /eqP.
have row0 (a b : 'I_d) q : a != i -> Gam (mxvec_index a b) q = 0.
  by move=> a_ne; apply: mx_diag0_row0 => //; exact: diag0.
have col0 p (a b : 'I_d) : a != i -> Gam p (mxvec_index a b) = 0.
  move=> a_ne.
  by rewrite (@mx_herm_sym _ Gam (mxvec_index a b) p) // row0 // conjC0.
apply/matrixP => p q; case/mxvec_indexP: p => a b; case/mxvec_indexP: q => a' b'.
rewrite kronmxE mxE.
have [->|a_ne] := eqVneq a i; last by rewrite row0 // mul0r.
have [->|a'_ne] := eqVneq a' i; last by rewrite col0 // mul0r.
rewrite mul1r -HL mxE (bigD1 i) //= big1 ?addr0 // => k k_ne.
exact: row0.
Qed.

(** The pair a Dirac graph transports: [|x_i><x_i| ⤳ |y_j><y_j|]. *)
Lemma delta_trmxC (i j : 'I_d) : (delta_mx i j : 'M[C]_d)^t* = delta_mx j i.
Proof. by rewrite trmx_delta map_delta_mx. Qed.

Lemma margL_dirac (i j : 'I_d) : margL (dirac i j) = delta_mx i i.
Proof. by rewrite margL_mx big_seq1 delta_trmxC mul_delta_mx. Qed.

Lemma margR_dirac (i j : 'I_d) : margR (dirac i j) = delta_mx j j.
Proof. by rewrite margR_mx big_seq1 delta_trmxC mul_delta_mx trmx_delta. Qed.

Lemma ginterp_dirac (i j : 'I_d) :
  ginterp (dirac i j) = delta_mx i i *t* delta_mx j j.
Proof.
have := graph_soundness (dirac_lgraph i j).
by rewrite margL_dirac margR_dirac => /coupling_pure_left.
Qed.

(** Dirac graphs are optimal for every cost: the set of couplings of the
    pair they transport has a single element. *)
Lemma dirac_optimal (W : CostScheme) (i j : 'I_d) :
  optimal W (dirac i j).
Proof.
apply: optimal_unique; last exact: dirac_lgraph.
move=> tau; rewrite margL_dirac margR_dirac => /coupling_pure_left ->.
by rewrite ginterp_dirac.
Qed.

(** Their antisymmetric costs: [1/2] off the diagonal, by the mirror rule
    (the edge's mirror is absent, so it costs half its mass), and [0] for
    a self-loop. *)
Lemma cost_dirac_ne (i j : 'I_d) :
  i != j -> \tr (ginterp (dirac i j) *m Pasym d) = 2^-1.
Proof.
move=> ne; rewrite ginterp_atom cost_layer_overlap lmass_delta tr_conjmx_mul.
rewrite big1 ?subr0 ?mulr1 // => a _; rewrite big1 // => b _; rewrite !mxE.
have [->|_] /= := eqVneq a i; last by rewrite conjC0 mul0r.
by rewrite (negbTE ne) andbF mulr0.
Qed.

Lemma cost_dirac_loop (i : 'I_d) : \tr (ginterp (dirac i i) *m Pasym d) = 0.
Proof. by rewrite ginterp_atom cost_symmetric_layer // trmx_delta. Qed.

Let half_ge0 : 0 <= 2^-1 :> C. Proof. by rewrite invr_ge0 ler0n. Qed.
Let half_le1 : 2^-1 <= 1 :> C. Proof. by rewrite invf_le1 ?ltr0n // ler1n. Qed.
Let halfD : 2^-1 + 2^-1 = 1 :> C.
Proof. by rewrite -mulr2n -[_ *+ 2]mulr_natr mulVf // pnatr_eq0. Qed.
Let half1B : 1 - 2^-1 = 2^-1 :> C.
Proof. by rewrite -{1}halfD addrK. Qed.

(** ** Proposition 2 (A convex sum of optimal atoms that is not optimal)

    Stated for any dimension and any two distinct sites [i != j]; the
    notes take [d = 2], [(i, j) = (1, 2)]. The Dirac graphs [G^δ_(i,j)]
    and [G^δ_(j,i)] are optimal, their convex sum at [1/2] costs [1/2],
    and [G^δ_(i,i) +_1/2 G^δ_(j,j)] computes the same pair at cost [0]. *)
Proposition csum_not_optimal (i j : 'I_d) :
  i != j ->
  [/\ optimal Pasym_scheme (dirac i j), optimal Pasym_scheme (dirac j i) &
      ~ optimal Pasym_scheme (csum 2^-1 (dirac i j) (dirac j i))].
Proof.
move=> ne; split; [exact: dirac_optimal | exact: dirac_optimal |].
set G := csum _ _ _; pose G' := csum 2^-1 (dirac i i) (dirac j j).
have HG' : is_lgraph G' by apply: csum_lgraph => //; exact: dirac_lgraph.
have HmL : margL G' = margL G.
  by rewrite !margL_csum // !margL_dirac.
have HmR : margR G' = margR G.
  by rewrite !margR_csum // !margR_dirac half1B addrC.
have HcG : gcost Pasym_scheme G = complex.Re (2^-1 : C).
  rewrite gcostRe ginterp_csum // mulmxDl linearD /= -!scalemxAl.
  by rewrite !mxtraceZ !cost_dirac_ne // 1?eq_sym // half1B -mulrDr halfD mulr1.
have HcG' : gcost Pasym_scheme G' = 0.
  rewrite gcostRe ginterp_csum // mulmxDl linearD /= -!scalemxAl.
  by rewrite !mxtraceZ !cost_dirac_loop !mulr0 addr0.
move=> Hopt; have := Tc_le_gcost Pasym_scheme HG'.
by rewrite HmL HmR -Hopt HcG HcG' lee_fin leNgt Re_gt0 // invr_gt0 ltr0n.
Qed.

End PureMarginal.

(** Proposition 2 exactly as in the notes: [d = 2], the Dirac graphs
    [G^δ_(1,2)] and [G^δ_(2,1)]. *)
Corollary csum_not_optimal_qubit :
  let u1 : 'I_2 := ord0 in
  let u2 : 'I_2 := ord_max in
  [/\ optimal Pasym_scheme (dirac u1 u2), optimal Pasym_scheme (dirac u2 u1) &
      ~ optimal Pasym_scheme (csum 2^-1 (dirac u1 u2) (dirac u2 u1))].
Proof. by move=> u1 u2; apply: csum_not_optimal. Qed.

(** * Extremal couplings, vectorisation and the Choi state

    Section 2 of "Quantum Couplings as Graphs": the optimal transport
    problem rewritten from a minimisation over couplings to a
    minimisation over families of operators [{V_j}], equation (16).

    The vectorisation [vec(M) = (M ⊗ 1)|Ω> = \sum_ki M_ki |k> ⊗ |i>] of
    (5) is the row-major stacking of the entries of [M]; it is the very
    same vector as the ket [|φ_λ>] of a layer with amplitude matrix [M],
    so [vec] is [LayeredGraphs.lket] and [|M>><<M|] is
    [LayeredGraphs.linterp M]. This is the observation of Section 4.1 of
    the notes: the matrices [Λ^(k)] of a layered graph are exactly the
    kind of operator that indexes the families [{V_j}].

    The notes obtain (16) from Rudolph's characterisation of extremal
    couplings and Jamiołkowski duality. Here the identity (16) is derived
    from the equivalence of couplings and layered graphs (Corollary 1),
    which gives the same Kraus-family description of [C(ρ, σ)]; the
    statement about extreme points (the joint linear independence
    condition and the bound [ℓ <= √2 d] cited from Rudolph) is not
    formalised. *)

From QOT Require Export LayeredGraphs.
From QOT Require Export GraphOperations.
From QOT Require Export GraphBases.
From QOT Require Export GraphCost.
From QOT Require Export GraphOptimality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Section Vectorisation.

Variable d : nat.

Implicit Types (A B K M : 'M[C]_d).

(** ** Vectorisation (Section 2.3) *)

Notation vec := (@lket d).

(** [|Ω> = \sum_i |i> ⊗ |i>], the unnormalised maximally entangled
    vector, and [|ψ_d> = |Ω> / √d]. *)
Definition Omega : 'cV[C]_(d * d) := vec 1%:M.

Definition psi_d : 'cV[C]_(d * d) := (sqrtC d%:R)^-1 *: Omega.

Lemma OmegaE (i j : 'I_d) : Omega (mxvec_index i j) ord0 = (i == j)%:R.
Proof. by rewrite lketE mxE. Qed.

(** Equation (5): [vec(M) = (M ⊗ 1)|Ω>], with entries [M_ki] at
    [|k> ⊗ |i>]. *)
Lemma vec_Omega M : vec M = (M *t* 1%:M) *m Omega.
Proof. by rewrite /Omega -lket_mulmxl mulmx1. Qed.

Lemma vecE M (k i : 'I_d) : vec M (mxvec_index k i) ord0 = M k i.
Proof. exact: lketE. Qed.

(** 1. [vec] is linear ... *)
Lemma vecD A B : vec (A + B) = vec A + vec B.
Proof. by rewrite /lket !linearD. Qed.

Lemma vecZ (c : C) A : vec (c *: A) = c *: vec A.
Proof. exact: lketZ. Qed.

(** ... and isometric for the Hilbert-Schmidt inner product, equation
    (6): [<vec(A), vec(B)> = Tr(A† B)]. *)
Lemma vec_dot A B : ((vec A)^t* *m vec B) ord0 ord0 = \tr (A^t* *m B).
Proof.
rewrite lket_dot /mxtrace exchange_big /=; apply: eq_bigr => j _.
by rewrite mxE; apply: eq_bigr => i _; rewrite !mxE.
Qed.

(** Equation (8): [||A||_2^2 = <<A|A>>] is the mass of [A] as a layer. *)
Lemma vec_norm A : ((vec A)^t* *m vec A) ord0 ord0 = lmass A.
Proof. exact: lket_dot_mass. Qed.

(** 2. On rank-one operators, [vec(|a><b|) = |a> ⊗ conj|b>]. *)
Lemma vec_rank1 (a b : 'cV[C]_d) (i j : 'I_d) :
  vec (a *m b^t*) (mxvec_index i j) ord0 = a i ord0 * conjC (b j ord0).
Proof. by rewrite lketE mxE big_ord1 !mxE. Qed.

(** 3. Equation (7): [vec] is built on [|Ω>] but [|ψ_d>] is normalised. *)
Lemma kron_psi K : (K *t* 1%:M) *m psi_d = (sqrtC d%:R)^-1 *: vec K.
Proof. by rewrite /psi_d -scalemxAr -vec_Omega. Qed.

Lemma lmass1 : lmass (1%:M : 'M[C]_d) = d%:R.
Proof. by rewrite lmass_trmx trmxC1 mulmx1 mxtrace1. Qed.

Lemma psi_d_unit : (0 < d)%N -> (psi_d^t* *m psi_d) ord0 ord0 = 1.
Proof.
move=> d_gt0.
rewrite /psi_d /Omega -lketZ lket_dot_mass lmassZ lmass1.
rewrite normsq_sqrtCV ?ler0n // mulVf // pnatr_eq0.
by rewrite -lt0n.
Qed.

(** ** The Choi state (Sections 2.2 and 2.4) *)

(** Equation (3)/(9): the Jamiołkowski state of the completely positive
    map with Kraus operators [K_j], [ρ_Λ = \sum_j (K_j ⊗ 1)|ψ_d><ψ_d|
    (K_j† ⊗ 1)]. *)
Definition choi (Ks : seq 'M[C]_d) : 'M[C]_(d * d) :=
  \sum_(K <- Ks) (K *t* 1%:M) *m (psi_d *m psi_d^t*) *m (K *t* 1%:M)^t*.

(** Equation (10): [ρ_Λ = 1/d \sum_j |K_j>><<K_j|]. *)
Lemma choiE (Ks : seq 'M[C]_d) : choi Ks = d%:R^-1 *: ginterp Ks.
Proof.
rewrite /choi /ginterp scaler_sumr; apply: eq_bigr => K _.
have -> : (K *t* 1%:M) *m (psi_d *m psi_d^t*) *m (K *t* 1%:M)^t* =
    ((K *t* 1%:M) *m psi_d) *m ((K *t* 1%:M) *m psi_d)^t*.
  by rewrite trmxC_mul !mulmxA.
rewrite kron_psi -lketZ -/(linterp _) linterpZ.
by rewrite normsq_sqrtCV ?ler0n.
Qed.

(** Equation (11): the coupling realised by a family [{V_j}], through
    [K_j = V_j†]. *)
Definition kraus_state (Vs : seq 'M[C]_d) : 'M[C]_(d * d) :=
  d%:R^-1 *: ginterp [seq V^t* | V <- Vs].

Lemma choi_kraus (Vs : seq 'M[C]_d) :
  choi [seq V^t* | V <- Vs] = kraus_state Vs.
Proof. exact: choiE. Qed.

(** The two marginals of [ρ_Λ]: the left-hand sides of the marginal
    conditions (4). *)
Lemma ptraceR_kraus (Vs : seq 'M[C]_d) :
  ptraceR (kraus_state Vs) = d%:R^-1 *: \sum_(V <- Vs) V^t* *m V.
Proof.
rewrite /kraus_state ptraceR_scale -/(margL _) margL_mx big_map.
by congr (_ *: _); apply: eq_bigr => V _; rewrite trmxCK.
Qed.

Lemma ptraceL_kraus (Vs : seq 'M[C]_d) :
  ptraceL (kraus_state Vs) = d%:R^-1 *: (\sum_(V <- Vs) V *m V^t*)^T.
Proof.
rewrite /kraus_state ptraceL_scale -/(margR _) margR_mx big_map.
by congr (_ *: (_)^T); apply: eq_bigr => V _; rewrite trmxCK.
Qed.

Hypothesis d_gt0 : (0 < d)%N.

Let d_neq0 : d%:R != 0 :> C. Proof. by rewrite pnatr_eq0 -lt0n. Qed.

(** Equation (4): the marginal conditions on [ρ_Λ] become
    [\sum_j V_j† V_j = dρ] and [\sum_j V_j V_j† = dσ^T]. *)
Lemma kraus_marginals (Vs : seq 'M[C]_d) (rho sigma : 'M[C]_d) :
  (ptraceR (kraus_state Vs) = rho /\ ptraceL (kraus_state Vs) = sigma) <->
  (\sum_(V <- Vs) V^t* *m V = d%:R *: rho /\
   \sum_(V <- Vs) V *m V^t* = d%:R *: sigma^T).
Proof.
rewrite ptraceR_kraus ptraceL_kraus; split=> [[<- <-]|[-> ->]].
- by rewrite [(_ *: _)^T]linearZ /= trmxK !scalerA divff // !scale1r.
- by rewrite [(_ *: _)^T]linearZ /= trmxK !scalerA mulVf // !scale1r.
Qed.

(** A family satisfying (4) for a pair with [Tr ρ = 1] denotes a
    coupling of that pair. *)
Lemma kraus_state_scale (Vs : seq 'M[C]_d) :
  kraus_state Vs = ginterp (gscale (sqrtC d%:R)^-1 [seq V^t* | V <- Vs]).
Proof. by rewrite ginterp_scale normsq_sqrtCV ?ler0n. Qed.

Lemma kraus_coupling (Vs : seq 'M[C]_d) (rho sigma : 'M[C]_d) :
  \tr rho = 1 ->
  \sum_(V <- Vs) V^t* *m V = d%:R *: rho ->
  \sum_(V <- Vs) V *m V^t* = d%:R *: sigma^T ->
  QCouplings rho sigma (kraus_state Vs).
Proof.
move=> tr_rho HR HL.
have [HmR HmL] : ptraceR (kraus_state Vs) = rho /\ ptraceL (kraus_state Vs) = sigma.
  exact/kraus_marginals.
split=> //; rewrite kraus_state_scale; apply: ginterp_density.
by rewrite /is_lgraph gmass_tr -kraus_state_scale -ptraceR_trace HmR.
Qed.

(** ** Inserting into [T_C] (Section 2.5) *)

(** Equation (15): the cost of the coupling of a family, by
    [Tr(C |x><y|) = <y|C|x>]. *)
Lemma tr_kraus_state (Vs : seq 'M[C]_d) (Cm : 'M[C]_(d * d)) :
  \tr (kraus_state Vs *m Cm) =
  d%:R^-1 * \sum_(V <- Vs) ((vec (V^t*))^t* *m Cm *m vec (V^t*)) ord0 ord0.
Proof.
rewrite /kraus_state -scalemxAl mxtraceZ tr_ginterp_mul big_map.
by congr (_ * _); apply: eq_bigr => V _; rewrite tr_linterp_mul.
Qed.

(** The relabelling [W_j = V_j†] of the optimisation variable moves the
    marginal conditions: [{V_j}] couples [(ρ, σ)] iff [{V_j†}] satisfies
    the constraints of (16). *)
Definition kraus_couples (Vs : seq 'M[C]_d) (rho sigma : 'M[C]_d) : Prop :=
  \sum_(V <- Vs) V *m V^t* = d%:R *: rho /\
  \sum_(V <- Vs) V^t* *m V = d%:R *: sigma^T.

Lemma kraus_couples_adjoint (Vs : seq 'M[C]_d) (rho sigma : 'M[C]_d) :
  kraus_couples [seq V^t* | V <- Vs] rho sigma <->
  (\sum_(V <- Vs) V^t* *m V = d%:R *: rho /\
   \sum_(V <- Vs) V *m V^t* = d%:R *: sigma^T).
Proof.
rewrite /kraus_couples !big_map.
by under eq_bigr do rewrite trmxCK; under [in X in _ /\ X]eq_bigr do rewrite trmxCK.
Qed.

(** The objective of (16): [1/d \sum_j <<V_j|C|V_j>>]. *)
Definition kraus_cost (Cm : 'M[C]_(d * d)) (Vs : seq 'M[C]_d) : C :=
  d%:R^-1 * \sum_(V <- Vs) ((vec V)^t* *m Cm *m vec V) ord0 ord0.

Lemma kraus_costE (Cm : 'M[C]_(d * d)) (Vs : seq 'M[C]_d) :
  kraus_cost Cm Vs = \tr (d%:R^-1 *: ginterp Vs *m Cm).
Proof.
rewrite /kraus_cost -scalemxAl mxtraceZ tr_ginterp_mul.
by congr (_ * _); apply: eq_bigr => V _; rewrite tr_linterp_mul.
Qed.

(** Families satisfying the constraints of (16) are exactly the
    couplings: this is Corollary 1 with the layers rescaled by [√d]. *)
Lemma kraus_couples_coupling (Vs : seq 'M[C]_d) (rho sigma : 'M[C]_d) :
  \tr rho = 1 -> kraus_couples Vs rho sigma ->
  QCouplings rho sigma (d%:R^-1 *: ginterp Vs).
Proof.
move=> tr_rho [HL HR].
have -> : d%:R^-1 *: ginterp Vs = kraus_state [seq V^t* | V <- Vs].
  rewrite /kraus_state -map_comp; congr (_ *: ginterp _).
  by rewrite -[LHS]map_id; apply: eq_map => V /=; rewrite trmxCK.
by apply: kraus_coupling => //; rewrite big_map; under eq_bigr do rewrite trmxCK.
Qed.

Lemma coupling_kraus_couples (rho sigma : 'M[C]_d) (Gam : 'M[C]_(d * d)) :
  QCouplings rho sigma Gam ->
  exists2 Vs, kraus_couples Vs rho sigma & d%:R^-1 *: ginterp Vs = Gam.
Proof.
move=> /graph_completeness [G [Hinterp [HG HmL HmR] _ _]].
have sq : `|sqrtC (d%:R : C)| ^+ 2 = d%:R by rewrite sqrtC_normsq ?ler0n.
exists (gscale (sqrtC d%:R) G); last first.
  by rewrite ginterp_scale sq scalerA mulVf // scale1r.
split.
- rewrite -HmL margL_mx big_map scaler_sumr; apply: eq_bigr => L _.
  by rewrite trmxC_scale -scalemxAl -scalemxAr scalerA -normCK sq.
- rewrite -HmR margR_mx trmxK big_map scaler_sumr; apply: eq_bigr => L _.
  by rewrite trmxC_scale -scalemxAl -scalemxAr scalerA mulrC -normCK sq.
Qed.

(** Equation (16): for a state [ρ],

      [T_C(ρ, σ) = 1/d min_{V_j} \sum_j <<V_j|C|V_j>>]
      subject to [\sum_j V_j V_j† = dρ] and [\sum_j V_j† V_j = dσ^T]. *)
Theorem Tc_kraus (W : forall d, 'M[C]_(d * d)) (rho sigma : 'M[C]_d) :
  \tr rho = 1 ->
  Tc W rho sigma =
  ereal_inf [set (complex.Re (kraus_cost (W d) Vs))%:E |
             Vs in [set Vs | kraus_couples Vs rho sigma]].
Proof.
move=> tr_rho; rewrite /Tc; congr (ereal_inf _).
rewrite eqEsubset; split=> [y [Gam HGam <-] | y [Vs HVs <-]].
- have [Vs HVs HGamE] := coupling_kraus_couples HGam.
  by exists Vs => //; rewrite kraus_costE HGamE.
- exists (d%:R^-1 *: ginterp Vs); first exact: kraus_couples_coupling.
  by rewrite kraus_costE.
Qed.

End Vectorisation.

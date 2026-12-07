(** * The quantum optimal transport cost

    Definition 1.1 and Definition 4.1 of Müller-Hermès, "On the monotonicity
    of a quantum optimal transport cost" (arXiv:2211.11713):

    - [T(ρ, σ)], the quantum optimal transport cost between quantum states
      [ρ, σ ∈ D(ℂ^d)], is

        [T(ρ, σ) = min_{τ ∈ D(ℂ^d ⊗ ℂ^d)} Tr[τ P_asym(d)]]

      where the minimum is over quantum states [τ] with marginals
      [τ_A = ρ] and [τ_B = σ].

    - [Ts(ρ, σ)], the *stabilized* quantum optimal transport cost
      (Definition 4.1), is

        [Ts(ρ, σ) = inf_γ T(ρ ⊗ γ, σ ⊗ γ)]

      where the infimum is over quantum states [γ] of any dimension.

    Both are stated here as genuine infima over [\bar R], MathComp-Analysis's
    extended reals, rather than as an unjustified "min"/"inf" of a value
    merely asserted to exist: [ereal_inf] of a set that is empty or
    unbounded below still yields a definite value ([+oo] or [-oo]
    respectively), so no side proof of nonemptiness, feasibility or
    boundedness is needed just to state the definition. (The paper's [min]
    in Definition 1.1 is in fact attained, by a standard compactness
    argument for semidefinite programs over the compact set of density
    operators with fixed marginals — but that existence argument is no part
    of *stating* what [T] and [Ts] are, so it is deliberately not
    formalized at this stage.)

    The real scalar under the infimum is [complex.Re (\tr (tau *m Pasym d))]:
    for Hermitian [τ] and [P_asym(d)] this trace is in fact real (a short
    consequence of trace-cyclicity, [\tr (A *m B) = \tr (B *m A)], and
    conjugate-linearity of the trace on Hermitian matrices), but again
    nothing beyond what is needed to state the definition is proved here.

    [T] and [Ts] are here defined as the specialization [Pasym] instance of
    [Cost.v]'s generalized costs [Tc]/[Tcs], which parametrize Definition
    1.1/4.1 by an arbitrary "cost operator" scheme in place of [Pasym]:
    [T := Tc Pasym], [Ts := Tcs Pasym]. Most of the theorems below
    ([T_sym], [T_ge0], [T_diag_zero], and the symmetric/nonnegative
    counterparts for [Ts]) are accordingly one-line corollaries of
    [Cost.v]'s generalized versions, instantiated at [Pasym] together with
    the facts from [SymAsym.v] that make [Pasym] fit the generalized
    hypotheses ([Wherm], [flip_comm], [Wpsd], [W_diag_kill]). The one genuine
    exception is [T_zero_eq] (equivalently, its core lemma
    [coupling_Pasym_zero_eq]): "[T rho sigma = 0] forces [rho = sigma]" does
    *not* generalize to an arbitrary cost operator -- see [Cost.v]'s header
    comment for why -- so it is proved here directly for [Pasym], using
    [Cost.Tc_attained] only for the "the infimum is attained" half of the
    argument (which *does* generalize, to any fixed cost operator). *)

From QOT Require Export Prelude.
From QOT Require Export Tensor.
From QOT Require Export QuantumStates.
From QOT Require Export SymAsym.
From QOT Require Export Compactness.
From QOT Require Export Cost.

(* [Compactness.v]'s own [Require Import] of these mathcomp-analysis
   libraries (needed below for [closed]/[compact]/[bounded_set]) is not
   re-exported by a bare [Require Export Compactness] -- see the
   compactness handoff doc's §4b gotcha on this. Redo them here. *)
From mathcomp Require Import boolp classical_sets reals topology normedtype.
(* [compact_EVT_min], the Extreme Value Theorem, lives in [derive.v] (it is
   proved there, alongside Rolle/MVT, since the library groups all
   single-variable real analysis together -- despite the name, using it
   needs no derivatives). *)
From mathcomp Require Import derive.
Import numFieldTopology.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ereal_scope.

(** Definition 1.1: the quantum optimal transport cost. [QCouplings], the
    set of couplings of [(ρ, σ)] that Definition 1.1's minimum ranges over,
    lives in [Cost.v] now (it never mentioned [Pasym]/a cost operator to
    begin with). *)
Definition T (d : nat) (rho sigma : 'M[C]_d) : \bar R := Tc Pasym rho sigma.

(** Definition 4.1: the stabilized quantum optimal transport cost,
    [Ts(ρ, σ) = inf_γ T(ρ ⊗ γ, σ ⊗ γ)] over quantum states [γ] of any
    dimension [D]. *)
Definition Ts (d : nat) (rho sigma : 'M[C]_d) : \bar R := Tcs Pasym rho sigma.

(** ** The facts about [Pasym] that [Cost.v]'s generalized hypotheses
    need

    [Pasym] is Hermitian ([SymAsym.Pasym_herm]), commutes with the flip at
    every dimension, is PSD at every
    dimension, and kills every diagonal rank-1 coupling at every dimension
    -- exactly [SymAsym.F_comm_Pasym], [SymAsym.Pasym_psd] and
    [SymAsym.diag_kron_Pasym0], repackaged as the hypotheses
    [Cost.Wherm], [Cost.flip_comm], [Cost.Wpsd], [Cost.W_diag_kill] expect. *)

Lemma Pasym_herm_all : Wherm Pasym.
Proof. move=> d0; exact: Pasym_herm. Qed.

Lemma flip_comm_Pasym : flip_comm Pasym.
Proof. exact: F_comm_Pasym. Qed.

Lemma Pasym_psd_all : Wpsd Pasym.
Proof. exact: Pasym_psd. Qed.

Lemma Pasym_diag_kill : W_diag_kill Pasym.
Proof. exact: diag_kron_Pasym0. Qed.

(** ** [T]/[Ts]: symmetry, nonnegativity, vanishing on the diagonal

    Each a one-line corollary of [Cost.v]'s generalized version,
    instantiated at [Pasym]. *)

(** The quantum optimal transport cost is symmetric in its two arguments. *)
Theorem T_sym (d : nat) (rho sigma : 'M[C]_d) : T rho sigma = T sigma rho.
Proof. apply: (Tc_sym flip_comm_Pasym). Qed.

(** The quantum optimal transport cost is always nonnegative. *)
Theorem T_ge0 (d : nat) (rho sigma : 'M[C]_d) : (0 : \bar R) <= T rho sigma.
Proof. apply: (Tc_ge0 Pasym_herm_all Pasym_psd_all). Qed.

(** [T] vanishes between a state and itself. *)
Theorem T_diag_zero (d : nat) (rho : 'M[C]_d) : is_density rho -> T rho rho = 0.
Proof. apply: (Tc_diag_zero Pasym_herm_all Pasym_psd_all Pasym_diag_kill). Qed.

(** The stabilized cost is symmetric too. *)
Theorem Ts_sym (d : nat) (rho sigma : 'M[C]_d) : Ts rho sigma = Ts sigma rho.
Proof. apply: (Tcs_sym flip_comm_Pasym). Qed.

(** ... and always nonnegative. *)
Theorem Ts_ge0 (d : nat) (rho sigma : 'M[C]_d) : (0 : \bar R) <= Ts rho sigma.
Proof. apply: (Tcs_ge0 Pasym_herm_all Pasym_psd_all). Qed.

(** ** Unitary invariance

    Applying the same unitary [U] to both states leaves the quantum
    optimal transport cost unchanged. This is the fact the "quantum earth
    mover's distance" no-go paper (docs/papers) leans on to characterize
    which cost operators [O] could arise from a unitary-invariant
    distance-like quantity via a bijection [f]: any such [O] must be left
    invariant by conjugating with [U *t* U] for every unitary [U], which --
    restricted to [O := Pasym d] -- is exactly [Pasym_kron_unitary_inv].
    Here that same hypothesis is packaged as [Cost.unitary_inv] and proved
    for [Pasym], giving [T]/[Ts] invariance as one-line corollaries of
    [Cost.Tc_unitary_inv], exactly as [T_sym]/[Ts_sym] are corollaries of
    [Tc_sym]. *)

(** [Pasym] is invariant under [U *t* U] conjugation at every dimension,
    for every unitary [U]: exactly [SymAsym.Pasym_kron_unitary_inv],
    repackaged as the [Cost.unitary_inv] hypothesis expects. *)
Lemma Pasym_unitary_inv_all : unitary_inv Pasym.
Proof. move=> d0 U0 HU0; exact: Pasym_kron_unitary_inv HU0. Qed.

(** The quantum optimal transport cost is unchanged by applying the same
    unitary to both states. *)
Theorem T_unitary_inv (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx) (rho sigma : 'M[C]_d) :
  T rho sigma = T (U *m rho *m U^t*) (U *m sigma *m U^t*).
Proof. exact: (Tc_unitary_inv Pasym_unitary_inv_all HU). Qed.

(** Conjugating [rho]/[sigma] by [U] before pairing each with a fixed
    ancilla [gamma] is the same as conjugating the pairing [rho *t* gamma]
    by the "local" unitary [U *t* 1%:M] that leaves [gamma] alone: the
    algebraic fact [Ts_unitary_inv] needs to push [T_unitary_inv]'s
    single-system statement through [Ts]'s outer infimum over ancillas. *)
Lemma kron_left_unitary_conj (d D : nat) (U : 'M[C]_d) (rho : 'M[C]_d) (gamma : 'M[C]_D) :
  (U *t* (1%:M : 'M[C]_D)) *m (rho *t* gamma) *m (U *t* (1%:M : 'M[C]_D))^t*
  = (U *m rho *m U^t*) *t* gamma.
Proof.
have Htrmx1 : (1%:M : 'M[C]_D)^t* = 1%:M.
  by apply/matrixP => i j; rewrite !mxE eq_sym conjC_nat.
rewrite kron_mulmx mul1mx.
rewrite kron_trmxC Htrmx1.
rewrite kron_mulmx mulmx1.
by [].
Qed.

(** ... and so is the stabilized cost: for each ancilla [gamma] in [Ts]'s
    defining infimum, [T_unitary_inv] applied at the "local" unitary [U *t*
    1%:M] (unitary by [Tensor.kron_unitary2], since [1%:M] trivially is,
    [Tensor.unitary1]) identifies, term by term, the two terms the two
    infima range over -- [T] of [(rho, sigma)] paired with [gamma], versus
    [T] of the [U]-conjugated [(rho, sigma)] paired with [gamma] -- so the
    two infima, and hence [Ts], coincide outright. *)
Theorem Ts_unitary_inv (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx) (rho sigma : 'M[C]_d) :
  Ts rho sigma = Ts (U *m rho *m U^t*) (U *m sigma *m U^t*).
Proof.
rewrite /Ts /Tcs.
congr ereal_inf.
apply/seteqP; split.
- move=> y [D [gamma [Hg ->]]].
  exists D, gamma; split=>//.
  have HV : (U *t* (1%:M : 'M[C]_D)) \is unitarymx := kron_unitary2 HU (unitary1 D).
  rewrite (Tc_unitary_inv Pasym_unitary_inv_all HV).
  by rewrite !kron_left_unitary_conj.
- move=> y [D [gamma [Hg ->]]].
  exists D, gamma; split=>//.
  have HV : (U *t* (1%:M : 'M[C]_D)) \is unitarymx := kron_unitary2 HU (unitary1 D).
  rewrite -(kron_left_unitary_conj U rho gamma) -(kron_left_unitary_conj U sigma gamma).
  by rewrite -(Tc_unitary_inv Pasym_unitary_inv_all HV).
Qed.

(** ** [T rho sigma = 0 -> rho = sigma]: the one direction specific to
    [Pasym]

    See [Cost.v]'s header comment for why this direction of Definition
    1.1's "[T] is a genuine distance-like quantity" claim does *not*
    generalize to an arbitrary cost operator: it needs [Pasym] to be an
    idempotent projector (via [PSD.psd_quad_zero_mx]) *and* needs the
    resulting flip-fixed equation to force equal marginals via
    [SymAsym.ptraceR_flip] -- a fact tied to what [flipmx] concretely is,
    not a consequence of any of [Cost.v]'s abstract hypotheses. *)

(** [T] vanishes only between equal states: a coupling [tau] of [(rho,
    sigma)] whose objective value [Tr[tau P_asym(d)]] is exactly [0] forces
    [rho = sigma].

    The argument: [PSD.psd_quad_zero_mx], applied with [W := P_asym(d)],
    [M := tau], turns [Tr[P_asym(d) tau P_asym(d)] = 0] (which follows from
    [Tr[tau P_asym(d)] = 0] by trace-cyclicity and [SymAsym.Pasym_idem])
    into [P_asym(d) tau = 0]; taking the Hermitian conjugate gives
    [tau P_asym(d) = 0] too. Unfolding [P_asym(d) = (1 - F_d)/2], both
    equations say [F_d tau = tau] and [tau F_d = tau], so
    [F_d tau F_d = tau]. Feeding this into [SymAsym.ptraceR_flip] gives
    [ptraceR tau = ptraceL tau], i.e. [rho = sigma].

    This is the content of Definition 1.1's claim that [T] is a genuine
    (asymmetric) distance-like quantity between states, specialized to the
    case where the defining infimum is realized by an explicit witness
    coupling: [T rho sigma] itself is an infimum ([ereal_inf]) rather than
    a witnessed minimum, so concluding [T rho sigma = 0 -> rho = sigma]
    outright additionally needs the infimum to be *attained* by some
    coupling -- [Cost.Tc_attained] below. *)
Local Open Scope ring_scope.
Theorem coupling_Pasym_zero_eq (d : nat) (rho sigma : 'M[C]_d)
    (tau : 'M[C]_(d * d)) :
  (* [tau] is a coupling of [(rho, sigma)], i.e. [tau \in QCouplings rho
     sigma] unfolded: *)
  is_density tau -> ptraceR tau = rho -> ptraceL tau = sigma ->
  complex.Re (\tr (tau *m Pasym d)) = 0 -> rho = sigma.
Proof.
move=> [tau_herm [tau_psd tau_tr1]] HptR HptL HRe.
have HMs : (Pasym d)^t* = Pasym d.
  by move: (Pasym_herm d); rewrite herm_eq => /eqP <-.
have HTs : tau^t* = tau.
  by move: tau_herm; rewrite herm_eq => /eqP <-.
have Htr0 : \tr (tau *m Pasym d) = 0.
  apply: selfconj_re0_eq0 HRe.
  by rewrite trace_conjC trmxC_mul HMs HTs mxtrace_mulC.
have Htr0' : \tr (Pasym d *m tau *m (Pasym d)^t*) = 0.
  rewrite HMs -mulmxA mxtrace_mulC.
  by rewrite -mulmxA Pasym_idem Htr0.
have HPtau0 : Pasym d *m tau = 0.
  apply: psd_quad_zero_mx tau_psd tau_herm Htr0'.
have HtauP0 : tau *m Pasym d = 0.
  have := f_equal (fun X => X^t*) HPtau0.
  by rewrite trmxC_mul HTs HMs trmx0 map_mx0.
have HFtau : flipmx d *m tau = tau.
  move: HPtau0; rewrite /Pasym -scalemxAl => /eqP.
  rewrite scaler_eq0 invr_eq0 pnatr_eq0 /=.
  by rewrite mulmxBl mul1mx subr_eq0 => /eqP <-.
have HtauF : tau *m flipmx d = tau.
  move: HtauP0; rewrite /Pasym -scalemxAr => /eqP.
  rewrite scaler_eq0 invr_eq0 pnatr_eq0 /=.
  by rewrite mulmxBr mulmx1 subr_eq0 => /eqP <-.
have HFtauF : flipmx d *m tau *m flipmx d = tau.
  by rewrite HFtau HtauF.
have := ptraceR_flip tau.
rewrite HFtauF => HptRL.
by rewrite -HptR -HptL HptRL.
Qed.

(** Definition 1.1's [min] is genuinely attained and pinned to [0] whenever
    [T rho sigma = 0]: [Cost.Tc_attained] (the generalized attainment
    theorem -- compactness of the coupling set plus continuity of the
    objective, neither of which cares what the fixed matrix [Pasym d] is)
    supplies a coupling [tau0] realizing [T rho sigma] exactly, and
    nonemptiness of the coupling set (which [Tc_attained] needs) is
    extracted from [T rho sigma = 0] itself via the convention
    [ereal_inf set0 = +oo] ([ereal_inf0]) -- an empty coupling set would
    force [T rho sigma = +oo <> 0]. Feeding the resulting witness
    [Tr[tau0 P_asym(d)] = 0] into [coupling_Pasym_zero_eq] finishes the
    argument. *)
Local Open Scope ereal_scope.
Theorem T_zero_eq (d : nat) (rho sigma : 'M[C]_d) : T rho sigma = 0 -> rho = sigma.
Proof.
move=> HT0.
have HT0' : Tc Pasym rho sigma = 0 := HT0.
have HSne : [set (complex.Re (\tr (tau *m Pasym d)))%:E | tau in QCouplings rho sigma] !=set0.
  apply: contrapT => /nonemptyPn HS0.
  by move: HT0'; rewrite /Tc HS0 ereal_inf0.
have Hne : QCouplings rho sigma !=set0 := nonempty_image HSne.
have [tau0 Htau0in HTeq] := Tc_attained Pasym Hne.
rewrite HT0' in HTeq.
move/esym: HTeq => HTeq2.
have Hf0 := EFin_inj HTeq2.
move: Htau0in; rewrite inE => -[Hdens [HptR HptL]].
exact: (coupling_Pasym_zero_eq Hdens HptR HptL Hf0).
Qed.

(** ** Monotonicity under mixed unitary channels

    [T] is monotone under any mixed unitary channel [Φ(ρ) = Σ_i p_i U_i ρ
    U_i^†] ([Cost.MUChannel]): a one-line corollary of [Cost.v]'s general
    [Cost.Tc_mixed_unitary_monotone], instantiated at [Pasym] via
    [Pasym_unitary_inv_all] -- exactly as [T_unitary_inv] is a corollary of
    [Cost.Tc_unitary_inv]. [Cost.Tc_mixed_unitary_monotone] is itself proved
    by composing [Cost.Tc_convex] (Sam Cole, Michał Eckstein, Shmuel
    Friedland, Karol Życzkowski, "On Quantum Optimal Transport", Prop. 2.2;
    PDF in docs/papers) with [Cost.Tc_unitary_inv] -- see that theorem's
    header comment for the argument.

    The only side condition needed is that [rho], [sigma] are density
    operators: [Cost.kron_mem_QCouplings] witnesses [QCouplings rho sigma]
    directly by the product state [rho *t* sigma], via the partial traces
    of a general Kronecker product ([Cost.ptraceR_kron]/[Cost.ptraceL_kron])
    and the fact that a Kronecker product of two PSD Hermitian matrices is
    PSD ([Cost.psd_kron]). *)
Theorem T_mixed_unitary_monotone (d k : nat)
    (p : 'I_k -> C) (Hp0 : forall i, (0 <= p i)%R) (Hp1 : (\sum_i p i = 1)%R)
    (U : 'I_k -> 'M[C]_d) (HU : forall i, U i \is unitarymx)
    (rho sigma : 'M[C]_d) (Hrho : is_density rho) (Hsigma : is_density sigma) :
  T (MUChannel p U rho) (MUChannel p U sigma) <= T rho sigma.
Proof. exact: (Tc_mixed_unitary_monotone Pasym_herm_all Pasym_unitary_inv_all Hp0 Hp1 HU Hrho Hsigma). Qed.

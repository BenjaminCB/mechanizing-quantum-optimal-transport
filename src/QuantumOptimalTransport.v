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
    nothing beyond what is needed to state the definition is proved here. *)

From QOT Require Export Prelude.
From QOT Require Export Tensor.
From QOT Require Export QuantumStates.
From QOT Require Export SymAsym.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ereal_scope.

(** The set of couplings of [ρ] and [σ]: quantum states on [ℂ^d ⊗ ℂ^d] whose
    marginals ([Tensor.ptraceR], [Tensor.ptraceL]) are [ρ] and [σ]. *)
Definition QCouplings (d : nat) (rho sigma : 'M[C]_d) : set 'M[C]_(d * d) :=
  [set tau | is_density tau /\ ptraceR tau = rho /\ ptraceL tau = sigma].

(** Definition 1.1: the quantum optimal transport cost. *)
Definition T (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set (complex.Re (\tr (tau *m Pasym d)))%:E | tau in QCouplings rho sigma].

(** Definition 4.1: the stabilized quantum optimal transport cost,
    [Ts(ρ, σ) = inf_γ T(ρ ⊗ γ, σ ⊗ γ)] over quantum states [γ] of any
    dimension [D]. *)
Definition Ts (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set y | exists D (gamma : 'M[C]_D),
    is_density gamma /\ y = T (rho *t* gamma) (sigma *t* gamma)].

(** Conjugation by the flip operator [F_d] (i.e. [SymAsym.flipmx d]) is a
    bijection between the couplings of [(ρ, σ)] and those of [(σ, ρ)] that
    leaves the objective [Tr[τ P_asym(d)]] unchanged: it swaps the two
    marginals ([SymAsym.ptraceR_flip], [SymAsym.ptraceL_flip]), preserves
    being a density operator ([SymAsym.flip_is_density]), and preserves the
    trace against [P_asym(d)] ([SymAsym.flip_trace_Pasym]). Consequently the
    two sets [T] takes an infimum over coincide. *)
Lemma QCouplings_flip_sub (d : nat) (rho sigma : 'M[C]_d) :
  [set (complex.Re (\tr (tau *m Pasym d)))%:E | tau in QCouplings rho sigma] `<=`
  [set (complex.Re (\tr (tau *m Pasym d)))%:E | tau in QCouplings sigma rho].
Proof.
move=> y [tau [dens [ptR ptL]] <-].
exists (flipmx d *m tau *m flipmx d).
  split; [exact: flip_is_density | split].
    by rewrite ptraceR_flip.
  by rewrite ptraceL_flip.
by rewrite flip_trace_Pasym.
Qed.

(** The quantum optimal transport cost is symmetric in its two arguments. *)
Theorem T_sym (d : nat) (rho sigma : 'M[C]_d) : T rho sigma = T sigma rho.
Proof.
rewrite /T; congr ereal_inf.
apply/seteqP; split.
- exact: QCouplings_flip_sub.
- exact: QCouplings_flip_sub.
Qed.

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
    coupling — a compactness argument (the couplings of [(rho, sigma)] form
    a compact set, and [tau |-> Tr[tau P_asym(d)]] is continuous) that, per
    the discussion at the top of this file, is deliberately not formalized
    here. *)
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
  rewrite scaler_eq0 invr_eq0 (negbTE (_ : (2:C) != 0)) //=.
  by rewrite mulmxBl mul1mx subr_eq0 => /eqP <-.
have HtauF : tau *m flipmx d = tau.
  move: HtauP0; rewrite /Pasym -scalemxAr => /eqP.
  rewrite scaler_eq0 invr_eq0 (negbTE (_ : (2:C) != 0)) //=.
  by rewrite mulmxBr mulmx1 subr_eq0 => /eqP <-.
have HFtauF : flipmx d *m tau *m flipmx d = tau.
  by rewrite HFtau HtauF.
have := ptraceR_flip tau.
rewrite HFtauF => HptRL.
by rewrite -HptR -HptL HptRL.
Qed.

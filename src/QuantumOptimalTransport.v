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
From QOT Require Export Compactness.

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

(** The couplings of [(rho, sigma)] form a compact subset of
    [ 'M[C]_(d * d) ] -- the attainment half of Definition 1.1's [min]
    (the other half, that the objective [tau |-> Tr[tau P_asym(d)]] is
    continuous, is not yet formalized; see [Compactness.v] for the
    infrastructure this builds on). [QCouplings rho sigma] unfolds to a
    conjunction of exactly four predicates on [tau] -- [is_density tau]
    (itself [hermsymmx] /\ [psdmx] /\ trace-one), [ptraceR tau = rho], and
    [ptraceL tau = sigma] -- each of which [Compactness.v] already shows
    cuts out a closed set, so [QCouplings rho sigma] is a finite
    intersection of closed sets ([QCouplings_closed]); it is also bounded
    ([QCouplings_bounded], via [Compactness.is_density_mx_norm_le1]: every
    density operator, regardless of marginals, already has [mx_norm <= 1]).
    Closed and bounded gives compact via [Compactness.mx_bounded_closed_compact]. *)
Lemma QCouplings_closed (d : nat) (rho sigma : 'M[C]_d) :
  closed (QCouplings rho sigma : set 'M[C^o]_(d * d)).
Proof.
have -> : (QCouplings rho sigma : set 'M[C^o]_(d * d)) =
    [set tau : 'M[C^o]_(d * d) | tau \is hermsymmx] `&`
    [set tau | psdmx tau] `&`
    [set tau | \tr tau = 1] `&`
    [set tau | ptraceR tau = rho] `&`
    [set tau | ptraceL tau = sigma].
  apply/seteqP; split => tau.
    by move=> [[Hh [Hp Ht]] [HR HL]].
  by move=> [[[[Hh Hp] Ht] HR] HL]; split; [split=>//; split | split].
apply: closedI; last exact: ptraceL_fiber_closed.
apply: closedI; last exact: ptraceR_fiber_closed.
apply: closedI; last exact: trace_eq1_closed.
apply: closedI; [exact: hermsymmx_closed | exact: psdmx_closed].
Qed.

Lemma QCouplings_bounded (d : nat) (rho sigma : 'M[C]_d) :
  bounded_set (QCouplings rho sigma : set 'M[C^o]_(d * d)).
Proof.
exists 1; split; first exact: real1.
move=> x x1 tau [Hdens _] /=.
apply: (le_trans (is_density_mx_norm_le1 Hdens)).
exact: ltW.
Qed.

Theorem QCouplings_compact (d : nat) (rho sigma : 'M[C]_d) :
  compact (QCouplings rho sigma : set 'M[C^o]_(d * d)).
Proof.
apply: mx_bounded_closed_compact.
  exact: QCouplings_bounded.
exact: QCouplings_closed.
Qed.

(** The objective [tau |-> Tr[tau P_asym(d)]] of Definition 1.1's [min] is
    continuous, real part included: it is the composite of [tau |-> tau *m
    Pasym d] (continuous, [mulmx_continuous_right] with the fixed matrix
    [Pasym d] on the right), [\tr] ([mxtrace_continuous]), and [Re]
    ([Re_continuous]). Together with [QCouplings_compact] above, this gives
    the attainment half of Definition 1.1's [min] in full: a continuous
    real-valued function on a compact set attains its infimum. *)
Lemma objective_continuous (d : nat) :
  continuous (fun tau : 'M[C^o]_(d*d) => complex.Re (\tr (tau *m Pasym d)) : R^o).
Proof.
move=> tau0.
apply: (continuous_comp
    (f := fun tau : 'M[C^o]_(d*d) => tau *m Pasym d : 'M[C^o]_(d*d))
    (g := fun M : 'M[C^o]_(d*d) => complex.Re (\tr M) : R^o)).
  exact: mulmx_continuous_right.
apply: (continuous_comp
    (f := fun M : 'M[C^o]_(d*d) => \tr M : C^o)
    (g := fun z : C^o => complex.Re (z:C) : R^o)).
  exact: mxtrace_continuous.
exact: Re_continuous.
Qed.

(** Definition 1.1's [min] is genuinely attained: the infimum defining [T]
    is realized by some coupling [tau0], not merely approached. Assembles
    [QCouplings_compact] (the coupling set is compact) with
    [objective_continuous] (the objective is continuous) via the Extreme
    Value Theorem ([compact_EVT_min], from mathcomp-analysis's [derive.v] --
    despite living alongside Rolle/MVT there, it needs no derivatives).

    The only wrinkle is connecting [T]'s [\bar R]-valued [ereal_inf] to the
    plain real minimum [compact_EVT_min] hands back: nonemptiness of
    [QCouplings rho sigma] is extracted from [T rho sigma = 0] itself
    (rather than exhibited by a separate witness) via the convention
    [ereal_inf set0 = +oo] ([ereal_inf0]) -- an empty coupling set would
    force [T rho sigma = +oo <> 0]; and the attained value [f tau0] is
    pinned to exactly [0] by squeezing it between the two directions of
    [ereal_inf]'s defining property ([ereal_inf_lbound], the lower bound,
    and [ereal_infP], the greatest-lower-bound direction), each applied
    against the hypothesis [T rho sigma = 0]. *)
Local Open Scope ereal_scope.
Theorem T_zero_eq (d : nat) (rho sigma : 'M[C]_d) : T rho sigma = 0 -> rho = sigma.
Proof.
rewrite /T => HT0.
set f := fun tau : 'M[C]_(d*d) => (complex.Re (\tr (tau *m Pasym d)))%:E.
have HSne : [set f tau | tau in QCouplings rho sigma] !=set0.
  apply: contrapT => /nonemptyPn HS0.
  by move: HT0; rewrite HS0 ereal_inf0 => HT0'.
have Hne : (QCouplings rho sigma : set 'M[C^o]_(d*d)) !=set0.
  exact: nonempty_image HSne.
have Hcompact : compact (QCouplings rho sigma : set 'M[C^o]_(d * d)).
  exact: QCouplings_compact.
have Hcont : {within (QCouplings rho sigma : set 'M[C^o]_(d*d)),
    continuous (fun tau => complex.Re (\tr (tau *m Pasym d)) : R^o)}.
  apply: continuous_subspaceT; exact: objective_continuous.
have [tau0 Htau0in Htau0min] := compact_EVT_min Hne Hcompact Hcont.
move: Htau0in; rewrite inE => Htau0in.
have Hle0 : f tau0 <= 0.
  rewrite -HT0; apply/ereal_infP => y [t Ht <-].
  rewrite lee_fin; apply: Htau0min; by rewrite inE.
have H0le : 0 <= f tau0.
  rewrite -HT0; apply: ereal_inf_lbound.
  by exists tau0.
have Hf0 : f tau0 = 0 :> \bar R.
  by apply/eqP; rewrite eq_le Hle0 H0le.
have Hf0' := EFin_inj Hf0.
case: Htau0in => [Hdens [HptR HptL]].
exact: (coupling_Pasym_zero_eq Hdens HptR HptL Hf0').
Qed.

(** The quantum optimal transport cost is always nonnegative: every term
    [Tr[tau P_asym(d)]] of the infimum defining [T] is, since [tau] and
    [P_asym(d)] are both PSD ([SymAsym.Re_tr_Pasym_ge0]). The converse
    direction of [T_zero_eq]'s statement, and the easy half of
    [T_diag_zero] below. *)
Theorem T_ge0 (d : nat) (rho sigma : 'M[C]_d) : (0 : \bar R) <= T rho sigma.
Proof.
rewrite /T; apply/ereal_infP => y [tau Htau <-].
case: Htau => [[_ [tau_psd _]] _].
rewrite lee_fin; exact: Re_tr_Pasym_ge0.
Qed.

(** [T] vanishes between a state and itself: the converse of [T_zero_eq]'s
    conclusion for [sigma = rho], and unlike [T_zero_eq] this direction
    needs no compactness/attainment argument -- an explicit witness
    coupling suffices.

    The witness: diagonalize [rho] via mathcomp's spectral theorem
    ([spectral.orthomx_spectralP]) as [rho = P^t* *m diag_mx sp *m P] with
    [P] unitary, expand this ([PSD.spectral_sum_eq]) as a mixture [rho =
    sum_i sp_i (row_i P)^t* *m (row_i P)] over the orthonormal rows of [P],
    and couple each term to itself via [SymAsym.diag_kron_ptraceR]/[_ptraceL]:
    [tau := sum_i sp_i *: ((row_i P *t* row_i P)^t* *m (row_i P *t*
    row_i P))] then has both marginals equal to [rho] and, by
    [SymAsym.diag_kron_Pasym0], satisfies [tau *m Pasym d = 0] outright (so
    in particular [Tr[tau P_asym(d)] = 0]) -- termwise, since each [row_i P
    *t* row_i P] is individually fixed by the flip [F_d], being built from
    two copies of the same vector. The eigenvalues [sp_i] are nonnegative
    because [rho] is PSD (via [PSD.psd_conj] applied to the unitary
    conjugation [P *m rho *m P^t* = diag_mx sp]), which is what makes [tau]
    itself PSD (hence a genuine coupling, together with its trace being [1]
    via [Tensor.ptraceR_trace]). *)
Theorem T_diag_zero (d : nat) (rho : 'M[C]_d) : is_density rho -> T rho rho = 0.
Proof.
move=> Hdens.
have [Hherm [Hpsd Htr1]] := Hdens.
have Hnorm : rho \is normalmx := hermitian_normalmx Hherm.
have HPunit : spectralmx rho \is unitarymx := spectral_unitarymx rho.
have HPinv : invmx (spectralmx rho) = (spectralmx rho)^t* := invmx_unitary HPunit.
have Hspec : rho = (spectralmx rho)^t* *m diag_mx (spectral_diag rho) *m spectralmx rho.
  by rewrite -HPinv; apply/orthomx_spectralP.
have HPP : spectralmx rho *m (spectralmx rho)^t* = 1%:M.
  by apply/eqP; move: HPunit; rewrite qualifE.
have HDeq : spectralmx rho *m rho *m (spectralmx rho)^t* = diag_mx (spectral_diag rho).
  rewrite {2}Hspec.
  rewrite mulmxA mulmxA.
  rewrite HPP mul1mx -mulmxA HPP mulmx1.
  by [].
have HDpsd : psdmx (diag_mx (spectral_diag rho)).
  by rewrite -HDeq; exact: psd_conj.
have Hspnn : forall i : 'I_d, (0 <= spectral_diag rho ord0 i)%R.
  move=> i.
  have H := mx_diag_ge0 i HDpsd.
  move: H.
  rewrite mxE.
  by rewrite eqxx mulr1n.
pose w := fun i : 'I_d => row i (spectralmx rho).
pose tau : 'M[C]_(d*d) := (\sum_(i < d) spectral_diag rho ord0 i *: ((w i *t* w i)^t* *m (w i *t* w i)))%R.
have Hwnorm : forall i, (w i *m (w i)^t*) ord0 ord0 = 1%R.
  move=> i; exact: row_unitary_norm1.
have HptR : ptraceR tau = rho.
  rewrite /tau ptraceR_sum.
  under eq_bigr => i _ do rewrite ptraceR_scale diag_kron_ptraceR //.
  by rewrite -spectral_sum_eq -Hspec.
have HptL : ptraceL tau = rho.
  rewrite /tau ptraceL_sum.
  under eq_bigr => i _ do rewrite ptraceL_scale diag_kron_ptraceL //.
  by rewrite -spectral_sum_eq -Hspec.
have HtauP0 : tau *m Pasym d = 0%R.
  rewrite /tau mulmx_suml.
  under eq_bigr => i _ do rewrite -scalemxAl diag_kron_Pasym0 scaler0.
  by rewrite big1.
have Hherm_tau : tau \is hermsymmx.
  rewrite /tau; apply: herm_sum => i.
  apply: herm_scale_real; first exact/geC0_conj/Hspnn.
  rewrite herm_eq trmxC_mul trmxCK.
  by [].
have Hpsd_tau : psdmx tau.
  rewrite /tau; apply: psd_sum => i.
  apply: psd_scale; first exact: Hspnn.
  exact: rv_outer_psd.
have Htr_tau : \tr tau = 1%R.
  by rewrite -ptraceR_trace HptR.
have Hdens_tau : is_density tau.
  by split; [exact: Hherm_tau | split; [exact: Hpsd_tau | exact: Htr_tau]].
have HRe0 : complex.Re (\tr (tau *m Pasym d)) = 0%R.
  by rewrite HtauP0 mxtrace0.
apply/eqP; rewrite eq_le; apply/andP; split; last exact: T_ge0.
rewrite /T; apply: ereal_inf_lbound.
exists tau; last by rewrite HRe0.
by split; [exact: Hdens_tau | split; [exact: HptR | exact: HptL]].
Qed.

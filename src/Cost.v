(** * A general cost operator, generalizing [P_asym(d)]

    Definition 1.1's cost [T] and Definition 4.1's stabilized cost [Ts] (see
    [QuantumOptimalTransport.v]) are built from one specific choice of "cost
    operator" on [ℂ^d ⊗ ℂ^d]: Müller-Hermès's [P_asym(d)], the projector onto
    the antisymmetric subspace. This file abstracts that choice into a *cost
    operator scheme* [W] -- a family of matrices [W d : 'M[C]_(d*d)], one per
    dimension, playing the role [Pasym] plays in [T] -- and defines the
    corresponding generalized costs [Tc W], [Tcs W]. [T]/[Ts] themselves are
    recovered as [Tc Pasym]/[Tcs Pasym]; see [QuantumOptimalTransport.v].

    Not every property [T]/[Ts] enjoy survives this generalization, since
    several of [SymAsym.v]'s facts about [Pasym] are genuinely specific to it
    being *the* projector built from the swap [flipmx d], not merely *some*
    PSD operator:

    - Symmetry ([Tc_sym], [Tcs_sym]) generalizes to any [W] that commutes
      with the flip at every dimension ([flip_comm]) -- [Pasym] and [Psym]
      both qualify, and so does any operator built as a polynomial in
      [flipmx d] (in particular [0] and [1%:M]).
    - Nonnegativity ([Tc_ge0], [Tcs_ge0]) generalizes to any [W] that is PSD
      at every dimension ([Wpsd]), full stop -- no relation to the flip is
      needed at all. The proof is not simply [SymAsym.Re_tr_Pasym_ge0]'s
      idempotency trick reused verbatim (that trick is special to
      projectors): the general statement instead diagonalizes the cost
      operator via the spectral theorem, exactly as
      [QuantumOptimalTransport.T_diag_zero]'s witness construction
      diagonalizes a density operator. See [PSD.psd_trace_mul_ge0].
    - Vanishing on the diagonal ([Tc_diag_zero], i.e. [Tc W rho rho = 0] for
      a density [rho]) generalizes to any [W] that kills every "diagonal"
      rank-1 coupling [(w *t* w)^t* *m (w *t* w)] ([W_diag_kill]) -- [Pasym]
      does, via [SymAsym.diag_kron_Pasym0], because [w *t* w] is manifestly
      flip-*symmetric* and [Pasym] is supported on the flip-*antisymmetric*
      subspace.
    - Attainment of the defining infimum by an explicit coupling
      ([Tc_attained]) generalizes to *any* fixed [W] whatsoever: the
      compactness of the coupling set ([QCouplings_compact]) and the
      continuity of the objective ([objective_continuous_W]) have nothing to
      do with [W]'s specific identity, only with it being one fixed matrix
      multiplied on the right.
    - The converse of [Tc_diag_zero], [Tc W rho sigma = 0 -> rho = sigma],
      does **not** generalize, and is deliberately *not* restated here.
      [QuantumOptimalTransport.coupling_Pasym_zero_eq]'s proof needs
      [Pasym] to be an idempotent projector (to turn [Tr[tau *m Pasym d] =
      0] into [Pasym d *m tau = 0], via [PSD.psd_quad_zero_mx]) *and* needs
      the resulting flip-fixed equation [flipmx d *m tau *m flipmx d = tau]
      to force [ptraceR tau = ptraceL tau] via [SymAsym.ptraceR_flip] -- a
      fact tied to what [flipmx] and the partial traces concretely *are*,
      not a formal consequence of any of the abstract hypotheses on [W]
      above. Taking [W := fun _ => 0] already shows the statement is false
      in general: it vacuously satisfies [flip_comm], [Wpsd] and
      [W_diag_kill], yet [Tc W rho sigma = 0] for *all* [rho], [sigma], not
      just equal ones. So this direction is kept where it belongs, in
      [QuantumOptimalTransport.v], proved only for [Pasym]. *)

From QOT Require Export Prelude.
From QOT Require Export Tensor.
From QOT Require Export QuantumStates.
From QOT Require Export PSD.
From QOT Require Export SymAsym.
From QOT Require Export Compactness.

(* [Compactness.v]'s own [Require Import] of these mathcomp-analysis
   libraries is not re-exported by a bare [Require Export Compactness] --
   see the compactness handoff doc's §4b gotcha on this. Redo them here,
   exactly as [QuantumOptimalTransport.v] does. *)
From mathcomp Require Import boolp classical_sets reals topology normedtype.
From mathcomp Require Import derive.
Import numFieldTopology.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** The couplings of [(ρ, σ)], and the generalized costs [Tc], [Tcs]

    [QCouplings] is unchanged from [QuantumOptimalTransport.v] (it does not
    mention a cost operator at all); [Tc]/[Tcs] are Definition 1.1/4.1 with
    [Pasym] replaced by an arbitrary cost operator scheme [W]. *)

Definition QCouplings (d : nat) (rho sigma : 'M[C]_d) : set 'M[C]_(d * d) :=
  [set tau | is_density tau /\ ptraceR tau = rho /\ ptraceL tau = sigma].

Local Open Scope ereal_scope.

Definition Tc (W : forall d, 'M[C]_(d * d)) (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set (complex.Re (\tr (tau *m W d)))%:E | tau in QCouplings rho sigma].

Definition Tcs (W : forall d, 'M[C]_(d * d)) (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set y | exists D (gamma : 'M[C]_D),
    is_density gamma /\ y = Tc W (rho *t* gamma) (sigma *t* gamma)].

(** ** Symmetry, under a flip-commuting cost operator scheme *)

(** [W] commutes with the flip at every dimension -- the hypothesis
    [Tc_sym]/[Tcs_sym] need. [Pasym] satisfies this via
    [SymAsym.F_comm_Pasym]; so does [Psym] (by an identical argument, since
    [Psym d = (2^-1) *: (1%:M + flipmx d)] just as [Pasym d] is built from
    [1%:M - flipmx d]), and so does any [W] with [W d] a polynomial in
    [flipmx d]. *)
Definition flip_comm (W : forall d, 'M[C]_(d * d)) : Prop :=
  forall d, flipmx d *m W d = W d *m flipmx d.

(** Generalizes [SymAsym.flip_trace_Pasym]: conjugating [tau] by the flip
    before pairing it with [W d] under the trace changes nothing, given
    [W]'s commutation with the flip. *)
Lemma flip_trace_W (W : forall d, 'M[C]_(d * d)) (Hcomm : flip_comm W)
    (d : nat) (tau : 'M[C]_(d * d)) :
  \tr ((flipmx d *m tau *m flipmx d) *m W d) = \tr (tau *m W d).
Proof.
rewrite -(flip_trace (tau *m W d)).
congr (\tr _).
by rewrite mulmxA -mulmxA (Hcomm d) mulmxA.
Qed.

(** Generalizes [QuantumOptimalTransport.QCouplings_flip_sub]: conjugation
    by the flip is a bijection between the couplings of [(ρ, σ)] and those
    of [(σ, ρ)] that leaves the (now generalized) objective unchanged. *)
Lemma QCouplings_flip_sub_W (W : forall d, 'M[C]_(d * d)) (Hcomm : flip_comm W)
    (d : nat) (rho sigma : 'M[C]_d) :
  [set (complex.Re (\tr (tau *m W d)))%:E | tau in QCouplings rho sigma] `<=`
  [set (complex.Re (\tr (tau *m W d)))%:E | tau in QCouplings sigma rho].
Proof.
move=> y [tau [dens [ptR ptL]] <-].
exists (flipmx d *m tau *m flipmx d).
  split; [exact: flip_is_density | split].
    by rewrite ptraceR_flip.
  by rewrite ptraceL_flip.
by rewrite (flip_trace_W Hcomm).
Qed.

(** Generalizes [QuantumOptimalTransport.T_sym]. *)
Theorem Tc_sym (W : forall d, 'M[C]_(d * d)) (Hcomm : flip_comm W)
    (d : nat) (rho sigma : 'M[C]_d) : Tc W rho sigma = Tc W sigma rho.
Proof.
rewrite /Tc; congr ereal_inf.
apply/seteqP; split.
- apply: (QCouplings_flip_sub_W Hcomm).
- apply: (QCouplings_flip_sub_W Hcomm).
Qed.

(** Lifts [Tc_sym] through the outer infimum defining [Tcs]: since each term
    [Tc W (ρ ⊗ γ) (σ ⊗ γ)] equals [Tc W (σ ⊗ γ) (ρ ⊗ γ)] pointwise (by
    [Tc_sym] at the dimension [d * D]), the two sets [Tcs] takes an infimum
    over coincide outright. *)
Theorem Tcs_sym (W : forall d, 'M[C]_(d * d)) (Hcomm : flip_comm W)
    (d : nat) (rho sigma : 'M[C]_d) : Tcs W rho sigma = Tcs W sigma rho.
Proof.
rewrite /Tcs; congr ereal_inf.
apply/seteqP; split => y [D [gamma [Hg ->]]].
- exists D, gamma; split=> //; exact: Tc_sym.
- exists D, gamma; split=> //.
  by rewrite [Tc W (sigma *t* gamma) (rho *t* gamma)]Tc_sym.
Qed.

(** ** Nonnegativity, under a PSD cost operator scheme *)

(** [W d] is PSD at every dimension -- the hypothesis [Tc_ge0]/[Tcs_ge0]
    need. Unlike [flip_comm] above, this has nothing to do with the flip:
    [Pasym] and [Psym] both qualify (via [SymAsym.Pasym_psd] and an
    analogous argument for [Psym]), but so does any PSD operator at all,
    flip-related or not. *)
Definition Wpsd (W : forall d, 'M[C]_(d * d)) : Prop := forall d, psdmx (W d).

(** Generalizes [SymAsym.Re_tr_Pasym_ge0]: every term
    [Tr[tau *m W d]] of the infimum defining [Tc] is nonnegative, since
    [tau] and [W d] are both PSD ([PSD.Re_psd_trace_mul_ge0]). *)
Theorem Tc_ge0 (W : forall d, 'M[C]_(d * d)) (HWpsd : Wpsd W)
    (d : nat) (rho sigma : 'M[C]_d) : (0 : \bar R) <= Tc W rho sigma.
Proof.
rewrite /Tc; apply/ereal_infP => y [tau Htau <-].
case: Htau => [[tau_herm [tau_psd _]] _].
rewrite lee_fin; apply: Re_psd_trace_mul_ge0 => //.
Qed.

(** Lifts [Tc_ge0] through the outer infimum defining [Tcs]: every term is
    itself [>= 0]. *)
Theorem Tcs_ge0 (W : forall d, 'M[C]_(d * d)) (HWpsd : Wpsd W)
    (d : nat) (rho sigma : 'M[C]_d) : (0 : \bar R) <= Tcs W rho sigma.
Proof.
rewrite /Tcs; apply/ereal_infP => y [D [gamma [Hg ->]]].
exact: Tc_ge0.
Qed.

(** ** Vanishing on the diagonal, under a diagonal-killing cost operator
    scheme *)

Local Open Scope ring_scope.

(** [W] kills every "diagonal" rank-1 coupling [(w *t* w)^t* *m (w *t* w)]
    at every dimension -- the hypothesis [Tc_diag_zero] needs, generalizing
    [SymAsym.diag_kron_Pasym0]. *)
Definition W_diag_kill (W : forall d, 'M[C]_(d * d)) : Prop :=
  forall d (w : 'rV[C]_d), (w *t* w)^t* *m (w *t* w) *m W d = 0.

Local Open Scope ereal_scope.

(** Generalizes [QuantumOptimalTransport.T_diag_zero]: [Tc W] vanishes
    between a density operator and itself. The witness construction --
    diagonalize [rho] via the spectral theorem and couple each eigenvector
    to itself -- is unchanged from [T_diag_zero]; only the final step
    (that the witness has zero cost) now invokes [HWdiag] instead of the
    Pasym-specific [diag_kron_Pasym0]. *)
Theorem Tc_diag_zero (W : forall d, 'M[C]_(d * d)) (HWpsd : Wpsd W)
    (HWdiag : W_diag_kill W) (d : nat) (rho : 'M[C]_d) :
  is_density rho -> Tc W rho rho = 0.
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
have HtauW0 : tau *m W d = 0%R.
  rewrite /tau mulmx_suml.
  under eq_bigr => i _ do rewrite -scalemxAl (HWdiag d (w i)) scaler0.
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
have HRe0 : complex.Re (\tr (tau *m W d)) = 0%R.
  by rewrite HtauW0 mxtrace0.
apply/eqP; rewrite eq_le; apply/andP; split; last exact: Tc_ge0.
rewrite /Tc; apply: ereal_inf_lbound.
exists tau; last by rewrite HRe0.
by split; [exact: Hdens_tau | split; [exact: HptR | exact: HptL]].
Qed.

(** ** Attainment, for any fixed cost operator scheme

    Unlike [Tc_sym]/[Tc_ge0]/[Tc_diag_zero] above, this direction needs no
    hypothesis on [W] at all: the couplings of [(ρ, σ)] form a compact set
    regardless of the cost ([QCouplings_closed]/[QCouplings_bounded]/
    [QCouplings_compact], verbatim from
    [QuantumOptimalTransport.v], since [QCouplings] does not mention [W]),
    and [tau |-> Tr[tau *m W d]] is continuous for *any* fixed matrix [W d]
    ([objective_continuous_W], [QuantumOptimalTransport.objective_continuous]
    generalized). The Extreme Value Theorem then attains the infimum,
    provided only that some coupling exists to begin with. *)

Local Open Scope ring_scope.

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

Lemma objective_continuous_W (W : forall d, 'M[C]_(d * d)) (d : nat) :
  continuous (fun tau : 'M[C^o]_(d*d) => complex.Re (\tr (tau *m W d)) : R^o).
Proof.
move=> tau0.
apply: (continuous_comp
    (f := fun tau : 'M[C^o]_(d*d) => tau *m W d : 'M[C^o]_(d*d))
    (g := fun M : 'M[C^o]_(d*d) => complex.Re (\tr M) : R^o)).
  exact: mulmx_continuous_right.
apply: (continuous_comp
    (f := fun M : 'M[C^o]_(d*d) => \tr M : C^o)
    (g := fun z : C^o => complex.Re (z:C) : R^o)).
  exact: mxtrace_continuous.
exact: Re_continuous.
Qed.

(** [Tc W rho sigma]'s defining infimum, for *any* fixed cost operator [W d],
    is attained by an explicit coupling -- provided one exists at all.
    Generalizes the attainment half of
    [QuantumOptimalTransport.T_zero_eq]'s proof (there specialized to the
    case [Tc Pasym rho sigma = 0], which is exactly what supplies
    nonemptiness there via [ereal_inf0]). *)
Theorem Tc_attained (W : forall d, 'M[C]_(d * d)) (d : nat) (rho sigma : 'M[C]_d) :
  QCouplings rho sigma !=set0 ->
  exists2 tau0, tau0 \in QCouplings rho sigma &
    Tc W rho sigma = (complex.Re (\tr (tau0 *m W d)))%:E.
Proof.
move=> Hne.
have Hcompact : compact (QCouplings rho sigma : set 'M[C^o]_(d * d)).
  exact: QCouplings_compact.
have Hcont : {within (QCouplings rho sigma : set 'M[C^o]_(d*d)),
    continuous (fun tau => complex.Re (\tr (tau *m W d)) : R^o)}.
  apply: continuous_subspaceT; exact: objective_continuous_W.
have Hne' : (QCouplings rho sigma : set 'M[C^o]_(d*d)) !=set0 := Hne.
have [tau0 Htau0in Htau0min] := compact_EVT_min Hne' Hcompact Hcont.
exists tau0; first exact: Htau0in.
move: Htau0in; rewrite inE => Htau0in.
apply/eqP; rewrite eq_le; apply/andP; split.
- rewrite /Tc; apply: ereal_inf_lbound.
  by exists tau0.
- rewrite /Tc; apply/ereal_infP => y [t Ht <-].
  rewrite lee_fin; apply: Htau0min; by rewrite inE.
Qed.

(** ** Unitary invariance, under a cost operator scheme invariant under
    [U *t* U] conjugation

    The no-go theorem's argument for the invalidity of a quantum
    Kantorovich-Rubinstein equality (see the "quantum earth mover's
    distance" paper, docs/papers) turns on exactly this fact: applying the
    same unitary [U] to both states being compared leaves the transport
    cost unchanged, since the cost operator [O] itself is invariant under
    conjugation by [U ⊗ U]. Generalizes to any cost operator scheme
    satisfying that same invariance. *)

Local Open Scope ring_scope.

(** [W] is invariant under conjugation by [U *t* U] at every dimension, for
    every unitary [U] -- the hypothesis [Tc_unitary_inv] needs. [Pasym]
    satisfies this via [SymAsym.Pasym_kron_unitary_inv]: unfolding [Pasym
    d] into [1%:M] and [flipmx d], the identity is trivially invariant
    (conjugation by any unitary fixes it) and the flip is invariant because
    it commutes with [U *t* U] ([SymAsym.flip_kron_swap], specialized to
    two copies of the same matrix). *)
Definition unitary_inv (W : forall d, 'M[C]_(d * d)) : Prop :=
  forall d (U : 'M[C]_d), U \is unitarymx -> (U *t* U)^t* *m W d *m (U *t* U) = W d.

(** Conjugating the coupling [tau] by [U *t* U] before pairing it with [W
    d] under the trace changes nothing, given [W]'s invariance under [U *t*
    U] conjugation. Generalizes [flip_trace_W] from conjugation by the
    (involutive) flip to conjugation by an arbitrary unitary applied to
    both tensor factors. *)
Lemma unitary_trace_W (W : forall d, 'M[C]_(d * d)) (Hinv : unitary_inv W)
    (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx) (tau : 'M[C]_(d * d)) :
  \tr (((U *t* U) *m tau *m (U *t* U)^t*) *m W d) = \tr (tau *m W d).
Proof.
have Hinv_d := Hinv d U HU.
rewrite -mulmxA.
rewrite -mulmxA mxtrace_mulC.
congr (\tr _).
rewrite -mulmxA.
by rewrite Hinv_d.
Qed.

(** Conjugation by [U *t* U] preserves being a density operator, for [U]
    unitary. Generalizes [SymAsym.flip_is_density] from the flip to an
    arbitrary unitary applied to both tensor factors. *)
Lemma kron_unitary_is_density (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx) (tau : 'M[C]_(d * d)) :
  is_density tau -> is_density ((U *t* U) *m tau *m (U *t* U)^t*).
Proof.
move=> [Hh [Hp Ht]]; split; [|split].
- exact: sesq_herm.
- exact: psd_conj.
- have -> : \tr (U *t* U *m tau *m (U *t* U)^t*) = \tr tau.
    by apply: unitary_conj_trace; exact: kron_unitary.
  by rewrite Ht.
Qed.

Local Open Scope ereal_scope.

(** Generalizes [QCouplings_flip_sub_W]: conjugation by [U *t* U] is a
    bijection between the couplings of [(rho, sigma)] and those of the pair
    obtained by conjugating each of [rho], [sigma] by [U], that leaves the
    (generalized) objective unchanged -- using
    [Tensor.ptraceR_kron_unitary]/[Tensor.ptraceL_kron_unitary] in place of
    [ptraceR_flip]/[ptraceL_flip] to track the marginals, and
    [unitary_trace_W] in place of [flip_trace_W] for the objective. *)
Lemma QCouplings_unitary_sub_W (W : forall d, 'M[C]_(d * d)) (Hinv : unitary_inv W)
    (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx) (rho sigma : 'M[C]_d) :
  [set (complex.Re (\tr (tau *m W d)))%:E | tau in QCouplings rho sigma] `<=`
  [set (complex.Re (\tr (tau *m W d)))%:E | tau in QCouplings (U *m rho *m U^t*) (U *m sigma *m U^t*)].
Proof.
move=> y [tau [dens [ptR ptL]] <-].
exists ((U *t* U) *m tau *m (U *t* U)^t*).
  split; [exact: (kron_unitary_is_density HU) | split].
    by rewrite ptraceR_kron_unitary // ptR.
  by rewrite ptraceL_kron_unitary // ptL.
congr (_ %:E).
by rewrite (unitary_trace_W Hinv HU).
Qed.

Local Open Scope ring_scope.

(** The conjugate transpose of a unitary matrix is itself unitary --
    needed to run [QCouplings_unitary_sub_W] "backwards" (with [U^t*] in
    place of [U]) in [Tc_unitary_inv], recovering the original couplings
    from the [U]-conjugated ones. *)
Lemma trmxC_unitary (d : nat) (U : 'M[C]_d) : U \is unitarymx -> U^t* \is unitarymx.
Proof.
move=> HU.
apply/unitarymxP.
rewrite trmxCK.
exact: unitary_trmxCV HU.
Qed.

Local Open Scope ereal_scope.

(** Generalizes [QuantumOptimalTransport.T_unitary_inv]: [Tc W] is
    unchanged by applying the same unitary [U] to both states, for any cost
    operator scheme [W] invariant under [U *t* U] conjugation. The two
    inclusions of [QCouplings_unitary_sub_W] -- one with [U], one with
    [U^t*] -- give the two directions, exactly as [Tc_sym] runs
    [QCouplings_flip_sub_W] in both directions using that the flip is its
    own inverse; here [U^t*] plays that role of "the inverse
    transformation" instead. *)
Theorem Tc_unitary_inv (W : forall d, 'M[C]_(d * d)) (Hinv : unitary_inv W)
    (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx) (rho sigma : 'M[C]_d) :
  Tc W rho sigma = Tc W (U *m rho *m U^t*) (U *m sigma *m U^t*).
Proof.
rewrite /Tc; congr ereal_inf.
apply/seteqP; split.
- exact: (QCouplings_unitary_sub_W Hinv HU).
- have HUt := trmxC_unitary HU.
  have Hsub := @QCouplings_unitary_sub_W W Hinv d (U^t*) HUt
                 (U *m rho *m U^t*) (U *m sigma *m U^t*).
  have Erho : U^t* *m (U *m rho *m U^t*) *m (U^t*)^t* = rho.
    rewrite trmxCK.
    rewrite -[U^t* *m (U *m rho *m U^t*) *m U]mulmxA.
    rewrite -[U *m rho *m U^t* *m U]mulmxA (unitary_trmxCV HU) mulmx1.
    by rewrite mulmxA (unitary_trmxCV HU) mul1mx.
  have Esigma : U^t* *m (U *m sigma *m U^t*) *m (U^t*)^t* = sigma.
    rewrite trmxCK.
    rewrite -[U^t* *m (U *m sigma *m U^t*) *m U]mulmxA.
    rewrite -[U *m sigma *m U^t* *m U]mulmxA (unitary_trmxCV HU) mulmx1.
    by rewrite mulmxA (unitary_trmxCV HU) mul1mx.
  rewrite Erho Esigma in Hsub.
  exact: Hsub.
Qed.

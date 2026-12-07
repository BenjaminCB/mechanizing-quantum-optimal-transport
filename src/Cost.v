(** * A general cost operator, generalizing [P_asym(d)]

    Definition 1.1's cost [T] and Definition 4.1's stabilized cost [Ts] (see
    [QuantumOptimalTransport.v]) are built from one specific choice of "cost
    operator" on [ℂ^d ⊗ ℂ^d]: Müller-Hermès's [P_asym(d)], the projector onto
    the antisymmetric subspace. This file abstracts that choice into a *cost
    operator scheme* [W] -- a family of matrices [W d : 'M[C]_(d*d)], one per
    dimension, playing the role [Pasym] plays in [T] -- and defines the
    corresponding generalized costs [Tc W], [Tcs W]. [T]/[Ts] themselves are
    recovered as [Tc Pasym_scheme]/[Tcs Pasym_scheme]; see
    [QuantumOptimalTransport.v].

    Not every property [T]/[Ts] enjoy survives this generalization, since
    several of [SymAsym.v]'s facts about [Pasym] are genuinely specific to it
    being *the* projector built from the swap [flipmx d], not merely *some*
    PSD operator.

    A cost operator scheme ([CostScheme]) is bundled with the proof that
    [W d] is Hermitian at every dimension, as the cost operator is in the
    papers, and [Tc]'s definition uses that proof: the cost of a coupling
    is a real number carried together with the proof that it equals the
    trace [Tr[tau W]] ([real_cost]). Beyond Hermiticity:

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

(** ** The couplings of [(ρ, σ)]

    [QCouplings] is unchanged from [QuantumOptimalTransport.v] (it does not
    mention a cost operator at all); [Tc]/[Tcs] are Definition 1.1/4.1 with
    [Pasym] replaced by an arbitrary Hermitian cost operator scheme [W],
    defined further below. *)

Definition QCouplings (d : nat) (rho sigma : 'M[C]_d) : set 'M[C]_(d * d) :=
  [set tau | is_density tau /\ ptraceR tau = rho /\ ptraceL tau = sigma].

(** ** The trace of a product of Hermitian matrices is real *)

(** [W d] is Hermitian at every dimension -- the setting of the papers.
    [Pasym] satisfies it via [SymAsym.Pasym_herm]. *)
Definition Wherm (W : forall d, 'M[C]_(d * d)) : Prop :=
  forall d, W d \is hermsymmx.

(** The trace of the conjugate transpose is the conjugate of the trace. *)
Lemma mxtrace_trmxC (n : nat) (M : 'M[C]_n) : \tr (M^t*) = conjC (\tr M).
Proof. by rewrite /mxtrace rmorph_sum; apply: eq_bigr => i _; rewrite !mxE. Qed.

(** A complex number equal to its own conjugate is the embedding of its
    real part. *)
Lemma Re_real_id (z : C) : conjC z = z -> (complex.Re z)%:C = z.
Proof. by move=> Hz; apply: RRe_real; rewrite CrealE Hz. Qed.

(** The trace of a product of two Hermitian matrices is real:
    [conj Tr[AB] = Tr[(AB)^*] = Tr[B^* A^*] = Tr[BA] = Tr[AB]]. *)
Lemma tr_mul_herm_real (n : nat) (A B : 'M[C]_n) :
  A \is hermsymmx -> B \is hermsymmx ->
  (complex.Re (\tr (A *m B)))%:C = \tr (A *m B).
Proof.
rewrite !herm_eq => /eqP HA /eqP HB; apply: Re_real_id.
by rewrite -mxtrace_trmxC trmxC_mul -HA -HB mxtrace_mulC.
Qed.

(** [complex.Re] changes nothing in [Tc]'s objective: for a Hermitian cost
    operator scheme and a Hermitian [tau] (in particular any coupling), the
    real part of [Tr[tau W]], embedded back into [C], is [Tr[tau W]]
    itself. *)
Lemma Re_cost_lossless (W : forall d, 'M[C]_(d * d)) (HWherm : Wherm W)
    (d : nat) (tau : 'M[C]_(d * d)) :
  tau \is hermsymmx -> (complex.Re (\tr (tau *m W d)))%:C = \tr (tau *m W d).
Proof. by move=> Htau; exact: tr_mul_herm_real Htau (HWherm d). Qed.

(** ** Cost operator schemes, and the generalized costs [Tc], [Tcs] *)

(** A cost operator scheme: a family of matrices [W d], one per dimension,
    bundled with the proof that each is Hermitian, as the cost operator is
    in the papers. Building an instance therefore requires proving [W]
    Hermitian; [Tc] below needs that proof to be well defined. The
    coercion lets a scheme [W] be applied directly, as [W d]. *)
Record CostScheme := {
  cost_op :> forall d, 'M[C]_(d * d);
  cost_herm : Wherm cost_op }.

(** [P_asym] as a cost operator scheme. *)
Canonical Pasym_scheme : CostScheme :=
  {| cost_op := Pasym; cost_herm := fun d => Pasym_herm d |}.

(** The couplings of [(ρ, σ)] as a type: a matrix packed with the proof
    that it is a coupling. *)
Definition Coupling (d : nat) (rho sigma : 'M[C]_d) :=
  {tau : 'M[C]_(d * d) | QCouplings rho sigma tau}.

(** A coupling is Hermitian, being a density operator. *)
Definition coupling_herm (d : nat) (rho sigma : 'M[C]_d) (t : Coupling rho sigma) :
  sval t \is hermsymmx :=
  proj1 (proj1 (proj2_sig t)).

(** The cost [Tr[tau W]] of a Hermitian [tau] as a real number, together
    with the proof that it *is* [Tr[tau W]]: its type says that embedding
    it back into [C] gives the trace exactly. The value is computed as the
    real part, and [Re_cost_lossless] supplies the proof that taking the
    real part discarded nothing. *)
Definition real_cost (W : CostScheme) (d : nat) (tau : 'M[C]_(d * d))
    (Htau : tau \is hermsymmx) : {x : R | x%:C = \tr (tau *m W d)} :=
  exist _ (complex.Re (\tr (tau *m W d))) (Re_cost_lossless (cost_herm W) Htau).

Local Open Scope ereal_scope.

(** Definition 1.1, generalized to a cost operator scheme [W]: the
    infimum, over all couplings [t] of [(ρ, σ)], of the real number
    [real_cost W t], which by its type equals [Tr[t W]].

    Why a real number has to be produced at all: [ereal_inf] takes values
    in [\bar R] ([C] is only partially ordered, so it has no infimum), while
    [\tr (tau *m W d)] has type [C], and in Coq a proof that a term is real
    cannot change its type. In the papers the trace is real because [W] and
    every coupling are Hermitian. Here that argument is part of the
    definition: [real_cost] can only be applied to a Hermitian [tau] and a
    scheme [W] carrying its Hermitian proof, and returns the real number
    together with the proof that it equals the trace. [TcE] below restates
    [Tc] with the bare real part, for use in proofs. *)
Definition Tc (W : CostScheme) (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set (sval (real_cost W (coupling_herm t)))%:E
            | t in [set: Coupling rho sigma]].

Definition Tcs (W : CostScheme) (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set y | exists D (gamma : 'M[C]_D),
    is_density gamma /\ y = Tc W (rho *t* gamma) (sigma *t* gamma)].

(** [Tc] as an infimum over the coupling set itself, with the value read
    off by [complex.Re]: the form most proofs below work with. *)
Lemma TcE (W : CostScheme) (d : nat) (rho sigma : 'M[C]_d) :
  Tc W rho sigma =
  ereal_inf [set (complex.Re (\tr (tau *m W d)))%:E | tau in QCouplings rho sigma].
Proof.
rewrite /Tc; congr ereal_inf; apply/seteqP; split=> y.
- by move=> [t _ <-]; exists (sval t); [exact: (proj2_sig t) | by []].
- by move=> [tau Htau <-]; exists (exist _ tau Htau).
Qed.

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
Theorem Tc_sym (W : CostScheme) (Hcomm : flip_comm W)
    (d : nat) (rho sigma : 'M[C]_d) : Tc W rho sigma = Tc W sigma rho.
Proof.
rewrite !TcE; congr ereal_inf.
apply/seteqP; split.
- apply: (QCouplings_flip_sub_W Hcomm).
- apply: (QCouplings_flip_sub_W Hcomm).
Qed.

(** Lifts [Tc_sym] through the outer infimum defining [Tcs]: since each term
    [Tc W (ρ ⊗ γ) (σ ⊗ γ)] equals [Tc W (σ ⊗ γ) (ρ ⊗ γ)] pointwise (by
    [Tc_sym] at the dimension [d * D]), the two sets [Tcs] takes an infimum
    over coincide outright. *)
Theorem Tcs_sym (W : CostScheme) (Hcomm : flip_comm W)
    (d : nat) (rho sigma : 'M[C]_d) : Tcs W rho sigma = Tcs W sigma rho.
Proof.
rewrite /Tcs; congr ereal_inf.
apply/seteqP; split => y [D [gamma [Hg ->]]].
- exists D, gamma; split=> //; exact: (Tc_sym Hcomm).
- exists D, gamma; split=> //.
  by rewrite [Tc W (sigma *t* gamma) (rho *t* gamma)](Tc_sym Hcomm).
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
Theorem Tc_ge0 (W : CostScheme) (HWpsd : Wpsd W)
    (d : nat) (rho sigma : 'M[C]_d) : (0 : \bar R) <= Tc W rho sigma.
Proof.
rewrite !TcE; apply/ereal_infP => y [tau Htau <-].
case: Htau => [[tau_herm [tau_psd _]] _].
rewrite lee_fin -ler0c (Re_cost_lossless (cost_herm W) tau_herm).
exact: psd_trace_mul_ge0.
Qed.

(** Lifts [Tc_ge0] through the outer infimum defining [Tcs]: every term is
    itself [>= 0]. *)
Theorem Tcs_ge0 (W : CostScheme) (HWpsd : Wpsd W)
    (d : nat) (rho sigma : 'M[C]_d) : (0 : \bar R) <= Tcs W rho sigma.
Proof.
rewrite /Tcs; apply/ereal_infP => y [D [gamma [Hg ->]]].
exact: (Tc_ge0 HWpsd).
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
Theorem Tc_diag_zero (W : CostScheme) (HWpsd : Wpsd W)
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
  apply: complexI.
  by rewrite (Re_cost_lossless (cost_herm W) Hherm_tau) HtauW0 mxtrace0.
apply/eqP; rewrite eq_le; apply/andP; split; last exact: (Tc_ge0 HWpsd).
rewrite !TcE; apply: ereal_inf_lbound.
exists tau; last by rewrite HRe0.
by split; [exact: Hdens_tau | split; [exact: HptR | exact: HptL]].
Qed.

(** ** Attainment, for any fixed cost operator scheme

    Unlike [Tc_sym]/[Tc_ge0]/[Tc_diag_zero] above, this direction needs no
    hypothesis on [W] beyond being a cost operator scheme: the couplings of
    [(ρ, σ)] form a compact set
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
Theorem Tc_attained (W : CostScheme) (d : nat) (rho sigma : 'M[C]_d) :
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
- rewrite !TcE; apply: ereal_inf_lbound.
  by exists tau0.
- rewrite !TcE; apply/ereal_infP => y [t Ht <-].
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
Theorem Tc_unitary_inv (W : CostScheme) (Hinv : unitary_inv W)
    (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx) (rho sigma : 'M[C]_d) :
  Tc W rho sigma = Tc W (U *m rho *m U^t*) (U *m sigma *m U^t*).
Proof.
rewrite !TcE; congr ereal_inf.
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

(** ** Joint convexity, for any fixed cost operator scheme

    Sam Cole, Michał Eckstein, Shmuel Friedland, Karol Życzkowski, "On
    Quantum Optimal Transport" (Math. Phys. Anal. Geom. 26:14, 2023;
    arXiv:2102.03086; PDF in docs/papers), Proposition 2.2: for a fixed cost
    operator [C], the map [(ρ_A, ρ_B) |-> T_C(ρ_A, ρ_B)] is jointly convex --
    stated there for a two-term combination [a ρ_A + (1-a) σ_A],
    [a ρ_B + (1-a) σ_B], [0 < a < 1]. The proof: given optimal couplings
    [ρ_AB] of [(ρ_A, ρ_B)] and [σ_AB] of [(σ_A, σ_B)], the combination
    [τ_AB := a ρ_AB + (1-a) σ_AB] is itself a coupling of the combined
    marginals, with objective value exactly the same convex combination
    [a Tr[Cρ_AB] + (1-a) Tr[Cσ_AB]] -- both facts because [Tr B(·)],
    [Tr A(·)], and [τ |-> Tr[Cτ]] are all *linear*, so a convex combination
    of couplings is again a coupling of the convex combination of the
    marginals, with the objective value forced along for the ride. The
    minimal characterization of [T_C] (here, [ereal_inf_lbound]) then turns
    that witnessed value into the convexity inequality.

    Unlike [Pasym]-specific results elsewhere in this file, this needs no
    hypothesis on [W] beyond being a cost operator scheme (its Hermiticity
    is used, via [Re_cost_lossless], to compute the combined objective in
    [C] rather than through [complex.Re]) -- like [Tc_attained], it is a
    fact about the
    linear structure of [QCouplings] and the objective, not about [W]'s
    identity. It is proved here directly for an *n*-ary convex combination
    over an arbitrary finite index [k] (Cole's two-term statement is the
    case [k := 2]), since that is the form [Tc_mixed_unitary_monotone]
    below actually needs, and the proof is no harder than the two-term
    case: [PSD.psd_sum]/[PSD.herm_sum] and [Tensor.ptraceR_sum]/
    [Tensor.ptraceL_sum] already give the closure properties for an
    arbitrary finite sum, not just a pair.

    The weights [p i] are taken in [C] (as e.g. [PSD.spectral_diag] values
    already are elsewhere in this development), constrained to be
    nonnegative in the (real-compatible) order on [C] -- which, by
    [PSD.geC0_conj], already forces each [p i] to be real. *)

Local Open Scope ring_scope.

(** [complex.Re] distributes over a finite sum -- immediate from [complex.Re]
    being a componentwise projection of [+] on [R[i]]. *)
Lemma Re_sum (k : nat) (F : 'I_k -> C) :
  complex.Re (\sum_i F i) = (\sum_i complex.Re (F i))%R.
Proof.
elim/big_rec2: _ => [|i x y _ <-] //=.
by case: (F i) => rx ix; case: y => ry iy.
Qed.

(** If [c] is real (in the sense [conjC c = c]), multiplying by it commutes
    with taking the real part: [Re (c * z) = Re c * Re z]. Used to turn a
    weighted sum of complex trace values, weighted by nonnegative (hence
    real) [p i], into a weighted sum of their real parts. *)
Lemma Re_mul_realL (c z : C) :
  conjC c = c -> complex.Re (c * z) = (complex.Re c * complex.Re z)%R.
Proof.
case: c => rc ic; case: z => rz iz /=.
move=> Heq.
have Hic0 : ic = 0%R.
  move: Heq => /=.
  case=> Hic0.
  move: Hic0 => /eqP.
  rewrite eq_sym -subr_eq0 opprK -mulr2n mulrn_eq0 orbC /=.
  by case/orP=> [/eqP //|].
by rewrite Hic0 mul0r subr0.
Qed.

(** [\tr] distributes over a finite sum of matrices -- the [mxtrace]
    analogue of [Re_sum], by the same additive-morphism argument
    ([mxtraceD]/[mxtrace0] in place of complex addition). *)
Lemma mxtrace_sum (n k : nat) (F : 'I_k -> 'M[C]_n) :
  \tr (\sum_i F i) = (\sum_i \tr (F i))%R.
Proof.
elim/big_rec2: _ => [|i x y _ <-].
  by rewrite mxtrace0.
by rewrite mxtraceD.
Qed.

Local Open Scope ereal_scope.

(** The core of joint convexity: given *any* witnessing couplings [tau i]
    (not necessarily optimal) of each [(rho i, sigma i)], their
    [p]-weighted combination witnesses that [Tc W] at the [p]-weighted
    combination of marginals is at most the [p]-weighted combination of the
    [tau i]'s own objective values -- Cole Proposition 2.2's argument,
    generalized from a pair to an arbitrary finite family and stripped of
    the optimality assumption on the [tau i] (optimality is exactly what
    turns this into an inequality against [Tc W (rho i) (sigma i)] itself;
    see [Tc_convex] below). *)
Theorem Tc_convex_witness (W : CostScheme) (d k : nat)
    (p : 'I_k -> C) (Hp0 : forall i, (0 <= p i)%R) (Hp1 : (\sum_i p i = 1)%R)
    (rho sigma : 'I_k -> 'M[C]_d) (tau : 'I_k -> 'M[C]_(d * d))
    (Htau : forall i, tau i \in QCouplings (rho i) (sigma i)) :
  Tc W (\sum_i p i *: rho i) (\sum_i p i *: sigma i) <=
    (\sum_i complex.Re (p i) * complex.Re (\tr (tau i *m W d)))%:E.
Proof.
pose combined := (\sum_i p i *: tau i)%R.
have Htau' : forall i, is_density (tau i) /\ ptraceR (tau i) = rho i /\ ptraceL (tau i) = sigma i.
  move=> i; move: (Htau i); by rewrite inE.
have Hherm : combined \is hermsymmx.
  apply: herm_sum => i; apply: herm_scale_real; first exact/geC0_conj/Hp0.
  by case: (Htau' i) => [[]].
have Hpsd : psdmx combined.
  apply: psd_sum => i; apply: psd_scale; first exact: Hp0.
  by case: (Htau' i) => [[_ []]].
have Htr : \tr combined = 1%R.
  rewrite /combined mxtrace_sum.
  under eq_bigr => i _ do rewrite mxtraceZ.
  have -> : (\sum_i p i * \tr (tau i))%R = (\sum_i p i * 1)%R.
    apply: eq_bigr => i _; congr (p i * _)%R.
    by case: (Htau' i) => [[_ [_ ->]]].
  have -> : (\sum_i p i * 1)%R = (\sum_i p i)%R.
    by apply: eq_bigr => i _; rewrite mulr1.
  exact: Hp1.
have Hdens : is_density combined.
  by split; [exact: Hherm | split; [exact: Hpsd | exact: Htr]].
have HptR : ptraceR combined = (\sum_i p i *: rho i)%R.
  rewrite /combined ptraceR_sum.
  apply: eq_bigr => i _; rewrite ptraceR_scale.
  by case: (Htau' i) => [_ [-> _]].
have HptL : ptraceL combined = (\sum_i p i *: sigma i)%R.
  rewrite /combined ptraceL_sum.
  apply: eq_bigr => i _; rewrite ptraceL_scale.
  by case: (Htau' i) => [_ [_ ->]].
have Hmem : combined \in QCouplings (\sum_i p i *: rho i)%R (\sum_i p i *: sigma i)%R.
  by rewrite inE; split; [exact: Hdens | split].
have Hobj : \tr (combined *m W d) = (\sum_i p i * \tr (tau i *m W d))%R.
  rewrite /combined mulmx_suml mxtrace_sum.
  apply: eq_bigr => i _.
  by rewrite -scalemxAl mxtraceZ.
rewrite !TcE; apply: ereal_inf_lbound.
exists combined.
  by move: Hmem; rewrite inE.
congr (_%:E).
apply: complexI.
rewrite (Re_cost_lossless (cost_herm W) Hherm) Hobj rmorph_sum.
apply: eq_bigr => i _.
have Htau_herm : tau i \is hermsymmx by case: (Htau' i) => [[]].
rewrite rmorphM -{1}(Re_real_id (geC0_conj (Hp0 i))) -{1}(Re_cost_lossless (cost_herm W) Htau_herm).
by [].
Qed.

(** Joint convexity proper (Cole Proposition 2.2, generalized to an
    [k]-ary convex combination): specializing [Tc_convex_witness] to
    couplings [tau i] attaining [Tc W (rho i) (sigma i)] exactly
    ([Tc_attained]) turns the bound against the [tau i]'s objective values
    into a bound against [Tc W (rho i) (sigma i)] itself. Needs, for each
    [i], that [QCouplings (rho i) (sigma i)] is nonempty -- [Tc_attained]'s
    own hypothesis -- since [Tc W] of an empty coupling set is [+oo] by
    convention, at which point no finite witness of the kind
    [Tc_convex_witness] builds exists. *)
Theorem Tc_convex (W : CostScheme) (d k : nat)
    (p : 'I_k -> C) (Hp0 : forall i, (0 <= p i)%R) (Hp1 : (\sum_i p i = 1)%R)
    (rho sigma : 'I_k -> 'M[C]_d)
    (Hne : forall i, QCouplings (rho i) (sigma i) !=set0) :
  Tc W (\sum_i p i *: rho i) (\sum_i p i *: sigma i) <=
    \sum_i (complex.Re (p i))%:E * Tc W (rho i) (sigma i).
Proof.
pose tau := fun i => projT1 (cid2 (Tc_attained W (Hne i))).
have Htau : forall i, tau i \in QCouplings (rho i) (sigma i).
  move=> i; rewrite /tau; by case: (cid2 (Tc_attained W (Hne i))).
have HtauE : forall i, Tc W (rho i) (sigma i) = (complex.Re (\tr (tau i *m W d)))%:E.
  move=> i; rewrite /tau; by case: (cid2 (Tc_attained W (Hne i))).
have -> : \sum_i (complex.Re (p i))%:E * Tc W (rho i) (sigma i) =
    (\sum_i complex.Re (p i) * complex.Re (\tr (tau i *m W d)))%:E.
  rewrite -sumEFin.
  apply: eq_bigr => i _.
  by rewrite HtauE EFinM.
exact: (Tc_convex_witness W Hp0 Hp1 Htau).
Qed.

(** ** Monotonicity under mixed unitary channels

    A *mixed unitary channel* is a channel of the form
    [Φ(ρ) = Σ_i p_i U_i ρ U_i^†] for a probability distribution [(p_i)] and
    unitaries [(U_i)] -- a convex combination of unitary conjugations.
    [Tc W] is monotone under any such channel, for any cost operator scheme
    [W] invariant under [U *t* U] conjugation ([unitary_inv], the same
    hypothesis [Tc_unitary_inv] needs): applying [Φ] to both [ρ] and [σ]
    can only decrease the cost between them.

    This is exactly the two facts proved above, composed the way the
    informal argument goes: since each branch [(U_i ρ U_i^†, U_i σ U_i^†)]
    has *the same* [Tc W] value as [(ρ, σ)] itself ([Tc_unitary_inv]),
    joint convexity ([Tc_convex]) bounds [Tc W] at the [p]-weighted mixture
    of the branches by the [p]-weighted mixture of their (identical)
    values, i.e. by [Tc W rho sigma] itself:

      [Tc W (Φρ, Φσ) <=_{Tc_convex} Σ_i p_i · Tc W (U_i ρ U_i^†, U_i σ U_i^†)
                      =_{Tc_unitary_inv, termwise} Σ_i p_i · Tc W (ρ, σ)
                      =_{Σ p_i = 1} Tc W (ρ, σ)].

    Any two density operators [rho], [sigma] admit a coupling to begin
    with -- witnessed by the product state [rho *t* sigma] itself
    ([kron_mem_QCouplings] below) -- so the side condition needed is simply
    that [rho], [sigma] are density operators (each branch's coupling set
    is then nonempty too, via [QCouplings_unitary_nonempty], by conjugating
    a witness coupling of [(rho, sigma)] by [U_i *t* U_i]). *)

Local Open Scope ring_scope.

(** ** The Kronecker product of two density operators is a coupling

    [rho *t* sigma] is always a valid coupling of [(rho, sigma)] when both
    are density operators: its marginals are [rho] and [sigma] exactly
    ([ptraceR_kron]/[ptraceL_kron] below, specialized to unit trace), and it
    is itself a density operator ([psd_kron] for positive semidefiniteness,
    via the spectral decomposition of each factor). This is the fact
    [docs/foundations.md] flagged as not yet formalized ("kronmx/ptraceL/
    ptraceR are mutually consistent"); it is what lets
    [Tc_mixed_unitary_monotone]/[QuantumOptimalTransport.T_mixed_unitary_monotone]
    take [is_density] hypotheses on [rho]/[sigma] directly, rather than
    carrying [QCouplings rho sigma !=set0] as an unexplained side condition. *)

(** The partial trace of a Kronecker product [A *t* B], tracing out the
    second factor: entry [(i, j)] sums [(A *t* B) (mxvec_index i k)
    (mxvec_index j k)] over [k], which [Tensor.kronmxE] computes as
    [A i j * B k k], so the sum telescopes to [A i j * Tr B]. *)
Lemma ptraceR_kron (d : nat) (A B : 'M[C]_d) : ptraceR (A *t* B) = (\tr B) *: A.
Proof.
apply/matrixP => i j; rewrite !mxE.
under eq_bigr => k _ do rewrite kronmxE.
by rewrite -mulr_sumr mulrC.
Qed.

(** ... and the mirror fact for [ptraceL], tracing out the first factor. *)
Lemma ptraceL_kron (d : nat) (A B : 'M[C]_d) : ptraceL (A *t* B) = (\tr A) *: B.
Proof.
apply/matrixP => i j; rewrite !mxE.
under eq_bigr => k _ do rewrite kronmxE.
by rewrite -mulr_suml.
Qed.

(** [diag_mx sp] is PSD whenever [sp] has nonnegative entries: it is the
    sum, over the standard basis vectors [e_i := row i 1%:M], of the PSD
    rank-1 terms [sp_i *: (e_i^t* *m e_i)] ([PSD.rv_outer_psd]/
    [PSD.psd_scale]/[PSD.psd_sum]) -- [PSD.spectral_sum_eq] specialized to
    [A := 1%:M] gives exactly this decomposition of [diag_mx sp]. *)
Lemma psd_diag_mx (n : nat) (sp : 'rV[C]_n) :
  (forall i, 0 <= sp ord0 i) -> psdmx (diag_mx sp).
Proof.
move=> Hsp.
have -> : diag_mx sp = \sum_i sp ord0 i *: ((row i (1%:M : 'M[C]_n))^t* *m row i (1%:M : 'M[C]_n)).
  by rewrite -spectral_sum_eq trmxC1 mul1mx mulmx1.
apply: psd_sum => i; apply: psd_scale; [exact: Hsp | exact: rv_outer_psd].
Qed.

(** The Kronecker product of two diagonal matrices is again diagonal, with
    entries the pairwise products, indexed by [Tensor.mxvec_index] the same
    way [Tensor.kronmx_rvE] indexes a Kronecker product of row vectors --
    which is exactly what the proof reduces to, since [sp1]/[sp2] and
    [sp1 *t* sp2] are themselves row vectors. *)
Lemma diag_mx_kron (n1 n2 : nat) (sp1 : 'rV[C]_n1) (sp2 : 'rV[C]_n2) :
  diag_mx sp1 *t* diag_mx sp2 = diag_mx (sp1 *t* sp2).
Proof.
apply/matrixP => a b.
case/mxvec_indexP: a => i1 i2.
case/mxvec_indexP: b => j1 j2.
rewrite kronmxE !mxE.
have kronmx_rv2E : forall (m n : nat) (w1 : 'rV[C]_m) (w2 : 'rV[C]_n) (a : 'I_m) (b : 'I_n),
    (w1 *t* w2) ord0 (mxvec_index a b) = w1 ord0 a * w2 ord0 b.
  move=> m n w1 w2 a b.
  rewrite /kronmx castmxE mxE /= /mxvec_index !cast_ordK !enum_rankK /=.
  congr (w1 _ _ * w2 _ _); apply/ord_inj => //=.
  by rewrite ord1.
  by rewrite ord1.
rewrite kronmx_rv2E.
rewrite mxvec_index_inj2.
by case: (i1 == j1); case: (i2 == j2); rewrite ?mulr1n ?mulr0n ?mul0rn ?mul1r ?mul0r ?mulr0.
Qed.

(** [M]'s spectral decomposition, unfolded from mathcomp's
    [orthomx_spectralP] (which is stated via [invmx]) into the more usable
    [M = P^t* *m diag_mx (spectral_diag M) *m P] form, for [P := spectralmx
    M] -- exactly the equation [Tc_diag_zero] establishes inline as [Hspec]
    for a density operator, generalized to any Hermitian [M] and extracted
    as its own lemma since [psd_kron] below needs it for *two* matrices at
    once. *)
Lemma spectral_decomp (d : nat) (M : 'M[C]_d) :
  M \is hermsymmx -> M = (spectralmx M)^t* *m diag_mx (spectral_diag M) *m spectralmx M.
Proof.
move=> Hherm.
have Hnorm : M \is normalmx := hermitian_normalmx Hherm.
have HPunit : spectralmx M \is unitarymx := spectral_unitarymx M.
have HPinv : invmx (spectralmx M) = (spectralmx M)^t* := invmx_unitary HPunit.
rewrite -HPinv; apply/orthomx_spectralP.
exact: Hnorm.
Qed.

(** [M]'s spectral values are nonnegative whenever [M] is Hermitian PSD:
    exactly the computation [Tc_diag_zero] does inline (via [HDeq]/[HDpsd])
    to get its own [Hspnn], generalized to any Hermitian PSD [M] and
    extracted as its own lemma for reuse in [psd_kron] below. *)
Lemma spectral_diag_nonneg (d : nat) (M : 'M[C]_d) :
  M \is hermsymmx -> psdmx M -> forall i, 0 <= spectral_diag M ord0 i.
Proof.
move=> Hherm Hpsd i.
have HPunit : spectralmx M \is unitarymx := spectral_unitarymx M.
have HPP : spectralmx M *m (spectralmx M)^t* = 1%:M.
  by apply/eqP; move: HPunit; rewrite qualifE.
have HDeq : spectralmx M *m M *m (spectralmx M)^t* = diag_mx (spectral_diag M).
  rewrite {2}(spectral_decomp Hherm).
  rewrite mulmxA mulmxA HPP mul1mx -mulmxA HPP mulmx1.
  by [].
have HDpsd : psdmx (diag_mx (spectral_diag M)).
  by rewrite -HDeq; exact: psd_conj.
have H := mx_diag_ge0 i HDpsd.
move: H; rewrite mxE eqxx mulr1n; by [].
Qed.

(** The Kronecker product of two PSD Hermitian matrices is PSD: diagonalize
    each factor ([spectral_decomp]) as [A = P^t* *m Da *m P], [B = Q^t* *m
    Db *m Q], so [A *t* B = (P *t* Q)^t* *m (Da *t* Db) *m (P *t* Q)] (two
    applications of [Tensor.kron_mulmx] plus [Tensor.kron_trmxC]) -- a
    congruence transform ([PSD.psd_conj]) of the diagonal matrix [Da *t*
    Db], which [diag_mx_kron] identifies as [diag_mx (spectral_diag A *t*
    spectral_diag B)], PSD by [psd_diag_mx] since its entries are products
    of the nonnegative spectral values ([spectral_diag_nonneg]). *)
Lemma psd_kron (d : nat) (A B : 'M[C]_d) :
  A \is hermsymmx -> psdmx A -> B \is hermsymmx -> psdmx B -> psdmx (A *t* B).
Proof.
move=> HhA HpA HhB HpB.
pose P := spectralmx A; pose Q := spectralmx B.
pose Da := diag_mx (spectral_diag A); pose Db := diag_mx (spectral_diag B).
have -> : A *t* B = (P *t* Q)^t* *m diag_mx (spectral_diag A *t* spectral_diag B) *m (P *t* Q).
  rewrite -diag_mx_kron -/Da -/Db.
  rewrite {1}(spectral_decomp HhA) {1}(spectral_decomp HhB) -/P -/Q.
  rewrite -kron_mulmx.
  rewrite -kron_mulmx -kron_trmxC -/Da -/Db.
  by [].
rewrite -[X in _ *m X]trmxCK.
apply: psd_conj.
apply: psd_diag_mx => i.
case/mxvec_indexP: i => a b.
rewrite kronmx_rvE.
apply: mulr_ge0; [exact: (spectral_diag_nonneg HhA HpA a) | exact: (spectral_diag_nonneg HhB HpB b)].
Qed.

(** [rho *t* sigma] is always a coupling of [(rho, sigma)] when both are
    density operators: Hermitian ([kron_trmxC] plus each factor's own
    symmetry), PSD ([psd_kron]), of unit trace (via [ptraceR_trace]/
    [ptraceR_kron]: [Tr[rho *t* sigma] = Tr[ptraceR(rho *t* sigma)] =
    Tr[(Tr sigma) *: rho] = Tr sigma * Tr rho = 1]), with marginals [rho]
    and [sigma] exactly ([ptraceR_kron]/[ptraceL_kron], each scaled by the
    other factor's unit trace). *)
Lemma kron_mem_QCouplings (d : nat) (rho sigma : 'M[C]_d) :
  is_density rho -> is_density sigma -> QCouplings rho sigma !=set0.
Proof.
move=> [HhR [HpR HtR]] [HhS [HpS HtS]].
exists (rho *t* sigma).
have Hherm : rho *t* sigma \is hermsymmx.
  rewrite herm_eq kron_trmxC.
  by move: HhR HhS; rewrite !herm_eq => /eqP<- /eqP<-.
have Htr : \tr (rho *t* sigma) = 1.
  by rewrite -ptraceR_trace ptraceR_kron HtS mxtraceZ HtR mulr1.
split; [split; [exact: Hherm | split; [exact: (psd_kron HhR HpR HhS HpS) | exact: Htr]] |].
split.
  by rewrite ptraceR_kron HtS scale1r.
by rewrite ptraceL_kron HtR scale1r.
Qed.

(** Conjugating both marginals of a coupling problem by the same unitary
    preserves nonemptiness of the coupling set: conjugate a witness coupling
    of [(rho, sigma)] by [U *t* U] to get one of [(U rho U^†, U sigma U^†)],
    using the same [kron_unitary_is_density]/[ptraceR_kron_unitary]/
    [ptraceL_kron_unitary] facts [QCouplings_unitary_sub_W] is built from. *)
Lemma QCouplings_unitary_nonempty (d : nat) (U : 'M[C]_d) (HU : U \is unitarymx)
    (rho sigma : 'M[C]_d) :
  QCouplings rho sigma !=set0 ->
  QCouplings (U *m rho *m U^t*) (U *m sigma *m U^t*) !=set0.
Proof.
move=> [tau [dens [ptR ptL]]].
exists ((U *t* U) *m tau *m (U *t* U)^t*).
split; [exact: (kron_unitary_is_density HU dens) | split].
  by rewrite ptraceR_kron_unitary // ptR.
by rewrite ptraceL_kron_unitary // ptL.
Qed.

(** [Φ(ρ) = Σ_i p_i U_i ρ U_i^†]: a mixed unitary channel, applying [U i]
    with probability [p i] and averaging the results. *)
Definition MUChannel (d k : nat) (p : 'I_k -> C) (U : 'I_k -> 'M[C]_d)
    (rho : 'M[C]_d) : 'M[C]_d :=
  (\sum_i p i *: (U i *m rho *m (U i)^t*))%R.

Local Open Scope ereal_scope.

(** [Tc W] is monotone under any mixed unitary channel [Φ], for any [W]
    invariant under [U *t* U] conjugation: applying the same [Φ] to both
    [ρ] and [σ] can only decrease [Tc W (ρ, σ)]. *)
Theorem Tc_mixed_unitary_monotone (W : CostScheme) (Hinv : unitary_inv W)
    (d k : nat) (p : 'I_k -> C) (Hp0 : forall i, (0 <= p i)%R) (Hp1 : (\sum_i p i = 1)%R)
    (U : 'I_k -> 'M[C]_d) (HU : forall i, U i \is unitarymx)
    (rho sigma : 'M[C]_d) (Hrho : is_density rho) (Hsigma : is_density sigma) :
  Tc W (MUChannel p U rho) (MUChannel p U sigma) <= Tc W rho sigma.
Proof.
have Hne : QCouplings rho sigma !=set0 := kron_mem_QCouplings Hrho Hsigma.
rewrite /MUChannel.
have Hne' : forall i, QCouplings (U i *m rho *m (U i)^t*) (U i *m sigma *m (U i)^t*) !=set0.
  move=> i; exact: QCouplings_unitary_nonempty.
apply: (le_trans (Tc_convex W Hp0 Hp1 Hne')).
under eq_bigr => i _ do rewrite -(Tc_unitary_inv Hinv (HU i)).
have [tau0 _ Hz] := Tc_attained W Hne.
rewrite Hz.
under eq_bigr => i _ do rewrite -EFinM.
rewrite sumEFin.
rewrite -mulr_suml -Re_sum Hp1.
simpl complex.Re.
rewrite mul1r.
exact: lexx.
Qed.

(** * The flip operator and the symmetric/antisymmetric projectors

    Follows the introduction of Müller-Hermès, "On the monotonicity of a
    quantum optimal transport cost": for every dimension [d] the flip
    operator [F_d] on [ℂ^d ⊗ ℂ^d] swaps the two tensor factors,

      [F_d (|a⟩ ⊗ |b⟩) = |b⟩ ⊗ |a⟩],

    and [P_sym(d)], [P_asym(d)] are the orthogonal projections onto its
    [+1]/[-1] eigenspaces, i.e. onto the symmetric and antisymmetric
    subspaces of [ℂ^d ⊗ ℂ^d]:

      [P_sym(d) = (1/2) (I + F_d)],   [P_asym(d) = (1/2) (I - F_d)]. *)

From QOT Require Export Prelude.
From QOT Require Export Tensor.
From QOT Require Export QuantumStates.
From QOT Require Export PSD.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** [flipmx d], the matrix of [F_d] with respect to the product basis,
    indexed via the same [mxvec_index]/[enum_val] pairing [kronmx] uses:
    entry [((i1, i2), (j1, j2))] is [1] exactly when [(j1, j2) = (i2, i1)],
    i.e. when swapping the two indices of the "input" pair gives the
    "output" pair. *)
Definition flipmx (d : nat) : 'M[C]_(d * d, d * d) :=
  castmx (mxvec_cast d d, mxvec_cast d d)
    (\matrix_(i, j)
       (if ((enum_val i).1 == (enum_val j).2) && ((enum_val i).2 == (enum_val j).1)
        then 1 else 0)).

(** The orthogonal projection onto the symmetric subspace [ℂ^d ∨ ℂ^d]. *)
Definition Psym (d : nat) : 'M[C]_(d * d, d * d) :=
  (2%:R)^-1 *: (1%:M + flipmx d).

(** The orthogonal projection onto the antisymmetric subspace [ℂ^d ∧ ℂ^d].
    This is the operator appearing in the quantum optimal transport cost
    [T] of Definition 1.1. *)
Definition Pasym (d : nat) : 'M[C]_(d * d, d * d) :=
  (2%:R)^-1 *: (1%:M - flipmx d).

(** ** Basic properties of [flipmx], [Pasym]

    Enough sanity lemmas about [F_d] and [P_asym(d)] to prove [T_sym] below
    (Theorem: the quantum optimal transport cost is symmetric in its two
    arguments): [F_d] is an involution and self-adjoint, hence commutes with
    [P_asym(d)] and preserves density operators under conjugation, and
    conjugation by [F_d] swaps the two partial traces. *)

(** The entry of [flipmx d] at the composite index pair
    [(mxvec_index i j, mxvec_index k l)], unfolding the [castmx]/[enum_val]
    machinery down to the underlying pairs. *)
Lemma flipmxE (d : nat) (i j k l : 'I_d) :
  flipmx d (mxvec_index i j) (mxvec_index k l) = ((i == l) && (j == k))%:R.
Proof.
rewrite /flipmx castmxE mxE /= /mxvec_index !cast_ordK !enum_rankK /=.
by case: (_ && _).
Qed.

(** [(a && b)%:R] as a product of the two casts, used to turn a sum of
    products of indicators into a product of sums. *)
Local Lemma andR (a b : bool) : (a && b)%:R = a%:R * b%:R :> C.
Proof. by rewrite -mulnb natrM. Qed.

(** Regrouping four conjuncts, used to separate the two independent
    "column" and "row" conditions appearing in [flipmxK]'s proof. *)
Local Lemma re4 (p1 p2 p3 p4 : bool) :
  [&& p1 && p2, p3 & p4] = (p2 && p3) && (p1 && p4).
Proof. by case: p1; case: p2; case: p3; case: p4. Qed.

(** A sum with a unique nonzero ("Kronecker delta") term. *)
Local Lemma sum_eq2 (d : nat) (j l : 'I_d) :
  \sum_(i0 < d) ((j == i0) && (i0 == l))%:R = (j == l)%:R :> C.
Proof.
have [->|ne] := eqVneq j l.
  by rewrite (bigD1 l) //= eqxx big1 ?addr0 // => i0 /negbTE ->; rewrite andbF.
rewrite big1 // => i0 _.
have -> : (j == i0) && (i0 == l) = false.
  apply/negbTE/negP => /andP[/eqP eq1 /eqP eq2].
  by move: ne; rewrite eq1 eq2 eqxx.
by [].
Qed.

(** [F_d] is an involution. *)
Lemma flipmxK (d : nat) : flipmx d *m flipmx d = 1%:M.
Proof.
apply/matrixP => a b.
case/mxvec_indexP: a => i j.
case/mxvec_indexP: b => k l.
rewrite !mxE (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite (eq_bigr (fun p : 'I_d * 'I_d => flipmx d (mxvec_index i j) (mxvec_index p.1 p.2)
                                          * flipmx d (mxvec_index p.1 p.2) (mxvec_index k l)));
  last by case.
rewrite -(pair_bigA _ (fun p1 p2 => flipmx d (mxvec_index i j) (mxvec_index p1 p2)
                                     * flipmx d (mxvec_index p1 p2) (mxvec_index k l))) /=.
rewrite mxvec_index_inj.
under eq_bigr => i0 _ do
  under eq_bigr => j0 _ do rewrite !flipmxE -natrM mulnb re4 andR.
under eq_bigr => i0 _ do rewrite -mulr_sumr.
rewrite -mulr_suml !sum_eq2.
by rewrite mulrC -andR andbC.
Qed.

(** [F_d] is self-adjoint: it is real-valued and symmetric, hence equal to
    its own conjugate transpose. *)
Lemma flipmx_herm (d : nat) : (flipmx d)^t* = flipmx d.
Proof.
apply/matrixP => a b.
case/mxvec_indexP: a => i j.
case/mxvec_indexP: b => k l.
rewrite !mxE flipmxE flipmxE conjC_nat.
by rewrite [k == j]eq_sym [l == i]eq_sym andbC.
Qed.

(** [P_asym(d)] is invariant under conjugation by [F_d]: its range is
    exactly the [-1]-eigenspace of [F_d]. *)
Lemma flip_Pasym (d : nat) : flipmx d *m Pasym d *m flipmx d = Pasym d.
Proof.
rewrite /Pasym -!scalemxAr -!scalemxAl; congr (_ *: _).
by rewrite mulmxBr mulmxBl mulmx1 !flipmxK mul1mx.
Qed.

(** [F_d] and [P_asym(d)] commute, a direct consequence of [flip_Pasym]
    together with [F_d] being its own inverse. *)
Lemma F_comm_Pasym (d : nat) : flipmx d *m Pasym d = Pasym d *m flipmx d.
Proof.
have := flip_Pasym d.
move=> /(congr1 (mulmx^~ (flipmx d))).
by rewrite -!mulmxA flipmxK mulmx1.
Qed.

(** Conjugation by [F_d] preserves the trace of any operator on
    [ℂ^d ⊗ ℂ^d]. *)
Lemma flip_trace (d : nat) (M : 'M[C]_(d * d)) :
  \tr (flipmx d *m M *m flipmx d) = \tr M.
Proof. by rewrite mxtrace_mulC mulmxA flipmxK mul1mx. Qed.

(** Conjugating [tau] by [F_d] before pairing it with [P_asym(d)] under the
    trace changes nothing: this is what makes [T] symmetric in its two
    arguments (see [QuantumOptimalTransport.T_sym]). *)
Lemma flip_trace_Pasym (d : nat) (tau : 'M[C]_(d * d)) :
  \tr ((flipmx d *m tau *m flipmx d) *m Pasym d) = \tr (tau *m Pasym d).
Proof.
rewrite -(flip_trace (tau *m Pasym d)).
congr (\tr _).
by rewrite mulmxA -mulmxA F_comm_Pasym mulmxA.
Qed.

(** Conjugation by [F_d] preserves Hermitian symmetry. *)
Lemma flip_herm_conj (d : nat) (tau : 'M[C]_(d * d)) :
  tau \is hermsymmx -> (flipmx d *m tau *m flipmx d) \is hermsymmx.
Proof.
rewrite !herm_eq => /eqP herm_tau.
rewrite !trmxC_mul flipmx_herm.
by rewrite -herm_tau mulmxA.
Qed.

(** Conjugation by [F_d] preserves positive semidefiniteness: for any row
    vector [v], its quadratic form against [F_d tau F_d] is that of [tau]
    against the row vector [v *m F_d]. *)
Lemma flip_psd_conj (d : nat) (tau : 'M[C]_(d * d)) :
  psdmx tau -> psdmx (flipmx d *m tau *m flipmx d).
Proof.
move=> psd_tau v.
have -> : v *m (flipmx d *m tau *m flipmx d) *m v^t*
        = (v *m flipmx d) *m tau *m (v *m flipmx d)^t*.
  by rewrite trmxC_mul flipmx_herm !mulmxA.
exact: psd_tau.
Qed.

(** A row of [F_d *m M] is the corresponding row of [M] with its composite
    index flipped. *)
Lemma flip_mul_row (n d : nat) (M : 'M[C]_(d * d, n)) (p1 p2 : 'I_d) (q : 'I_n) :
  (flipmx d *m M) (mxvec_index p1 p2) q = M (mxvec_index p2 p1) q.
Proof.
rewrite mxE (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite (eq_bigr (fun s : 'I_d * 'I_d =>
                     flipmx d (mxvec_index p1 p2) (mxvec_index s.1 s.2) * M (mxvec_index s.1 s.2) q));
  last by case.
rewrite -(pair_bigA _ (fun s1 s2 => flipmx d (mxvec_index p1 p2) (mxvec_index s1 s2)
                                     * M (mxvec_index s1 s2) q)) /=.
under eq_bigr => i0 _ do
  under eq_bigr => j0 _ do rewrite flipmxE.
have inner_eq : forall i0, \sum_(j0 < d) ((p1 == j0) && (p2 == i0))%:R * M (mxvec_index i0 j0) q
                            = (p2 == i0)%:R * M (mxvec_index i0 p1) q.
  move=> i0; rewrite (bigD1 p1) //= eqxx big1 ?addr0 //.
  by move=> i ne; rewrite eq_sym (negbTE ne) mul0r.
rewrite (eq_bigr _ (fun i0 _ => inner_eq i0)).
rewrite (bigD1 p2) //= eqxx mul1r big1 ?addr0 //.
by move=> i ne; rewrite eq_sym (negbTE ne) mul0r.
Qed.

(** A column of [M *m F_d] is the corresponding column of [M] with its
    composite index flipped. *)
Lemma flip_mul_col (n d : nat) (M : 'M[C]_(n, d * d)) (p : 'I_n) (q1 q2 : 'I_d) :
  (M *m flipmx d) p (mxvec_index q1 q2) = M p (mxvec_index q2 q1).
Proof.
rewrite mxE (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite (eq_bigr (fun s : 'I_d * 'I_d =>
                     M p (mxvec_index s.1 s.2) * flipmx d (mxvec_index s.1 s.2) (mxvec_index q1 q2)));
  last by case.
rewrite -(pair_bigA _ (fun s1 s2 => M p (mxvec_index s1 s2)
                                     * flipmx d (mxvec_index s1 s2) (mxvec_index q1 q2))) /=.
under eq_bigr => i0 _ do
  under eq_bigr => j0 _ do rewrite flipmxE.
have inner_eq : forall i0, \sum_(j0 < d) M p (mxvec_index i0 j0) * ((i0 == q2) && (j0 == q1))%:R
                            = (i0 == q2)%:R * M p (mxvec_index i0 q1).
  move=> i0; rewrite (bigD1 q1) //= eqxx andbT big1 ?addr0.
    by rewrite mulrC.
  by move=> i ne; rewrite (negbTE ne) andbF mulr0.
rewrite (eq_bigr _ (fun i0 _ => inner_eq i0)).
rewrite (bigD1 q2) //= eqxx mul1r big1 ?addr0 //.
by move=> i ne; rewrite (negbTE ne) mul0r.
Qed.

(** Conjugation by [F_d] swaps the two partial traces: this, together with
    [flip_is_density] and [flip_trace_Pasym], is what makes [tau |->
    F_d *m tau *m F_d] a bijection between the couplings of [(rho, sigma)]
    and those of [(sigma, rho)] in [T_sym]. *)
Lemma ptraceR_flip (d : nat) (tau : 'M[C]_(d * d)) :
  ptraceR (flipmx d *m tau *m flipmx d) = ptraceL tau.
Proof.
apply/matrixP => i j; rewrite !mxE.
apply: eq_bigr => k _.
by rewrite flip_mul_col flip_mul_row.
Qed.

Lemma ptraceL_flip (d : nat) (tau : 'M[C]_(d * d)) :
  ptraceL (flipmx d *m tau *m flipmx d) = ptraceR tau.
Proof.
apply/matrixP => i j; rewrite !mxE.
apply: eq_bigr => k _.
by rewrite flip_mul_col flip_mul_row.
Qed.

(** Conjugation by [F_d] preserves being a density operator. *)
Lemma flip_is_density (d : nat) (tau : 'M[C]_(d * d)) :
  is_density tau -> is_density (flipmx d *m tau *m flipmx d).
Proof.
move=> [herm_tau [psd_tau tr_tau]]; split; [|split].
- exact: flip_herm_conj.
- exact: flip_psd_conj.
- by rewrite flip_trace.
Qed.

(** ** [P_asym(d)] as an orthogonal projector

    The two facts needed to identify the kernel of the quadratic form
    [Tr[tau P_asym(d)]] with the [+1]-eigenspace of [F_d]: [P_asym(d)] is
    Hermitian and idempotent. Together with [PSD.psd_quad_zero_mx] this is
    what lets [QuantumOptimalTransport.coupling_Pasym_zero_eq] turn
    [Tr[tau P_asym(d)] = 0] into [F_d tau = tau F_d = tau]. *)

Lemma Pasym_herm (d : nat) : Pasym d \is hermsymmx.
Proof.
rewrite herm_eq /Pasym trmxC_scale trmxC_sub trmxC1 flipmx_herm.
by have -> : conjC (2^-1 : C) = 2^-1 by apply: geC0_conj; rewrite invr_ge0.
Qed.

(** [1/2 + 1/2 = 1] and [1/4 + 1/4 = 1/2], used only to verify [Pasym_idem]
    below; this development has no [ring] tactic available for [C], so
    these small numeral facts have to be established by hand. *)
Local Lemma half_half : (2^-1 + 2^-1 : C) = 1.
Proof.
have H2 : (2 : C) = 1 + 1 by [].
have Hinv : (2 : C) * 2^-1 = 1 by apply: divff.
by rewrite -{2}(mul1r (2^-1 : C)) -{1}(mul1r (2^-1 : C)) -mulrDl -H2.
Qed.

Local Lemma quarter_half : (2^-1 / 2 + 2^-1 / 2 : C) = 2^-1.
Proof. by rewrite -mulrDr half_half mulr1. Qed.

Lemma Pasym_idem (d : nat) : Pasym d *m Pasym d = Pasym d.
Proof.
rewrite /Pasym -scalemxAl -scalemxAr scalerA.
rewrite mulmxBl !mulmxBr !mul1mx !mulmx1 flipmxK opprB addrA !scalerDr.
by rewrite -addrA addrACA -!scalerDl quarter_half.
Qed.

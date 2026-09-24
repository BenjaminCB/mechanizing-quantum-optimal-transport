(** * Tensor products and partial traces

    MathComp's matrix library has no notion of tensor product: a matrix
    [ 'M[R]_(m, n) ] is just an [m] by [n] grid of scalars, with no built-in
    way to see a [ 'M[R]_(m1 * m2, n1 * n2) ] as acting on a product of two
    spaces of respective dimensions [(m1, n1)] and [(m2, n2)]. This file adds
    exactly that structure, reusing MathComp's own [mxvec_index] /
    [mxvec_cast] machinery (the bijection [ 'I_m * 'I_n <-> 'I_(m * n) ]
    that MathComp's [matrix.v] already uses internally to define [mxvec] and
    [vec_mx]) rather than inventing a new indexing scheme.

    Throughout, a composite index [ 'I_(m1 * m2) ] is identified with a pair
    [ 'I_m1 * 'I_m2 ] using this same bijection, consistently, so that
    [kronmx], [ptraceL] and [ptraceR] below all agree on which factor is
    "first" (A) and which is "second" (B). *)

From QOT Require Export Prelude.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Kronecker (tensor) product *)

(** [kronmx A B] is the Kronecker product [A ⊗ B], the matrix of the tensor
    product map on [ℂ^m1 ⊗ ℂ^m2 -> ℂ^n1 ⊗ ℂ^n2] once we identify
    [ 'I_(m1 * m2) ] with [ 'I_m1 * 'I_m2 ] via [enum_val]/[mxvec_cast], the
    same identification [mxvec]/[vec_mx] use. Entry [(i, j)], read as the
    pair [((i1, i2), (j1, j2))], is [A i1 j1 * B i2 j2]. *)
Definition kronmx (R : nzRingType) (m1 n1 m2 n2 : nat)
    (A : 'M[R]_(m1, n1)) (B : 'M[R]_(m2, n2)) : 'M[R]_(m1 * m2, n1 * n2) :=
  castmx (mxvec_cast m1 m2, mxvec_cast n1 n2)
    (\matrix_(i, j)
       (A (enum_val i).1 (enum_val j).1 * B (enum_val i).2 (enum_val j).2)).

Notation "A *t* B" := (kronmx A B) (at level 40, left associativity) : ring_scope.

(** ** Partial traces

    For a bipartite operator [tau] on [ℂ^d ⊗ ℂ^d] (indices paired via
    [mxvec_index], the same convention [kronmx] uses), [ptraceR tau] traces
    out the second ("B") factor, leaving the marginal on the first ("A")
    factor, and [ptraceL tau] traces out the first factor, leaving the
    marginal on the second. These are exactly the marginals [τ_A] and [τ_B]
    of Definition 1.1. *)
Definition ptraceR (d : nat) (tau : 'M[C]_(d * d)) : 'M[C]_d :=
  \matrix_(i, j) \sum_(k : 'I_d) tau (mxvec_index i k) (mxvec_index j k).

Definition ptraceL (d : nat) (tau : 'M[C]_(d * d)) : 'M[C]_d :=
  \matrix_(i, j) \sum_(k : 'I_d) tau (mxvec_index k i) (mxvec_index k j).

(** [mxvec_index] is injective in both arguments jointly: it identifies
    [ 'I_(d * d) ] with the product [ 'I_d * 'I_d ], so two pairs land on
    the same composite index exactly when they agree componentwise. *)
Lemma mxvec_index_inj (d : nat) (i j k l : 'I_d) :
  (mxvec_index i j == mxvec_index k l) = (i == k) && (j == l).
Proof.
apply/eqP/andP => [eq_mvi | [/eqP -> /eqP ->]//].
have /(congr1 enum_val) : enum_rank (i, j) = enum_rank (k, l).
  by apply: cast_ord_inj eq_mvi.
by rewrite !enum_rankK => -[-> ->].
Qed.

(** Tracing out either factor preserves the total trace: [ptraceR]/[ptraceL]
    just regroup the same diagonal entries of [tau] (reindexed along the
    [mxvec_index] bijection [ 'I_d * 'I_d <-> 'I_(d * d) ]), so summing them
    again recovers [\tr tau]. *)
Lemma ptraceR_trace (d : nat) (tau : 'M[C]_(d * d)) : \tr (ptraceR tau) = \tr tau.
Proof.
rewrite /ptraceR /mxtrace.
under eq_bigr do rewrite mxE.
rewrite (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite pair_bigA /=.
apply: eq_bigr => -[i k] _ //=.
Qed.

Lemma ptraceL_trace (d : nat) (tau : 'M[C]_(d * d)) : \tr (ptraceL tau) = \tr tau.
Proof.
rewrite /ptraceL /mxtrace.
under eq_bigr do rewrite mxE.
rewrite exchange_big /=.
rewrite (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite pair_bigA /=.
apply: eq_bigr => -[i k] _ //=.
Qed.

(** The Kronecker product of two row vectors, entrywise: the [(0, (a, b))]
    entry of [w1 *t* w2] (a row vector on [ℂ^d ⊗ ℂ^d]) is the product of
    the [a]-th entry of [w1] and the [b]-th entry of [w2]. Used to build the
    "diagonal" couplings [QuantumOptimalTransport.T_diag_zero] needs, whose
    marginals come from an eigenbasis of a density operator. *)
Lemma kronmx_rvE (d : nat) (w1 w2 : 'rV[C]_d) (a b : 'I_d) :
  (w1 *t* w2) ord0 (mxvec_index a b) = w1 ord0 a * w2 ord0 b.
Proof.
rewrite /kronmx castmxE mxE /= /mxvec_index !cast_ordK !enum_rankK /=.
congr (w1 _ _ * w2 _ _); apply/ord_inj => //=.
by rewrite ord1.
by rewrite ord1.
Qed.

(** [ptraceR]/[ptraceL] are linear in their argument: both are defined
    entrywise as a sum of entries of [tau], so scaling or summing [tau]
    scales or sums the partial trace the same way. Needed to combine
    [QuantumOptimalTransport.T_diag_zero]'s witness coupling -- a mixture
    over an eigenbasis -- from its individual rank-1 terms. *)
Lemma ptraceR_scale (d : nat) (c : C) (tau : 'M[C]_(d * d)) :
  ptraceR (c *: tau) = c *: ptraceR tau.
Proof.
apply/matrixP => i j; rewrite !mxE mulr_sumr.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptraceL_scale (d : nat) (c : C) (tau : 'M[C]_(d * d)) :
  ptraceL (c *: tau) = c *: ptraceL tau.
Proof.
apply/matrixP => i j; rewrite !mxE mulr_sumr.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptraceR_sum (d k : nat) (F : 'I_k -> 'M[C]_(d * d)) :
  ptraceR (\sum_i F i) = \sum_i ptraceR (F i).
Proof.
apply/matrixP => p q; rewrite !mxE.
under eq_bigr => k0 _ do rewrite summxE.
rewrite exchange_big /=.
rewrite summxE.
apply: eq_bigr => i _.
by rewrite mxE.
Qed.

Lemma ptraceL_sum (d k : nat) (F : 'I_k -> 'M[C]_(d * d)) :
  ptraceL (\sum_i F i) = \sum_i ptraceL (F i).
Proof.
apply/matrixP => p q; rewrite !mxE.
under eq_bigr => k0 _ do rewrite summxE.
rewrite exchange_big /=.
rewrite summxE.
apply: eq_bigr => i _.
by rewrite mxE.
Qed.

(** ** Local operators and unitary conjugation on a tensor factor

    The machinery [QuantumOptimalTransport.T_unitary_inv] needs to show the
    quantum optimal transport cost is unchanged by applying the same
    unitary [U] to both marginals: conjugating a coupling by [U *t* U]
    conjugates each marginal by [U] in turn. The fact proved here is that
    both partial traces commute with such a conjugation in exactly this
    way -- the standard quantum-mechanical fact that a partial trace is
    unchanged by a unitary applied only to the traced-out factor, and
    commutes with one applied only to the other factor. It is built from
    four entrywise lemmas ([kron1_mul_row], [kron1_mul_col],
    [kron1R_mul_row], [kron1R_mul_col], giving the rows/columns of a
    product against [A *t* 1%:M] or [1%:M *t* A]) exactly as
    [SymAsym.v]'s [flip_mul_row]/[flip_mul_col] give the rows/columns of a
    product against [flipmx d]. *)

(** The entry of a Kronecker product [A *t* B] at composite indices,
    generalizing [kronmx_rvE] from row vectors to arbitrary matrices: this
    is the general form of the [castmx]/[enum_val] unfolding [flipmxE] does
    for [flipmx d]. *)
Lemma kronmxE (m1 n1 m2 n2 : nat) (A : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2))
    (i1 : 'I_m1) (i2 : 'I_m2) (j1 : 'I_n1) (j2 : 'I_n2) :
  (A *t* B) (mxvec_index i1 i2) (mxvec_index j1 j2) = A i1 j1 * B i2 j2.
Proof.
rewrite /kronmx castmxE mxE /= /mxvec_index !cast_ordK !enum_rankK /=.
by [].
Qed.

(** The conjugate transpose distributes over a Kronecker product. *)
Lemma kron_trmxC (m1 n1 m2 n2 : nat) (A : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2)) :
  (A *t* B)^t* = A^t* *t* B^t*.
Proof.
apply/matrixP => p q.
case/mxvec_indexP: p => p1 p2.
case/mxvec_indexP: q => q1 q2.
by rewrite mxE mxE kronmxE kronmxE !mxE rmorphM.
Qed.

(** The mixed-product property: [(A *t* B) *m (P *t* Q) = (A *m P) *t* (B
    *m Q)], for any matrices of compatible dimensions. *)
Lemma kron_mulmx (m1 n1 p1 m2 n2 p2 : nat)
    (A : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2)) (P : 'M[C]_(n1, p1)) (Q : 'M[C]_(n2, p2)) :
  (A *t* B) *m (P *t* Q) = (A *m P) *t* (B *m Q).
Proof.
apply/matrixP => a b.
case/mxvec_indexP: a => i1 i2.
case/mxvec_indexP: b => j1 j2.
rewrite kronmxE !mxE.
rewrite (reindex (uncurry (@mxvec_index n1 n2)) (curry_mxvec_bij n1 n2)) /=.
rewrite (eq_bigr (fun p : 'I_n1 * 'I_n2 =>
    (A *t* B) (mxvec_index i1 i2) (mxvec_index p.1 p.2)
    * (P *t* Q) (mxvec_index p.1 p.2) (mxvec_index j1 j2)));
  last by case.
rewrite -(pair_bigA _ (fun k1 k2 => (A *t* B) (mxvec_index i1 i2) (mxvec_index k1 k2)
                                     * (P *t* Q) (mxvec_index k1 k2) (mxvec_index j1 j2))) /=.
under eq_bigr => k1 _ do under eq_bigr => k2 _ do rewrite kronmxE kronmxE.
rewrite mulr_suml.
apply: eq_bigr => k1 _.
rewrite mulr_sumr.
apply: eq_bigr => k2 _.
by rewrite mulrACA.
Qed.

(** The Kronecker product of two identities is the identity. *)
Lemma kron1mx (d : nat) : (1%:M : 'M[C]_d) *t* (1%:M : 'M[C]_d) = 1%:M.
Proof.
apply/matrixP => a b.
case/mxvec_indexP: a => i1 i2.
case/mxvec_indexP: b => j1 j2.
rewrite kronmxE !mxE mxvec_index_inj -natrM mulnb.
by [].
Qed.

(** The Kronecker product of two unitary matrices is unitary. *)
Lemma kron_unitary (d : nat) (U : 'M[C]_d) : U \is unitarymx -> (U *t* U) \is unitarymx.
Proof.
move=> HU.
apply/unitarymxP.
rewrite kron_trmxC kron_mulmx.
move/unitarymxP: HU => ->.
exact: kron1mx.
Qed.

(** A unitary matrix's conjugate transpose is a two-sided inverse (not just
    the right inverse [unitarymxP] directly gives), via the standard
    [invmx]/[unitmx] route. *)
Lemma unitary_trmxCV (d : nat) (U : 'M[C]_d) : U \is unitarymx -> U^t* *m U = 1%:M.
Proof.
move=> HU.
have := mulVmx (unitarymx_unit HU).
by rewrite (invmx_unitary HU).
Qed.

(** Conjugation by a unitary matrix preserves the trace. *)
Lemma unitary_conj_trace (d : nat) (U : 'M[C]_d) (tau : 'M[C]_d) :
  U \is unitarymx -> \tr (U *m tau *m U^t*) = \tr tau.
Proof.
move=> HU.
by rewrite mxtrace_mulC mulmxA unitary_trmxCV // mul1mx.
Qed.

(** A row of [(A *t* 1%:M) *m M], expanding the composite index against
    [A] and collapsing the identity factor -- the [A *t* 1%:M] analogue of
    [SymAsym.flip_mul_row]. *)
Lemma kron1_mul_row (n d : nat) (A : 'M[C]_d) (M : 'M[C]_(d * d, n)) (p1 p2 : 'I_d) (q : 'I_n) :
  ((A *t* 1%:M) *m M) (mxvec_index p1 p2) q = \sum_(a < d) A p1 a * M (mxvec_index a p2) q.
Proof.
rewrite mxE (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite (eq_bigr (fun s : 'I_d * 'I_d =>
                     (A *t* 1%:M) (mxvec_index p1 p2) (mxvec_index s.1 s.2) * M (mxvec_index s.1 s.2) q));
  last by case.
rewrite -(pair_bigA _ (fun s1 s2 => (A *t* 1%:M) (mxvec_index p1 p2) (mxvec_index s1 s2)
                                     * M (mxvec_index s1 s2) q)) /=.
under eq_bigr => i0 _ do
  under eq_bigr => j0 _ do rewrite kronmxE mxE.
have inner_eq : forall i0, \sum_(j0 < d) (A p1 i0 * (p2 == j0)%:R) * M (mxvec_index i0 j0) q
                            = A p1 i0 * M (mxvec_index i0 p2) q.
  move=> i0; rewrite (bigD1 p2) //= eqxx big1 ?addr0 //.
    by rewrite mulr1.
  by move=> j ne; rewrite eq_sym (negbTE ne) mulr0 mul0r.
rewrite (eq_bigr _ (fun i0 _ => inner_eq i0)).
by [].
Qed.

(** A column of [M *m (A *t* 1%:M)] -- the [A *t* 1%:M] analogue of
    [SymAsym.flip_mul_col]. *)
Lemma kron1_mul_col (n d : nat) (M : 'M[C]_(n, d * d)) (A : 'M[C]_d) (p : 'I_n) (q1 q2 : 'I_d) :
  (M *m (A *t* 1%:M)) p (mxvec_index q1 q2) = \sum_(a < d) M p (mxvec_index a q2) * A a q1.
Proof.
rewrite mxE (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite (eq_bigr (fun s : 'I_d * 'I_d =>
                     M p (mxvec_index s.1 s.2) * (A *t* 1%:M) (mxvec_index s.1 s.2) (mxvec_index q1 q2)));
  last by case.
rewrite -(pair_bigA _ (fun s1 s2 => M p (mxvec_index s1 s2)
                                     * (A *t* 1%:M) (mxvec_index s1 s2) (mxvec_index q1 q2))) /=.
under eq_bigr => i0 _ do
  under eq_bigr => j0 _ do rewrite kronmxE mxE.
have inner_eq : forall i0, \sum_(j0 < d) M p (mxvec_index i0 j0) * (A i0 q1 * (j0 == q2)%:R)
                            = M p (mxvec_index i0 q2) * A i0 q1.
  move=> i0; rewrite (bigD1 q2) //= eqxx big1 ?addr0.
    by rewrite mulr1.
  by move=> j ne; rewrite (negbTE ne) mulr0 mulr0.
rewrite (eq_bigr _ (fun i0 _ => inner_eq i0)).
by [].
Qed.

(** A row of [(1%:M *t* A) *m M]: unlike [kron1_mul_row], the surviving
    index ([p1]) collapses through the identity factor on the *composite*
    index, leaving [A] applied to the *other* ([p2]) coordinate. *)
Lemma kron1R_mul_row (n d : nat) (A : 'M[C]_d) (M : 'M[C]_(d * d, n)) (p1 p2 : 'I_d) (q : 'I_n) :
  ((1%:M *t* A) *m M) (mxvec_index p1 p2) q = \sum_(b < d) A p2 b * M (mxvec_index p1 b) q.
Proof.
rewrite mxE (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite (eq_bigr (fun s : 'I_d * 'I_d =>
                     (1%:M *t* A) (mxvec_index p1 p2) (mxvec_index s.1 s.2) * M (mxvec_index s.1 s.2) q));
  last by case.
rewrite -(pair_bigA _ (fun s1 s2 => (1%:M *t* A) (mxvec_index p1 p2) (mxvec_index s1 s2)
                                     * M (mxvec_index s1 s2) q)) /=.
under eq_bigr => i0 _ do
  under eq_bigr => j0 _ do rewrite kronmxE mxE.
rewrite (bigD1 p1) //= eqxx.
have -> : \sum_(j0 < d) true%:R * A p2 j0 * M (mxvec_index p1 j0) q
    = \sum_(b < d) A p2 b * M (mxvec_index p1 b) q.
  by apply: eq_bigr => j0 _; rewrite mul1r.
have -> : \sum_(i < d | i != p1) \sum_(j0 < d) (p1 == i)%:R * A p2 j0 * M (mxvec_index i j0) q = 0.
  apply: big1 => i ne.
  have -> : (p1 == i)%:R = 0 :> C by rewrite eq_sym (negbTE ne).
  by apply: big1 => j0 _; rewrite mul0r mul0r.
by rewrite addr0.
Qed.

(** A column of [M *m (1%:M *t* A)]. *)
Lemma kron1R_mul_col (n d : nat) (M : 'M[C]_(n, d * d)) (A : 'M[C]_d) (p : 'I_n) (q1 q2 : 'I_d) :
  (M *m (1%:M *t* A)) p (mxvec_index q1 q2) = \sum_(b < d) M p (mxvec_index q1 b) * A b q2.
Proof.
rewrite mxE (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite (eq_bigr (fun s : 'I_d * 'I_d =>
                     M p (mxvec_index s.1 s.2) * (1%:M *t* A) (mxvec_index s.1 s.2) (mxvec_index q1 q2)));
  last by case.
rewrite -(pair_bigA _ (fun s1 s2 => M p (mxvec_index s1 s2)
                                     * (1%:M *t* A) (mxvec_index s1 s2) (mxvec_index q1 q2))) /=.
under eq_bigr => i0 _ do
  under eq_bigr => j0 _ do rewrite kronmxE mxE.
rewrite (bigD1 q1) //= eqxx.
have -> : \sum_(j0 < d) M p (mxvec_index q1 j0) * (true%:R * A j0 q2)
    = \sum_(b < d) M p (mxvec_index q1 b) * A b q2.
  by apply: eq_bigr => j0 _; rewrite mul1r.
have -> : \sum_(i < d | i != q1) \sum_(j0 < d) M p (mxvec_index i j0) * ((i == q1)%:R * A j0 q2) = 0.
  apply: big1 => i ne.
  have -> : (i == q1)%:R = 0 :> C by rewrite (negbTE ne).
  apply: big1 => j0 _.
  by rewrite mul0r mulr0.
by rewrite addr0.
Qed.

(** A local operator on the *first* factor factors straight out of
    [ptraceR] (which traces out the second): left multiplication. *)
Lemma ptraceR_kron1_mulL (d : nat) (A : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  ptraceR ((A *t* 1%:M) *m tau) = A *m ptraceR tau.
Proof.
apply/matrixP => i j; rewrite !mxE.
under eq_bigr => k _ do rewrite kron1_mul_row.
rewrite exchange_big /=.
apply: eq_bigr => a _.
rewrite mxE -mulr_sumr.
by [].
Qed.

(** ... and right multiplication. *)
Lemma ptraceR_kron1_mulR (d : nat) (A : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  ptraceR (tau *m (A *t* 1%:M)) = ptraceR tau *m A.
Proof.
apply/matrixP => i j; rewrite !mxE.
under eq_bigr => k _ do rewrite (kron1_mul_col tau A (mxvec_index i k) j k).
rewrite exchange_big /=.
apply: eq_bigr => a _.
rewrite mxE -mulr_suml.
by [].
Qed.

(** Combining the two: conjugating by a local operator on the first factor
    commutes with [ptraceR], acting as the same conjugation on the
    marginal. *)
Lemma ptraceR_kron1_conj (d : nat) (A : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  ptraceR ((A *t* 1%:M) *m tau *m (A *t* 1%:M)^t*) = A *m ptraceR tau *m A^t*.
Proof.
have Htrmx1 : (1%:M : 'M[C]_d)^t* = 1%:M.
  by apply/matrixP => i j; rewrite !mxE eq_sym conjC_nat.
have -> : (A *t* (1%:M : 'M[C]_d))^t* = A^t* *t* (1%:M : 'M[C]_d).
  by rewrite kron_trmxC Htrmx1.
by rewrite ptraceR_kron1_mulR ptraceR_kron1_mulL.
Qed.

(** [ptraceR] is invariant under conjugation by a *unitary* operator on the
    factor it traces out (the second): the genuinely quantum-mechanical
    fact ("tracing out a system after applying a unitary to it changes
    nothing") that [SymAsym.ptraceR_flip] specializes to the involutive
    unitary [flipmx d]. *)
Lemma ptraceR_kron1R_unitary (d : nat) (U : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  U \is unitarymx -> ptraceR ((1%:M *t* U) *m tau *m (1%:M *t* U)^t*) = ptraceR tau.
Proof.
move=> HU.
have Htrmx1 : (1%:M : 'M[C]_d)^t* = 1%:M.
  by apply/matrixP => a b; rewrite !mxE eq_sym conjC_nat.
have HR : ((1%:M : 'M[C]_d) *t* U)^t* = (1%:M : 'M[C]_d) *t* U^t*.
  by rewrite kron_trmxC Htrmx1.
apply/matrixP => i j; rewrite mxE.
under eq_bigr => k _ do rewrite HR.
under eq_bigr => k _ do rewrite (kron1R_mul_col ((1%:M *t* U) *m tau) (U^t*) (mxvec_index i k) j k).
under eq_bigr => k _ do under eq_bigr => b _ do rewrite (kron1R_mul_row U tau i k (mxvec_index j b)).
under eq_bigr => k _ do under eq_bigr => b _ do rewrite mulr_suml.
rewrite exchange_big /=.
under eq_bigr => b _ do rewrite exchange_big /=.
under eq_bigr => b _ do under eq_bigr => j0 _ do under eq_bigr => i0 _ do rewrite mulrAC.
have Hcol : forall j0 b : 'I_d, \sum_(i0 < d) U i0 j0 * (U^t*) b i0 = (b == j0)%:R.
  move=> j0 b.
  have -> : \sum_(i0 < d) U i0 j0 * (U^t*) b i0 = (U^t* *m U) b j0.
    rewrite mxE; apply: eq_bigr => i0 _; by rewrite mulrC.
  by rewrite unitary_trmxCV // mxE.
under eq_bigr => b _ do under eq_bigr => j0 _ do rewrite -mulr_suml Hcol.
have Hb : forall b : 'I_d, \sum_(j0 < d) (b == j0)%:R * tau (mxvec_index i j0) (mxvec_index j b)
    = tau (mxvec_index i b) (mxvec_index j b).
  move=> b.
  rewrite (bigD1 b) //= eqxx mul1r big1 ?addr0 //.
  by move=> j0 ne; rewrite eq_sym (negbTE ne) mul0r.
by rewrite (eq_bigr _ (fun b _ => Hb b)) mxE.
Qed.

(** A local operator on the *second* factor factors straight out of
    [ptraceL] (which traces out the first): the [ptraceL] mirror of
    [ptraceR_kron1_mulL]/[ptraceR_kron1_mulR]. *)
Lemma ptraceL_kron1R_mulL (d : nat) (A : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  ptraceL ((1%:M *t* A) *m tau) = A *m ptraceL tau.
Proof.
apply/matrixP => i j; rewrite !mxE.
under eq_bigr => k _ do rewrite (kron1R_mul_row A tau k i (mxvec_index k j)).
rewrite exchange_big /=.
apply: eq_bigr => a _.
rewrite mxE -mulr_sumr.
by [].
Qed.

Lemma ptraceL_kron1R_mulR (d : nat) (A : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  ptraceL (tau *m (1%:M *t* A)) = ptraceL tau *m A.
Proof.
apply/matrixP => i j; rewrite !mxE.
under eq_bigr => k _ do rewrite (kron1R_mul_col tau A (mxvec_index k i) k j).
rewrite exchange_big /=.
apply: eq_bigr => a _.
rewrite mxE -mulr_suml.
by [].
Qed.

Lemma ptraceL_kron1R_conj (d : nat) (A : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  ptraceL ((1%:M *t* A) *m tau *m (1%:M *t* A)^t*) = A *m ptraceL tau *m A^t*.
Proof.
have Htrmx1 : (1%:M : 'M[C]_d)^t* = 1%:M.
  by apply/matrixP => a b; rewrite !mxE eq_sym conjC_nat.
have -> : ((1%:M : 'M[C]_d) *t* A)^t* = (1%:M : 'M[C]_d) *t* A^t*.
  by rewrite kron_trmxC Htrmx1.
by rewrite ptraceL_kron1R_mulR ptraceL_kron1R_mulL.
Qed.

(** [ptraceL] is invariant under conjugation by a *unitary* operator on the
    factor it traces out (the first): the [ptraceL] mirror of
    [ptraceR_kron1R_unitary]. *)
Lemma ptraceL_kron1_unitary (d : nat) (U : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  U \is unitarymx -> ptraceL ((U *t* 1%:M) *m tau *m (U *t* 1%:M)^t*) = ptraceL tau.
Proof.
move=> HU.
have Htrmx1 : (1%:M : 'M[C]_d)^t* = 1%:M.
  by apply/matrixP => a b; rewrite !mxE eq_sym conjC_nat.
have HR : (U *t* (1%:M : 'M[C]_d))^t* = U^t* *t* (1%:M : 'M[C]_d).
  by rewrite kron_trmxC Htrmx1.
apply/matrixP => i j; rewrite mxE.
under eq_bigr => k _ do rewrite HR.
under eq_bigr => k _ do rewrite (kron1_mul_col ((U *t* 1%:M) *m tau) (U^t*) (mxvec_index k i) k j).
under eq_bigr => k _ do under eq_bigr => a _ do rewrite (kron1_mul_row U tau k i (mxvec_index a j)).
under eq_bigr => k _ do under eq_bigr => a _ do rewrite mulr_suml.
rewrite exchange_big /=.
under eq_bigr => a _ do rewrite exchange_big /=.
under eq_bigr => a _ do under eq_bigr => j0 _ do under eq_bigr => i0 _ do rewrite mulrAC.
have Hcol : forall j0 a : 'I_d, \sum_(i0 < d) U i0 j0 * (U^t*) a i0 = (a == j0)%:R.
  move=> j0 a.
  have -> : \sum_(i0 < d) U i0 j0 * (U^t*) a i0 = (U^t* *m U) a j0.
    rewrite mxE; apply: eq_bigr => i0 _; by rewrite mulrC.
  by rewrite unitary_trmxCV // mxE.
under eq_bigr => a _ do under eq_bigr => j0 _ do rewrite -mulr_suml Hcol.
have Hb : forall a : 'I_d, \sum_(j0 < d) (a == j0)%:R * tau (mxvec_index j0 i) (mxvec_index a j)
    = tau (mxvec_index a i) (mxvec_index a j).
  move=> a.
  rewrite (bigD1 a) //= eqxx mul1r big1 ?addr0 //.
  by move=> j0 ne; rewrite eq_sym (negbTE ne) mul0r.
by rewrite (eq_bigr _ (fun a _ => Hb a)) mxE.
Qed.

(** [(U *t* U)] splits as either order of the two "local" pieces [U *t*
    1%:M]/[1%:M *t* U] -- used to route [ptraceR_kron_unitary]/
    [ptraceL_kron_unitary] through whichever of [ptraceR_kron1_conj]/
    [ptraceR_kron1R_unitary] (respectively their [ptraceL] mirrors) applies
    to which factor. *)
Lemma kron_UU_split1 (d : nat) (U : 'M[C]_d) : U *t* U = (U *t* 1%:M) *m (1%:M *t* U).
Proof. by rewrite kron_mulmx mulmx1 mul1mx. Qed.

Lemma kron_UU_split2 (d : nat) (U : 'M[C]_d) : U *t* U = (1%:M *t* U) *m (U *t* 1%:M).
Proof. by rewrite kron_mulmx mulmx1 mul1mx. Qed.

(** The two partial traces of a [(U *t* U)]-conjugated operator: applying
    the same unitary [U] to both tensor factors before tracing out either
    one is the same as tracing first and then applying [U] to what
    remains. This is the key fact [QuantumOptimalTransport.T_unitary_inv]
    needs to see that conjugating a coupling by [U *t* U] maps the
    couplings of [(rho, sigma)] onto those of the pair of states obtained
    by conjugating [rho] and [sigma] each by [U]. *)
Lemma ptraceR_kron_unitary (d : nat) (U : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  U \is unitarymx -> ptraceR ((U *t* U) *m tau *m (U *t* U)^t*) = U *m ptraceR tau *m U^t*.
Proof.
move=> HU.
have Hsplit_t : (U *t* U)^t* = (1%:M *t* U)^t* *m (U *t* 1%:M)^t*.
  by rewrite {1}kron_UU_split1 trmx_mul map_mxM.
have -> : (U *t* U) *m tau *m (U *t* U)^t*
    = (U *t* 1%:M) *m ((1%:M *t* U) *m tau *m (1%:M *t* U)^t*) *m (U *t* 1%:M)^t*.
  rewrite {1}kron_UU_split1 Hsplit_t.
  by rewrite !mulmxA.
rewrite ptraceR_kron1_conj.
by rewrite ptraceR_kron1R_unitary.
Qed.

Lemma ptraceL_kron_unitary (d : nat) (U : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  U \is unitarymx -> ptraceL ((U *t* U) *m tau *m (U *t* U)^t*) = U *m ptraceL tau *m U^t*.
Proof.
move=> HU.
have Hsplit_t : (U *t* U)^t* = (U *t* 1%:M)^t* *m (1%:M *t* U)^t*.
  by rewrite {1}kron_UU_split2 trmx_mul map_mxM.
have -> : (U *t* U) *m tau *m (U *t* U)^t*
    = (1%:M *t* U) *m ((U *t* 1%:M) *m tau *m (U *t* 1%:M)^t*) *m (1%:M *t* U)^t*.
  rewrite {1}kron_UU_split2 Hsplit_t.
  by rewrite !mulmxA.
rewrite ptraceL_kron1R_conj.
by rewrite ptraceL_kron1_unitary.
Qed.

(** ** Unitarity of a Kronecker product, at unequal dimensions

    [kron_unitary] above only handles [U *t* U], the case
    [QuantumOptimalTransport.T_unitary_inv] needs. The stabilized cost
    [Ts]'s invariance ([QuantumOptimalTransport.Ts_unitary_inv]) instead
    needs to conjugate a state on [ℂ^d ⊗ ℂ^D] by [U *t* 1%:M], a unitary
    built from two different factors of possibly different dimensions --
    hence the more general facts here, of which [kron_unitary]/[kron1mx]
    are the special case [m = n], [A = B]. *)

(** [mxvec_index]'s joint injectivity, generalized from [mxvec_index_inj]
    (which fixes both factors at a common dimension [d]) to two possibly
    different dimensions [m], [n]. *)
Lemma mxvec_index_inj2 (m n : nat) (i k : 'I_m) (j l : 'I_n) :
  (mxvec_index i j == mxvec_index k l) = (i == k) && (j == l).
Proof.
apply/eqP/andP => [eq_mvi | [/eqP -> /eqP ->]//].
have /(congr1 enum_val) : enum_rank (i, j) = enum_rank (k, l).
  by apply: cast_ord_inj eq_mvi.
by rewrite !enum_rankK => -[-> ->].
Qed.

(** The Kronecker product of two identities of possibly different
    dimensions is the identity, generalizing [kron1mx]. *)
Lemma kron1mx2 (m n : nat) : (1%:M : 'M[C]_m) *t* (1%:M : 'M[C]_n) = 1%:M.
Proof.
apply/matrixP => a b.
case/mxvec_indexP: a => i1 i2.
case/mxvec_indexP: b => j1 j2.
rewrite kronmxE !mxE mxvec_index_inj2 -natrM mulnb.
by [].
Qed.

(** The identity matrix is (trivially) unitary. *)
Lemma unitary1 (n : nat) : (1%:M : 'M[C]_n) \is unitarymx.
Proof.
apply/unitarymxP.
have -> : (1%:M : 'M[C]_n)^t* = 1%:M.
  by apply/matrixP => i j; rewrite !mxE eq_sym conjC_nat.
by rewrite mulmx1.
Qed.

(** The Kronecker product of two unitary matrices of possibly different
    dimensions is unitary, generalizing [kron_unitary]. *)
Lemma kron_unitary2 (m n : nat) (A : 'M[C]_m) (B : 'M[C]_n) :
  A \is unitarymx -> B \is unitarymx -> (A *t* B) \is unitarymx.
Proof.
move=> HA HB.
apply/unitarymxP.
rewrite kron_trmxC kron_mulmx.
move/unitarymxP: HA => ->.
move/unitarymxP: HB => ->.
exact: kron1mx2.
Qed.

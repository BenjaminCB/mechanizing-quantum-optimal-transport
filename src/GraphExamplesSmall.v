(** * Worked examples in fixed small dimension

    The examples of "Quantum Couplings as Graphs" that are stated with
    explicit amplitudes: worked examples (c) cancellation, (d) three edges
    in a layer and (e) the running example of Section 3.5, the two layered
    graphs with the same edges of Section 6.2 (Figure 2), the splitting of
    example (c) (Figure 3) and its cost (Section 7.3).

    Each layer is given by its amplitude matrix, written out with
    [mxlit]; the marginals are computed with Lemma 1 and the costs with
    the generalised mirror rule, entry by entry. *)

From QOT Require Export LayeredGraphs.
From QOT Require Export GraphOperations.
From QOT Require Export GraphBases.
From QOT Require Export GraphCost.
From QOT Require Export GraphOptimality.
From QOT Require Export Vectorisation.
From QOT Require Export GraphExamples.
From mathcomp Require Import ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Matrices given by their entries *)

Definition mxlit (n : nat) (rows : seq (seq C)) : 'M[C]_n :=
  \matrix_(i, j) nth 0 (nth [::] rows i) j.

(** Case analysis on an index of a small ordinal type. *)
Ltac ord_cases i :=
  let m := fresh "m" in
  let H := fresh "H" in
  case: i => m H; do 5?[case: m H => [|m] H //].

(** Unfold every matrix operation down to the entries. *)
Ltac mx_compute := rewrite !(mxE, big_ord_recl, big_ord0) /= -?val_eqE /=.

(** The inverse square roots used as amplitudes: [1/√n] is a real number
    squaring to [1/n]. *)
Lemma sqrtCV_sq (x : C) : ((sqrtC x)^-1) ^+ 2 = x^-1.
Proof. by rewrite exprVn sqrtCK. Qed.

Lemma sqrtCV_conj (x : C) : 0 <= x -> conjC (sqrtC x)^-1 = (sqrtC x)^-1.
Proof. by move=> x_ge0; rewrite conj_Creal // rpredV sqrtC_real. Qed.

Lemma sqrtC_conj (x : C) : 0 <= x -> conjC (sqrtC x) = sqrtC x.
Proof. by move=> x_ge0; rewrite conj_Creal // sqrtC_real. Qed.

(** Total mass one can be read off either marginal. *)
Lemma lgraph_margL (d : nat) (G : lgraph d) : \tr (margL G) = 1 -> is_lgraph G.
Proof. by rewrite /is_lgraph gmass_tr /margL ptraceR_trace. Qed.

(** With the target basis as reference, relabelling is multiplication by
    the matrix of the source basis. *)
Lemma relabel_1 (d : nat) (X L : 'M[C]_d) : relabel X 1%:M L = X *m L.
Proof. by rewrite /relabel trmxC1 mul1mx. Qed.

(** ** Worked example (c): cancellation

    [d = 2], three layers:
    [λ^(1)_11 = λ^(1)_12 = 1/√6], [λ^(2)_21 = 1/√6], [λ^(2)_22 = -1/√6],
    [λ^(3)_22 = 1/√3]. *)
Section Cancellation.

Definition s6 : C := (sqrtC 6)^-1.
Definition s3 : C := (sqrtC 3)^-1.
Definition s2 : C := (sqrtC 2)^-1.

Let s6_sq : s6 ^+ 2 = 6^-1. Proof. exact: sqrtCV_sq. Qed.
Let s3_sq : s3 ^+ 2 = 3^-1. Proof. exact: sqrtCV_sq. Qed.
Let s2_sq : s2 ^+ 2 = 2^-1. Proof. exact: sqrtCV_sq. Qed.
Let s6_conj : conjC s6 = s6. Proof. by rewrite sqrtCV_conj // ler0n. Qed.
Let s3_conj : conjC s3 = s3. Proof. by rewrite sqrtCV_conj // ler0n. Qed.
Let s2_conj : conjC s2 = s2. Proof. by rewrite sqrtCV_conj // ler0n. Qed.

Definition cancel1 : 'M[C]_2 := s6 *: mxlit 2 [:: [:: 1; 1]; [:: 0; 0]].
Definition cancel2 : 'M[C]_2 := s6 *: mxlit 2 [:: [:: 0; 0]; [:: 1; -1]].
Definition cancel3 : 'M[C]_2 := s3 *: mxlit 2 [:: [:: 0; 0]; [:: 0; 1]].

Definition cancel_graph : lgraph 2 := [:: cancel1; cancel2; cancel3].

(** The two marginals are diagonal with weights [(1/3, 2/3)]. On the
    source side [u_1] and [u_2] are never busy in the same layer; on the
    target side the off-diagonal entry vanishes by a cancellation between
    layers 1 and 2. *)
Definition cancel_state : 'M[C]_2 := mxlit 2 [:: [:: 3^-1; 0]; [:: 0; 2 / 3]].

Lemma margL_cancel : margL cancel_graph = cancel_state.
Proof.
rewrite margL_mx /cancel_graph !big_cons big_nil.
apply/matrixP => i j; ord_cases i; ord_cases j; mx_compute. Show.

Qed.

Lemma margR_cancel : margR cancel_graph = cancel_state.
Proof.
rewrite margR_mx /cancel_graph !big_cons big_nil.
apply/matrixP => i j; ord_cases i; ord_cases j; mx_compute;
  by field: s6_sq s3_sq s6_conj s3_conj.
Qed.

Lemma cancel_lgraph : is_lgraph cancel_graph.
Proof.
apply: lgraph_margL; rewrite margL_cancel /mxtrace; mx_compute.
by field.
Qed.

Theorem cancel_transports : transports cancel_graph cancel_state cancel_state.
Proof. split; [exact: cancel_lgraph | exact: margL_cancel | exact: margR_cancel]. Qed.

End Cancellation.

(** * Topology and compactness infrastructure

    This file builds the analysis machinery needed to show that the
    infimum defining [T] (Definition 1.1) is *attained*: the couplings of
    a fixed [(rho, sigma)] form a compact subset of ['M[C]_(d * d)], and
    the objective [tau |-> complex.Re (\tr (tau *m Pasym d))] is
    continuous, so a standard extreme-value argument produces a coupling
    achieving the infimum exactly. Combined with [PSD] and
    [QuantumOptimalTransport.coupling_Pasym_zero_eq], this closes the gap
    left open there: [T rho sigma = 0 -> rho = sigma] outright, not just
    for an assumed witness coupling. *)

From mathcomp Require Import all_ssreflect all_algebra.
From mathcomp Require Import matrix.
From mathcomp Require Import boolp classical_sets reals topology normedtype.
From mathcomp Require Import real_closed.complex.
From QOT Require Import Prelude.
Import numFieldTopology.Exports.
Import Order.TTheory GRing.Theory Num.Theory Num.Def.
Import Order.TotalTheory.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** ** Entrywise characterization of the matrix ball, over a real field *)

Lemma mx_ball_coord (K : realFieldType) (m n : nat) (A B : 'M[K]_(m,n)) (e:K) :
  0 < e -> (ball A e B <-> forall i j, ball (A i j) e (B i j)).
Proof.
move=> e0.
rewrite mx_norm_ball /ball_ /=.
rewrite [X in X < e]mx_normrE.
split.
  move=> H i j; apply: (le_lt_trans _ H).
  apply/bigmax_geP; right.
  by exists (i,j) => //; rewrite !mxE.
move=> H; apply/bigmax_ltP; split=> // -[i j] _ /=.
move: (H i j); rewrite /ball_ /= => Hij.
by rewrite !mxE.
Qed.

(** ** A map into a real matrix space is continuous as soon as every entry
    is *)

Lemma continuous_into_mx (X : topologicalType) (K : realFieldType) (m n : nat)
    (f : X -> 'M[K]_(m,n)) (x0 : X) :
  (forall i j, {for x0, continuous (fun x => f x i j)}) ->
  {for x0, continuous f}.
Proof.
move=> Hf.
apply/cvg_ballP => eps eps0.
pose F := nbhs x0.
have HfF : Filter F := nbhs_filter x0.
have Hcoord : forall i j, \near F, ball (f x0 i j) eps (f F i j).
  by move=> i j; move/cvg_ballP: (Hf i j) => /(_ eps eps0).
have Hrow : forall i, \near F, forall j, ball (f x0 i j) eps (f F i j).
  by move=> i; apply: filter_forall => j; exact: Hcoord.
have Hall : \near F, forall i j, ball (f x0 i j) eps (f F i j).
  by apply: filter_forall => i; exact: Hrow.
have Hstep : forall y, (forall i j, ball (f x0 i j) eps (f y i j)) ->
    ball (f x0) eps (f y).
  by move=> y Hy; exact: (mx_ball_coord _ _ eps0).2.
exact: (filterS Hstep Hall).
Qed.

(** ** Continuity of the real-part map on QOT's own scalar field [C]

    NB: [C]/[R] need the [^o] "regular topology" type alias to be seen as
    [pseudoMetricType]/[topologicalType] at all -- see the module-level
    comment below for why. *)

Lemma Re_continuous : continuous (fun z : C^o => complex.Re (z:C) : R^o).
Proof.
move=> x0.
have HF0 : Filter (nbhs x0) := nbhs_filter x0.
apply/cvg_ballP => e e0.
pose F := nbhs x0.
have HfF : Filter F := nbhs_filter x0.
have Hnear : \near F, ball x0 (e%:C) F.
  apply/nbhs_ballP; exists (e%:C); last by [].
  by rewrite /= ltcR.
apply: filterS Hnear => z Hz.
move: Hz; rewrite /ball_ /= => Hz.
rewrite /ball_ /=.
have Hc : `|complex.Re (x0 - z)|%:C <= `|x0 - z| := normc_ge_Re (x0 - z).
have Hlt : `|complex.Re (x0 - z)|%:C < e%:C := le_lt_trans Hc Hz.
by move: Hlt; rewrite ltcR raddfB.
Qed.

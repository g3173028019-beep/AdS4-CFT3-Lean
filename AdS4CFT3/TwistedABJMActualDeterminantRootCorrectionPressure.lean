import AdS4CFT3.TwistedABJMActualPreconditionedDeterminantComparison
import AdS4CFT3.TwistedABJMActualAllGenusSupportEntropy
/-! # The actual original determinant correction is pressure-subleading

For any sequence of genuine matter-regular log centers and comparison
points with a common rank-wise preconditioner at the two points and a
fixed defect c<1, their original off-shell determinant log moduli differ
by at most O(N log N). Dividing by N√N gives zero. In particular a root
certified by the previous finite quantitative root constructions does
not introduce an uncontrolled leading determinant-pressure correction.
The theorem compares the original microscopic determinant, not the
full handle or the signed complete Bethe sum.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Complex

theorem actual_factorial_double_rank_log_bound(N:ℕ)(hN:0<N):
    Real.log (Nat.factorial (2*N):ℝ)≤
      2*(N:ℝ)*(Real.log 2+Real.log ((N:ℝ)+1)):=by
  have F:(Nat.factorial (2*N):ℝ)≤((2*N:ℕ):ℝ)^(2*N):=by
    exact_mod_cast Nat.factorial_le_pow (2*N)
  have P:0<(Nat.factorial (2*N):ℝ):=by exact_mod_cast Nat.factorial_pos (2*N)
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have E:=Real.log_le_log P F
  rw [Real.log_pow] at E
  push_cast at E
  have M:Real.log (2*(N:ℝ))≤Real.log 2+Real.log ((N:ℝ)+1):=by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (N:ℝ)+1≠0)]
    exact Real.log_le_log (by positivity) (by linarith)
  exact E.trans (mul_le_mul_of_nonneg_left M (by positivity))

theorem actual_preconditioned_original_determinant_pressure_correction
    (k:ℕ)(τ:ℕ→ℂ)(Y:ℕ→Flavors)(l w:(N:ℕ)→CoeffPoint N)
    (B:(N:ℕ)→CoeffPoint N→L[ℂ]CoeffPoint N)
    (ny:∀N a,Y N a≠0)(R:∀N,actualLogChartRegular (Y N) (l N))
    (W:∀N,actualLogChartRegular (Y N) (w N))
    {c:ℝ≥0}(c1:c<1)
    (Ql:∀N,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) (l N))‖₊≤c)
    (Qw:∀N,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) (w N))‖₊≤c):
    Tendsto (fun N:ℕ=>
      |Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (w N)))
          (upperTuple (actualExpCartanLogPoint (w N)))).det‖-
        Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (l N)))
          (upperTuple (actualExpCartanLogPoint (l N)))).det‖|/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  let C:ℝ:=Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ))
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have E:=(((tendsto_const_nhds (x:=Real.log 2)).div_atTop hs).add
      actual_log_rank_plus_one_over_sqrt).const_mul 4
  have E':=E.add (((tendsto_const_nhds (x:=C)).div_atTop hs).const_mul 2)
  simp only [mul_zero,add_zero] at E'
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (abs_nonneg _) (by positivity))) _ E'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  have hn:0<(N:ℝ):=by exact_mod_cast H
  have sn:0<Real.sqrt N:=Real.sqrt_pos_of_pos hn
  have G:=actual_preconditioned_original_log_det_comparison (ny N) (l N) (w N) (R N) (W N)
    (B N) c1 (Ql N) (Qw N)
  have F:=actual_factorial_double_rank_log_bound N H
  have K:|Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (w N)))
          (upperTuple (actualExpCartanLogPoint (w N)))).det‖-
        Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (l N)))
          (upperTuple (actualExpCartanLogPoint (l N)))).det‖|≤
      4*(N:ℝ)*(Real.log 2+Real.log ((N:ℝ)+1))+2*(N:ℝ)*C:=by
    dsimp [C]
    linarith
  change _≤4*(Real.log 2/Real.sqrt N+Real.log ((N:ℝ)+1)/Real.sqrt N)+2*(C/Real.sqrt N)
  calc
    _≤(4*(N:ℝ)*(Real.log 2+Real.log ((N:ℝ)+1))+2*(N:ℝ)*C)/((N:ℝ)*Real.sqrt N):=
      div_le_div_of_nonneg_right K (mul_pos hn sn).le
    _=_:=by field_simp [hn.ne',sn.ne'] <;> ring

#print axioms actual_preconditioned_original_determinant_pressure_correction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

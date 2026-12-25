import AdS4CFT3.TwistedABJMActualSplitAngularDetNormalized
import AdS4CFT3.TwistedABJMActualSplitSignedHandleReduction
import AdS4CFT3.TwistedABJMActualPairedJacobianSchur
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# The only remaining exact physical determinant is the radial Schur block

The original multiplicative Jacobian at the active Bethe root
equals the log Jacobian. Combining its real Schur factorization
with the proved physical angular normalization gives exactly
Jbar=det Hnorm · det Schur. Therefore all angular wall factors
are controlled, and their contribution to the true universal
handle pressure vanishes at N sqrt N for arbitrary positive
balanced physical doublets, including their collapsed cases.
-/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Finset Filter
variable {N k:ℕ}

theorem actual_split_pole_removed_Schur(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
    (Act:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ))):
    let g:=actualSplitPairedSlope (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ
    actualSplitPoleRemovedDet k θ x δ=(pairedNormalizedH g).det*(pairedCSSchur (k:ℝ) g).det:=by
  dsimp only
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let g:=actualSplitPairedSlope a b x δ
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  have Param:actualSplitNaturalParameters a b:=(actual_split_centered_parameters θ P Bal).1
  have D:∀i j,0<pairedEdgeD g i j:=actual_split_paired_slope_dissipates a b Param x δ OK
  obtain ⟨H,S,E⟩:=actual_split_paired_logdet_positive_factors hk θ P Bal x δ OK
  change 0<(pairedCSH g).det at H
  change 0<(pairedCSSchur (k:ℝ) g).det at S
  change (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det=
    (((pairedCSH g).det*(pairedCSSchur (k:ℝ) g).det:ℝ):ℂ) at E
  have Diag(i:Fin N):2*actualSplitDiagonalDiss a b (δ i)=pairedSelfWeight g i:=by
    unfold pairedSelfWeight pairedEdgeD g actualSplitPairedSlope actualSplitDiagonalDiss
    simp only [g,Matrix.of_apply]
    rw [show actualPairedAngleAvg δ i i=δ i by unfold actualPairedAngleAvg;ring,
      show actualPairedRadialDiff x i i=0 by simp [actualPairedRadialDiff]]
  change ‖(originalJacobian k 1 Y (lowerTuple z) (upperTuple z)).det‖/
    (∏i:Fin N,2*actualSplitDiagonalDiss a b (δ i))=_
  rw [original_on_solutions Act.1.2.2.2,E,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos H S)]
  simp_rw [Diag]
  rw [paired_H_normalized_factor g D]
  have WP:0<∏i:Fin N,pairedSelfWeight g i:=prod_pos (fun i _=>mul_pos (by norm_num) (D i i))
  field_simp [WP.ne'] <;>rfl

theorem actual_split_angular_log_rate(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (x δ:(N:ℕ)→ActualPairedRealPoint N)(OK:∀N,δ N∈actualSplitPairedAllowed N a b):
    Tendsto (fun N:ℕ=>Real.log (pairedNormalizedH (actualSplitPairedSlope a b (x N) (δ N))).det/
      ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  let C:=actualSplitAngularRowRatio a b
  have C0:0≤C:=by
    unfold C actualSplitAngularRowRatio
    have R:0≤max (a/b) (b/a):=(div_nonneg P.1.le P.2.2.1.le).trans (le_max_left ..)
    positivity
  have B(N:ℕ):1≤(pairedNormalizedH (actualSplitPairedSlope a b (x N) (δ N))).det ∧
      (pairedNormalizedH (actualSplitPairedSlope a b (x N) (δ N))).det≤(1+(N:ℝ)^2*C/2)^N:=
    (actual_split_normalized_angular_factor a b P (x N) (δ N) (OK N)).2
  have hn:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hs:Tendsto (fun n:ℕ=>Real.sqrt n) atTop atTop:=Real.tendsto_sqrt_atTop.comp hn
  have g:Tendsto (fun n:ℝ=>Real.log n/Real.sqrt n) atTop (𝓝 0):=by
    simpa only [Real.sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).tendsto_div_nhds_zero
  have H:Tendsto (fun n:ℕ=>Real.log n/Real.sqrt n) atTop (𝓝 0):=g.comp hn
  have hc:Tendsto (fun n:ℕ=>Real.log (1+C/2)/Real.sqrt n) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hs
  have up:Tendsto (fun n:ℕ=>Real.log (1+C/2)/Real.sqrt n+2*(Real.log n/Real.sqrt n)) atTop (𝓝 0):=by
    simpa using hc.add (H.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_nonneg (Real.log_nonneg (B N).1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have NN:0<(N:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have N1:1≤(N:ℝ):=by exact_mod_cast hN
    have SS:0<Real.sqrt (N:ℝ):=Real.sqrt_pos.2 NN
    have CP:0<1+C/2:=by linarith
    have M:1+(N:ℝ)^2*C/2≤(1+C/2)*(N:ℝ)^2:=by nlinarith
    have lg:=Real.log_le_log (by linarith [(B N).1]) (B N).2
    rw [Real.log_pow] at lg
    have lg2:=Real.log_le_log (show 0<1+(N:ℝ)^2*C/2 by positivity) M
    rw [Real.log_mul CP.ne' (pow_ne_zero _ NN.ne'),Real.log_pow] at lg2
    calc
      _≤((N:ℝ)*Real.log (1+(N:ℝ)^2*C/2))/((N:ℝ)*Real.sqrt N):=
        div_le_div_of_nonneg_right lg (by positivity)
      _=Real.log (1+(N:ℝ)^2*C/2)/Real.sqrt N:=by field_simp
      _≤(Real.log (1+C/2)+2*Real.log N)/Real.sqrt N:=
        div_le_div_of_nonneg_right (by simpa using lg2) SS.le
      _=_:=by ring

#print axioms actual_split_pole_removed_Schur
#print axioms actual_split_angular_log_rate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

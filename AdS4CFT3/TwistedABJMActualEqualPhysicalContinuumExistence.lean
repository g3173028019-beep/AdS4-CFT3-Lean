import AdS4CFT3.TwistedABJMActualEqualPhysicalContinuumBudget
import AdS4CFT3.TwistedABJMActualEqualPhysicalShell
import AdS4CFT3.TwistedABJMActualEqualPhysicalAggregateTail
/-! # The compactness estimates hold on genuine active original Bethe roots

The same controlled stationary saddle, not a separately chosen
root, has the new radial moment, unit-bin L² and microscopic
shell estimates. Recover its actual original integer-label
equations and active physical handle using the existing strict
strip and distinct exponential-root arguments. This couples the
microscopic compactness to genuine finite-rank existence.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_equal_controlled_saddle_active(hk:0<k)(hN:0<N)
    (S:ActualEqualPairedControlledSaddle N k):
    actualPrincipalIntegerLabel k 0 actualEqualPrincipalAngles
      (actualEqualPairedCartan k S.x S.δ) (actualTriangularPhaseLabels N)∧
    ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity actualEqualPrincipalAngles)
      (actualExpCartanLogPoint (actualEqualPairedCartan k S.x S.δ)):=by
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  let w:=actualEqualPairedCartan k S.x S.δ
  let n:=actualTriangularPhaseLabels N
  have V:actualPrincipalIntegerLabel k 0 actualEqualPrincipalAngles w n:=
    actual_equal_paired_full_label hk S.x S.δ A
      (actual_equal_paired_saddle_radial_stationarity S)
      (actual_equal_paired_saddle_angle_stationarity S)
  have W:actualPrincipalCartanStrip actualEqualPrincipalAngles w:=
    actual_fixed_angular_cartan_in_strip _ _ _ (actual_equal_paired_cartan_allowed k S.δ A)
  have Dist:actualLogChartDistinct w:=by
    apply actual_principal_distinct_labels_distinct_exponential_roots k 0 actualEqualPrincipalAngles w ⟨0,hN⟩
      actual_equal_principal_angles_positive W n V
    · intro i j E
      change (i.val:ℤ)-(N:ℤ)=(j.val:ℤ)-(N:ℤ) at E
      exact Fin.ext (by omega)
    · intro i j E
      change -(i.val:ℤ)-1= -(j.val:ℤ)-1 at E
      exact Fin.ext (by omega)
  have Sol:solutions k (Complex.exp 0) (actualPhysicalAngleFugacity actualEqualPrincipalAngles)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w)):=
    (actual_principal_vacuum_iff_labels k 0 actualEqualPrincipalAngles w W).mpr ⟨n,V⟩
  exact ⟨V,by simpa only [Complex.exp_zero] using
    actual_principal_strict_vacuum_active hk 0 actualEqualPrincipalAngles w W Dist Sol⟩

theorem actual_equal_angle_active_compactness(hk:0<k)(hN:0<N):
    ∃S:ActualEqualPairedControlledSaddle N k,
    ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity actualEqualPrincipalAngles)
      (actualExpCartanLogPoint (actualEqualPairedCartan k S.x S.δ))∧
    (∑i:Fin N,|S.x i|)≤(8*actualEqualEnergyCapConstant k/(k:ℝ))*(N:ℝ)*Real.sqrt (N:ℝ)∧
    (∑m∈actualEqualPhysicalBinSupport S.x,((actualEqualPhysicalBinFiber S.x m).card:ℝ)^2)≤
      (actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2)*(N:ℝ)*Real.sqrt (N:ℝ)∧
    (∀a b:ℝ,a≤b→
      (((actualEqualPhysicalInterval S.x (Real.sqrt (N:ℝ)*a) (Real.sqrt (N:ℝ)*b)).card:ℝ)/(N:ℝ))^2≤
        (actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2)*(b-a+2/Real.sqrt (N:ℝ)))∧
    (∀R:ℝ,0<R→((actualEqualPhysicalOuterLabels S.x R).card:ℝ)/(N:ℝ)≤
      (8*actualEqualEnergyCapConstant k/(k:ℝ))/R)∧
    (∑i:Fin N,∑j:Fin N,Real.exp (-|S.x j-S.x i|))≤
      Real.pi*actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ)∧
    (∀c:ℝ,∀n:ℕ,((radialUnitShell S.x c n).card:ℝ)≤2*Real.sqrt
      (actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ)/actualEqualCentralPhaseDefect 2)):=by
  obtain ⟨S⟩:=actual_equal_paired_controlled_saddle_exists hk hN
  exact ⟨S,(actual_equal_controlled_saddle_active hk hN S).2,
    actual_equal_physical_first_moment hN hk S,
    actual_equal_physical_histogram_l2 hN S,
    fun _ _ H=>actual_equal_physical_scaled_interval_mass hN S H,
    fun _ H=>actual_equal_physical_scaled_tail_mass hN hk S H,
    actual_equal_physical_aggregate_exponential hN S,
    actual_equal_physical_shell_bound hN S⟩

#print axioms actual_equal_angle_active_compactness
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

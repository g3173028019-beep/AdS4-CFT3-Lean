import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularFourth
/-!
# Genuine one-sided third and fourth extremal master derivatives

The closed continuous higher jet supplies actual one-sided
ordinary derivatives at the future horizon, not merely values
assigned to extend the exterior derivative functions.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

theorem ext_third_actual_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (R:Polar.Regular 3 K c s Y D):
    HasDerivWithinAt (filledAccel 3 K c s Y D) (masterThird 3 K c s Y D 1)
      (Iic 1) 1:=by
  have A:=ext_regular_fourth K0 rt S s0 R
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
    (fun x X=>(A.thirdD x X).differentiableAt.differentiableWithinAt)
    ((A.second.accelC 1 (by norm_num)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))
  apply (end_right A.thirdC).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
  exact (A.thirdD x X).deriv.symm

theorem ext_fourth_actual_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (R:Polar.Regular 3 K c s Y D):
    HasDerivWithinAt (masterThird 3 K c s Y D) (masterFourth 3 K c s Y D 1)
      (Iic 1) 1:=by
  have A:=ext_regular_fourth K0 rt S s0 R
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
    (fun x X=>(A.fourthD x X).differentiableAt.differentiableWithinAt)
    ((A.thirdC 1 (by norm_num)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))
  apply (end_right A.fourthC).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
  exact (A.fourthD x X).deriv.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

import AdS4CFT3.ThermalHairHomogeneousStaticCutoffEnergy
import AdS4CFT3.ThermalHairHomogeneousStaticBFCountertermLimits

/-!
# The actual static BF metric-rate drift makes zero finite energy contribution

Both the background scalar and the forced perturbation can
carry nonzero logarithmic BF source. Their strong trace
pairs give O(√r) bounds for X and Y and a bounded N.
The true metric transverse UV rate behaves like r^-2.
Hence the curvature drift
    (F/r²−1)Y(N−3X/2)
is O(r^-1) and vanishes before taking the genuine finite
cutoff variation limit. No setting the background source
to zero or dropping a divergent product is permitted.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem static_BF_scaled_value_eq (v:ℝ→ℂ) (r:ℝ):
    staticBFScaledScalar v r=homogeneousBFValue (masterField v) r:=by
  unfold staticBFScaledScalar homogeneousBFValue masterField dynBFWeight
  ring

theorem actual_static_BF_curvature_drift_zero {P:PhysicalWeylProblem}
    (B:WeylBackground P) {φ v:ℝ→ℂ} {α β A D:ℂ}
    (Bg:HomogeneousBFTrace P.mu P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) α β)
    (Var:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) A D):
    Tendsto (fun r=>((scaledActualBlackening P r:ℂ)-1)*staticBFScaledScalar v r*
      (homogeneousBFNormal P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) r-
        (3/2:ℂ)*staticBFScaledScalar φ r)) atTop (𝓝 0):=by
  obtain ⟨C,a,Cp,ap,CB⟩:=actual_static_blackening_curvature_rate B
  obtain ⟨M,b,Mp,bp,MB⟩:=static_strong_BF_value_sqrt_bound B.mupos Bg
  obtain ⟨K,c,Kp,cp,KB⟩:=static_strong_BF_value_sqrt_bound B.mupos Var
  let t:=max (max a b) c
  let H:=3*C*K*M
  have Hp:0≤H:=by unfold H;positivity
  have tp:1<t:=cp.trans_le (le_max_right _ _)
  apply norm_inverse_power_bound_zero_limit Hp (a:=t)
  intro r hr
  have ra:a≤r:=(le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have rb:b≤r:=(le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have rc:c≤r:=(le_max_right _ _).trans hr
  have rp:=zero_lt_one.trans (tp.trans_le hr)
  have s1:1≤Real.sqrt r:=Real.one_le_sqrt.mpr (tp.trans_le hr).le
  obtain ⟨X,N⟩:=MB r rb
  have Y:‖staticBFScaledScalar v r‖≤K*Real.sqrt r:=by
    rw [static_BF_scaled_value_eq]
    exact (KB r rc).1
  have Z:‖homogeneousBFNormal P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) r-
      (3/2:ℂ)*staticBFScaledScalar φ r‖≤3*M*Real.sqrt r:=by
    calc
      _ ≤ ‖homogeneousBFNormal P.s (masterField φ)
          (masterOpticalNormal (realLift P.s) φ (realLift P.p)) r‖+
        ‖(3/2:ℂ)*staticBFScaledScalar φ r‖:=norm_sub_le _ _
      _ ≤ M+(3/2)*(M*Real.sqrt r):=by
        rw [norm_mul,static_BF_scaled_value_eq,show ‖(3/2:ℂ)‖=(3/2:ℝ) by norm_num]
        exact add_le_add N (mul_le_mul_of_nonneg_left X (by norm_num))
      _ ≤ 3*M*Real.sqrt r:=by
        have q:M≤M*Real.sqrt r:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left s1 Mp
        nlinarith
  have E:‖(scaledActualBlackening P r:ℂ)-1‖≤C/r^2:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real]
    exact CB r ra
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (C/r^2)*(K*Real.sqrt r)*(3*M*Real.sqrt r):=
      mul_le_mul (mul_le_mul E Y (norm_nonneg _) (by positivity)) Z (norm_nonneg _) (by positivity)
    _ = H/r:=by
      unfold H
      field_simp [rp.ne']
      nlinarith [Real.sq_sqrt rp.le]

#print axioms actual_static_BF_curvature_drift_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous

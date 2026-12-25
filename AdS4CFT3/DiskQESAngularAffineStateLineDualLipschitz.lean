import AdS4CFT3.DiskQESAngularAffineStateLineDualBounds

/-!
# Quantitative actual state-line stability of the exact optimal dual value
On the central half of any independent affine-state
segment with genuinely feasible endpoint currents,
the optimal physical dual cost is Lipschitz with
constant 2 max(B[j_-],B[j_+]). Convex interpolation
toward each endpoint bounds the two directed value
differences. This is a true stability theorem for
the original weak generalized-entropy infimum,
even when no unregularized physical QES is attained.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_affine_state_line_dual_value_lipschitz {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k)
    {s t : ℝ} (S : s∈Icc (-(1/2):ℝ) (1/2)) (T : t∈Icc (-(1/2):ℝ) (1/2)):
    |physicalAffineStateLineDualValue H P F G eps s-physicalAffineStateLineDualValue H P F G eps t|≤
      2*max (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)*|s-t| := by
  let f:=physicalAffineStateLineDualValue H P F G eps
  let C:=max (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)
  have C0:0≤C:=(actual_weak_dual_cost_nonneg j J.1).trans (le_max_left _ _)
  wlog O:s≤t generalizing s t
  · rw [abs_sub_comm (f s) (f t),abs_sub_comm s t]
    exact this T S (le_of_not_ge O)
  have S0:s∈Icc (-1:ℝ) 1:=⟨by linarith only [S.1],by linarith only [S.2]⟩
  have T0:t∈Icc (-1:ℝ) 1:=⟨by linarith only [T.1],by linarith only [T.2]⟩
  have B0:=actual_affine_state_line_dual_value_bound H P F G eps J K S0
  have B1:=actual_affine_state_line_dual_value_bound H P F G eps J K T0
  have EndP:=actual_affine_state_line_dual_value_bound H P F G eps J K (s:=1) (by norm_num)
  have EndM:=actual_affine_state_line_dual_value_bound H P F G eps J K (s:=-1) (by norm_num)
  let r:=(t-s)/(1-s)
  have Rden:0<1-s:=by linarith only [S.2]
  have R0:0≤r:=div_nonneg (sub_nonneg.mpr O) Rden.le
  have R1:r≤1:=(div_le_iff₀ Rden).mpr (by linarith only [T.2])
  have R2:r≤2*(t-s):=by
    apply (div_le_iff₀ Rden).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr O) (show 0≤1-2*s by linarith only [S.2])]
  have E:(1-r)*s+r*1=t:=by unfold r;field_simp [Rden.ne'];ring
  have A:=actual_affine_state_line_dual_value_convex H P F G eps J K S0 (t:=1) (by norm_num) R0 R1
  rw [E] at A
  change f t≤(1-r)*f s+r*f 1 at A
  have D:f t-f s≤2*C*(t-s):=by
    have P0:=mul_le_mul_of_nonneg_left EndP.2 R0
    have Q0:=mul_nonneg R0 B0.1
    have L:=mul_le_mul_of_nonneg_right R2 C0
    nlinarith only [A,P0,Q0,L]
  let q:=(t-s)/(t+1)
  have Qden:0<t+1:=by linarith only [T.1]
  have Q0:0≤q:=div_nonneg (sub_nonneg.mpr O) Qden.le
  have Q1:q≤1:=(div_le_iff₀ Qden).mpr (by linarith only [S.1])
  have Q2:q≤2*(t-s):=by
    apply (div_le_iff₀ Qden).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr O) (show 0≤2*t+1 by linarith only [T.1])]
  have E1:(1-q)*t+q*(-1)=s:=by unfold q;field_simp [Qden.ne'];ring
  have A1:=actual_affine_state_line_dual_value_convex H P F G eps J K T0 (t:=-1) (by norm_num) Q0 Q1
  rw [E1] at A1
  change f s≤(1-q)*f t+q*f (-1) at A1
  have D1:f s-f t≤2*C*(t-s):=by
    have P0:=mul_le_mul_of_nonneg_left EndM.2 Q0
    have Q0':=mul_nonneg Q0 B1.1
    have L:=mul_le_mul_of_nonneg_right Q2 C0
    nlinarith only [A1,P0,Q0',L]
  change |f s-f t|≤2*C*|s-t|
  rw [abs_of_nonpos (sub_nonpos.mpr O)]
  exact abs_le.mpr ⟨by linarith only [D],by linarith only [D1]⟩

#print axioms actual_affine_state_line_dual_value_lipschitz
end AdS4CFT3.DiskQES.Angular

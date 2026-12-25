import AdS4CFT3.ThermalHairHomogeneousStaticForcedBFEuler
import AdS4CFT3.ThermalHairHomogeneousStrongBFSubtraction
import AdS4CFT3.ThermalHairHomogeneousStaticForcingUVRate

/-!
# Exact forced resonance-subtracted BF rows and integrable source bound

For Y=X−L N with L=log(r/μ), the independent static
thermal charge adds (−L QBF,QBF) to the checked homogeneous
integrating-factor pair. The genuine background source
Q=2J(rp)' satisfies Q=O(r^-2); physical S/r²→1.
Consequently both forced resonance-subtracted contributions
are O(r^-3), with no pole in the AdS UV region. This is
the actual physical forced equation, not an arbitrary
affine response function at the boundary.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_forced_subtracted_BF_rows {P:PhysicalWeylProblem} (B:WeylBackground P)
    {J:ℂ} {ψ η:ℝ→ℂ}
    (H:ForcedRealOpticalRows P.R P.s (actualHomogeneousPotential P) (actualStaticThermalLoad P J) ψ η)
    {r:ℝ} (hr:P.R<r):
    let Y:=homogeneousBFSubtracted P.mu P.s ψ η
    let N:=homogeneousBFNormal P.s ψ η
    HasDerivAt Y (subtractedValueRow P 0 Y N r-dynBFLog P.mu r*actualStaticBFDrive P J r) r∧
      HasDerivAt N (subtractedSlopeRow P 0 Y N r+actualStaticBFDrive P J r) r:=by
  obtain ⟨Xj,Nj⟩:=actual_static_forced_BF_euler_rows B H hr
  let Y:=homogeneousBFSubtracted P.mu P.s ψ η
  let N:=homogeneousBFNormal P.s ψ η
  have L:=actual_homogeneous_BF_log_jet (B.exterior.radius.trans hr) B.mupos
  have eq:homogeneousBFValue ψ r=Y r+dynBFLog P.mu r*N r:=by
    unfold Y N homogeneousBFSubtracted
    ring
  have Q:HasDerivAt N (subtractedSlopeRow P 0 Y N r+actualStaticBFDrive P J r) r:=by
    unfold subtractedSlopeRow
    rw [←eq]
    exact Nj
  refine ⟨?_,Q⟩
  apply (Xj.fun_sub (L.fun_mul Q)).congr_deriv
  unfold subtractedValueRow N
  ring

theorem actual_static_BF_drive_tail_bound {P:PhysicalWeylProblem}
    (B:WeylBackground P) (J:ℂ):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,
      ‖actualStaticBFDrive P J r‖≤C/r^3∧
      ‖dynBFLog P.mu r*actualStaticBFDrive P J r‖≤C/r^3:=by
  obtain ⟨C,b,Cp,bp,Q⟩:=actual_static_thermal_forcing_tail_bound B J
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  obtain ⟨c,A⟩:=eventually_atTop.mp ((S.eventually
    (Ioi_mem_nhds (by norm_num:(1/2:ℝ)<1))).and (actual_BF_log_sqrt_bound B.mupos))
  let a:=max b c
  have ap:max P.R 1<a:=bp.trans_le (le_max_left _ _)
  refine ⟨2*C,a,mul_nonneg (by norm_num) Cp,ap,?_⟩
  intro r hr
  have rb:b≤r:=(le_max_left _ _).trans hr
  have rc:c≤r:=(le_max_right _ _).trans hr
  have r1:1<r:=((le_max_right P.R 1).trans_lt ap).trans_le hr
  have rp:0<r:=zero_lt_one.trans r1
  obtain ⟨low,log⟩:=A r rc
  have ss:0<P.s r:=by
    have h:1/2*r^2<P.s r:=(lt_div_iff₀ (sq_pos_of_pos rp)).mp low
    exact (mul_pos (by norm_num) (sq_pos_of_pos rp)).trans h
  have inv:1/P.s r≤2/r^2:=by
    apply (div_le_iff₀ ss).mpr
    have h:1/2*r^2<P.s r:=(lt_div_iff₀ (sq_pos_of_pos rp)).mp low
    have q:1≤2*P.s r/r^2:=(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith)
    convert q using 1 <;> ring
  have db:‖actualStaticBFDrive P J r‖≤Real.sqrt r*(2/r^2)*(C/r^2):=by
    unfold actualStaticBFDrive
    rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg ss.le,div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [one_div] using inv) (Real.sqrt_nonneg _))
      (Q r rb) (norm_nonneg _) (by positivity)
  have s1:1≤Real.sqrt r:=Real.one_le_sqrt.mpr r1.le
  have tail:Real.sqrt r*‖actualStaticBFDrive P J r‖≤2*C/r^3:=by
    calc
      _ ≤ Real.sqrt r*(Real.sqrt r*(2/r^2)*(C/r^2)):=mul_le_mul_of_nonneg_left db (Real.sqrt_nonneg _)
      _ = 2*C/r^3:=by field_simp [rp.ne'];nlinarith [Real.sq_sqrt rp.le]
  constructor
  · exact ((one_mul ‖actualStaticBFDrive P J r‖).symm.le.trans
      (mul_le_mul_of_nonneg_right s1 (norm_nonneg _))).trans tail
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right log (norm_nonneg _)).trans tail

#print axioms actual_static_forced_subtracted_BF_rows
#print axioms actual_static_BF_drive_tail_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous

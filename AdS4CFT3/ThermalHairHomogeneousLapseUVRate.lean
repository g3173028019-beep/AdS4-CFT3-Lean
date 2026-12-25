import AdS4CFT3.ThermalHairHomogeneousScalarGradientBFRate

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_homogeneous_background_gradient_tail {P:PhysicalWeylProblem}
    (B:WeylBackground P):
    ∃C a:ℝ,0≤C∧1<a∧∀r≥a,‖P.p r‖≤C/r^2:=by
  have Q:Tendsto (fun r=>r^2*P.p r) atTop (𝓝 0):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 3
  obtain ⟨C,Cp,H⟩:=finite_endpoint_bound Q
  obtain ⟨a,A⟩:=eventually_atTop.mp (H.and (eventually_gt_atTop (1:ℝ)))
  refine ⟨C,a,Cp,(A a le_rfl).2,?_⟩
  intro r hr
  have B:=A r hr
  have rp:=zero_lt_one.trans B.2
  have e:=B.1
  rw [norm_mul,norm_pow,Real.norm_of_nonneg rp.le] at e
  exact (le_div_iff₀ (sq_pos_of_pos rp)).mpr (by simpa only [mul_comm] using e)

theorem actual_homogeneous_lapse_gradient_tail_bound {P:PhysicalWeylProblem}
    (B:WeylBackground P)
    {ψ η:ℝ→ℂ} {α β:ℂ} (BF:HomogeneousBFTrace P.mu P.s ψ η α β):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,‖lapseModeGradient P ψ η r‖≤C/r^3:=by
  have sn:∀ᶠ r in atTop,P.s r≠0:=(eventually_gt_atTop P.R).mono
    (fun r hr=>Complex.ofReal_ne_zero.mp (B.geom.nonzeroSpeed r hr))
  obtain ⟨C,a,Cp,ap,A⟩:=actual_homogeneous_scalar_gradient_BF_decay B.mupos BF sn
  obtain ⟨D,b,Dp,bp,E⟩:=actual_homogeneous_background_gradient_tail B
  let t:=max (max a b) (P.R+1)
  have tp:max P.R 1<t:=max_lt_iff.mpr ⟨(lt_add_one P.R).trans_le (le_max_right _ _),
    ap.trans_le ((le_max_left a b).trans (le_max_left _ _))⟩
  let K:=2*P.g*D*C
  have gp:0<P.g:=B.gpos
  have Kp:0≤K:=by dsimp [K];positivity
  refine ⟨K,t,Kp,tp,?_⟩
  intro r hr
  have ra:a≤r:=(le_max_left a b).trans ((le_max_left _ _).trans hr)
  have rb:b≤r:=(le_max_right a b).trans ((le_max_left _ _).trans hr)
  have rp:0<r:=zero_lt_one.trans (ap.trans_le ra)
  unfold lapseModeGradient realLift
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg B.gpos.le,Real.norm_of_nonneg rp.le]
  calc
    _ ≤ 2*P.g*r*(D/r^2)*(C/r^2):=
      mul_le_mul (mul_le_mul_of_nonneg_left (E r rb) (by positivity)) (A r ra) (norm_nonneg _) (by positivity)
    _ = K/r^3:=by field_simp [rp.ne'];unfold K;ring

#print axioms actual_homogeneous_lapse_gradient_tail_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous

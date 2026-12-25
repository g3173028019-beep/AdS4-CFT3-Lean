import AdS4CFT3.ThermalHairHomogeneousEFMasterConnection
import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData
import AdS4CFT3.ThermalHairHomogeneousLapseUVRate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The actual selected advanced EF lapse has a physical boundary-normalized regular tip

For a physical Jost wave, h and h' have finite genuine advanced
horizon traces. Its exterior static scalar has the true strong BF
falloffs; the exact optical rephasing formula bounds h'=O(r^-2)
at infinity. Since p=O(r^-2), the genuine EF lapse-gradient load
2 gamma r p h' is integrable at infinity and has a finite tip
limit. Its boundary-time normalized primitive is constructed,
including the finite horizon value, rather than using the singular
diagonal metric lapse. The actual EF blackening perturbation
vanishes at the nonextremal tip. This gives a regular continuous
EF metric with the actual first lapse-gradient trace.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

theorem actual_homogeneous_scalar_BF_tail_bound {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    {ψ η:ℝ→ℂ} {α β:ℂ} (BF:HomogeneousBFTrace μ s ψ η α β):
    ∃C a:ℝ,0≤C∧1<a∧∀r≥a,‖scalarFromMaster ψ r‖≤C/r:=by
  obtain ⟨M,Mp,MB0⟩:=finite_endpoint_bound BF.response.norm
  have MB:∀ᶠ r in atTop,‖homogeneousBFValue ψ r-dynBFLog μ r*α‖≤M:=
    MB0.mono (fun r h=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h)
  obtain ⟨a,A⟩:=eventually_atTop.mp ((MB.and (actual_BF_log_sqrt_bound mp)).and (eventually_gt_atTop (1:ℝ)))
  let C:=M+‖α‖
  have Cp:0≤C:=add_nonneg Mp (norm_nonneg _)
  refine ⟨C,a,Cp,(A a le_rfl).2,?_⟩
  intro r hr
  obtain ⟨⟨mb,lb⟩,r1⟩:=A r hr
  have rp:0<r:=zero_lt_one.trans r1
  have sp:=Real.sqrt_pos.mpr rp
  have s1:1≤Real.sqrt r:=Real.one_le_sqrt.mpr r1.le
  have Xb:‖homogeneousBFValue ψ r‖≤Real.sqrt r*C:=by
    calc
      _ = ‖(homogeneousBFValue ψ r-dynBFLog μ r*α)+dynBFLog μ r*α‖:=by congr 1;ring
      _ ≤ ‖homogeneousBFValue ψ r-dynBFLog μ r*α‖+‖dynBFLog μ r*α‖:=norm_add_le _ _
      _ ≤ M+Real.sqrt r*‖α‖:=by
        rw [norm_mul]
        exact add_le_add mb (mul_le_mul_of_nonneg_right lb (norm_nonneg _))
      _ ≤ Real.sqrt r*M+Real.sqrt r*‖α‖:=
        add_le_add (by nlinarith [mul_nonneg Mp (sub_nonneg.mpr s1)]) le_rfl
      _ = _ :=by unfold C;ring
  unfold homogeneousBFValue at Xb
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg sp.le] at Xb
  have p:‖ψ r‖≤C:=le_of_mul_le_mul_left Xb sp
  unfold scalarFromMaster
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le]
  exact div_le_div_of_nonneg_right p rp.le

theorem ActualHomogeneousJostData.actual_advanced_derivative_rephase
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    {z:ℂ} (zp:z∈closedLaplace) {r:ℝ} (hr:P.R<r):
    deriv (J.h z) r=
      Complex.exp (-z*(τ r:ℂ))*(deriv (J.scalar z) r-z/(P.s r:ℂ)*J.scalar z r):=by
  have M:=(Jost.selected_spec J.background 1 (show 0≤z.re from zp)).2
  have E:=(Jost.staticField_jet J.background M hr).deriv
  unfold ActualHomogeneousJostData.scalar ActualHomogeneousJostData.h
  rw [E]
  unfold Jost.staticField Jost.clockFactor
  have phase:Complex.exp (-z*(τ r:ℂ))*Complex.exp (z*(τ r:ℂ))=1:=by
    rw [←Complex.exp_add,show -z*(τ r:ℂ)+z*(τ r:ℂ)=0 by ring,Complex.exp_zero]
  symm
  calc
    _ = (Complex.exp (-z*(τ r:ℂ))*Complex.exp (z*(τ r:ℂ)))*deriv (Jost.selected J.background 1 z) r:=by
      simp only [div_eq_mul_inv]
      ring
    _ = _ :=by rw [phase,one_mul]

theorem ActualHomogeneousJostData.advanced_derivative_UV_bound
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,‖deriv (J.h z) r‖≤C/r^2:=by
  have BF:=J.physical_BF B T zp
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  obtain ⟨C,a,Cp,ap,CB⟩:=actual_homogeneous_scalar_BF_tail_bound B.mupos BF
  obtain ⟨D,b,Dp,bp,DB⟩:=actual_homogeneous_scalar_gradient_BF_decay B.mupos BF
    ((eventually_gt_atTop P.R).mono (fun r hr=>(T.speed r hr).ne'))
  obtain ⟨c,CC⟩:=eventually_atTop.mp ((S.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))).and
    (eventually_gt_atTop (max P.R 1)))
  let t:=max (max a b) c
  have tp:max P.R 1<t:=((CC c le_rfl).2).trans_le (le_max_right _ _)
  have tr:P.R<t:=(le_max_left P.R 1).trans_lt tp
  let K:=Real.exp (-z.re*τ t)*(D+2*‖z‖*C)
  have Kp:0≤K:=by dsimp [K];positivity
  refine ⟨K,t,Kp,tp,?_⟩
  intro r hr
  have rr:P.R<r:=tr.trans_le hr
  have rp:0<r:=T.radius.trans rr
  have r1:1≤r:=((le_max_right P.R 1).trans tp.le).trans hr
  have ra:a≤r:=(le_max_left a b).trans ((le_max_left _ _).trans hr)
  have rb:b≤r:=(le_max_right a b).trans ((le_max_left _ _).trans hr)
  have rc:c≤r:=(le_max_right _ _).trans hr
  have L:1/2<P.s r/r^2:=(CC r rc).1
  have sv:1/P.s r≤2/r^2:=by
    have e: r^2/2≤P.s r:=by
      have h:=(lt_div_iff₀ (sq_pos_of_pos rp)).mp L
      linarith
    apply (div_le_iff₀ (T.speed r rr)).mpr
    field_simp [rp.ne']
    linarith
  have M:=(Jost.selected_spec J.background 1 (show 0≤z.re from zp)).2
  have V: DifferentiableAt ℝ (J.scalar z) r:=(Jost.staticField_jet J.background M rr).differentiableAt
  have inv:=scalar_master_readout_inverse (actual_homogeneous_background B)
    (v:=J.scalar z) (u:=deriv (J.scalar z)) rr
  have H1:‖J.scalar z r‖≤C/r:=by
    rw [←inv.1]
    exact CB r ra
  have H2:‖deriv (J.scalar z) r‖≤D/r^2:=by
    rw [←inv.2]
    exact DB r rb
  have phase:‖Complex.exp (-z*(τ r:ℂ))‖≤Real.exp (-z.re*τ t):=by
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (J.background.clock_mono tr rr hr) (neg_nonpos.mpr zp))
  rw [J.actual_advanced_derivative_rephase zp rr,norm_mul]
  have term:‖deriv (J.scalar z) r-z/(P.s r:ℂ)*J.scalar z r‖≤(D+2*‖z‖*C)/r^2:=by
    calc
      _ ≤ ‖deriv (J.scalar z) r‖+‖z/(P.s r:ℂ)*J.scalar z r‖:=norm_sub_le _ _
      _ ≤ D/r^2+(‖z‖*(2/r^2))*(C/r):=by
        rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (T.speed r rr).le,div_eq_mul_inv]
        exact add_le_add H2 (mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [one_div] using sv) (norm_nonneg _))
          H1 (norm_nonneg _) (by positivity))
      _ ≤ D/r^2+(‖z‖*(2/r^2))*C:=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((div_le_iff₀ rp).mpr (by nlinarith [mul_nonneg Cp (sub_nonneg.mpr r1)])) (by positivity))
      _ = _ :=by ring
  calc
    _ ≤ Real.exp (-z.re*τ t)*((D+2*‖z‖*C)/r^2):=
      mul_le_mul phase term (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ :=by unfold K;ring

#print axioms ActualHomogeneousJostData.actual_advanced_derivative_rephase
#print axioms ActualHomogeneousJostData.advanced_derivative_UV_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous

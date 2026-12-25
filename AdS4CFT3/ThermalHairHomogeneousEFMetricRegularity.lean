import AdS4CFT3.ThermalHairHomogeneousEFRegularLapse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Actual normalized regular EF metric reconstruction on the whole exterior and tip

For the genuine selected Jost advanced wave the lapse load is
continuous outside, has a true finite regular tip limit and is
absolutely integrable at the AdS boundary. Fill only the single
tip value by that limit and extend constantly below R for the
calculus of ordinary primitives. The actual EF relative lapse
is the unique boundary-time normalized primitive; it has a
finite tip value and a finite lapse-gradient trace. The true
metric amplitudes deltaF and deltaD then give a continuous
regular EF metric at the tip, and the actual original advanced
Einstein and KG tangent rows hold throughout the exterior.
No division by F is used in the true horizon metric components.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

def ActualHomogeneousJostData.advancedLapseGradient {P:PhysicalWeylProblem}
    {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ) (z:ℂ) (r:ℝ):ℂ:=
  2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv (J.h z) r

theorem ActualHomogeneousJostData.advanced_lapse_gradient_tail_bound
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,‖J.advancedLapseGradient z r‖≤C/r^3:=by
  obtain ⟨C,a,Cp,ap,A⟩:=J.advanced_derivative_UV_bound B T zp
  obtain ⟨D,b,Dp,bp,H⟩:=actual_homogeneous_background_gradient_tail B
  let t:=max a b
  have tp:max P.R 1<t:=ap.trans_le (le_max_left _ _)
  let K:=2*P.g*D*C
  have gp:=B.gpos.le
  have Kp:0≤K:=by dsimp [K];positivity
  refine ⟨K,t,Kp,tp,?_⟩
  intro r hr
  have ra:a≤r:=(le_max_left _ _).trans hr
  have rb:b≤r:=(le_max_right _ _).trans hr
  have rp:0<r:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt (tp.trans_le hr))
  unfold ActualHomogeneousJostData.advancedLapseGradient realLift
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg B.gpos.le,Real.norm_of_nonneg rp.le]
  calc
    _ ≤ 2*P.g*r*(D/r^2)*(C/r^2):=
      mul_le_mul (mul_le_mul_of_nonneg_left (H r rb) (by positivity)) (A r ra) (norm_nonneg _) (by positivity)
    _ = K/r^3:=by field_simp [rp.ne'];unfold K;ring

theorem ActualHomogeneousJostData.advanced_lapse_gradient_tip
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    Tendsto (J.advancedLapseGradient z) (𝓝[>]P.R)
      (𝓝 (2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*Jost.indicial P.R J.k J.u0 z 1)):=by
  have I:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]P.R) (𝓝 (P.R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have p0:Tendsto (realLift P.p) (𝓝[>]P.R) (𝓝 (p₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.scalarTip
  have E:=(Jost.selected_spec J.background 1 (show 0≤z.re from zp)).1
  have h1:=E.regular_derivative J.background (show 0≤z.re from zp)
  exact (((I.const_mul (2*(P.g:ℂ))).mul p0).mul h1)

theorem ActualHomogeneousJostData.advanced_lapse_gradient_continuous
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {z:ℂ} (zp:z∈closedLaplace):
    ContinuousOn (J.advancedLapseGradient z) (Ioi P.R):=by
  have p:ContinuousOn (realLift P.p) (Ioi P.R):=fun r hr=>(B.geom.gradient r hr).continuousAt.continuousWithinAt
  have c:ContinuousOn (J.h z) (Ioi P.R):=
    (Jost.selected_spec J.background 1 (show 0≤z.re from zp)).1.continuous.continuousOn
  have M:=(Jost.selected_spec J.background 1 (show 0≤z.re from zp)).2
  have mom:ContinuousOn (Jost.momentum (Jost.principal P.s) (J.h z)) (Ioi P.R):=
    fun r hr=>(M.kg r hr).continuousAt.continuousWithinAt
  have S:ContinuousOn (realLift P.s) (Ioi P.R):=fun r hr=>(B.geom.speed r hr).continuousAt.continuousWithinAt
  have I:ContinuousOn (fun r:ℝ=>(r:ℂ)) (Ioi P.R):=Complex.continuous_ofReal.continuousOn
  have pr:ContinuousOn (fun r:ℝ=>(r:ℂ)^2*realLift P.s r) (Ioi P.R):=(I.pow 2).mul S
  have sn(r:ℝ)(hr:r∈Ioi P.R): (r:ℂ)^2*realLift P.s r≠0:=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (B.exterior.radius.trans hr).ne'))
      (B.geom.nonzeroSpeed r hr)
  have h':ContinuousOn (deriv (J.h z)) (Ioi P.R):=by
    apply (mom.div pr sn).congr
    intro r hr
    unfold Jost.momentum Jost.principal realLift
    simp only [Pi.div_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (B.exterior.radius.trans hr).ne',
      show (P.s r:ℂ)≠0 from B.geom.nonzeroSpeed r hr]
  unfold ActualHomogeneousJostData.advancedLapseGradient
  exact ((continuousOn_const.mul I).mul p).mul h'

theorem ActualHomogeneousJostData.actual_advanced_normalized_regular_lapse
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    ∃ρ:ℝ→ℂ,Continuous ρ∧
      (∀r>P.R,HasDerivAt ρ (J.advancedLapseGradient z r) r)∧
      Tendsto ρ atTop (𝓝 0)∧
      Tendsto (deriv ρ) (𝓝[>]P.R)
        (𝓝 (2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*Jost.indicial P.R J.k J.u0 z 1)):=by
  obtain ⟨C,a,Cp,ap,Ab⟩:=J.advanced_lapse_gradient_tail_bound B T zp
  let L:=J.advancedLapseGradient z
  let Lh:=2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*Jost.indicial P.R J.k J.u0 z 1
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  have a0:0<a:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have Cont:=J.advanced_lapse_gradient_continuous B zp
  have tip:=J.advanced_lapse_gradient_tip T zp
  have fillCont:ContinuousOn (Jost.tipFill P.R Lh L) (Ici P.R):=Jost.tipFill_cont tip Cont
  let Lfull:=fun r:ℝ=>Jost.tipFill P.R Lh L (max P.R r)
  have fullCont:Continuous Lfull:=fillCont.comp_continuous (continuous_const.max continuous_id)
    (fun r=>mem_Ici.mpr (le_max_left P.R r))
  have same(r:ℝ)(hr:P.R<r):Lfull r=L r:=by
    unfold Lfull
    rw [max_eq_right hr.le]
    simp only [Jost.tipFill,if_neg hr.ne']
  have cap:IntegrableOn (fun r:ℝ=>C/r^3) (Ioi a):=by
    have Jc:IntegrableOn (fun r:ℝ=>r^(-3:ℝ)) (Ioi a):=
      integrableOn_Ioi_rpow_of_lt (by norm_num) a0
    have JH:IntegrableOn (fun r:ℝ=>C*r^(-3:ℝ)) (Ioi a):=Jc.const_mul _
    apply JH.congr_fun _ measurableSet_Ioi
    intro r hr
    change C*r^(-3:ℝ)=C/r^3
    rw [Real.rpow_neg (a0.trans hr).le]
    simp only [Real.rpow_ofNat,div_eq_mul_inv,inv_pow]
  have Int:IntegrableOn Lfull (Ioi a):=cap.mono' fullCont.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi a) measurableSet_Ioi] with r hr
    simpa only [same r (ar.trans hr)] using Ab r hr.le)
  let ρ:=fun r:ℝ=>(∫t in a..r,Lfull t)-(∫t in Ioi a,Lfull t)
  have ρcont:Continuous ρ:=
    (intervalIntegral.continuous_primitive (fullCont.intervalIntegrable) a).sub continuous_const
  have D(r:ℝ)(hr:P.R<r):HasDerivAt ρ (L r) r:=by
    have I:=intervalIntegral.integral_hasDerivAt_right (fullCont.intervalIntegrable a r)
      fullCont.stronglyMeasurable.stronglyMeasurableAtFilter fullCont.continuousAt
    exact (I.sub_const _).congr_deriv (same r hr)
  have uv:Tendsto ρ atTop (𝓝 0):=by
    have Q:=intervalIntegral_tendsto_integral_Ioi a Int tendsto_id
    simpa only [ρ,id_eq,sub_self] using Q.sub_const (∫t in Ioi a,Lfull t)
  refine ⟨ρ,ρcont,D,uv,?_⟩
  apply tip.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (D r hr).deriv.symm

#print axioms ActualHomogeneousJostData.advanced_lapse_gradient_tail_bound
#print axioms ActualHomogeneousJostData.advanced_lapse_gradient_tip
#print axioms ActualHomogeneousJostData.actual_advanced_normalized_regular_lapse
end AdS4CFT3.Scalar.Thermal.Homogeneous

import AdS4CFT3.ThermalHairPolarUVGaugeGeometry
import AdS4CFT3.ThermalHairPolarUVInverseTail
import AdS4CFT3.ThermalHairPolarOrderedMetricNormals

/-!
# Source-preserving radial-radial gauge for the physical polar solution

The Schwarzschild radius is retained as the background variable. A
complex separated vector ξʳY changes h_rr by (D/S)′ξʳ+2(D/S)(ξʳ)′.
Solving this equation with its UV normalization determines ξʳ uniquely;
the opposite first normal contributions to the angular metric cancel.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

def radialDensity (D S : ℝ→ℝ) (H : ℝ→ℂ) (r : ℝ) := (radialWeight D S r:ℂ)*H r/2
def radialShift (R : ℝ) (D S : ℝ→ℝ) (H : ℝ→ℂ) (r : ℝ) :=
  anchoredPrimitive R (radialDensity D S H) r/(radialWeight D S r:ℂ)

structure RadialGauge (R : ℝ) (D S : ℝ→ℝ) (H ξ : ℝ→ℂ) (h : ℂ) : Prop where
  jet : ∀r,R<r → HasDerivAt ξ (H r/2-(weightSlope D S r:ℂ)*ξ r) r
  anchor : Tendsto (fun r=>(radialWeight D S r:ℂ)*ξ r) atTop (𝓝 0)
  tip : Tendsto ξ atTop (𝓝 (-h/2))
  velocity : Tendsto (fun r : ℝ=>(r:ℂ)*deriv ξ r) atTop (𝓝 0)

theorem solve_radial_gauge {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    {H : ℝ→ℂ} {h : ℂ} (C : ContinuousOn H (Ioi R)) (T : Tendsto (fun r : ℝ=>(r:ℂ)*H r) atTop (𝓝 h)) :
    RadialGauge R D S H (radialShift R D S H) h := by
  let p:=radialWeight D S;let j:=radialDensity D S H;let I:=anchoredPrimitive R j;let ξ:=radialShift R D S H
  have W (r : ℝ) (e : R<r) :=radial_weight_jet A e
  have pL:Tendsto (fun r : ℝ=>(r:ℂ)*(p r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (radial_weight_limit A F)
  have c:ContinuousOn j (Ioi R):=by
    intro r e;apply ContinuousWithinAt.div_const
    exact ((W r e).2.2.ofReal_comp.continuousAt.continuousWithinAt).mul (C r e)
  have JL:Tendsto (fun r : ℝ=>(r:ℂ)^2*j r) atTop (𝓝 (h/2)):=by
    apply (show Tendsto (fun r : ℝ=>((r:ℂ)*(p r:ℂ))*((r:ℂ)*H r)/2) atTop (𝓝 (h/2)) by
      simpa only [one_mul] using (pL.mul T).div_const 2).congr'
    filter_upwards with r;dsimp [j,p,radialDensity];ring
  obtain ⟨I0,IJ,I1⟩:=anchored_primitive_limit c JL
  have X:Tendsto ξ atTop (𝓝 (-h/2)):=by
    apply (show Tendsto (fun r : ℝ=>((r:ℂ)*I r)/((r:ℂ)*(p r:ℂ))) atTop (𝓝 (-h/2)) by
      simpa only [Pi.div_def,div_one,neg_div] using I1.div pL one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    dsimp [ξ,radialShift,I,j,p]
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (W r e).1.ne']
  have eq (r : ℝ) (e : R<r) : (p r:ℂ)*ξ r=I r:=by
    dsimp [ξ,radialShift,I,p,j];field_simp [Complex.ofReal_ne_zero.mpr (W r e).1.ne']
  have J (r : ℝ) (e : R<r) :HasDerivAt ξ (H r/2-(weightSlope D S r:ℂ)*ξ r) r:=by
    apply ((IJ r e).fun_div (W r e).2.2.ofReal_comp (Complex.ofReal_ne_zero.mpr (W r e).1.ne')).congr_deriv
    dsimp only [ξ,radialShift,j,radialDensity];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (W r e).1.ne'] <;> ring
  refine ⟨J,I0.congr' (by filter_upwards [eventually_gt_atTop R] with r e using (eq r e).symm),X,?_⟩
  have s:Tendsto (fun r : ℝ=>(r:ℂ)*(weightSlope D S r:ℂ)) atTop (𝓝 (-1)):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (-1:ℝ)).comp (geometry_log_normals A F).2.2
  apply (show Tendsto (fun r : ℝ=>((r:ℂ)*H r)/2-((r:ℂ)*(weightSlope D S r:ℂ))*ξ r) atTop (𝓝 0) by
    simpa only [neg_one_mul,neg_div,neg_neg,sub_self] using (T.div_const 2).sub (s.mul X)).congr'
  filter_upwards [eventually_gt_atTop R] with r e;rw [(J r e).deriv];ring

theorem RadialGauge.rr_zero {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {H ξ : ℝ→ℂ} {h : ℂ} (G : RadialGauge R D S H ξ h) {r : ℝ} (e : R<r) :
    ((D r/S r:ℝ):ℂ)*H r-((deriv (fun t=>D t/S t) r:ℝ):ℂ)*ξ r-
      2*((D r/S r:ℝ):ℂ)*deriv ξ r=0 := by
  rw [((A.lapseSmooth r e).hasDerivAt.fun_div (A.speedSmooth r e).hasDerivAt (A.speed r e).ne').deriv,(G.jet r e).deriv]
  unfold weightSlope;push_cast;field_simp [Complex.ofReal_ne_zero.mpr (A.lapse r e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne'] <;> ring

theorem RadialGauge.unique {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {H ξ η : ℝ→ℂ} {h k : ℂ} (G : RadialGauge R D S H ξ h) (J : RadialGauge R D S H η k) :
    EqOn ξ η (Ioi R) := by
  have jj (f : ℝ→ℂ) (c : ℂ) (x : RadialGauge R D S H f c) (r : ℝ) (e : R<r) :
      HasDerivAt (fun t=>(radialWeight D S t:ℂ)*f t) (radialDensity D S H r) r:=by
    apply ((radial_weight_jet A e).2.2.ofReal_comp.fun_mul (x.jet r e)).congr_deriv
    dsimp [radialDensity];push_cast;ring
  have K:=anchored_primitive_unique (jj _ _ G) (jj _ _ J) G.anchor J.anchor
  intro r e;exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (radial_weight_jet A e).1.ne') (K e)

#print axioms solve_radial_gauge
#print axioms RadialGauge.rr_zero
end AdS4CFT3.Scalar.Thermal.Polar.UV

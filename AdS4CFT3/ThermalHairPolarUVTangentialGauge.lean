import AdS4CFT3.ThermalHairPolarUVRadialGauge
import AdS4CFT3.ThermalHairPolarUVTerminalCoefficient

/-!
# UV fixing of radial-time and radial-angular metric perturbations

After fixing ξʳ, the t-r and r-i Lie variations uniquely determine the
derivatives of ξᵗY and L DⁱY. Vanishing of their boundary values removes
the residual boundary diffeomorphisms. Their first nonzero terms have
different orders: r²ξᵗ→z m and r³L→−H₁/6.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

def timeDrive (S : ℝ→ℝ) (z : ℂ) (ξ J : ℝ→ℂ) (r : ℝ) := z*ξ r/(S r:ℂ)^2-J r/(S r:ℂ)
def angleDrive (D S : ℝ→ℝ) (ξ : ℝ→ℂ) (r : ℝ) := -(D r:ℂ)*ξ r/((S r:ℂ)*(r:ℂ)^2)

structure SurfaceGauge (R : ℝ) (D S : ℝ→ℝ) (z m h : ℂ) (ξ J t L : ℝ→ℂ) : Prop where
  timeJet : ∀r,R<r → HasDerivAt t (timeDrive S z ξ J r) r
  angleJet : ∀r,R<r → HasDerivAt L (angleDrive D S ξ r) r
  timeAnchor : Tendsto t atTop (𝓝 0)
  angleAnchor : Tendsto L atTop (𝓝 0)
  timeNormal : Tendsto (fun r : ℝ=>(r:ℂ)^2*t r) atTop (𝓝 (z*m))
  angleNormal : Tendsto (fun r : ℝ=>(r:ℂ)^3*L r) atTop (𝓝 (-h/6))

theorem surface_drives {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) {z m h : ℂ} {ξ J : ℝ→ℂ} (X : Tendsto ξ atTop (𝓝 (-h/2)))
    (V : Tendsto (fun r : ℝ=>(r:ℂ)*J r) atTop (𝓝 (2*z*m))) :
    Tendsto (fun r : ℝ=>(r:ℂ)^3*timeDrive S z ξ J r) atTop (𝓝 (-(2*z*m))) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)^4*angleDrive D S ξ r) atTop (𝓝 (h/2)) := by
  have s:Tendsto (fun r : ℝ=>(S r:ℂ)/(r:ℂ)^2) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp F.speed
  have d:Tendsto (fun r=>(D r:ℂ)) atTop (𝓝 1):=by simpa only [Function.comp_def,Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp F.lapse
  have i:=FirstJet.inverseRadius.value
  constructor
  · apply (show Tendsto (fun r : ℝ=> z*ξ r*(r:ℂ)⁻¹/((S r:ℂ)/(r:ℂ)^2)^2-((r:ℂ)*J r)/((S r:ℂ)/(r:ℂ)^2))
      atTop (𝓝 (-(2*z*m))) by
      simpa only [Pi.div_def,Pi.pow_apply,mul_zero,zero_div,one_pow,div_one,zero_sub] using
        ((((X.const_mul z).mul i).div (s.pow 2) (by norm_num)).sub (V.div s one_ne_zero))).congr'
    filter_upwards [eventually_gt_atTop R] with r e;dsimp [timeDrive]
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne'] <;> ring
  · apply (show Tendsto (fun r : ℝ=> -(D r:ℂ)*ξ r/((S r:ℂ)/(r:ℂ)^2)) atTop (𝓝 (h/2)) by
      simpa only [Pi.div_def,neg_one_mul,neg_div,neg_neg,div_one] using (d.neg.mul X).div s one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop R] with r e;dsimp [angleDrive]
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne'] <;> ring

theorem solve_surface_gauge {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) {z m h : ℂ} {H ξ J : ℝ→ℂ} (G : RadialGauge R D S H ξ h)
    (C : ContinuousOn J (Ioi R)) (V : Tendsto (fun r : ℝ=>(r:ℂ)*J r) atTop (𝓝 (2*z*m))) :
    SurfaceGauge R D S z m h ξ J (anchoredPrimitive R (timeDrive S z ξ J)) (anchoredPrimitive R (angleDrive D S ξ)) := by
  let f:=timeDrive S z ξ J;let g:=angleDrive D S ξ
  have cx:ContinuousOn ξ (Ioi R):=fun r e=>(G.jet r e).continuousAt.continuousWithinAt
  have cs:ContinuousOn (fun r=>(S r:ℂ)) (Ioi R):=fun r e=>(A.speedSmooth r e).hasDerivAt.ofReal_comp.continuousAt.continuousWithinAt
  have cd:ContinuousOn (fun r=>(D r:ℂ)) (Ioi R):=fun r e=>(A.lapseSmooth r e).hasDerivAt.ofReal_comp.continuousAt.continuousWithinAt
  have ci:ContinuousOn (fun r : ℝ=>(r:ℂ)) (Ioi R):=Complex.continuous_ofReal.continuousOn
  have sn (r : ℝ) (e : r∈Ioi R) :=Complex.ofReal_ne_zero.mpr (A.speed r e).ne'
  have rn (r : ℝ) (e : r∈Ioi R) :=Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'
  have cf:ContinuousOn f (Ioi R):=
    ((continuousOn_const.mul cx).div (cs.pow 2) (fun r e=>pow_ne_zero 2 (sn r e))).sub (C.div cs sn)
  have cg:ContinuousOn g (Ioi R):=(cd.neg.mul cx).div (cs.mul (ci.pow 2)) (fun r e=>mul_ne_zero (sn r e) (pow_ne_zero 2 (rn r e)))
  obtain ⟨t,a⟩:=surface_drives A F G.tip V
  have i:=FirstJet.inverseRadius.value
  have t0:Tendsto (fun r : ℝ=>(r:ℂ)^2*f r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)^3*f r*(r:ℂ)⁻¹) atTop (𝓝 0) by simpa only [mul_zero] using t.mul i).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'] <;> ring
  have a0:Tendsto (fun r : ℝ=>(r:ℂ)^2*g r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)^4*g r*((r:ℂ)⁻¹)^2) atTop (𝓝 0) by simpa only [zero_pow (by decide : 2≠0),mul_zero] using a.mul (i.pow 2)).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'] <;> ring
  obtain ⟨T,jt,_⟩:=anchored_primitive_limit cf t0
  obtain ⟨L,jl,_⟩:=anchored_primitive_limit cg a0
  refine ⟨jt,jl,T,L,?_,?_⟩
  · have U:=terminal_coefficient (δ:=2) (by norm_num) jt T (L:= -(2*z*m))
      (by norm_num [Real.rpow_natCast] at t ⊢;exact t)
    convert U using 1 <;> first | rfl | (funext r;norm_num [f,g,Real.rpow_two]) | (norm_num <;> ring)
  · have U:=terminal_coefficient (δ:=3) (by norm_num) jl L (L:= h/2)
      (by norm_num [Real.rpow_natCast] at a ⊢;exact a)
    convert U using 1 <;> first | rfl | (funext r;norm_num [f,g,Real.rpow_natCast]) | (norm_num <;> ring)

theorem SurfaceGauge.orthogonal {R : ℝ} {D S : ℝ→ℝ} {z m h : ℂ} {ξ J t L : ℝ→ℂ}
    (G : SurfaceGauge R D S z m h ξ J t L) {r : ℝ} (e : R<r) (rn : r≠0) (sn : S r≠0) :
    (D r:ℂ)*J r+(D r:ℂ)*(S r:ℂ)*deriv t r-((D r:ℂ)/(S r:ℂ))*z*ξ r=0 ∧
    (r:ℂ)^2*deriv L r+((D r:ℂ)/(S r:ℂ))*ξ r=0 := by
  rw [(G.timeJet r e).deriv,(G.angleJet r e).deriv]
  constructor <;> simp only [timeDrive,angleDrive] <;>
    field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr sn] <;> ring

#print axioms solve_surface_gauge
#print axioms SurfaceGauge.orthogonal
end AdS4CFT3.Scalar.Thermal.Polar.UV

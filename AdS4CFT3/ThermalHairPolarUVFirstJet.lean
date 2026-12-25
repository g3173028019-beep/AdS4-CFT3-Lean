import AdS4CFT3.ThermalHairPolarUVNormalForm

/-!
# First inverse-radius coefficients of radial fields

The operation is a one-sided asymptotic difference quotient at infinity;
neither a differentiable compactification nor a convergent Frobenius
series is postulated. Product and quotient laws can therefore be used
on the actual BF-hairy coefficients, whose higher orders have logarithms.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter
open scoped Topology

structure FirstJet (f : ℝ→ℂ) (a da : ℂ) : Prop where
  value : Tendsto f atTop (𝓝 a)
  rate : Tendsto (fun r : ℝ=>(r:ℂ)*(f r-a)) atTop (𝓝 da)

namespace FirstJet

theorem constant (a : ℂ) : FirstJet (fun _=>a) a 0 :=
  ⟨tendsto_const_nhds,by simpa only [sub_self,mul_zero] using (tendsto_const_nhds (f:=atTop (α:=ℝ)) (x:=(0:ℂ)))⟩

theorem ofReal {f : ℝ→ℝ} {a da : ℝ} (F : Tendsto f atTop (𝓝 a)) (J : Tendsto (fun r=>r*(f r-a)) atTop (𝓝 da)) :
    FirstJet (fun r=>(f r:ℂ)) a da := by
  refine ⟨(Complex.continuous_ofReal.tendsto a).comp F,?_⟩
  simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_sub] using (Complex.continuous_ofReal.tendsto da).comp J

theorem inverseRadius : FirstJet (fun r : ℝ=>(r:ℂ)⁻¹) 0 1 := by
  have T:=ofReal (tendsto_inv_atTop_zero (𝕜:=ℝ)) (show Tendsto (fun r : ℝ=>r*(r⁻¹-0)) atTop (𝓝 1) by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;simp [n])
  simpa only [Complex.ofReal_inv,Complex.ofReal_zero,Complex.ofReal_one] using T

variable {f g : ℝ→ℂ} {a da b db : ℂ}

theorem congr (J : FirstJet f a da) (Q : f=ᶠ[atTop] g) : FirstJet g a da :=
  ⟨J.value.congr' Q,J.rate.congr' (Q.mono (by intro r h;rw [h]))⟩

theorem add (F : FirstJet f a da) (G : FirstJet g b db) : FirstJet (fun t=>f t+g t) (a+b) (da+db) := by
  exact ⟨F.value.add G.value,(F.rate.add G.rate).congr' (Eventually.of_forall (by intro r;dsimp;ring))⟩

theorem sub (F : FirstJet f a da) (G : FirstJet g b db) : FirstJet (fun t=>f t-g t) (a-b) (da-db) := by
  exact ⟨F.value.sub G.value,(F.rate.sub G.rate).congr' (Eventually.of_forall (by intro r;dsimp;ring))⟩

theorem mul (F : FirstJet f a da) (G : FirstJet g b db) : FirstJet (fun t=>f t*g t) (a*b) (da*b+a*db) := by
  exact ⟨F.value.mul G.value,((F.rate.mul G.value).add (G.rate.const_mul a)).congr'
    (Eventually.of_forall (by intro r;dsimp;ring))⟩

theorem div (F : FirstJet f a da) (G : FirstJet g b db) (n : b≠0) :
    FirstJet (fun t=>f t/g t) (a/b) ((da*b-a*db)/b^2) := by
  refine ⟨F.value.div G.value n,?_⟩
  have L:=((F.rate.mul_const b).sub (G.rate.const_mul a)).div (G.value.mul_const b) (mul_ne_zero n n)
  apply (show Tendsto (fun r : ℝ=>(((r:ℂ)*(f r-a))*b-a*((r:ℂ)*(g r-b)))/(g r*b)) atTop (𝓝 ((da*b-a*db)/b^2)) by
    simpa only [Pi.div_def,pow_two] using L).congr'
  filter_upwards [G.value.eventually_ne n] with r h;field_simp [h,n] <;> ring

theorem square (F : FirstJet f a da) : FirstJet (fun t=>(f t)^2) (a^2) (2*a*da) := by
  have K:=F.mul F
  have d:da*a+a*da=2*a*da:=by ring
  simpa only [←sq,d] using K

theorem scale (F : FirstJet f a da) (c : ℂ) : FirstJet (fun t=>c*f t) (c*a) (c*da) := by
  simpa only [zero_mul,zero_add] using (constant c).mul F

theorem scaleRight (F : FirstJet f a da) (c : ℂ) : FirstJet (fun t=>f t*c) (a*c) (da*c) := by
  simpa only [mul_zero,add_zero] using F.mul (constant c)

end FirstJet
#print axioms FirstJet.div
end AdS4CFT3.Scalar.Thermal.Polar.UV

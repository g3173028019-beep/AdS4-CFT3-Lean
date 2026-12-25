import AdS4CFT3.MellinOddRRAllOddMomentCoefficients
import AdS4CFT3.MellinOddRROddSevenGaussMoments
/-!
# Exact infinite signed moments for every original odd RR twist

Apply the same actual Wallis boundary and its vanishing
lower powers to the three rational quartic telescopers.
The resulting falling-factorial moments are exact for
all r≥0, with the signed first shell included.
-/
namespace AdS4CFT3.MellinOddRRAllOddMoments
open Real Filter
open scoped Topology
open MellinOddRRAllOddWeight (weight boundary lower_boundary)
open MellinOddRRAllOddMomentCoefficients (D₀ D₁ D₂ g0 g1 g2)
open MellinOddRROddSevenGaussMoments (telescoped)
noncomputable section

theorem quartic (r:ℕ) (c₁ c₂ c₃ c₄:ℝ):
    Tendsto (fun k:ℕ=>(c₁*k+c₂*(k:ℝ)^2+c₃*(k:ℝ)^3+c₄*(k:ℝ)^4)*(weight r k:ℝ))
      atTop (𝓝 (c₄/π)):=by
  have E:(fun k:ℕ=>(c₁*k+c₂*(k:ℝ)^2+c₃*(k:ℝ)^3+c₄*(k:ℝ)^4)*(weight r k:ℝ))=
    fun k:ℕ=>c₁*((k:ℝ)^1*(weight r k:ℝ))+c₂*((k:ℝ)^2*(weight r k:ℝ))+
      c₃*((k:ℝ)^3*(weight r k:ℝ))+c₄*((k:ℝ)^4*(weight r k:ℝ)):=by
    funext k;ring
  rw [E]
  have L:=((((lower_boundary r 1 (by decide)).const_mul c₁).add
      ((lower_boundary r 2 (by decide)).const_mul c₂)).add
      ((lower_boundary r 3 (by decide)).const_mul c₃)).add ((boundary r).const_mul c₄)
  simpa only [mul_zero,zero_add,add_zero,mul_one_div] using L

theorem boundary0 (r:ℕ):
    Tendsto (fun k:ℕ=>((g0 r k*weight r k:ℚ):ℝ)) atTop (𝓝 (-128/(105*(D₀ r:ℝ)*π))):=by
  let a:ℝ:=(-4)/(105*(D₀ r:ℝ))
  have H:=quartic r
    (a*(r+3)*(140*(r:ℝ)^2+168*r+1)) (a*(252*(r:ℝ)^2+576*r+217))
    (a*24*(6*r+7)) (a*32)
  convert H using 2 <;> simp only [a,g0] <;> push_cast <;> ring

theorem boundary1 (r:ℕ):
    Tendsto (fun k:ℕ=>((g1 r k*weight r k:ℚ):ℝ)) atTop (𝓝 (-16/(35*(D₁ r:ℝ)*π))):=by
  let a:ℝ:=4/(35*(D₁ r:ℝ))
  have H:=quartic r
    (a*(r+3)*(14*r+13)) (-a*(14*(r:ℝ)^2+37*r+14))
    (-a*3*(6*r+7)) (-a*4)
  convert H using 2 <;> simp only [a,g1] <;> push_cast <;> ring

theorem boundary2 (r:ℕ):
    Tendsto (fun k:ℕ=>((g2 r k*weight r k:ℚ):ℝ)) atTop (𝓝 (-4/(7*(D₂ r:ℝ)*π))):=by
  let a:ℝ:=(-4)/(7*(D₂ r:ℝ))
  have H:=quartic r (a*2*(r+3)) (-a*(3*r+7)) (a*r) a
  convert H using 2 <;> simp only [a,g2] <;> push_cast <;> ring

theorem summed0 (r:ℕ):
    HasSum (fun k:ℕ=>(weight r k:ℝ)) (128/(105*(D₀ r:ℝ)*π)):=by
  have H:=telescoped (f:=fun k=>(weight r k:ℝ)) (g:=fun k=>((g0 r k*weight r k:ℚ):ℝ))
    (fun k=>by exact_mod_cast (MellinOddRRAllOddMomentCoefficients.telescoper0 r k).symm)
    (fun k=>by exact_mod_cast MellinOddRRAllOddWeight.tail_nonnegative r k) (boundary0 r)
  simpa [g0,neg_div] using H

theorem summed1 (r:ℕ):
    HasSum (fun k:ℕ=>(k:ℝ)*(weight r k:ℝ)) (16/(35*(D₁ r:ℝ)*π)):=by
  have H:=telescoped (f:=fun k=>(k:ℝ)*(weight r k:ℝ)) (g:=fun k=>((g1 r k*weight r k:ℚ):ℝ))
    (fun k=>by exact_mod_cast (MellinOddRRAllOddMomentCoefficients.telescoper1 r k).symm)
    (fun k=>mul_nonneg (by positivity) (by exact_mod_cast MellinOddRRAllOddWeight.tail_nonnegative r k))
    (boundary1 r)
  simpa [g1,neg_div] using H

theorem summed2 (r:ℕ):
    HasSum (fun k:ℕ=>(k:ℝ)*((k:ℝ)-1)*(weight r k:ℝ)) (4/(7*(D₂ r:ℝ)*π)):=by
  have H:=telescoped (f:=fun k=>(k:ℝ)*((k:ℝ)-1)*(weight r k:ℝ))
      (g:=fun k=>((g2 r k*weight r k:ℚ):ℝ))
    (fun k=>by exact_mod_cast (MellinOddRRAllOddMomentCoefficients.telescoper2 r k).symm)
    (fun k=>by
      have K:0≤((k+1:ℕ):ℝ)-1:=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
      exact mul_nonneg (mul_nonneg (by positivity) K)
        (by exact_mod_cast MellinOddRRAllOddWeight.tail_nonnegative r k))
    (boundary2 r)
  simpa [g2,neg_div] using H

#print axioms summed0
#print axioms summed1
#print axioms summed2
end
end AdS4CFT3.MellinOddRRAllOddMoments

import AdS4CFT3.MellinOddRROddSevenActualWallis
/-!
# Original signed radial RR Gamma ladders at every odd twist

Let s=7+2r, m=s/2, n=k+3/2. The common radial factor
sqrt(pi) Gamma(m)/Gamma(m-1/2) is excluded here. The
remaining rational weight is generated from the actual
first-odd Gamma ladder by its exact neighboring twist
ratio (k+r-1/2)/(k+r+4). All twists have the same
leading k^-4 Wallis asymptotic.
-/
namespace AdS4CFT3.MellinOddRRAllOddWeight
open Real Filter
open scoped Topology
noncomputable section

def weight : ℕ→ℕ→ℚ
  | 0=>MellinOddRROddSevenWeight.w
  | r+1=>fun k=>weight r k*((k:ℚ)+r-1/2)/((k:ℚ)+r+4)

theorem base (k:ℕ):weight 0 k=MellinOddRROddSevenWeight.w k:=rfl

theorem radial_step (r k:ℕ):
    weight r (k+1)=weight r k*((k:ℚ)+3/2)*((k:ℚ)+r-1/2)/
      (((k:ℚ)+1)*((k:ℚ)+r+4)):=by
  induction r with
  | zero=>simpa only [base,Nat.cast_zero,add_zero] using MellinOddRROddSevenWeight.step k
  | succ r ih=>
    simp only [weight]
    rw [ih]
    push_cast
    field_simp (disch:=positivity) <;> ring

theorem tail_nonnegative (r k:ℕ):0≤weight r (k+1):=by
  induction r with
  | zero=>exact MellinOddRROddSevenWeight.positive k
  | succ r ih=>
    rw [weight]
    have H:0≤((k+1:ℕ):ℚ)+r-1/2:=by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) k,Nat.cast_nonneg (α:=ℚ) r]
    exact div_nonneg (mul_nonneg ih H) (by positivity)

theorem first_positive (r:ℕ):0<weight (r+1) 0:=by
  induction r with
  | zero=>simp only [weight,MellinOddRROddSevenWeight.first];norm_num
  | succ r ih=>
    rw [weight]
    have H:0<((0:ℕ):ℚ)+(r+1:ℕ)-1/2:=by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) r]
    exact div_pos (mul_pos ih H) (by positivity)

theorem nonnegative (r k:ℕ):0≤weight (r+1) k:=by
  cases k with
  | zero=>exact (first_positive r).le
  | succ k=>exact tail_nonnegative _ _

theorem ratio_limit (r:ℕ):
    Tendsto (fun k:ℕ=>((k:ℝ)+r-1/2)/((k:ℝ)+r+4)) atTop (𝓝 1):=by
  have H:Tendsto (fun k:ℕ=>(k:ℝ)+r+4) atTop atTop:=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(r:ℝ)))).atTop_add
      (tendsto_const_nhds (x:=(4:ℝ)))
  have E:(fun k:ℕ=>((k:ℝ)+r-1/2)/((k:ℝ)+r+4))=
      fun k:ℕ=>1+(-9/2:ℝ)/((k:ℝ)+r+4):=by
    funext k
    field_simp (disch:=positivity)
    ring
  rw [E]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(-9/2:ℝ))).div_atTop H)

theorem boundary (r:ℕ):
    Tendsto (fun k:ℕ=>(k:ℝ)^4*(weight r k:ℝ)) atTop (𝓝 (1/π)):=by
  induction r with
  | zero=>exact MellinOddRROddSevenWeight.boundary MellinOddRROddSevenActualWallis.actual
  | succ r ih=>
    have H:=ih.mul (ratio_limit r)
    have E:(fun k:ℕ=>(k:ℝ)^4*(weight (r+1) k:ℝ))=
      fun k:ℕ=>((k:ℝ)^4*(weight r k:ℝ))*(((k:ℝ)+r-1/2)/((k:ℝ)+r+4)):=by
      funext k;rw [weight];push_cast;ring
    rw [E]
    simpa using H

theorem lower_boundary (r j:ℕ) (J:j<4):
    Tendsto (fun k:ℕ=>(k:ℝ)^j*(weight r k:ℝ)) atTop (𝓝 0):=by
  induction r with
  | zero=>exact MellinOddRROddSevenWeight.lower_boundary MellinOddRROddSevenActualWallis.actual j J
  | succ r ih=>
    have H:=ih.mul (ratio_limit r)
    have E:(fun k:ℕ=>(k:ℝ)^j*(weight (r+1) k:ℝ))=
      fun k:ℕ=>((k:ℝ)^j*(weight r k:ℝ))*(((k:ℝ)+r-1/2)/((k:ℝ)+r+4)):=by
      funext k;rw [weight];push_cast;ring
    rw [E]
    simpa using H

#print axioms radial_step
#print axioms boundary
end
end AdS4CFT3.MellinOddRRAllOddWeight

import AdS4CFT3.ThermalHairBaldPolarEulerGammaDivisor

/-!
# Positive static shape susceptibility for the full compact harmonic spectrum

The quotient's threshold at λ=1/4 does not obstruct the equilibrium
response. In the complementary range all four Euler arguments are
positive real; in the principal range the Γ-pairs are complex
conjugates. This proves a positive real shear and pressure coefficient
on both ranges, without imposing the continuum lower bound λ≥1/4.
The two branches agree at the threshold, where the answer involves
Γ(1/4)/Γ(3/4) rather than a pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open Set Filter Complex
open scoped Topology ComplexConjugate

def staticQuotient (x y : ℝ) := Real.Gamma x*Real.Gamma y/(Real.Gamma (x+1/2)*Real.Gamma (y+1/2))
def principalQuotient (x : ℂ) :=‖Gamma x‖^2/‖Gamma (x+1/2)‖^2

theorem complementary_static {lam : ℝ} (lp : 0<lam) (small : lam≤1/4) :
    let x:=(1/2+Real.sqrt (1/4-lam))/2
    let y:=(1/2-Real.sqrt (1/4-lam))/2
    ratio lam 0=(staticQuotient x y:ℂ) ∧ 0<staticQuotient x y :=by
  let x:=(1/2+Real.sqrt (1/4-lam))/2
  let y:=(1/2-Real.sqrt (1/4-lam))/2
  have a₀:a lam 0=(x:ℂ):=by dsimp [a,rootShift,x];rw [if_pos small];push_cast;ring
  have b₀:b lam 0=(y:ℂ):=by dsimp [b,rootShift,y];rw [if_pos small];push_cast;ring
  obtain ⟨h,k⟩:=parameter_domain lp (show (0:ℝ)≤(0:ℂ).re by norm_num)
  rw [a₀,ofReal_re] at h;rw [b₀,ofReal_re] at k
  have e (t : ℝ):(t:ℂ)+1/2=((t+1/2:ℝ):ℂ):=by push_cast;rfl
  refine ⟨?_,div_pos (mul_pos (Real.Gamma_pos_of_pos h) (Real.Gamma_pos_of_pos k))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith : 0<x+1/2)) (Real.Gamma_pos_of_pos (by linarith : 0<y+1/2)))⟩
  unfold ratio;rw [a₀,b₀,e x,e y];simp only [Gamma_ofReal,staticQuotient,ofReal_div,ofReal_mul];rfl

theorem principal_static {lam : ℝ} (lp : 1/4<lam) :
    ratio lam 0=(principalQuotient (a lam 0):ℂ) ∧ 0<principalQuotient (a lam 0) :=by
  have pos:0<lam:=by linarith
  have dom:0<(a lam 0).re:=(parameter_domain pos (show 0≤(0:ℂ).re by norm_num)).1
  have dom':0<(a lam 0+1/2).re:=by simp;linarith
  have neg:conj (rootShift lam)= -rootShift lam:=by
    simp only [rootShift,if_neg (not_le.mpr lp),map_mul,conj_I,conj_ofReal,neg_mul]
  have b₀:b lam 0=conj (a lam 0):=by
    dsimp [a,b];simp only [map_div₀,map_add,map_zero,map_one,map_ofNat,neg,sub_eq_add_neg]
  have b₁:b lam 0+1/2=conj (a lam 0+1/2):=by simp only [b₀,map_add,map_div₀,map_one,map_ofNat]
  refine ⟨?_,div_pos (sq_pos_of_pos (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos dom)))
    (sq_pos_of_pos (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos dom')))⟩
  unfold ratio;rw [b₁,b₀,Gamma_conj,Gamma_conj,mul_conj',mul_conj']
  push_cast [principalQuotient];rfl

theorem static_susceptibilities {lam : ℝ} (lp : 0<lam) :
    ∃c : ℝ,0<c ∧ ratio lam 0=(c:ℂ) ∧
      (lam:ℂ)/4*ratio lam 0=((lam*c/4:ℝ):ℂ) ∧
      (lam:ℂ)*((lam:ℂ)+2)/8*ratio lam 0=((lam*(lam+2)*c/8:ℝ):ℂ) ∧
      0<lam*(lam+2)*c/8 :=by
  have q : ∃c : ℝ,0<c ∧ ratio lam 0=(c:ℂ):=by
    by_cases e:lam≤1/4
    · obtain ⟨q,p⟩:=complementary_static lp e;exact ⟨_,p,q⟩
    · obtain ⟨q,p⟩:=principal_static (lt_of_not_ge e);exact ⟨_,p,q⟩
  obtain ⟨c,p,e⟩:=q
  refine ⟨c,p,e,?_,?_,by positivity⟩ <;> rw [e] <;> push_cast <;> ring

theorem threshold_value :
    ratio (1/4) 0=((Real.Gamma (1/4)/Real.Gamma (3/4))^2:ℝ) :=by
  have l:= (complementary_static (by norm_num : 0<(1/4:ℝ)) le_rfl).1
  norm_num [staticQuotient] at l
  rw [l];push_cast;ring

#print axioms static_susceptibilities
#print axioms threshold_value
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler

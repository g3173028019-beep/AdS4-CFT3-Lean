import AdS4CFT3.TwistedAbelianGenusThree
/-! # Exact destructive interference in a pole-free flavored twisted index
At N=1 and the physical angular fugacities (5π/6,π/6,π/2,π/2), the full
genus-three index is zero for every k≥3. If 4∤k, *all* k² genuine abelian
Bethe vacua are regular, individually nonzero, and still cancel exactly.
This is not the equal-fugacity black-hole point. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
open Complex Finset Polynomial AdS4CFT3.RankOneBF
def theta:ℂ:=((Real.pi/3:ℝ):ℂ)*I
def cancelMass:Mass:=![theta,-theta,0]
def cancelY:Four:=fug cancelMass
theorem cancel_components:cancelY 0=I*Complex.exp theta ∧ cancelY 1=I*Complex.exp (-theta) ∧ cancelY 2=I ∧ cancelY 3=I:=by
  simp [cancelY,cancelMass,fug,fourth]
theorem cancel_angles:∀a:Fin 4,cancelY a=Complex.exp (I*((![5*Real.pi/6,Real.pi/6,Real.pi/2,Real.pi/2]:Fin 4→ℝ) a:ℂ)):=by
  let m:ℂ:=((Real.pi/2:ℝ):ℂ)*I
  have half:Complex.exp m=I:=by dsimp [m];push_cast;exact Complex.exp_pi_div_two_mul_I
  obtain ⟨a,b,c,d⟩:=cancel_components
  intro j;fin_cases j
  · change cancelY 0=Complex.exp (I*((5*Real.pi/6:ℝ):ℂ))
    calc cancelY 0 = Complex.exp (m+theta) := by rw [Complex.exp_add,half];exact a
         _ = _ := by congr 1;dsimp [m,theta];push_cast;ring
  · change cancelY 1=Complex.exp (I*((Real.pi/6:ℝ):ℂ))
    calc cancelY 1 = Complex.exp (m + -theta) := by rw [Complex.exp_add,half];exact b
         _ = _ := by congr 1;dsimp [m,theta];push_cast;ring
  · change cancelY 2=Complex.exp (I*((Real.pi/2:ℝ):ℂ))
    calc cancelY 2 = Complex.exp m := c.trans half.symm
         _ = _ := by congr 1;dsimp [m];ring
  · change cancelY 3=Complex.exp (I*((Real.pi/2:ℝ):ℂ))
    calc cancelY 3 = Complex.exp m := d.trans half.symm
         _ = _ := by congr 1;dsimp [m];ring
theorem cancel_sum_pair:cancelY 0+cancelY 1=I:=by
  have C:Complex.cos ((Real.pi/3:ℝ):ℂ)=(1:ℂ)/2:=by rw [←Complex.ofReal_cos,Real.cos_pi_div_three];norm_num
  unfold Complex.cos at C
  have T:Complex.exp theta+Complex.exp (-theta)=1:=by
    dsimp [theta];rw [←neg_mul];linear_combination 2*C
  rw [cancel_components.1,cancel_components.2.1,←mul_add,T,mul_one]
theorem zero_index {k:ℕ}(hk:3≤k):fullOdd k 1 cancelY=0:=by
  rw [genus_three_large_level (Y:=cancelY) hk (fug_nz cancelMass) (balanced_fug cancelMass),cancel_sum_pair,cancel_components.2.2.1,cancel_components.2.2.2]
  have r:2+I*(I+I)=0:=by linear_combination 2*Complex.I_sq
  rw [r,mul_zero]
private theorem cubics:cancelY 0^3=I ∧ cancelY 1^3=I:=by
  have e:Complex.exp theta^3=(-1:ℂ):=by
    rw [←Complex.exp_natCast_mul];norm_num only [Nat.cast_ofNat];rw [show (3:ℂ)*theta=Real.pi*I by unfold theta;push_cast;ring,Complex.exp_pi_mul_I]
  have f:Complex.exp (-theta)^3=(-1:ℂ):=by
    rw [Complex.exp_neg,inv_pow,e];norm_num
  rw [cancel_components.1,cancel_components.2.1,mul_pow,mul_pow,Complex.I_pow_three,e,f];simp
theorem all_regular_unity {k:ℕ}(d:¬4∣k){r:ℂ}(h:r^k=1):reg cancelY r:=by
  have notC:r^3≠I:=by
    intro e;have q:(I:ℂ)^k=1:=by rw [←e,←pow_mul,Nat.mul_comm 3 k,pow_mul,h,one_pow]
    exact d ((Complex.isPrimitiveRoot_I.pow_eq_one_iff_dvd k).mp q)
  have nq:1-I*r≠0:=by
    intro t;have s:r= -I:=by linear_combination I*t + r*Complex.I_sq
    apply notC;rw [s,show (-I)^3= -(I^3) by ring,Complex.I_pow_three,neg_neg]
  have a:cancelY 0-r≠0:=by intro t;apply notC;rw [←sub_eq_zero.mp t,cubics.1]
  have b:cancelY 1-r≠0:=by intro t;apply notC;rw [←sub_eq_zero.mp t,cubics.2]
  exact ⟨by unfold numer;rw [cancel_components.2.2.1,cancel_components.2.2.2];exact mul_ne_zero nq nq, mul_ne_zero a b⟩
open scoped Classical in
def rootCount (k:ℕ)(Y:Four):ℕ:=∑j∈range k,let r:=unitRoot k^j
  if reg Y r then (lifts k Y r).card else 0
theorem count_cancel {k:ℕ}(hk:0<k)(d:¬4∣k):rootCount k cancelY=k^2:=by
  classical
  let w:=unitRoot k
  have W:w^k=1:=(Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one
  have r(j:ℕ):reg cancelY (w^j):=all_regular_unity d (by rw [←pow_mul,Nat.mul_comm j k,pow_mul,W,one_pow])
  change (∑j∈range k,if reg cancelY (w^j) then (lifts k cancelY (w^j)).card else 0)=_
  calc
    _ = ∑ _j∈range k,k := by
      apply Finset.sum_congr rfl;intro j _
      rw [if_pos (r j)];exact lifts_number (Y:=cancelY) hk (fug_nz cancelMass) (r j)
    _ = _ := by simp [pow_two]
theorem every_summand_nonzero {k:ℕ}(hk:0<k)(d:¬4∣k){r:ℂ}(h:r^k=1){x:ℂ}(lift:x∈lifts k cancelY r):
    FiniteBethe.IsRoot (scattering cancelY) k x (x*r) ∧ residue k cancelY x (x*r)≠0:=by
  obtain ⟨xn,root⟩:=(lift_equation hk (fug_nz cancelMass) (all_regular_unity d h) h).1 lift
  have rn:r≠0:=by intro E;rw [E,zero_pow hk.ne'] at h;exact zero_ne_one h
  have open':=all_regular_unity d h
  refine ⟨root,?_⟩;rw [residue_ratio xn rn,eval_poly]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hk.ne'))) (div_ne_zero (mul_ne_zero open'.2 open'.1) (pow_ne_zero _ rn))
theorem nine_vacua_cancel:rootCount 3 cancelY=9 ∧ fullOdd 3 1 cancelY=0:=⟨count_cancel (by decide) (by decide),zero_index (by decide)⟩
#print axioms nine_vacua_cancel
#print axioms every_summand_nonzero
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian

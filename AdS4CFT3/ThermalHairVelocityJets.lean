import AdS4CFT3.ThermalHairLorentzianConstraints

/-!
# Linearizing the full time-dependent EKG loads about a static solution

The independent jets include variation of the lapse, blackening factor,
radial and time derivatives of the scalar. At zero *background* scalar
velocity the velocity-squared terms in both radial Einstein equations
drop out, while the mixed Ricci component provides a nontrivial mass
transport law. The scalar time momentum varies with the optical weight
r²/(D F); it is not a free choice of Lorentzian completion of a static
quadratic form.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qLorentzTimeMomentum (r D F vt : ℝ) := r^2/(D*F)*vt

lemma qLorentzTimeMomentum_jet {r e d f v : ℝ} {D F V : ℝ→ℝ}
    (HD : HasDerivAt D d e) (HF : HasDerivAt F f e) (HV : HasDerivAt V v e)
    (Z : V e=0) (N : D e*F e≠0) :
    HasDerivAt (fun a=>qLorentzTimeMomentum r (D a) (F a) (V a)) (r^2/(D e*F e)*v) e := by
  apply (((hasDerivAt_const e (r^2)).fun_div (HD.fun_mul HF) N).fun_mul HV).congr_deriv
  rw [Z,mul_zero,zero_add]

lemma qLorentzMassFlow_jet {γ r e f w v : ℝ} {F W V : ℝ→ℝ}
    (HF : HasDerivAt F f e) (HW : HasDerivAt W w e) (HV : HasDerivAt V v e)
    (Z : V e=0) :
    HasDerivAt (fun a=>qLorentzMassFlow γ r (F a) (W a) (V a)) (γ*r^2*F e*W e*v) e := by
  apply (((HF.const_mul (γ*r^2)).fun_mul HW).fun_mul HV).congr_deriv
  rw [Z,mul_zero,zero_add]

lemma qLorentzEnergy_jet {γ r e d f w v pot : ℝ} {D F W V A : ℝ→ℝ}
    (HD : HasDerivAt D d e) (HF : HasDerivAt F f e) (HW : HasDerivAt W w e)
    (HV : HasDerivAt V v e) (HA : HasDerivAt A pot e)
    (Z : V e=0) (n : D e≠0) (m : F e≠0) :
    HasDerivAt (fun a=>qLorentzEnergy γ r (D a) (F a) (W a) (V a) (A a))
      (γ*r^2*(f*(W e)^2/2+F e*W e*w+pot)) e := by
  have N:2*(D e)^2*F e≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ n)) m
  have T:=(HV.fun_pow 2).fun_div (((HD.fun_pow 2).const_mul 2).fun_mul HF) N
  apply (((((HF.fun_mul (HW.fun_pow 2)).div_const 2).fun_add T).fun_add HA).const_mul (γ*r^2)).congr_deriv
  rw [Z]; simp only [pow_one,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,sub_zero,zero_div,add_zero]; ring

lemma qLorentzLapse_jet {γ r e d f w v : ℝ} {D F W V : ℝ→ℝ}
    (HD : HasDerivAt D d e) (HF : HasDerivAt F f e) (HW : HasDerivAt W w e) (HV : HasDerivAt V v e)
    (Z : V e=0) (n : D e≠0) (m : F e≠0) :
    HasDerivAt (fun a=>qLorentzLapse γ r (D a) (F a) (W a) (V a))
      (-2*γ*r*W e*w) e := by
  have N:(D e)^2*(F e)^2≠0:=mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ m)
  have T:=(HV.fun_pow 2).fun_div ((HD.fun_pow 2).fun_mul (HF.fun_pow 2)) N
  apply (((HW.fun_pow 2).fun_add T).const_mul (-(γ*r))).congr_deriv
  rw [Z]; simp only [pow_one,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,sub_zero,zero_div,add_zero]; ring

lemma qLorentzEnergy_perturbation {γ r e dm d dw v : ℝ} {M D W V A : ℝ→ℝ} {a : ℝ}
    (HM : HasDerivAt M dm e) (HD : HasDerivAt D d e) (HW : HasDerivAt W dw e)
    (HV : HasDerivAt V v e) (HA : HasDerivAt A a e) (Z : V e=0)
    (p : r≠0) (n : D e≠0) (f : qBlack r (M e)≠0) :
    HasDerivAt (fun z=>qLorentzEnergy γ r (D z) (qBlack r (M z)) (W z) (V z) (A z))
      (-(γ*r*(W e)^2)*dm+γ*r^2*(qBlack r (M e)*W e*dw+a)) e := by
  have B:HasDerivAt (fun z=>qBlack r (M z)) (-2*dm/r) e:=by
    apply ((hasDerivAt_const e (r^2-1)).fun_sub ((HM.const_mul 2).div_const r)).congr_deriv
    ring
  apply (qLorentzEnergy_jet HD B HW HV HA Z n f).congr_deriv
  field_simp [p]; ring

/-- The matrix of multiplication by z=s+iω is nonsingular for every
nonstatic mode. Hence the two metric-flow equations enforce *zero*
first-law charge in each real quadrature rather than allowing a
frequency-dependent free mass source. -/
theorem qLorentzFlow_invert {s ω A B m n u v : ℝ} (z : s^2+ω^2≠0)
    (X : A*(s*m-ω*n)=B*(s*u-ω*v)) (Y : A*(s*n+ω*m)=B*(s*v+ω*u)) :
    A*m=B*u ∧ A*n=B*v := by
  constructor
  · apply mul_left_cancel₀ z; linear_combination s*X+ω*Y
  · apply mul_left_cancel₀ z; linear_combination s*Y-ω*X

#print axioms qLorentzEnergy_perturbation
#print axioms qLorentzFlow_invert
end
end AdS4CFT3.Scalar.Thermal

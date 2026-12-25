import AdS4CFT3.TwistedABJMActualOffRingPolynomial
/-! Both monic quadratic pairs are precisely the original homogeneous
matter ratio. Reflecting the opposite-node color through the actual
radius of the variable color gives the conjugate genuine matter ratio.
Same-ring colors are fixed and therefore cancel from the row comparison. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Polynomial

def actualRingRatio (lo:Bool)(a w:ℂ):ℂ:=if lo then w/a else a/w
def actualRingMatter (lo:Bool)(Y:Flavors)(a w:ℂ):ℂ:=matter Y (actualRingRatio lo a w)

theorem actual_ring_matter_eval (lo:Bool)(Y:Flavors)(ny:∀i,Y i≠0)(B:balanced Y)
    (a w:ℂ)(na:a≠0)(nw:w≠0):
    (actualRingNumerator lo Y w).eval a/(actualRingDenominator lo Y w).eval a=actualRingMatter lo Y a w:=by
  cases lo with
  | false=>
    simp only [actualRingNumerator,actualRingDenominator,actualRingMatter,actualRingRatio,Bool.false_eq_true,if_false,eval_mul,eval_sub,eval_X,eval_C]
    rw [←homogeneousLink_is_actual Y nw]
    unfold homogeneousLink edgeNum edgeDen
    have n₂:w-Y 2*a= -(Y 2*(a-w/Y 2)):=by field_simp [ny 2] <;>ring
    have n₃:w-Y 3*a= -(Y 3*(a-w/Y 3)):=by field_simp [ny 3] <;>ring
    have d₀:Y 0*w-a= -(a-Y 0*w):=by ring
    have d₁:Y 1*w-a= -(a-Y 1*w):=by ring
    have E:Y 0*Y 1*Y 2*Y 3=1:=by simpa [balanced,Fin.prod_univ_four,mul_assoc] using B
    rw [n₂,n₃,d₀,d₁,neg_mul_neg,neg_mul_neg]
    symm
    calc _=(Y 0*Y 1*Y 2*Y 3)*(((a-w/Y 2)*(a-w/Y 3))/((a-Y 0*w)*(a-Y 1*w))):=by ring
         _=_:=by rw [E,one_mul]
  | true=>
    simp only [actualRingNumerator,actualRingDenominator,actualRingMatter,actualRingRatio,if_true,eval_mul,eval_sub,eval_X,eval_C]
    rw [←homogeneousLink_is_actual Y na]
    unfold homogeneousLink edgeNum edgeDen
    have d₀:Y 0*a-w=Y 0*(a-w/Y 0):=by field_simp [ny 0] <;>ring
    have d₁:Y 1*a-w=Y 1*(a-w/Y 1):=by field_simp [ny 1] <;>ring
    rw [d₀,d₁,show Y 0*(a-w/Y 0)*(Y 1*(a-w/Y 1))=Y 0*Y 1*((a-w/Y 0)*(a-w/Y 1)) by ring,←mul_div_assoc]
    exact (mul_div_mul_left _ _ (mul_ne_zero (ny 0) (ny 1))).symm

theorem actual_ring_matter_den_nonzero (lo:Bool)(Y:Flavors)(ny:∀i,Y i≠0)(B:balanced Y)
    (a w:ℂ)(na:a≠0)(nw:w≠0)(R:regular Y (actualRingRatio lo a w)):
    (actualRingDenominator lo Y w).eval a≠0:=by
  intro E
  have H:=actual_ring_matter_eval lo Y ny B a w na nw
  rw [E,div_zero] at H
  exact torus_matter_nz Y _ R ny H.symm

lemma actual_ring_conj_radius (a:ℂ)(na:a≠0){ρ:ℝ}(R:‖a‖=ρ):conj a=(ρ:ℂ)^2/a:=by
  apply (eq_div_iff na).mpr
  rw [mul_comm,Complex.mul_conj',R]

lemma actual_ring_partner_fixed (w:ℂ)(nw:w≠0){ρ:ℝ}(R:‖w‖=ρ):actualRingReflectedPartner ρ w=w:=by
  unfold actualRingReflectedPartner
  apply (div_eq_iff ((_root_.map_ne_zero _).mpr nw)).mpr
  rw [Complex.mul_conj',R]

lemma actual_ring_partner_nonzero (w:ℂ){ρ:ℝ}(h:ρ≠0)(nw:w≠0):actualRingReflectedPartner ρ w≠0:=
  div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h)) ((_root_.map_ne_zero _).mpr nw)

lemma actual_ring_ratio_nonzero (lo:Bool)(a w:ℂ)(na:a≠0)(nw:w≠0):actualRingRatio lo a w≠0:=by
  cases lo <;> first | exact div_ne_zero na nw | exact div_ne_zero nw na

theorem actual_ring_ratio_reflection (lo:Bool)(a w:ℂ)(na:a≠0)(nw:w≠0){ρ:ℝ}(R:‖a‖=ρ):
    radialReflect (actualRingRatio lo a w)=actualRingRatio lo a (actualRingReflectedPartner ρ w):=by
  have Hρ:ρ≠0:=R ▸ norm_ne_zero_iff.mpr na
  have hc:conj w≠0:=(_root_.map_ne_zero _).mpr nw
  cases lo <;> simp only [actualRingRatio,actualRingReflectedPartner,Bool.false_eq_true,if_false,if_true,radialReflect,map_div₀,actual_ring_conj_radius a na R] <;>
    field_simp [na,hc,Complex.ofReal_ne_zero.mpr Hρ] <;>ring

theorem actual_ring_link_reflection (lo:Bool)(Y:Flavors)(U:∀i,‖Y i‖=1)(B:balanced Y)
    (a w:ℂ)(na:a≠0)(nw:w≠0){ρ:ℝ}(R:‖a‖=ρ)(P:regular Y (actualRingRatio lo a w)):
    actualRingMatter lo Y a (actualRingReflectedPartner ρ w)=conj (actualRingMatter lo Y a w)∧
    regular Y (actualRingRatio lo a (actualRingReflectedPartner ρ w)):=by
  have E:=actual_ring_ratio_reflection lo a w na nw R
  unfold actualRingMatter
  rw [←E]
  exact ⟨actual_matter_radial_reflection Y U B (actual_ring_ratio_nonzero lo a w na nw) P,
    radial_reflection_regular Y U (actual_ring_ratio_nonzero lo a w na nw) P⟩

#print axioms actual_ring_link_reflection
#print axioms actual_ring_matter_eval
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

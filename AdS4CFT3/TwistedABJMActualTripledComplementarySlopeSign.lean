import AdS4CFT3.TwistedABJMActualTripledComplementaryFourierEdges

/-! # Actual pairwise negative imaginary neutral slope on the upper half plane

Each actual antipodal chiral pair has neutral contribution
  g=-6q/(1-q²), q=(B*r)^3.
For actual upper-half-plane q its imaginary part is strictly
negative, since
  -Im g=6 Im(q)(1+|q|²)/|1-q²|².
This exact algebraic sign, applied separately to both pairs,
is the strict physical input for the verified twisted energy
argument. No magnitude estimate or general split sign claim.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal

theorem pair_safe_denominator (z:ℂ)(P:(-z)^3≠1)(Q:z^3≠1):
    1-(z^3)^2≠0:=by
  have A:1+z^3≠0:=by
    intro H
    apply P
    calc
      (-z)^3= -(z^3):=by ring
      _=1:=by linear_combination -H
  rw [show 1-(z^3)^2=(1+z^3)*(1-z^3) by ring]
  exact mul_ne_zero A (sub_ne_zero.mpr Q.symm)

theorem neutral_pair_formula (z:ℂ)(P:(-z)^3≠1)(Q:z^3≠1):
    pairedMode z 0/2= -6*(z^3)/(1-(z^3)^2):=by
  have A:1+z^3≠0:=by
    intro H
    apply P
    calc
      (-z)^3= -(z^3):=by ring
      _=1:=by linear_combination -H
  have B:1-z^3≠0:=sub_ne_zero.mpr Q.symm
  have C:=pair_safe_denominator z P Q
  have C':1-z^6≠0:=by simpa only [←pow_mul] using C
  norm_num [pairedMode]
  field_simp [A,B,C,C'] <;>ring

theorem rational_pair_slope_formula (q:ℂ):
    (-6*q/(1-q^2)).im= -(6*q.im*(1+Complex.normSq q))/Complex.normSq (1-q^2):=by
  rw [Complex.div_im,←sub_div]
  congr 1
  simp only [pow_two,Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.sub_re,Complex.normSq_apply,
    Complex.neg_im,Complex.neg_re,Complex.one_re,Complex.one_im]
  norm_num <;>ring

theorem rational_pair_slope_strict (q:ℂ)(P:0<q.im)(Q:1-q^2≠0):
    0< -(-6*q/(1-q^2)).im:=by
  rw [rational_pair_slope_formula,neg_div,neg_neg]
  exact div_pos (mul_pos (mul_pos (by norm_num) P) (by linarith [Complex.normSq_nonneg q]))
    (Complex.normSq_pos.mpr Q)

theorem actual_complementary_pair_slope_strict(b:Fin 2→ℂ)(B:∀a,b a≠0)(r:ℂ)
    (R:regular (powered 3 (splitFugacity b)) (r^3))(a:Fin 2)(I0:0<((b a*r)^3).im):
    0< -(pairSlope b r a).im:=by
  have H:=split_pair_safe b B r R a
  rw [pairSlope,pairModePart,neutral_pair_formula _ H.1 H.2]
  exact rational_pair_slope_strict _ I0 (pair_safe_denominator _ H.1 H.2)

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_complementary_pair_slope_strict

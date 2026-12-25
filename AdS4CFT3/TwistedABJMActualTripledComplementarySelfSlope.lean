import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalSlopes

/-! # Original paired Cartan self-edge quantitative dissipation
Actual paired lower/upper nodes at equal color share real log radial
coordinate. Hence the corresponding original cubed twisted ratio has
unit norm. The exact neutral chiral-pair slope has -Im g≥3 on this
unit upper semicircle, even arbitrarily near a wall. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal

theorem unit_q_pair_slope_lower(q:ℂ)(U:‖q‖=1)(P:0<q.im):
    3≤ -(-6*q/(1-q^2)).im:=by
  have H:Complex.normSq q=1:=by rw [Complex.normSq_eq_norm_sq,U,one_pow]
  have H':q.re^2+q.im^2=1:=by simpa [Complex.normSq_apply,pow_two] using H
  have D:Complex.normSq (1-q^2)=4*q.im^2:=by
    simp only [Complex.normSq_apply,pow_two,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im]
    calc
      _=1-2*(q.re^2-q.im^2)+(q.re^2+q.im^2)^2:=by ring
      _=4*q.im^2:=by rw [H'];linarith
      _=4*(q.im*q.im):=by ring
  rw [rational_pair_slope_formula,neg_div,neg_neg,H,D]
  have T:q.im≤1:=(le_abs_self _).trans ((Complex.abs_im_le_norm q).trans_eq U)
  apply (le_div_iff₀ (by positivity:0<4*q.im^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_right T P.le]

theorem actual_complementary_pair_self_lower(b:Fin 2→ℂ)(B:∀a,b a≠0)(r:ℂ)
    (R:regular (powered 3 (splitFugacity b)) (r^3))(a:Fin 2)
    (U:‖(b a*r)^3‖=1)(P:0<((b a*r)^3).im):3≤ -(pairSlope b r a).im:=by
  have H:=split_pair_safe b B r R a
  rw [pairSlope,pairModePart,neutral_pair_formula _ H.1 H.2]
  exact unit_q_pair_slope_lower _ U P

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary

namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N κ:ℕ}

theorem actual_complementary_self_unit(a c:ℝ)(x δ:ActualPairedRealPoint N)(u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (i:Fin N)(t:Fin 2):‖(actualComplementaryB a c t*(v i/u i))^3‖=1:=by
  let w:=actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ
  have E:u i^3=Complex.exp (w (.inl i)):=congrFun X i
  have F:v i^3=Complex.exp (w (.inr i)):=congrFun Y i
  rw [mul_pow,div_pow,actual_complementary_B_cube,E,F,←Complex.exp_sub,←Complex.exp_add,Complex.norm_exp]
  have L: (w (.inl i)).re=x i:=(actual_split_paired_cartan_left κ _ x δ i).1
  have R: (w (.inr i)).re=x i:=(actual_split_paired_cartan_right κ _ x δ i).1
  simp [Complex.add_re,Complex.mul_re,Complex.sub_re,L,R]

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_complementary_pair_self_lower
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_self_unit

import AdS4CFT3.TwistedABJMActualTripledGenericRankTwoEdges

/-! # A zero generic mean correction identifies the two unordered unit twist pairs
This is a genuine obstruction, not a numerical sample. For four unit
phases whose two sums are nonzero, equality of sums forces equality of
pair products via conjugation. Hence one lower phase equals one upper
phase. The physical angular arc lemma below will exclude this at every
integer-independent source selected by the generic shape-gap theorem. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
open Complex Finset

theorem unit_conj_mul_self(z:ℂ)(U:‖z‖=1):conj z*z=1:=by
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,U,one_pow,Complex.ofReal_one]

theorem unit_pair_sum_product(a b:ℂ)(A:‖a‖=1)(B:‖b‖=1):conj (a+b)*(a*b)=a+b:=by
  have A':conj a*a=1:=unit_conj_mul_self a A
  have B':conj b*b=1:=unit_conj_mul_self b B
  rw [map_add]
  calc
    _=(conj a*a)*b+(conj b*b)*a:=by ring
    _=_:=by rw [A',B',one_mul,one_mul,add_comm]

theorem unit_pair_sum_match(a b c d:ℂ)(A:‖a‖=1)(B:‖b‖=1)(C:‖c‖=1)(D:‖d‖=1)
    (S:a+b≠0)(E:a+b=c+d):a=c∨a=d:=by
  have P:=unit_pair_sum_product a b A B
  have Q:=unit_pair_sum_product c d C D
  rw [←E] at Q
  have X:a*b=c*d:=mul_left_cancel₀ (show conj (a+b)≠0 from fun H=>S (by simpa using congrArg (fun z:ℂ=>conj z) H)) (P.trans Q.symm)
  have Z:(a-c)*(a-d)=0:=by linear_combination a*E-X
  exact (mul_eq_zero.mp Z).imp sub_eq_zero.mp sub_eq_zero.mp

theorem mean_twist_unit(Y:Flavors)(U:∀a,‖Y a‖=1)(a:Fin 4):‖meanTwist Y a‖=1:=by
  rw [meanTwist,norm_pow,norm_inv,physical_letter_phase_unit Y U a,inv_one,one_pow]

theorem mean_correction_zero_implies_match(Y:Flavors)(U:∀a,‖Y a‖=1)
    (S:meanTwist Y 0+meanTwist Y 1≠0)(K:meanCorrection Y=0):
    meanTwist Y 0=meanTwist Y 2∨meanTwist Y 0=meanTwist Y 3:=by
  have H:(∑a:Fin 4,orientationSign a*meanTwist Y a)=0:=(mul_eq_zero.mp K).resolve_left (by norm_num)
  norm_num [Fin.sum_univ_four,orientationSign] at H
  apply unit_pair_sum_match _ _ _ _ (mean_twist_unit Y U 0) (mean_twist_unit Y U 1)
    (mean_twist_unit Y U 2) (mean_twist_unit Y U 3) S
  linear_combination H

end AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.mean_correction_zero_implies_match

import AdS4CFT3.M2AllRankProtectedStressCenterPhysicalWard
import AdS4CFT3.M2FIRankTwoMomentTower
/-!
# Literal rank-two gap moments in the original grouped stress observable

At N=2 the four actual thermal contacts consist of two unit
diagonal entries and two equal off-diagonal gap contacts.
The already checked original rank-two determinant Fourier
gap recurrence gives their exact measured first and second
powers at zero FI, with the identical original partition
normalization used by the grouped stress generator.
No historical mass-jet closure or rank-two fit is replayed.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset Oscillatory M2AllRankOrdered
open M2FIRankTwo (gap gapMoment normalizedGap physicalIntegral insert
  physical_gap_tower first_physical_gap sech)
noncomputable section

theorem actual_gap_average (m:ℕ):
    average (fun x:Vec 2=>gapMoment m (gap x))=(normalizedGap m 0).re:=by
  exact (average_actual (fun x:Vec 2=>gapMoment m (gap x))).symm

theorem rank_two_gap1:average (fun x:Vec 2=>gapMoment 1 (gap x))=1/6:=by
  rw [actual_gap_average,first_physical_gap]
  norm_num [Complex.div_re]

theorem rank_two_gap2:average (fun x:Vec 2=>gapMoment 2 (gap x))=3/40:=by
  have H:=physical_gap_tower 1 0
  rw [first_physical_gap] at H
  norm_num at H
  have E:normalizedGap 2 0=(3/40:ℂ):=by
    linear_combination (1/20:ℂ)*H
  rw [actual_gap_average,E]
  norm_num [Complex.div_re]

theorem rank_two_offdiag (x:Vec 2):
    thermalSquare x (0,1)=gapMoment 1 (gap x)∧
      thermalSquare x (1,0)=gapMoment 1 (gap x):=by
  constructor
  · rfl
  · have Z:pairGap x (1,0)= -(gap x):=by unfold pairGap gap;ring
    simp [thermalSquare,gapMoment,Z,sech,Real.cosh_neg]

theorem rank_two_q (x:Vec 2):quadraticWick x=1+gapMoment 1 (gap x):=by
  rw [quadratic_integrand]
  change (∑p:Block 2,thermalSquare x p)/2=_
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,thermal_diag,(rank_two_offdiag x).1,(rank_two_offdiag x).2]
  ring

theorem rank_two_contact_square (x:Vec 2):
    (∑p:Block 2,(thermalSquare x p)^2)=2+2*gapMoment 2 (gap x):=by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,thermal_diag,(rank_two_offdiag x).1,(rank_two_offdiag x).2]
  unfold gapMoment
  ring

theorem rank_two_four (x:Vec 2):
    extremalMoment x 2=4+4*gapMoment 1 (gap x)+4*gapMoment 2 (gap x):=by
  rw [second_grouped_exact,rank_two_q,rank_two_contact_square]
  unfold gapMoment
  ring

theorem actual_gap1_tame:Tame (fun x:Vec 2=>(gapMoment 1 (gap x):ℂ)):=by
  convert (thermal_contact_tame (N:=2) (0,1)) using 1
  funext x
  rw [(rank_two_offdiag x).1]

theorem actual_gap2_tame:Tame (fun x:Vec 2=>(gapMoment 2 (gap x):ℂ)):=by
  have T:=actual_gap1_tame.power 2
  convert T using 1
  funext x
  simp only [gapMoment,←Complex.ofReal_pow,←pow_mul]

end
end AdS4CFT3.M2AllRankProtectedStressBounds

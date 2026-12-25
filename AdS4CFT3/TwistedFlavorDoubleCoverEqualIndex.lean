import AdS4CFT3.TwistedFlavorDoubleCoverRankTwoProjection
import AdS4CFT3.TwistedFlavorDoubleCoverFixedPositivity
/-! # Closed all-high-level rank-two fixed-sector index at equal physical charge
At four equal Δ=π/2, resonant ratios have both zero continued numerator
and no active base. Thus the finite alias-free formula is a polynomial
in κ valid for every κ≥5, not an asymptotic fit. At κ=2 the entire
fixed sector disappears; this is odd degeneration, not destructive
interference among nonzero weights. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Polynomial Abelian Physical

theorem equal_phase :PhysicalPhase equalFlavors:=by
  constructor
  · intro i;change (starRingEnd ℂ) I*I=1;rw [Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg]
  · change I*I*I*I=1;rw [Complex.I_mul_I,neg_one_mul,neg_mul,Complex.I_mul_I,neg_neg]
theorem equal_square:squareY equalFlavors=fun _=>-1:=by funext i;exact Complex.I_sq
theorem equal_regular {r:ℂ}:reg (squareY equalFlavors) r ↔ r≠ -1:=by
  rw [equal_square];unfold reg numer denom;simp only [neg_one_mul,sub_neg_eq_add]
  constructor
  · intro e x;subst r;norm_num at e
  · intro n
    have a:1+r≠0:=by intro e;apply n;linear_combination e
    have b:-1-r≠0:=by intro e;apply n;linear_combination -e
    exact ⟨mul_ne_zero a a,mul_ne_zero b b⟩
theorem equal_numerator (k:ℕ):fixedNumerator k equalFlavors=
    C ((k:ℂ)^4)*(1+X)^4-C ((16:ℂ)*(k:ℂ)^2)*X*(1+X)^2:=by
  have a:wrZero equalFlavors=4*I:=by
    unfold wrZero equalFlavors;rw [Complex.I_mul_I];ring
  have b:wrOne equalFlavors=0:=by unfold wrOne;rw [equal_phase.balanced];ring
  have c:wrTwo equalFlavors=4*I:=by
    unfold wrTwo equalFlavors;rw [Complex.I_mul_I];ring
  have p:flavourPoly (squareY equalFlavors)=(1+X)^4:=by
    rw [equal_square];simp [flavourPoly];ring
  have ii:(C (4*I):Polynomial ℂ)^2= -16:=by
    rw [←map_pow,mul_pow,Complex.I_sq];norm_num [Polynomial.C_ofNat]
  have sq:(C (4*I)+C (4*I)*X : Polynomial ℂ)^2= -16*(1+X)^2:=by
    rw [←mul_one_add,mul_pow,ii]
  rw [fixedNumerator,p,a,b,c];simp only [zero_pow (by decide:2≠0),map_zero,zero_mul,sub_zero];rw [sq];simp only [map_mul,Polynomial.C_ofNat];ring

theorem equal_trace (k:ℕ)(r:ℂ):fixedTrace k equalFlavors r=
    ((k:ℂ)^4*(1+r)^4-16*(k:ℂ)^2*r*(1+r)^2)^2/r^4:=by
  simp [fixedTrace,equal_numerator]
theorem equal_resonance_debt (k:ℕ):resonanceDebt k equalFlavors=0:=by
  unfold resonanceDebt
  have every(j:Fin k):(if reg (squareY equalFlavors) (One.ratioRoot k j) then 0 else fixedTrace k equalFlavors (One.ratioRoot k j))=0:=by
    by_cases R:reg (squareY equalFlavors) (One.ratioRoot k j)
    · rw [if_pos R]
    · have atPole:One.ratioRoot k j= -1:=not_ne_iff.mp (mt equal_regular.mpr R)
      rw [if_neg R,atPole,equal_trace];norm_num
  simp only [every,sum_const_zero,mul_zero]

theorem equal_middle_coefficient (k:ℕ):((fixedNumerator k equalFlavors)^2).coeff 4=
    70*(k:ℂ)^8-640*(k:ℂ)^6+1536*(k:ℂ)^4:=by
  have e:(fixedNumerator k equalFlavors)^2=
    C ((k:ℂ)^8)*(1+X)^8-C (32*(k:ℂ)^6)*((1+X)^6*X)+C (256*(k:ℂ)^4)*((1+X)^4*X^2):=by
    rw [equal_numerator];simp only [map_pow,map_mul,map_ofNat];ring
  rw [e,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_mul_X _ 3,coeff_mul_X_pow _ 2 2]
  simp only [coeff_one_add_X_pow];norm_num [Nat.choose];ring

theorem equal_high_level_index {k:ℕ}(hk:4<k):
    fixedSectorSum (m:=1) (τ:=1) (by omega:0<k) (phase_nz equal_phase)=
      70*(k:ℂ)^10-640*(k:ℂ)^8+1536*(k:ℂ)^6:=by
  have e:=high_level_exact_projection hk (phase_nz equal_phase)
  rw [equal_resonance_debt,add_zero,equal_middle_coefficient] at e;rw [e];ring

theorem equal_level_two_index :
    fixedSectorSum (m:=1) (τ:=1) (by decide:0<1) (phase_nz equal_phase)=2304:=by
  rw [exact_rank_two_quadrature,Fin.sum_univ_one]
  have z:One.ratioRoot 1 0=1:=by simp [One.ratioRoot]
  rw [z,if_pos (equal_regular.mpr (by norm_num: (1:ℂ)≠ -1)),equal_trace];norm_num

theorem equal_level_four_index :
    fixedSectorSum (m:=1) (τ:=1) (by decide:0<2) (phase_nz equal_phase)=0:=by
  rw [exact_rank_two_quadrature]
  have v(j:Fin 2):fixedTrace 2 equalFlavors (One.ratioRoot 2 j)=0:=by
    have root:One.ratioRoot 2 j^2=(1:ℂ)^2:=by simpa only [one_pow] using One.root_order (by decide:0<2) j
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp root with p|p <;>rw [p,equal_trace] <;>norm_num
  simp [v]
theorem equal_level_four_no_fixed :¬Nonempty (Fixed 1 2 1 equalFlavors):=by
  intro existsFixed
  have pos:0<fixedBudget (m:=1) (by decide:0<2) equal_phase:=(rank_two_fixed_budget_pos_iff (by decide:0<2) equal_phase).mpr existsFixed
  have w:=exact_fixed_two_color_phase (by decide:0<2) equal_phase
  rw [equal_level_four_index] at w
  have z:=congrArg Complex.re w
  simp only [Complex.zero_re,Complex.ofReal_re] at z;linarith only [z,pos]

#print axioms equal_high_level_index
#print axioms equal_level_four_no_fixed
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

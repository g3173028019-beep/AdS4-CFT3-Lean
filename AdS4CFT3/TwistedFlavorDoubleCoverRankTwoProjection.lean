import AdS4CFT3.TwistedFlavorDoubleCoverRankTwoQuadrature
import AdS4CFT3.TwistedAbelianFlavorIndex
/-! # Exact finite Fourier projection of the original order-two-fixed sector
The computed quartic leaves only nine modes in its squared amplitude.
Levels κ>4 have no aliasing at the central coefficient. At a matter
resonance the corresponding correction is displayed explicitly rather
than analytically continuing the regular-root prescription. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Polynomial Abelian Physical
open AdS4CFT3.RankOneBF

def resonanceDebt (k:ℕ)(Y:Four):ℂ:=(k:ℂ)*∑j:Fin k,
  if reg (squareY Y) (One.ratioRoot k j) then 0 else fixedTrace k Y (One.ratioRoot k j)

theorem trace_character_projection {k:ℕ}(hk:0<k)(Y:Four):
    (∑j:Fin k,fixedTrace k Y (One.ratioRoot k j))=(k:ℂ)*slice ((fixedNumerator k Y)^2) k 4:=by
  let P:Polynomial ℂ:=(fixedNumerator k Y)^2
  have one(j:Fin k):fixedTrace k Y (One.ratioRoot k j)=P.eval (unitRoot k^j.val)/(unitRoot k^j.val)^4:=by
    simp only [fixedTrace,One.ratioRoot,P,Polynomial.eval_pow]
  simp_rw [one]
  exact (Fin.sum_univ_eq_sum_range (fun j:ℕ=>P.eval (unitRoot k^j)/(unitRoot k^j)^4) k).trans (projected_poly hk P 4)

theorem rank_two_complete_projection {k:ℕ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    fixedSectorSum (m:=1) (τ:=1) hk yn+resonanceDebt k Y=
    (k:ℂ)^2*slice ((fixedNumerator k Y)^2) k 4:=by
  rw [exact_rank_two_quadrature hk yn];unfold resonanceDebt
  rw [←mul_add,←sum_add_distrib]
  have split(j:Fin k):
      (if reg (squareY Y) (One.ratioRoot k j) then fixedTrace k Y (One.ratioRoot k j) else 0)+
      (if reg (squareY Y) (One.ratioRoot k j) then 0 else fixedTrace k Y (One.ratioRoot k j))=
      fixedTrace k Y (One.ratioRoot k j):=by split_ifs <;>simp
  simp_rw [split];rw [trace_character_projection hk];ring

private theorem central_mode_only {k j:ℕ}(hk:4<k)(hj:j≤8)(dv:(k:ℤ)∣(j:ℤ)-4):j=4:=by
  by_cases lower:4≤j
  · have z:=Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega:0≤(j:ℤ)-4) (by omega:(j:ℤ)-4<k) dv;omega
  · have neg:(k:ℤ)∣4-(j:ℤ):=by simpa only [neg_sub] using dvd_neg.mpr dv
    have z:=Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega:0≤4-(j:ℤ)) (by omega:4-(j:ℤ)<k) neg;omega

theorem no_alias_eight {k:ℕ}(hk:4<k)(P:Polynomial ℂ)(deg:P.natDegree≤8):slice P k 4=P.coeff 4:=by
  unfold slice
  calc
    _= (if (k:ℤ)∣((4:ℕ):ℤ)-4 then P.coeff 4 else 0):=by
      apply Finset.sum_eq_single 4
      · intro j hj ne
        have hle:j≤8:=by have jlt:=mem_range.mp hj;omega
        rw [if_neg (fun e=>ne (central_mode_only hk hle e))]
      · intro notin
        have lt:P.natDegree<4:=by simp only [mem_range] at notin;omega
        simp [coeff_eq_zero_of_natDegree_lt lt]
    _=P.coeff 4:=by simp

theorem high_level_exact_projection {k:ℕ}{Y:Four}(hk:4<k)(yn:∀j,Y j≠0):
    fixedSectorSum (m:=1) (τ:=1) (by omega:0<k) yn+resonanceDebt k Y=
    (k:ℂ)^2*((fixedNumerator k Y)^2).coeff 4:=by
  rw [rank_two_complete_projection (by omega:0<k) yn,no_alias_eight hk]
  calc ((fixedNumerator k Y)^2).natDegree≤2*(fixedNumerator k Y).natDegree:=natDegree_pow_le
       _≤8:=by have d:=numerator_degree k Y;omega

theorem regular_sector_projection {k:ℕ}{Y:Four}(hk:4<k)(yn:∀j,Y j≠0)
    (all:∀j:Fin k,reg (squareY Y) (One.ratioRoot k j)):
    fixedSectorSum (m:=1) (τ:=1) (by omega:0<k) yn=(k:ℂ)^2*((fixedNumerator k Y)^2).coeff 4:=by
  have e:=high_level_exact_projection hk yn
  simpa only [resonanceDebt,all,ite_true,sum_const_zero,mul_zero,add_zero] using e

#print axioms rank_two_complete_projection
#print axioms high_level_exact_projection
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

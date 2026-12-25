import AdS4CFT3.D4FluxActualHaarAllCartesianMoments

/-! # Sixth-order real Cartesian Haar moment classes

The full all-degree recurrence specializes to the three
distinct even partitions of six powers: 6, 4+2, and 2+2+2.
The formulas retain the actual area factor and are useful for
realizing explicit low scalar neutral quadrupole cubic matrix
elements. They follow by specializing the genuine all-degree
product formula and not by a new angular integration assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarSixthMoments
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarFourthEvenMoments (integralPoly)
open D4FluxActualHaarAllCartesianMoments (Ex evenMoment doubled exact_even_moment numerator_step numerator denominator oddFactor)
open D4FluxActualHaarMonomialRecurrence (moment)
open MvPolynomial
def s (i:Axis):Ex:=Finsupp.single i 1
theorem numerator_zero:numerator (0:Ex)=1:=by simp [numerator,oddFactor]
theorem degree_s (i:Axis):(s i).degree=1:=by simp [s]
theorem even_6 (i:Axis):integralPoly ((X i:P)^6)=area/64:=by
  let d:Ex:=s i+s i+s i
  have E:=exact_even_moment d
  have D:d.degree=3:=by simp [d,degree_s]
  have N:numerator d=15:=by
    unfold d
    have T (e:Ex):numerator (e+s i)=(2*(e i:ℂ)+1)*numerator e:=numerator_step e i
    rw [T,T,show s i=(0:Ex)+s i by simp,T,numerator_zero]
    norm_num [s]
  rw [D,N] at E
  have G:doubled d=Finsupp.single i 6:=by
    ext l;by_cases H:l=i
    · subst l;norm_num [d,doubled,s]
    · simp [d,doubled,s,Finsupp.single_apply,H,Ne.symm H]
  unfold evenMoment moment at E;rw [G] at E
  rw [X_pow_eq_monomial]
  norm_num [denominator,Finset.prod_range_succ] at E
  linear_combination E
theorem even_42 {i j:Axis} (h:i≠j):
    integralPoly ((X i:P)^4*(X j)^2)=area/320:=by
  let d:Ex:=s i+s i+s j
  have E:=exact_even_moment d
  have D:d.degree=3:=by simp [d,degree_s]
  have N:numerator d=3:=by
    unfold d
    have T (e:Ex) (k:Axis):numerator (e+s k)=(2*(e k:ℂ)+1)*numerator e:=numerator_step e k
    rw [T,T,show s i=(0:Ex)+s i by simp,T,numerator_zero]
    norm_num [s,Finsupp.single_apply,h,Ne.symm h]
  rw [D,N] at E
  have G:doubled d=Finsupp.single i 4+Finsupp.single j 2:=by
    ext l;by_cases H:l=i <;> by_cases J:l=j <;>
      simp_all [d,doubled,s,Finsupp.single_apply,Ne.symm h] <;>omega
  unfold evenMoment moment at E;rw [G] at E
  rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,mul_one]
  norm_num [denominator,Finset.prod_range_succ] at E
  linear_combination E
theorem even_222 {i j l:Axis} (h:i≠j) (h':i≠l) (h'':j≠l):
    integralPoly ((X i:P)^2*(X j)^2*(X l)^2)=area/960:=by
  let d:Ex:=s i+s j+s l
  have E:=exact_even_moment d
  have D:d.degree=3:=by simp [d,degree_s]
  have N:numerator d=1:=by
    unfold d
    have T (e:Ex) (k:Axis):numerator (e+s k)=(2*(e k:ℂ)+1)*numerator e:=numerator_step e k
    rw [T,T,show s i=(0:Ex)+s i by simp,T,numerator_zero]
    norm_num [s,Finsupp.single_apply,h,h',h'',Ne.symm h,Ne.symm h',Ne.symm h'']
  rw [D,N] at E
  have G:doubled d=Finsupp.single i 2+Finsupp.single j 2+Finsupp.single l 2:=by
    ext k;by_cases I:k=i <;> by_cases J:k=j <;> by_cases L:k=l <;>
      simp_all [d,doubled,s,Finsupp.single_apply,Ne.symm h,Ne.symm h',Ne.symm h''] <;>omega
  unfold evenMoment moment at E;rw [G] at E
  simp only [X_pow_eq_monomial,monomial_mul_monomial,mul_one]
  norm_num [denominator,Finset.prod_range_succ] at E
  exact E
end AdS4CFT3.D4FluxActualHaarSixthMoments
#print axioms AdS4CFT3.D4FluxActualHaarSixthMoments.even_6
#print axioms AdS4CFT3.D4FluxActualHaarSixthMoments.even_42
#print axioms AdS4CFT3.D4FluxActualHaarSixthMoments.even_222

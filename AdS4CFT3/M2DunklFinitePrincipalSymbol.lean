import AdS4CFT3.M2DunklFinitePrincipalCuts
import AdS4CFT3.M2DunklFiniteBinomialWeights
import AdS4CFT3.M2DunklFiniteRadialProduct
/-! # Principal symbol of the genuine finite-N protected mixed traces
Cut the measured current t_{a,b} against any Weyl-invariant position
polynomial S. Exactly a cuts measure a! times Σ xᵢᵇ(∂ᵢS)^a.
All exchange terms cancel by the divided-difference invariant product
law before symbol measurement. This works at collisions, for complex
c and arbitrary test wavefunctions, not just asymptotically in N. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}{A:Type*}[Ring A][Algebra ℂ A]

theorem commuting_polar_coefficient (x h:A)(comm:Commute h x)(a b:ℕ):
    ((formalPencil x h)^(a+b)).coeff a=((a+b).choose a:ℂ) • (h^a*x^b):=by
  have e:Commute (Polynomial.X*Polynomial.C h) (Polynomial.C x):=
    (Polynomial.commute_X _).mul_left (comm.map Polynomial.C)
  rw [formalPencil,add_comm,e.add_pow,Polynomial.finsetSum_coeff]
  simp only [(Polynomial.commute_X (Polynomial.C h)).mul_pow,←Polynomial.C_eq_natCast,
    ←Polynomial.C_pow,Polynomial.coeff_mul_C]
  rw [Finset.sum_eq_single a]
  · rw [Polynomial.coeff_X_pow_self,one_mul,Nat.add_sub_cancel_left,Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul,Nat.cast_comm]
  · intro k _ hk;simp [Polynomial.coeff_X_pow,hk.symm]
  · intro hk;exact False.elim (hk (mem_range.mpr (by omega)))

theorem rcut_finite_sum {ι:Type*}(p:A)(s:Finset ι)(f:ι→A)(k:ℕ):
    rightCuts p (∑i∈s,f i) k=∑i∈s,rightCuts p (f i) k:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [rcut_zero]
  | @insert i s h ih=>simp only [Finset.sum_insert h,rcut_add,ih]

def positionMultiplier (P:Wave N):Endo N:=LinearMap.mulLeft ℂ P

theorem multiplier_commutes (S F:Wave N):Commute (positionMultiplier S) (positionMultiplier F):=by
  apply LinearMap.ext;intro G
  change S*(F*G)=F*(S*G);ring

theorem multiplier_power_apply (S F:Wave N)(k:ℕ):((positionMultiplier S)^k) F=S^k*F:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ']
    change S*(S^k*F)=S*S^k*F;ring

theorem dunkl_probe_contact (c:ℂ)(i:Fin N)(S:Wave N)(sym:S.IsSymmetric):
    bracket (D c i) (positionMultiplier S)=positionMultiplier (pderiv i S):=by
  apply LinearMap.ext;intro F
  change D c i (S*F)-S*D c i F=pderiv i S*F
  rw [invariant_multiplier _ _ _ _ sym];abel

theorem trace_principal_operator (c:ℂ)(a b:ℕ)(S:Wave N)(sym:S.IsSymmetric):
    rightCuts (positionMultiplier S) (mixedTrace N c a b) a=
      (a.factorial:ℂ) • ∑i:Fin N,(positionMultiplier (pderiv i S))^a*(coordinate i)^b:=by
  rw [mixedTrace,rcut_scale,rawMixed,formalMeasuredMoment,Polynomial.finsetSum_coeff,rcut_finite_sum]
  have cell(i:Fin N):
      rightCuts (positionMultiplier S) (((formalPencil (coordinate i) (D c i))^(a+b)).coeff a) a=
      ((a.factorial:ℂ)*((a+b).choose a:ℂ)) • (positionMultiplier (pderiv i S)^a*(coordinate i)^b):=by
    have X:bracket (coordinate i) (positionMultiplier S)=0:=sub_eq_zero.mpr (multiplier_commutes (MvPolynomial.X i) S).eq
    have H:bracket (positionMultiplier (pderiv i S)) (positionMultiplier S)=0:=sub_eq_zero.mpr (multiplier_commutes _ _).eq
    rw [principal_ordered_coefficient _ _ _ _ X (dunkl_probe_contact c i S sym) H,
      commuting_polar_coefficient (coordinate i) (positionMultiplier (pderiv i S)) (multiplier_commutes (pderiv i S) (MvPolynomial.X i)) a b,smul_smul]
  simp only [cell,←Finset.smul_sum,smul_smul]
  rw [mul_left_comm,inv_mul_cancel₀ (binomial_unit (show a≤a+b by omega)),mul_one]

theorem measured_symbol_on_wave (c:ℂ)(a b:ℕ)(S F:Wave N)(sym:S.IsSymmetric):
    rightCuts (positionMultiplier S) (mixedTrace N c a b) a F=
      (a.factorial:ℂ) • ((∑i:Fin N,(pderiv i S)^a*(MvPolynomial.X i)^b)*F):=by
  rw [trace_principal_operator _ _ _ _ sym,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intro i _
  rw [Module.End.mul_apply,multiplier_power_apply,position_power];ring

theorem strictly_higher_vanishes (c:ℂ)(a b:ℕ)(S:Wave N)(sym:S.IsSymmetric):
    rightCuts (positionMultiplier S) (mixedTrace N c a b) (a+1)=0:=by
  rw [mixedTrace,rcut_scale,rawMixed,formalMeasuredMoment,Polynomial.finsetSum_coeff,rcut_finite_sum]
  rw [Finset.sum_eq_zero,smul_zero];intro i _
  have X:bracket (coordinate i) (positionMultiplier S)=0:=sub_eq_zero.mpr (multiplier_commutes (MvPolynomial.X i) S).eq
  have H:bracket (positionMultiplier (pderiv i S)) (positionMultiplier S)=0:=sub_eq_zero.mpr (multiplier_commutes _ _).eq
  exact beyond_principal_symbol _ _ _ _ X (dunkl_probe_contact c i S sym) H _ _

#print axioms measured_symbol_on_wave
#print axioms strictly_higher_vanishes
end AdS4CFT3.M2DunklFinite

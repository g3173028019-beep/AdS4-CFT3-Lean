import AdS4CFT3.M2DunklFiniteContacts
/-! # Exact finite-N radial product rule
The radial Hamiltonian acts on Weyl-invariant polynomials. Its carré
du champ is the ordinary labeled gradient pairing: all interaction
terms are drift terms, even at coincident eigenvalues. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem invariant_multiplier (c:ℂ)(i:Fin N)(S Q:Wave N)(sinv:S.IsSymmetric):
    D c i (S*Q)=pderiv i S*Q+S*D c i Q:=by
  rw [action_at,action_at,pderiv_mul]
  have zero(j:Fin N):delta i j S=0:=annihilates_symmetric _ _ _ (sinv (Equiv.swap i j))
  simp only [delta_twisted_product,zero,zero_mul,add_zero,←Finset.mul_sum];ring

theorem one_radial_product (c:ℂ)(i:Fin N)(S F:Wave N)(si:S.IsSymmetric)(fi:F.IsSymmetric):
    D c i (D c i (S*F))=
      D c i (D c i S)*F+S*D c i (D c i F)+2*(pderiv i S*pderiv i F):=by
  rw [invariant_multiplier c i S F si,acts_on_invariants c i F fi,map_add,
    mul_comm (pderiv i S) F,invariant_multiplier c i F _ fi,invariant_multiplier c i S _ si,
    acts_on_invariants c i S si];ring

theorem physical_radial_product (c:ℂ)(S F:Wave N)(si:S.IsSymmetric)(fi:F.IsSymmetric):
    radialLaplacian c (S*F)=radialLaplacian c S*F+S*radialLaplacian c F+
      2*∑i:Fin N,pderiv i S*pderiv i F:=by
  simp only [radialLaplacian,one_radial_product c _ _ _ si fi,Finset.sum_add_distrib,
    ←Finset.sum_mul,←Finset.mul_sum]

def powerSum (N m:ℕ):Wave N:=∑i:Fin N,(X i)^m
theorem powers_are_invariant (m:ℕ):(powerSum N m).IsSymmetric:=by
  intro g;rw [powerSum,map_sum];simp only [map_pow,MvPolynomial.rename_X]
  exact Equiv.sum_comp g (fun i=>(X i:Wave N)^m)

theorem power_gradient (m:ℕ)(i:Fin N):
    pderiv i (powerSum N (m+1))=C ((m+1:ℕ):ℂ)*(X i)^m:=by
  rw [powerSum,map_sum,Finset.sum_eq_single i]
  · rw [pderiv_pow,pderiv_X_self,mul_one]
    rw [Nat.add_sub_cancel,C_eq_natCast]
  · intro j _ ne;rw [pderiv_pow,pderiv_X_of_ne ne,mul_zero]
  · simp

def dividedPowers (x y:Wave N):ℕ→Wave N
  | 0=>0
  | k+1=>x^k+y*dividedPowers x y k

theorem polarized_factor (x y:Wave N)(m:ℕ):
    (x-y)*dividedPowers x y m=x^m-y^m:=by
  induction m with
  | zero=>simp [dividedPowers]
  | succ k ih=>
    rw [dividedPowers,mul_add,show (x-y)*(y*dividedPowers x y k)=y*((x-y)*dividedPowers x y k) by ring,ih]
    ring

theorem remove_power_pole (i j:Fin N)(m:ℕ):
    delta i j ((X i)^m)=if i=j then 0 else dividedPowers (X i) (X j) m:=by
  by_cases e:i=j
  · subst j;simp [divided,delta]
  · rw [if_neg e];apply mul_left_cancel₀ (separation_ne e)
    change separation i j*divided i j ((X i)^m)=(X i-X j)*dividedPowers (X i) (X j) m
    rw [divisible_identity,polarized_factor,map_pow]
    simp [exchange]

theorem scalar_as_constant (a:ℂ)(P:Wave N):a • P=C a*P:=by rw [Algebra.smul_def];rfl

theorem explicit_radial_power (c:ℂ)(m:ℕ):
    radialLaplacian c (powerSum N (m+2))=
      C ((m+2:ℕ):ℂ)*C ((m+1:ℕ):ℂ)*powerSum N m-
      C c*C ((m+2:ℕ):ℂ)*(∑i:Fin N,∑j:Fin N,if i=j then 0 else dividedPowers (X i) (X j) (m+1)):=by
  rw [genuine_radial_laplacian _ _ (powers_are_invariant _)]
  have deriv (i:Fin N):pderiv i (C ((m+2:ℕ):ℂ)*(X i)^(m+1))=
    C ((m+2:ℕ):ℂ)*(C ((m+1:ℕ):ℂ)*(X i)^m):=by
    rw [pderiv_C_mul,pderiv_pow,pderiv_X_self,mul_one]
    simp only [Nat.add_sub_cancel,C_eq_natCast]
  have del (i j:Fin N):delta i j (C ((m+2:ℕ):ℂ)*(X i)^(m+1))=
    C ((m+2:ℕ):ℂ)*(if i=j then 0 else dividedPowers (X i) (X j) (m+1)):=by
    rw [←scalar_as_constant,map_smul,scalar_as_constant,remove_power_pole]
  have g (i:Fin N):pderiv i (powerSum N (m+2))=C ((m+2:ℕ):ℂ)*(X i)^(m+1):=power_gradient (m+1) i
  simp only [g,deriv,del,←Finset.mul_sum];unfold powerSum;ring

#print axioms physical_radial_product
#print axioms explicit_radial_power
end AdS4CFT3.M2DunklFinite


import AdS4CFT3.EnergyShell

/-! # Noncompact generators in global ball coordinates
For a pure compact-energy grade k, factor out exp(−i(Δ+k)t)
(1−|y|²)^(Δ/2) with y=sinρ Ω. The first-order operators below are
the compact raising/lowering combinations of spatial AdS boosts on the
remaining polynomial. This file establishes exact commutators; neither
unitarity nor an interacting conformal algebra is asserted. -/
namespace AdS4CFT3.BallGenerators
open MvPolynomial CartesianHarmonics
open scoped BigOperators
noncomputable section

def E (p : CPoly) := ∑ i : Fin 3,X i*pderiv i p
abbrev J (i j : Fin 3) (p : CPoly) := AngularCasimir.planeRotation i j p
def raise (Δ k : ℂ) (i : Fin 3) (p : CPoly) : CPoly :=
  X i*(C (2*Δ+k)*p+E p)-pderiv i p
def lower (k : ℂ) (i : Fin 3) (p : CPoly) : CPoly :=
  pderiv i p+X i*(C k*p-E p)

theorem E_add (p q : CPoly) : E (p+q)=E p+E q := by simp [E,map_add,mul_add,Finset.sum_add_distrib]
theorem E_sub (p q : CPoly) : E (p-q)=E p-E q := by simp [E,map_sub,mul_sub,Finset.sum_sub_distrib]
theorem E_C_mul (a : ℂ) (p : CPoly) : E (C a*p)=C a*E p := by
  simp [E,Finset.mul_sum,mul_left_comm]
theorem E_X_mul (i : Fin 3) (p : CPoly) : E (X i*p)=X i*(p+E p) := by
  simp [E,pderiv_X,Pi.single_apply,mul_ite,Finset.sum_add_distrib,mul_add,
    Finset.mul_sum,mul_left_comm,add_comm]

theorem D_E (i : Fin 3) (p : CPoly) : pderiv i (E p)=pderiv i p+E (pderiv i p) := by
  have h (j : Fin 3) : pderiv i (X j*pderiv j p) =
      (if i=j then pderiv i p else 0)+X j*pderiv j (pderiv i p) := by
    by_cases hij : i=j
    · subst j; simp [add_comm]
    · simp [hij,Ne.symm hij,pderiv_comm i j p]
  simp [E,map_sum,h,Finset.sum_add_distrib]

private theorem D_add (i : Fin 3) (p q : CPoly) : pderiv i (p+q)=pderiv i p+pderiv i q := map_add _ _ _
private theorem D_sub (i : Fin 3) (p q : CPoly) : pderiv i (p-q)=pderiv i p-pderiv i q := map_sub _ _ _
private theorem D_X (i j : Fin 3) (p : CPoly) :
    pderiv i (X j*p)=(if i=j then p else 0)+X j*pderiv i p := by
  by_cases h : i=j
  · subst j; simp [add_comm]
  · simp [h,Ne.symm h]

theorem raising_commute (Δ k : ℂ) (i j : Fin 3) (p : CPoly) :
    raise Δ (k+1) i (raise Δ k j p)=raise Δ (k+1) j (raise Δ k i p) := by
  by_cases hij : i=j
  · subst j; rfl
  · simp only [raise,E_sub,E_X_mul,E_add,E_C_mul,D_sub,D_add,D_X,D_E,pderiv_C_mul,hij,Ne.symm hij,↓reduceIte,zero_add]
    rw [pderiv_comm i j p]; simp only [map_add,map_mul,map_ofNat,map_one]; ring

theorem lowering_commute (k : ℂ) (i j : Fin 3) (p : CPoly) :
    lower (k-1) i (lower k j p)=lower (k-1) j (lower k i p) := by
  by_cases hij : i=j
  · subst j; rfl
  · simp only [lower,E_add,E_sub,E_X_mul,E_C_mul,D_sub,D_add,D_X,D_E,pderiv_C_mul,hij,Ne.symm hij,↓reduceIte,zero_add]
    rw [pderiv_comm i j p]; simp only [map_sub,map_one]; ring

theorem lower_raise (Δ k : ℂ) (i j : Fin 3) (p : CPoly) :
    lower (k+1) i (raise Δ k j p)-raise Δ (k-1) j (lower k i p)=
      (if i=j then C (2*(Δ+k))*p else 0)-2*J i j p := by
  by_cases hij : i=j
  · subst j
    simp only [lower,raise,E_sub,E_add,E_X_mul,E_C_mul,D_sub,D_add,D_X,D_E,pderiv_C_mul,
      AngularCasimir.planeRotation,↓reduceIte]
    simp only [map_add,map_sub,map_mul,map_ofNat,map_one]; ring
  · simp only [lower,raise,E_sub,E_add,E_X_mul,E_C_mul,D_sub,D_add,D_X,D_E,pderiv_C_mul,
      AngularCasimir.planeRotation,hij,Ne.symm hij,↓reduceIte,zero_add]
    rw [pderiv_comm i j p]; simp only [map_add,map_sub,map_mul,map_ofNat,map_one]; ring

#print axioms raising_commute
#print axioms lower_raise

theorem J_add (i j : Fin 3) (p q : CPoly) : J i j (p+q)=J i j p+J i j q := by
  simp [AngularCasimir.planeRotation,map_add]; ring
theorem J_sub (i j : Fin 3) (p q : CPoly) : J i j (p-q)=J i j p-J i j q := by
  simp [AngularCasimir.planeRotation,map_sub]; ring
theorem J_C (i j : Fin 3) (a : ℂ) (p : CPoly) : J i j (C a*p)=C a*J i j p := by
  simp [AngularCasimir.planeRotation]; ring

def delta (i j : Fin 3) : CPoly := if i=j then 1 else 0

theorem J_X (i j d : Fin 3) (p : CPoly) :
    J i j (X d*p)=X d*J i j p+delta j d*X i*p-delta i d*X j*p := by
  unfold J AngularCasimir.planeRotation delta
  simp only [D_X]
  split <;> split <;> simp_all <;> ring

theorem J_D (i j d : Fin 3) (p : CPoly) :
    J i j (pderiv d p)=pderiv d (J i j p)+delta j d*pderiv i p-delta i d*pderiv j p := by
  unfold J AngularCasimir.planeRotation delta
  simp only [D_sub,D_X,pderiv_comm d i p,pderiv_comm d j p]
  by_cases hi : i=d <;> by_cases hj : j=d <;>
    (try have hin : d≠i := Ne.symm hi) <;> (try have hjn : d≠j := Ne.symm hj) <;> simp_all <;> ring

theorem J_E (i j : Fin 3) (p : CPoly) : J i j (E p)=E (J i j p) := by
  unfold J AngularCasimir.planeRotation
  rw [D_E,D_E,E_sub,E_X_mul,E_X_mul]

theorem rotation_raise (Δ k : ℂ) (i j d : Fin 3) (p : CPoly) :
    J i j (raise Δ k d p)=raise Δ k d (J i j p)+
      delta j d*raise Δ k i p-delta i d*raise Δ k j p := by
  simp only [raise,J_sub,J_X,J_add,J_C,J_D,J_E]; ring

theorem rotation_lower (k : ℂ) (i j d : Fin 3) (p : CPoly) :
    J i j (lower k d p)=lower k d (J i j p)+
      delta j d*lower k i p-delta i d*lower k j p := by
  simp only [lower,J_sub,J_X,J_add,J_C,J_D,J_E]; ring

theorem rotations_commute_relation (i j a b : Fin 3) (p : CPoly) :
    J i j (J a b p)-J a b (J i j p)=
      delta j a*J i b p-delta i a*J j b p-delta j b*J i a p+delta i b*J j a p := by
  change J i j (X a*pderiv b p-X b*pderiv a p)- _=_
  rw [J_sub,J_X,J_X,J_D,J_D]
  simp only [AngularCasimir.planeRotation]
  ring

theorem raise_add (Δ k : ℂ) (i : Fin 3) (p q : CPoly) :
    raise Δ k i (p+q)=raise Δ k i p+raise Δ k i q := by
  simp only [raise,E_add,D_add]; ring
theorem raise_C (Δ k : ℂ) (i : Fin 3) (a : ℂ) (p : CPoly) :
    raise Δ k i (C a*p)=C a*raise Δ k i p := by
  simp only [raise,E_C_mul,pderiv_C_mul]; ring
theorem lower_add (k : ℂ) (i : Fin 3) (p q : CPoly) :
    lower k i (p+q)=lower k i p+lower k i q := by
  simp only [lower,E_add,D_add]; ring
theorem lower_C (k : ℂ) (i : Fin 3) (a : ℂ) (p : CPoly) :
    lower k i (C a*p)=C a*lower k i p := by
  simp only [lower,E_C_mul,pderiv_C_mul]; ring

#print axioms rotation_raise
#print axioms rotations_commute_relation
end
end AdS4CFT3.BallGenerators


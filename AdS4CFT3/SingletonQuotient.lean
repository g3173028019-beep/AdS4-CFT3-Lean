import AdS4CFT3.Singleton

/-! # Conformally stable singleton quotient
The graded physical boundary trace detects the full ideal, not merely
its shellwise intersections. The lowering generator preserves this
ideal exactly at the unitarity endpoint. -/
namespace AdS4CFT3.SingletonQuotient
open MvPolynomial CartesianHarmonics BoundaryFischer BallGenerators BallPBW BallRank BallEquation Singleton
open scoped BigOperators
noncomputable section

def traceL : CPoly →ₗ[ℂ] (ℤ→TwoSphere→ℂ) where
  toFun := trace
  map_add' p q := by funext n x;simp [trace,restrictSphere]
  map_smul' c p := by
    funext n x
    change restrictSphere (embed dim (c • p) n) x=c*restrictSphere (embed dim p n) x
    rw [map_smul]
    change restrictSphere (c • embed dim p n) x=_
    rw [Algebra.smul_def]
    change eval _ (C c*embed dim p n)=c*eval _ (embed dim p n)
    simp

theorem component_trace (p : CPoly) {k : ℕ} (hk : k≤p.totalDegree) :
    trace (homogeneousComponent k p) (k:ℤ)=trace p (k:ℤ) := by
  have hs := congrArg (fun q:CPoly => (embed dim q) (k:ℤ)) (sum_homogeneousComponent p)
  simp only [map_sum,Finset.sum_apply] at hs
  rw [Finset.sum_eq_single k] at hs
  · exact congrArg restrictSphere hs
  · intro j hj hne
    exact only_grade (homogeneousComponent_isHomogeneous j p) _ (by exact_mod_cast Ne.symm hne)
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))

/-- Exact full-polynomial kernel; its quotient is the observable space
of finite graded boundary values on the real sphere. -/
theorem trace_kernel (p : CPoly) : traceL p=0 ↔ radius∣p := by
  constructor
  · intro h
    have hd : ∀ k∈Finset.range (p.totalDegree+1),radius∣homogeneousComponent k p := by
      intro k hk
      apply (endpoint_kernel (homogeneousComponent_isHomogeneous k p)).mp
      rw [component_trace p (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk)]
      exact congrFun h (k:ℤ)
    conv_rhs => rw [←sum_homogeneousComponent p]
    exact Finset.dvd_sum hd
  · rintro ⟨q,rfl⟩
    funext n;exact trace_ideal_zero q n

def nullIdeal : Submodule ℂ CPoly := (Ideal.span ({radius}:Set CPoly)).restrictScalars ℂ

theorem ker_eq_ideal : LinearMap.ker traceL=nullIdeal := by
  ext p
  change traceL p=0 ↔ p∈Ideal.span ({radius}:Set CPoly)
  rw [trace_kernel,Ideal.mem_span_singleton]

/-- Linear equivalence from the *principal-ideal quotient* to actual
boundary values. This is an algebraic module, not the usual bulk KG
Hilbert completion at Δ=1/2. -/
def quotientEquiv : (CPoly ⧸ nullIdeal) ≃ₗ[ℂ] LinearMap.range traceL :=
  (Submodule.quotEquivOfEq nullIdeal (LinearMap.ker traceL) ker_eq_ideal.symm).trans traceL.quotKerEquivRange

theorem DR (i : Fin 3) : pderiv i radius=2*X i := by
  fin_cases i <;> simp [radius,pderiv_X]

theorem ER (p : CPoly) : E (radius*p)=radius*(2*p+E p) := by
  have hm (q r : CPoly) : E (q*r)=E q*r+q*E r := by simp [E,Fin.sum_univ_three];ring
  have hr : E radius=2*radius := by
    simpa only [E,nsmul_eq_mul,Nat.cast_ofNat] using radius_homogeneous.sum_X_mul_pderiv
  rw [hm,hr];ring

theorem lap_radius (p : CPoly) : lap (radius*p)=radius*lap p+4*E p+6*p := by
  have hx (i : Fin 3) : lap (X i^2*p)=X i^2*lap p+4*X i*pderiv i p+2*p := by
    rw [pow_two,mul_assoc]
    change AngularCasimir.flatLaplacian (X i*(X i*p))=_
    rw [lap_X,lap_X,pderiv_mul,pderiv_X_self]
    change _=X i*X i*AngularCasimir.flatLaplacian p+4*X i*pderiv i p+2*p
    ring
  rw [radius,add_mul,add_mul,lap_add,lap_add,hx,hx,hx]
  simp only [E,Fin.sum_univ_three]
  ring

/-- Exact formula showing both the singular vector and the shifted
conformal weight of its whole descendant submodule. -/
theorem K_radius (Δ : ℂ) (i : Fin 3) (p : CPoly) :
    bdK Δ i (radius*p)=radius*bdK (Δ+2) i p+C (4*Δ-2)*X i*p := by
  have he2 (q : CPoly) : E (2*q)=2*E q := by rw [two_mul,E_add,two_mul]
  change 2*(C Δ*pderiv i (radius*p)+E (pderiv i (radius*p)))-X i*lap (radius*p)=_
  rw [lap_radius,pderiv_mul,DR,E_add,ER,mul_assoc,he2,E_X_mul]
  simp only [bdK,map_sub,map_mul,map_ofNat,map_add,lap]
  ring

/-- Lowering preserves the PBW trace ideal in *all* directions iff
Δ=1/2. The converse tests a complex null vector, so divisibility is not
silently inferred from vanishing only at the real origin. -/
theorem special_preserves_iff (Δ : ℂ) :
    (∀ i : Fin 3,∀ p : CPoly,radius∣bdK Δ i (radius*p)) ↔ Δ=dim := by
  constructor
  · intro hall
    obtain ⟨q,hq⟩ := hall 0 1
    rw [K_radius] at hq
    have h := congrArg (eval (![1,Complex.I,0]:Fin 3→ℂ)) hq
    norm_num [radius,Complex.I_sq] at h
    unfold dim
    linear_combination h/4
  · rintro rfl i p
    rw [K_radius]
    norm_num [dim]

theorem D_radius (Δ : ℂ) (p : CPoly) : bdD Δ (radius*p)=radius*bdD (Δ+2) p := by
  simp only [bdD,ER,map_add,map_ofNat];ring

theorem J_radius (i j : Fin 3) (p : CPoly) : J i j (radius*p)=radius*J i j p := by
  simp only [J,AngularCasimir.planeRotation,pderiv_mul,DR];ring

theorem P_radius (i : Fin 3) (p : CPoly) : X i*(radius*p)=radius*(X i*p) := by ring

#print axioms ker_eq_ideal
#print axioms quotientEquiv
#print axioms special_preserves_iff
end
end AdS4CFT3.SingletonQuotient


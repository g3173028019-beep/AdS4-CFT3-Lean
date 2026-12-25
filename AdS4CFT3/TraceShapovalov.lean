import AdS4CFT3.JacobiNorm
import AdS4CFT3.SingletonAction

/-! # All radial trace-descendant norms in the CFT polynomial module
The actual conformal K² differential operator is computed algebraically
on all harmonic-tensor PBW states. The resulting coefficient is fixed by
the radial adjoint P_i†=K_i, not postulated from a bulk norm. -/
namespace AdS4CFT3.TraceShapovalov
open MvPolynomial CartesianHarmonics BoundaryFischer BallGenerators BallPBW BallEquation BallJacobi JacobiNorm
open scoped BigOperators
noncomputable section

def Ksq (Δ : ℂ) (p : CPoly) := ∑ i : Fin 3,bdK Δ i (bdK Δ i p)

theorem E_hom {k : ℕ} {p : CPoly} (hp : p.IsHomogeneous k) : E p=C (k:ℂ)*p := by
  rw [map_natCast];simpa only [E,nsmul_eq_mul] using hp.sum_X_mul_pderiv

theorem lap_hom {k : ℕ} {p : CPoly} (hp : p.IsHomogeneous (k+2)) : (lap p).IsHomogeneous k := by
  change (∑ i : Fin 3,pderiv i (pderiv i p))∈ homogeneousSubmodule (Fin 3) ℂ k
  apply Submodule.sum_mem
  intro i hi
  have hD : (pderiv i p).IsHomogeneous (k+1) := by simpa using (hp.pderiv (i:=i))
  simpa using (hD.pderiv (i:=i))

theorem K_hom_eq (Δ : ℂ) (i : Fin 3) {k : ℕ} {p : CPoly} (hp : p.IsHomogeneous (k+1)) :
    bdK Δ i p=C (2*(Δ+k))*pderiv i p-X i*lap p := by
  have hp' : (pderiv i p).IsHomogeneous k := by simpa using (hp.pderiv (i:=i))
  simp only [bdK,E_hom hp',map_mul,map_ofNat,map_add,lap]
  ring

theorem K_hom (Δ : ℂ) (i : Fin 3) {k : ℕ} {p : CPoly} (hp : p.IsHomogeneous (k+2)) :
    (bdK Δ i p).IsHomogeneous (k+1) := by
  have hp' : (pderiv i p).IsHomogeneous (k+1) := by simpa using (hp.pderiv (i:=i))
  rw [K_hom_eq Δ i (k:=k+1) hp]
  exact (hp'.C_mul _).sub (by simpa [add_comm] using (isHomogeneous_X ℂ i).mul (lap_hom hp))

theorem K_C (Δ c : ℂ) (i : Fin 3) (p : CPoly) : bdK Δ i (C c*p)=C c*bdK Δ i p := by
  change SingletonAction.KE Δ i (C c*p)=C c*SingletonAction.KE Δ i p
  rw [C_mul',map_smul,←C_mul']

theorem Ksq_C (Δ c : ℂ) (p : CPoly) : Ksq Δ (C c*p)=C c*Ksq Δ p := by
  simp only [Ksq,K_C,Finset.mul_sum]

private theorem collect (a b : ℂ) (p : CPoly) :
    (∑ i : Fin 3, (C b*(C a*pderiv i (pderiv i p)-(lap p+X i*pderiv i (lap p)))-
      X i*(C a*pderiv i (lap p)-(2*pderiv i (lap p)+X i*lap (lap p)))))=
      C (a*b)*lap p-3*C b*lap p-(C a+C b-2)*E (lap p)+radius*lap (lap p) := by
  have hh : (∑ i : Fin 3, pderiv i (pderiv i p))=lap p := rfl
  simp only [Fin.sum_univ_three] at hh
  have he : E (lap p)=X 0*pderiv 0 (lap p)+X 1*pderiv 1 (lap p)+X 2*pderiv 2 (lap p) := by
    simp only [E,Fin.sum_univ_three]
  simp only [Fin.sum_univ_three,he,radius,map_mul]
  linear_combination C a*C b*hh

/-- K² on *any* degree k+2 polynomial. -/
theorem Ksq_hom (Δ : ℂ) (k : ℕ) (p : CPoly) (hp : p.IsHomogeneous (k+2)) :
    Ksq Δ p=C (2*(Δ+k)*(2*Δ-1))*lap p+radius*lap (lap p) := by
  let a := 2*(Δ+(k+1:ℕ))
  let b := 2*(Δ+k)
  have h1 (i : Fin 3) : bdK Δ i (bdK Δ i p)=
      C b*(C a*pderiv i (pderiv i p)-(lap p+X i*pderiv i (lap p)))-
      X i*(C a*pderiv i (lap p)-(2*pderiv i (lap p)+X i*lap (lap p))) := by
    rw [K_hom_eq Δ i (K_hom Δ i hp),K_hom_eq Δ i (k:=k+1) hp]
    simp only [map_sub,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_X_self,one_mul,lap_sub,lap_C,lap_D]
    change _-X i*(C a*pderiv i (lap p)-AngularCasimir.flatLaplacian (X i*lap p))=_
    rw [lap_X]
  unfold Ksq
  simp_rw [h1]
  rw [collect a b p,E_hom (lap_hom hp)]
  simp only [a,b,Nat.cast_succ,map_mul,map_sub,map_add,map_ofNat,map_one];ring

theorem trace_eigen (l n : ℕ) (H : CPoly) (hh : H.IsHomogeneous l) (hz : lap H=0) :
    radius*lap (radius^n*H)=C (4*(n:ℂ)*((l:ℂ)+n+1/2))*(radius^n*H) := by
  have h := RotationIntertwiner.trace_harmonic H l hh hz n
  change radius*lap (radius^n*H)=_ at h
  rw [←C_mul'] at h
  rw [h]
  congr 2;unfold RotationIntertwiner.eigen;push_cast;ring

/-- Exact trace-lowering ladder factor, with no assumptions on K
itself beyond its explicit differential definition. -/
theorem trace_ladder (Δ : ℂ) (l n : ℕ) (H : CPoly) (hh : H.IsHomogeneous l) (hz : lap H=0) :
    Ksq Δ (radius^(n+1)*H)=C (16*((n:ℂ)+1)*(l+3/2+(n:ℂ))*(Δ-1/2+n)*(Δ+l+n))*(radius^n*H) := by
  have hh' : (radius^(n+1)*H).IsHomogeneous (freq l n+2) := by
    convert (Singleton.radius_homogeneous.pow (n+1)).mul hh using 1 <;> unfold freq <;> omega
  rw [Ksq_hom Δ (freq l n) _ hh',lap_power_succ l n H hh hz,lap_C,
    show ∀ (c:ℂ) (p:CPoly),radius*(C c*p)=C c*(radius*p) by intro c p;ring,trace_eigen l n H hh hz]
  simp only [BallJacobi.slope,freq]
  push_cast
  simp only [←mul_assoc,←map_mul,←add_mul,←map_add]
  congr 2 <;> ring

def factor (Δ : ℝ) (l n : ℕ) := (16:ℝ)^n*n.factorial*rising (α l) n*rising (β Δ) n*rising (Δ+l) n

theorem factor_succ (Δ : ℝ) (l n : ℕ) : factor Δ l (n+1)=
      (16*((n:ℝ)+1)*(l+3/2+(n:ℝ))*(Δ-1/2+n)*(Δ+l+n))*factor Δ l n := by
  unfold factor
  rw [rising_succ_right,rising_succ_right,rising_succ_right,Nat.factorial_succ,pow_succ]
  unfold α β
  push_cast;ring

theorem iterate_C (Δ c : ℂ) (p : CPoly) (n : ℕ) :
    ((Ksq Δ)^[n]) (C c*p)=C c*(((Ksq Δ)^[n]) p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,Ksq_C,ih]

/-- All radial conformal adjoints on arbitrary harmonic seeds. -/
theorem trace_power (Δ : ℝ) (l n : ℕ) (H : CPoly) (hh : H.IsHomogeneous l) (hz : lap H=0) :
    ((Ksq (Δ:ℂ))^[n]) (radius^n*H)=C (factor Δ l n:ℂ)*H := by
  induction n with
  | zero => simp [factor,rising]
  | succ n ih =>
    rw [Function.iterate_succ_apply,trace_ladder (Δ:ℂ) l n H hh hz,iterate_C,ih,←mul_assoc,←map_mul,
      factor_succ]
    push_cast;rfl

#print axioms trace_power
end
end AdS4CFT3.TraceShapovalov


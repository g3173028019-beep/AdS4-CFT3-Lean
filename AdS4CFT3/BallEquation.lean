import AdS4CFT3.BallPBW

/-! # Conformal orbit and the ball-coordinate scalar equation
On the stripped grade-k polynomial Q, the normalized global KG
equation becomes [Δ_y−E²−2ΔE+k(2Δ+k)]Q=0. The explicit
Casimir operator commutes with raising up to the correct grade shift,
so the entire cyclic PBW orbit solves this PDE. -/
namespace AdS4CFT3.BallEquation
open MvPolynomial CartesianHarmonics BallGenerators BallPBW
open scoped BigOperators
noncomputable section

abbrev lap (p : CPoly) := AngularCasimir.flatLaplacian p
theorem lap_add (p q : CPoly) : lap (p+q)=lap p+lap q := by simp [lap,AngularCasimir.flatLaplacian,Finset.sum_add_distrib]
theorem lap_sub (p q : CPoly) : lap (p-q)=lap p-lap q := by simp [lap,AngularCasimir.flatLaplacian,Finset.sum_sub_distrib]
theorem lap_C (a : ℂ) (p : CPoly) : lap (C a*p)=C a*lap p := by simp [lap,AngularCasimir.flatLaplacian,Finset.mul_sum]

theorem lap_D (i : Fin 3) (p : CPoly) : lap (pderiv i p)=pderiv i (lap p) := by
  unfold lap AngularCasimir.flatLaplacian
  rw [map_sum]; apply Finset.sum_congr rfl; intro j _
  rw [pderiv_comm i j (pderiv j p),pderiv_comm i j p]

theorem lap_E (p : CPoly) : lap (E p)=E (lap p)+2*lap p := by
  change lap (∑ i : Fin 3,X i*pderiv i p)=_
  simp only [Fin.sum_univ_three,lap_add,lap_X,lap_D]
  simp only [E,lap,AngularCasimir.flatLaplacian,Fin.sum_univ_three,map_add]
  ring

def reduced (Δ k : ℂ) (p : CPoly) : CPoly :=
  lap p-E (E p)-C (2*Δ)*E p+C (k*(2*Δ+k))*p

theorem reduced_add (Δ k : ℂ) (p q : CPoly) : reduced Δ k (p+q)=reduced Δ k p+reduced Δ k q := by
  simp only [reduced,lap_add,E_add];ring

private theorem Ep2 (p : CPoly) : E (2*p)=2*E p := by rw [two_mul,E_add,two_mul]
private theorem Da (i : Fin 3) (p q : CPoly) : pderiv i (p+q)=pderiv i p+pderiv i q := map_add _ _ _
private theorem Ds (i : Fin 3) (p q : CPoly) : pderiv i (p-q)=pderiv i p-pderiv i q := map_sub _ _ _

/-- The exact spectrum-generating relation intertwines the mass-shell
polynomial expression; no induction hypothesis on an unverified PDE. -/
theorem reduced_raise (Δ k : ℂ) (i : Fin 3) (p : CPoly) :
    reduced Δ (k+1) (raise Δ k i p)=raise Δ (k+2) i (reduced Δ k p) := by
  simp only [reduced,raise,lap_sub,lap_X,lap_add,lap_C,lap_E,lap_D,
    E_add,E_sub,E_X_mul,E_C_mul,Ds,Da,pderiv_C_mul,D_E]
  simp only [map_add,map_mul,map_one,map_ofNat]
  ring

/-- Every single grade of every finite boundary polynomial belongs
to the genuine polynomial mass shell; applied to a homogeneous p
only its own integer grade can be nonzero. -/
theorem embed_on_shell (Δ : ℂ) (p : CPoly) (n : ℤ) : reduced Δ (n:ℂ) (embed Δ p n)=0 := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [embed_C]
    change reduced Δ (n:ℂ) (c • (if n=0 then (1:CPoly) else 0))=0
    by_cases hn : n=0
    · subst n; simp [reduced,E,lap,AngularCasimir.flatLaplacian,Algebra.smul_def]
    · simp [hn,reduced,E,lap,AngularCasimir.flatLaplacian]
  | add p q hp hq => simp only [map_add,Pi.add_apply,reduced_add,hp n,hq n,add_zero]
  | mul_X p i ih =>
    rw [mul_comm p,embed_X]
    change reduced Δ (n:ℂ) (raise Δ ((n-1:ℤ):ℂ) i (embed Δ p (n-1)))=0
    have hk : ((n-1:ℤ):ℂ)+1=(n:ℂ) := by push_cast;ring
    have h := reduced_raise Δ ((n-1:ℤ):ℂ) i (embed Δ p (n-1))
    rw [hk,ih] at h
    simpa [raise,E] using h

/-- The identity needed to relate the Cartesian polynomial PDE to
the ordinary sphere-rotation version of the global KG operator. -/
theorem casimir_identity (p : CPoly) : AngularCasimir.sphereCasimir p=
    E (E p)+E p-BoundaryFischer.radius*lap p := by
  have hh : (2:CPoly)*C (1/2:ℂ)=1 := by
    rw [←show C (2:ℂ)=(2:CPoly) from map_ofNat _ _,←map_mul]; norm_num
  apply mul_left_cancel₀ (show (2:CPoly)≠0 by norm_num)
  rw [AngularCasimir.sphereCasimir,mul_neg,←mul_assoc,hh,one_mul]
  simp [AngularCasimir.planeRotation,lap,AngularCasimir.flatLaplacian,E,BoundaryFischer.radius,
    Fin.sum_univ_three,pderiv_X,Pi.single_apply,
    pderiv_comm (1:Fin 3) 0 p,pderiv_comm (2:Fin 3) 0 p,pderiv_comm (2:Fin 3) 1 p]
  ring

#print axioms reduced_raise
#print axioms embed_on_shell
#print axioms casimir_identity
end
end AdS4CFT3.BallEquation


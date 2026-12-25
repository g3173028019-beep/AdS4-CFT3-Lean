import AdS4CFT3.DiskQESAngularExactAreaLocalStrongSupport
import AdS4CFT3.DiskQESAngularExactFiniteGalerkinMinimum

/-!
# Conditional strong convergence of expanding exact physical Galerkin solutions
Nested physical trial spaces and exact restricted
stationarity for a supplied convex state entropy imply
monotone decrease of the true nonpolynomial generalized
entropy. If every actual Galerkin solution obeys the
uniform AE finite scaled-slope bound t²|u_n|²≤1, the
strong local area support inequality controls the full
physical gradient difference between two nested solutions
by the entropy decrease. A quadratic vacuum support
bound gives a finite common lower bound. Thus their
actual complete weak gradient vectors converge strongly.
The uniform finite-slope premise is an explicit a priori
hypothesis, not derived from global area coercivity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_galerkin_strong_entropy_difference {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps : ℝ} (E : 0<eps) (u v : periodicPhysicalClosure H P)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1)
    (V : ∀ᵐx ∂diskMeasure,x.1^2*((v.1 0 x)^2+(v.1 1 x)^2)≤1)
    (R : inner ℝ (exactPeriodicQESResidual H P u (Ψ (periodicHeightOperator H P u)) eps) (v-u)=0):
    ‖v-u‖^2/(6*eps)≤actualExactWeakGeneralizedEntropy H P Q v eps-
      actualExactWeakGeneralizedEntropy H P Q u eps := by
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator H P v
  unfold exactPeriodicQESResidual at R
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) (v-u) eps⁻¹,
    actual_exact_periodic_area_force_pair,periodic_height_force_pair,map_sub] at R
  change eps⁻¹*actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+inner ℝ (Ψ x) (y-x)=0 at R
  have A:=div_le_div_of_nonneg_right (actual_weak_area_local_strong_support u.1 v.1 U V) E.le
  have B:=actual_convex_state_directional_support Q C Ψ D x y
  have L:(actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+‖v.1-u.1‖^2/6)/eps=
    eps⁻¹*actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+‖v-u‖^2/(6*eps):=by
    change _=eps⁻¹*actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+‖v.1-u.1‖^2/(6*eps)
    ring
  rw [L,sub_div] at A
  unfold actualExactWeakGeneralizedEntropy
  change _≤(weakPhysicalAreaDefect v.1/eps+Q y)-(weakPhysicalAreaDefect u.1/eps+Q x)
  linarith only [A,B,R]

theorem actual_scaled_slope_entropy_uniform_lower {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps : ℝ} (E : 0<eps) (u : periodicPhysicalClosure H P)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1):
    Q 0-3*eps*‖Ψ 0‖^2/4≤actualExactWeakGeneralizedEntropy H P Q u eps := by
  have A:=actual_galerkin_entropy_vacuum_lower H P Q C Ψ D u E U
  have B:Q 0-3*eps*‖Ψ 0‖^2/4≤Q 0+‖u‖^2/(3*eps)-‖Ψ 0‖*‖u‖:=by
    have Z:=sq_nonneg (‖u‖-3*eps*‖Ψ 0‖/2)
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : 0<(3:ℝ)) E)
    field_simp [E.ne']
    nlinarith only [Z]
  exact B.trans A

theorem actual_nested_galerkin_strong_convergence {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps : ℝ} (E : 0<eps)
    (W : ℕ→Submodule ℝ (periodicPhysicalClosure H P)) (M : Monotone W)
    (u : ℕ→periodicPhysicalClosure H P) (U : ∀n,u n∈W n)
    (B : ∀n,∀ᵐx ∂diskMeasure,x.1^2*((u n).1 0 x^2+(u n).1 1 x^2)≤1)
    (S : ∀n,∀v∈W n,inner ℝ (exactPeriodicQESResidual H P (u n) (Ψ (periodicHeightOperator H P (u n))) eps) v=0):
    ∃v:periodicPhysicalClosure H P,Tendsto u atTop (𝓝 v) := by
  let f:=fun n:ℕ=>actualExactWeakGeneralizedEntropy H P Q (u n) eps
  have L (m n : ℕ) (X : m≤n):‖u m-u n‖^2/(6*eps)≤f m-f n:=
    actual_galerkin_strong_entropy_difference H P Q C Ψ D E (u n) (u m) (B n) (B m)
      (S n _ ((W n).sub_mem (M X (U m)) (U n)))
  have A:Antitone f:=by
    intro m n X
    have Z:=L m n X
    have N:0≤‖u m-u n‖^2/(6*eps):=by positivity
    linarith only [Z,N]
  have F0:BddBelow (range f):=by
    refine ⟨Q 0-3*eps*‖Ψ 0‖^2/4,?_⟩
    rintro _ ⟨n,rfl⟩
    exact actual_scaled_slope_entropy_uniform_lower H P Q C Ψ D E (u n) (B n)
  have F1:=tendsto_atTop_ciInf A F0
  have F2:=F1.cauchySeq
  have U1:CauchySeq u:=by
    rw [Metric.cauchySeq_iff] at F2 ⊢
    intro η η0
    obtain ⟨N,HN⟩:=F2 (η^2/(6*eps)) (div_pos (sq_pos_of_pos η0) (mul_pos (by norm_num) E))
    refine ⟨N,?_⟩
    intro m Hm n Hn
    wlog X:m≤n generalizing m n
    · rw [dist_comm]
      exact this n Hn m Hm (le_of_not_ge X)
    have D0:=HN m Hm n Hn
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (A X))] at D0
    have R:‖u m-u n‖^2<η^2:=(div_lt_div_iff_of_pos_right (mul_pos (by norm_num) E)).mp ((L m n X).trans_lt D0)
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) η0.le).mp R
  exact cauchySeq_tendsto_of_complete U1

#print axioms actual_nested_galerkin_strong_convergence
end AdS4CFT3.DiskQES.Angular

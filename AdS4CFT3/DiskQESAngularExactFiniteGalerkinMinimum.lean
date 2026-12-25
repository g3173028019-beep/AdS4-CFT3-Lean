import AdS4CFT3.DiskQESAngularExactFiniteGalerkinExistence

/-!
# Exact nonlinear convex-state Galerkin minimization and uniqueness
A vanishing genuine Galerkin residual means the full
nonlinear area/state first variation vanishes along all
actual directions in W. Convex supporting inequalities
then give a global entropy minimum on W, not merely on
the compact ball used for existence. Strict area
monotonicity and convex state monotonicity imply uniqueness
among stationary Galerkin surfaces. No implication of full
periodic stationarity outside W is made.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

theorem actual_exact_galerkin_global_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : Submodule ℝ (periodicPhysicalClosure H P))
    (Q : DiskGradientL2→ℝ) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps : ℝ} (E : 0<eps) (u : W)
    (U : ∀v:W,inner ℝ (exactPeriodicQESResidual H P u.1 (Ψ (periodicHeightOperator H P u.1)) eps) v.1=0):
    ∀w:W,actualExactWeakGeneralizedEntropy H P Q u.1 eps≤actualExactWeakGeneralizedEntropy H P Q w.1 eps := by
  intro w
  let x:=periodicHeightOperator H P u.1
  let y:=periodicHeightOperator H P w.1
  have R:=U (w-u)
  change inner ℝ (exactPeriodicQESResidual H P u.1 (Ψ x) eps) (w.1-u.1)=0 at R
  unfold exactPeriodicQESResidual at R
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u.1) (w.1-u.1) eps⁻¹,
    actual_exact_periodic_area_force_pair,periodic_height_force_pair,map_sub] at R
  change eps⁻¹*actualWeakAreaDirectionalVariation u.1.1 (w.1.1-u.1.1)+inner ℝ (Ψ x) (y-x)=0 at R
  have A:=mul_le_mul_of_nonneg_left (actual_weak_area_supporting_inequality u.1.1 w.1.1) (inv_nonneg.mpr E.le)
  have B:=actual_convex_state_directional_support Q C Ψ D x y
  unfold actualExactWeakGeneralizedEntropy
  change weakPhysicalAreaDefect u.1.1/eps+Q x≤weakPhysicalAreaDefect w.1.1/eps+Q y
  have L:eps⁻¹*(weakPhysicalAreaDefect w.1.1-weakPhysicalAreaDefect u.1.1)=
    weakPhysicalAreaDefect w.1.1/eps-weakPhysicalAreaDefect u.1.1/eps:=by ring
  linarith only [A,B,R,L]

theorem exact_monotone_state_galerkin_unique {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (W : Submodule ℝ (periodicPhysicalClosure H P))
    (Ψ : DiskGradientL2→DiskGradientL2) (M : MonotonePhysicalStateForce Ψ)
    {eps : ℝ} (E : 0<eps) (u w : W)
    (U : ∀v:W,inner ℝ (exactPeriodicQESResidual H P u.1 (Ψ (periodicHeightOperator H P u.1)) eps) v.1=0)
    (V : ∀v:W,inner ℝ (exactPeriodicQESResidual H P w.1 (Ψ (periodicHeightOperator H P w.1)) eps) v.1=0):
    u=w := by
  by_contra N
  have N0:u.1≠w.1:=fun J=>N (Subtype.ext J)
  let x:=periodicHeightOperator H P u.1
  let y:=periodicHeightOperator H P w.1
  let a:=exactPeriodicAreaForce H P u.1
  let b:=exactPeriodicAreaForce H P w.1
  let f:=periodicHeightForce H P (Ψ x)
  let g:=periodicHeightForce H P (Ψ y)
  let z:=u.1-w.1
  have U0:inner ℝ (eps⁻¹ • a+f) z=0:=U (u-w)
  have V0:inner ℝ (eps⁻¹ • b+g) z=0:=V (u-w)
  have R:inner ℝ ((eps⁻¹ • a+f)-(eps⁻¹ • b+g)) z=0:=by rw [inner_sub_left,U0,V0,sub_self]
  rw [show (eps⁻¹ • a+f)-(eps⁻¹ • b+g)=eps⁻¹ • (a-b)+(f-g) by module,
    inner_add_left,real_inner_smul_left (a-b) z eps⁻¹] at R
  have A:0 < inner ℝ (a-b) z:=exact_periodic_area_force_strict_monotone H P u.1 w.1 N0
  have B:0 ≤ inner ℝ (f-g) z:=by
    unfold f g z
    rw [←periodic_height_force_sub,periodic_height_force_pair,map_sub]
    exact M x y
  have L:=mul_pos (inv_pos.mpr E) A
  linarith only [L,B,R]

theorem actual_exact_galerkin_exists_unique_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : Submodule ℝ (periodicPhysicalClosure H P)) [FiniteDimensional ℝ W]
    (Q : DiskGradientL2→ℝ) (QC : Continuous Q) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps r : ℝ} (E : 0<eps) (R : 0<r) (B : PhysicalGalerkinScaledSlopeBall H P W r)
    (S : eps*‖Ψ 0‖<r/3):
    ∃u:W,‖u‖<r ∧
      (∀v:W,inner ℝ (exactPeriodicQESResidual H P u.1 (Ψ (periodicHeightOperator H P u.1)) eps) v.1=0) ∧
      (∀w:W,(∀v:W,inner ℝ (exactPeriodicQESResidual H P w.1 (Ψ (periodicHeightOperator H P w.1)) eps) v.1=0) → w=u) ∧
      (∀w:W,actualExactWeakGeneralizedEntropy H P Q u.1 eps≤actualExactWeakGeneralizedEntropy H P Q w.1 eps) := by
  obtain ⟨u,U,V⟩:=actual_exact_galerkin_qes_exists H P W Q QC C Ψ D E R B S
  refine ⟨u,U,V,?_,actual_exact_galerkin_global_minimum H P W Q C Ψ D E u V⟩
  intro w J
  exact exact_monotone_state_galerkin_unique H P W Ψ (actual_convex_state_force_monotone Q C Ψ D) E w u J V

#print axioms actual_exact_galerkin_exists_unique_minimum
end AdS4CFT3.DiskQES.Angular

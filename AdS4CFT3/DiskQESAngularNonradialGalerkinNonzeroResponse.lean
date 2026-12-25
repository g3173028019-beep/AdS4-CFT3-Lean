import AdS4CFT3.DiskQESAngularNonradialGalerkinActualExistence

/-!
# A nonzero projected state force yields a nonzero actual dipole Galerkin solution
At the vacuum gradient the exact nonlinear physical area
directional derivative is exactly zero. Thus an actual
state force with nonzero pairing against the physical
dipole height cannot have the vacuum as its Galerkin
solution. Combined with the exact finite Galerkin
existence/uniqueness theorem, this yields a genuinely
nonzero nonradial response within the specified physical
trial ray, rather than merely existence of a possibly
vanishing coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weak_vacuum_area_variation_zero (v : DiskEnergyHilbert):
    actualWeakAreaDirectionalVariation 0 v=0 := by
  unfold actualWeakAreaDirectionalVariation
  have E:actualWeakAreaDirectionalDensity (0:DiskEnergyHilbert) v=ᵐ[diskMeasure] fun _=>(0:ℝ):=by
    filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x X
    unfold actualWeakAreaDirectionalDensity actualAreaLineForce
    change (((0:DiskGradientL2) x+0*v 0 x)*v 0 x+((0:DiskGradientL2) x+0*v 1 x)*v 1 x)/
      sqrt (1+x.1^2*(((0:DiskGradientL2) x+0*v 0 x)^2+((0:DiskGradientL2) x+0*v 1 x)^2))=0
    change (0:DiskGradientL2) x=0 at X
    rw [X]
    simp
  rw [integral_congr_ae E,integral_zero]

theorem actual_vacuum_qes_residual_pair {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (v : periodicPhysicalClosure H P):
    inner ℝ (exactPeriodicQESResidual H P 0 F eps) v=inner ℝ F (periodicHeightOperator H P v) := by
  unfold exactPeriodicQESResidual
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P 0) v eps⁻¹,
    actual_exact_periodic_area_force_pair,periodic_height_force_pair]
  change eps⁻¹*actualWeakAreaDirectionalVariation 0 v.1+inner ℝ F (periodicHeightOperator H P v)=_
  rw [actual_weak_vacuum_area_variation_zero,mul_zero,zero_add]

theorem actual_nonradial_dipole_galerkin_nonzero {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (QC : Continuous Q) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    (N : inner ℝ (Ψ 0) (periodicHeightOperator H P (nonradialGalerkinDirection H P))≠0):
    let W:=Submodule.span ℝ {nonradialGalerkinDirection H P}
    ∃r:ℝ,0<r ∧ ∀eps:ℝ,0<eps → eps*‖Ψ 0‖<r/3 →
      ∃u:W,u≠0 ∧
      (∀v:W,inner ℝ (exactPeriodicQESResidual H P u.1 (Ψ (periodicHeightOperator H P u.1)) eps) v.1=0) ∧
      (∀w:W,actualExactWeakGeneralizedEntropy H P Q u.1 eps≤actualExactWeakGeneralizedEntropy H P Q w.1 eps) := by
  dsimp only
  let w0:=nonradialGalerkinDirection H P
  let W:=Submodule.span ℝ {w0}
  let w:W:=⟨w0,Submodule.mem_span_singleton_self w0⟩
  obtain ⟨r,R,G⟩:=actual_nonradial_dipole_galerkin_qes_exists H P Q QC C Ψ D
  refine ⟨r,R,?_⟩
  intro eps E S
  obtain ⟨u,U,V,M⟩:=G eps E S
  refine ⟨u,?_,V,M⟩
  intro K
  have A:=V w
  rw [K,Submodule.coe_zero,map_zero,actual_vacuum_qes_residual_pair] at A
  exact N A

#print axioms actual_nonradial_dipole_galerkin_nonzero
end AdS4CFT3.DiskQES.Angular

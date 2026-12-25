import AdS4CFT3.DiskQESAngularWeakDualLineFirstVariation
import AdS4CFT3.DiskQESAngularAffineQESDualReconstructionCriterion

/-!
# True dual optimality forces inverse-gradient orthogonality to bounded divergence-free variations
At a uniformly subcritical physical dual minimizer,
every actual L² direction annihilating the physical
gradient closure and having bounded scaled slope
gives a feasible signed variation. Exact dual first
variation makes the inverse gradient orthogonal to
all such directions. If they are dense in the actual
physical orthogonal complement, then the true inverse
is in the physical gradient closure and yields a
full exact affine QES. The density and uniform pointwise
gap are explicit missing physical inputs, rather than
silently asserted for an arbitrary independent state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_dual_optimal_inverse_orthogonal_bounded_variation {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (U : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ M : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    (w : DiskEnergyHilbert) (W : boundedScaledDualVariation w M)
    (O : w∈(periodicPhysicalClosure H P)ᗮ):
    inner ℝ (actualWeakDualInverseGradient j D G) w=0 := by
  let η:=min 1 (δ/(8*(M+1)))
  have η0:0<η:=actual_dual_variation_window_positive D W.1
  have L:IsLocalMin (fun s:ℝ=>actualWeakAreaDualCost (j+s • w)) 0:=by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos η0) η0] with s S
    change actualWeakAreaDualCost (j+(0:ℝ) • w)≤actualWeakAreaDualCost (j+s • w)
    rw [zero_smul,add_zero]
    apply U
    refine ⟨?_,?_⟩
    · have A:=actual_dual_variation_window_gap D G W (abs_le.mpr ⟨S.1.le,S.2.le⟩)
      filter_upwards [A] with x X
      unfold actualWeakDualGap at X
      linarith only [X,D]
    · intro v
      have Q:=((periodicPhysicalClosure H P).mem_orthogonal' w).mp O v.1 v.2
      rw [inner_add_left,real_inner_smul_left w v.1 s,Q,mul_zero,add_zero]
      exact J.2 v
  exact (actual_weak_dual_first_variation D G W).deriv.symm.trans L.deriv_eq_zero

theorem actual_dual_optimal_inverse_closure_of_bounded_orthogonal_density {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (U : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    (A : ∀w∈(periodicPhysicalClosure H P)ᗮ,∃v:ℕ→DiskEnergyHilbert,
      Tendsto v atTop (𝓝 w) ∧ ∀n,v n∈(periodicPhysicalClosure H P)ᗮ ∧ ∃M,boundedScaledDualVariation (v n) M):
    actualWeakDualInverseGradient j D G∈periodicPhysicalClosure H P := by
  let u:=actualWeakDualInverseGradient j D G
  have L:u∈(periodicPhysicalClosure H P)ᗮᗮ:=by
    apply ((periodicPhysicalClosure H P)ᗮ.mem_orthogonal' u).mpr
    intro w W
    obtain ⟨v,V,K⟩:=A w W
    have N:∀n,inner ℝ u (v n)=0:=by
      intro n
      obtain ⟨O,M,B⟩:=K n
      exact actual_dual_optimal_inverse_orthogonal_bounded_variation H P F eps j J U D G (v n) B O
    have T:= (tendsto_const_nhds (x:=u)).inner (𝕜:=ℝ) V
    have Z:Tendsto (fun n=>inner ℝ u (v n)) atTop (𝓝 (0:ℝ)):=tendsto_const_nhds.congr (fun n=>(N n).symm)
    exact tendsto_nhds_unique T Z
  rwa [(periodicPhysicalClosure H P).orthogonal_orthogonal] at L

theorem actual_dual_optimal_primal_exists_of_bounded_orthogonal_density {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (U : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    (A : ∀w∈(periodicPhysicalClosure H P)ᗮ,∃v:ℕ→DiskEnergyHilbert,
      Tendsto v atTop (𝓝 w) ∧ ∀n,v n∈(periodicPhysicalClosure H P)ᗮ ∧ ∃M,boundedScaledDualVariation (v n) M):
    ∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0 := by
  let M:=actual_dual_optimal_inverse_closure_of_bounded_orthogonal_density H P F eps j J U D G A
  let u:periodicPhysicalClosure H P:=⟨actualWeakDualInverseGradient j D G,M⟩
  exact ⟨u,actual_physical_dual_normalized_gradient_residual H P F E u j J
    (actual_weak_dual_inverse_gradient_normalizes j D G)⟩

#print axioms actual_dual_optimal_inverse_orthogonal_bounded_variation
#print axioms actual_dual_optimal_primal_exists_of_bounded_orthogonal_density
end AdS4CFT3.DiskQES.Angular

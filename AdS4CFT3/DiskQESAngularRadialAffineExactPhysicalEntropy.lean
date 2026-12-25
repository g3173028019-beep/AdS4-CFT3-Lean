import AdS4CFT3.DiskQESAngularRadialAffineExactQESExistence

/-!
# Actual direct physical-z entropy of the constructed nonlinear radial QES
The genuinely constructed exact small-source radial graph
has measured original physical derivatives and its derived
cubic conformal trace, so the actual physical-z cutoff
finite generalized entropy exists at this exact solution.
This uses the original graph and its measured physical
gradients, rather than only the weak gradient surrogate.
For the supplied affine actual state, the constructed
solution minimizes the finite generalized entropy against
any actual complete periodic competitor with an actual
canonical measured height and physical rim trace.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem radial_affine_graph_uniform_half_trace {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    |radialAffinePhysicalGraph eps F t φ|≤16*radialAffineSlopeEnergyScale eps F*t*sqrt t := by
  have A:=radial_affine_primitive_uv_bound S T
  change |radialAffinePrimitive eps F t|≤_
  have H:t≤sqrt t:=by
    apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
    rw [sq_sqrt T.1]
    nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
  have K0:t^2≤t:=by nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
  have K:t^2≤sqrt t:=K0.trans H
  have D:t^3≤t*sqrt t:=by
    calc
      t^3=t*t^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_left K T.1
  exact A.trans ((mul_le_mul_of_nonneg_left D (mul_nonneg (by norm_num) (radial_affine_slope_energy_scale_nonneg S))).trans_eq (by ring))

def radialAffineExactPhysicalRegulatedEntropy {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (p : ℝ):ℝ :=
  let h:=radialAffinePhysicalGraph eps F
  let H:=radial_affine_graph_physical S
  let P:=radial_affine_graph_periodic eps F
  fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)/eps-
    2*π/(p*eps)+radialAffineStateEntropy S (periodicHeightOperator H P (radialAffineExactWeakQES S))

theorem actual_radial_affine_exact_physical_entropy_limit {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    let H:=radial_affine_graph_physical S
    let P:=radial_affine_graph_periodic eps F
    let u:=radialAffineExactWeakQES S
    Tendsto (radialAffineExactPhysicalRegulatedEntropy S) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+actualExactWeakGeneralizedEntropy H P (radialAffineStateEntropy S) u eps)) := by
  dsimp only
  let h:=radialAffinePhysicalGraph eps F
  let H:=radial_affine_graph_physical S
  let P:=radial_affine_graph_periodic eps F
  let u:=radialAffineExactWeakQES S
  have C:0≤16*radialAffineSlopeEnergyScale eps F:=mul_nonneg (by norm_num) (radial_affine_slope_energy_scale_nonneg S)
  have L:=actual_nonradial_three_halves_physical_finite_part H.measuredHeight
    (actual_uniform_half_log_radius_trace C (fun t T φ=>radial_affine_graph_uniform_half_trace S T φ)) H.finiteQuad
  rw [←weak_physical_area_agrees_actual H] at L
  have E:=(L.div_const eps).add_const (radialAffineStateEntropy S (periodicHeightOperator H P u))
  have Z:(-2*π+weakPhysicalAreaDefect (diskEnergyVector H))/eps+
      radialAffineStateEntropy S (periodicHeightOperator H P u)=
      -2*π/eps+actualExactWeakGeneralizedEntropy H P (radialAffineStateEntropy S) u eps:=by
    unfold actualExactWeakGeneralizedEntropy
    change _= -2*π/eps+ (weakPhysicalAreaDefect (diskEnergyVector H)/eps+
      radialAffineStateEntropy S (periodicHeightOperator H P u))
    ring
  rw [Z] at E
  apply E.congr
  intro p
  unfold radialAffineExactPhysicalRegulatedEntropy
  ring

theorem actual_radial_affine_exact_direct_cutoff_minimum {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (E : 0<eps)
    (v : periodicPhysicalClosure (radial_affine_graph_physical S) (radial_affine_graph_periodic eps F))
    {g : ℝ×ℝ→ℝ} (M : Measurable g)
    (G : g=ᵐ[diskMeasure] (periodicHeightOperator (radial_affine_graph_physical S)
      (radial_affine_graph_periodic eps F) v:DiskGradientL2))
    {C : ℝ} (C0 : 0≤C) (B : ∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤C*t*sqrt t):
    let H:=radial_affine_graph_physical S
    let P:=radial_affine_graph_periodic eps F
    let u:=radialAffineExactWeakQES S
    let a:=-2*π/eps+actualExactWeakGeneralizedEntropy H P (radialAffineStateEntropy S) u eps
    let b:=-2*π/eps+actualExactWeakGeneralizedEntropy H P (radialAffineStateEntropy S) v eps
    Tendsto (radialAffineExactPhysicalRegulatedEntropy S) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
      Tendsto (fun p=>exactStateDirectRegulatedEntropy H P (radialAffineStateEntropy S) v g eps p)
        (𝓝[>] (0:ℝ)) (𝓝 b) ∧ a≤b := by
  dsimp only
  refine ⟨actual_radial_affine_exact_physical_entropy_limit S,
    actual_exact_weak_state_direct_cutoff_limit _ _ _ v M C0 B eps,?_⟩
  exact add_le_add (le_refl _) (actual_small_radial_affine_qes_global_minimum S E v)

#print axioms actual_radial_affine_exact_physical_entropy_limit
#print axioms actual_radial_affine_exact_direct_cutoff_minimum
end AdS4CFT3.DiskQES.Angular

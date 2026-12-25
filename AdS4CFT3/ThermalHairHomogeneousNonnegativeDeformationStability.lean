import AdS4CFT3.ThermalHairHomogeneousDirichletEnergy
import AdS4CFT3.ThermalHairHomogeneousActualThermodynamicGrowthCount

/-! # Direct physical Dirichlet freedom and Robin threshold for a nonnegative BF deformation

The genuine homogeneous deformed potential nonnegative on the
entire exterior excludes every positive-growth Dirichlet source
zero by the actual BF energy identity. The selected wave cannot
vanish: its regular advanced horizon amplitude is R>0. Combined
with the genuine count/readout identity, this gives a direct
finite-hair sufficient condition for dynamic scalar stability
when the fixed-entropy physical curvature is nonnegative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_nonnegative_deformation_Dirichlet_free
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (nonneg:∀r>P.R,0≤actualHomogeneousDeformedPotential P r):
    ∀n:ℝ,0<n→J.α (n:ℂ)≠0:=by
  intro n np e
  have zn:(n:ℂ)∈closedLaplace:=np.le
  have BF:=J.physical_BF B T zn
  rw [e] at BF
  have clock(r:ℝ)(hr:P.R<r):HasDerivAt τ (1/P.s r) r:=by
    simpa only [one_div] using J.background.clock r hr
  have A:HomogeneousAdvancedTrace P.R P.s τ (n:ℂ) (J.ψ (n:ℂ)) (J.η (n:ℂ))
    (J.b (n:ℂ)) (J.c (n:ℂ)) P.R (J.cH (n:ℂ)):=(J.physical_rows B T zn).2
  have Z:=actual_homogeneous_Dirichlet_excludes_large_growth B T clock np (C:=0) (sq_pos_of_pos np)
    (fun r hr=>by simpa using nonneg r hr) (J.real_rows B T zn) BF A
  have be:∀ᶠ r in 𝓝[>]P.R,J.b (n:ℂ) r=0:=by
    filter_upwards [self_mem_nhdsWithin,A.field] with r hr H
    have H0: J.ψ (n:ℂ) r=0:=(Z r hr).1
    rw [H] at H0
    exact (mul_eq_zero.mp H0).resolve_left (Complex.exp_ne_zero _)
  have BL:Tendsto (J.b (n:ℂ)) (𝓝[>]P.R) (𝓝 0):=tendsto_const_nhds.congr' (be.mono fun _ h=>h.symm)
  exact (Complex.ofReal_ne_zero.mpr T.radius.ne') (tendsto_nhds_unique A.size BL)

theorem StaticMetricBasis.actual_nonnegative_deformation_no_growth_from_fixed_entropy_curvature
    {P:PhysicalWeylProblem} (M:StaticMetricBasis P)
    {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (nonneg:∀r>P.R,0≤actualHomogeneousDeformedPotential P r)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G)
    (a0:J.α 0≠0)
    (pos:0≤(M.realStateResponse J.k d₀ l p₀ κ vol G).hαα):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode P τ κ z:=by
  let H:=M.realStateResponse J.k d₀ l p₀ κ vol G
  have Np:0<H.N:=mul_pos B.gpos (div_pos vp (mul_pos (mul_pos (by norm_num) Real.pi_pos) gp))
  have C:=M.actual_fixed_entropy_energy_curvature_static_Weyl J B T κ vol G a0
  change H.hαα=H.N*(κ-(actualDirichletResponse J.α J.β 0).re) at C
  change 0≤H.hαα at pos
  rw [C,mul_nonneg_iff] at pos
  have K:(actualDirichletResponse J.α J.β 0).re≤κ:=
    sub_nonneg.mp (pos.resolve_right fun e=>(not_le_of_gt Np) e.1).2
  exact J.actual_dirichlet_free_physical_Robin_no_growth B T
    (J.actual_nonnegative_deformation_Dirichlet_free B T nonneg) a0 K

#print axioms ActualHomogeneousJostData.actual_nonnegative_deformation_Dirichlet_free
#print axioms StaticMetricBasis.actual_nonnegative_deformation_no_growth_from_fixed_entropy_curvature
end AdS4CFT3.Scalar.Thermal.Homogeneous

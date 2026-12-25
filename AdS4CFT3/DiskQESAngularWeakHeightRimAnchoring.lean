import AdS4CFT3.DiskQESAngularPhysicalHeightReconstruction

/-!
# Actual averaged rim anchoring of the reconstructed weak height

The physical Hardy estimate controls the L² height on a
true shrinking coordinate-rim strip, not a fictitious
cutoff mode. The bound passes to the complete weak energy
height by the continuous restriction map of actual L²
spaces. In particular its rim-averaged squared height is
bounded by −log(1−δ) times total gradient norm squared,
which tends to zero. This is a genuine averaged physical
boundary anchoring statement; it is not the stronger
pointwise cubic asymptotic of the smooth leading modes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def physicalRimMeasure (δ : ℝ) : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioo (0:ℝ) δ)).prod (volume.restrict (Ioc (0:ℝ) (2*π)))

theorem physical_rim_measure_le {δ : ℝ} (D : δ≤1):physicalRimMeasure δ≤diskMeasure := by
  unfold physicalRimMeasure diskMeasure
  exact Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right D) le_rfl) le_rfl

theorem actual_physical_height_rim_integral_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {δ : ℝ}
    (D : 0<δ) (D1 : δ<1):
    (∫x,(measuredGraphHeight h x)^2 ∂physicalRimMeasure δ)≤δ*(-log (1-δ))*(2*graphQuadValue h) := by
  have I:Integrable (fun x=>(measuredGraphHeight h x)^2) diskMeasure:=(physical_graph_height_memLp H).integrable_sq
  have J:=physical_radial_energy_integrable H
  have IR:=I.mono_measure (physical_rim_measure_le D1.le)
  have D0:0≤ -log (1-δ):=neg_nonneg.mpr (log_nonpos (by linarith only [D1]) (by linarith only [D.le]))
  have E0:0≤δ*(-log (1-δ)):=mul_nonneg D.le D0
  have B:(∫x,(measuredGraphHeight h x)^2 ∂physicalRimMeasure δ)≤
      δ*(-log (1-δ))*(∫x,radialWeight x.1*(measuredGraphR h x)^2 ∂diskMeasure):=by
    unfold physicalRimMeasure at IR ⊢
    unfold diskMeasure at J ⊢
    rw [integral_prod_symm _ IR,integral_prod_symm _ J,←integral_const_mul]
    apply integral_mono_ae IR.integral_prod_right (J.integral_prod_right.const_mul _)
    filter_upwards [IR.prod_left_ae,J.prod_left_ae] with φ K L
    let E:=∫s in Ioo (0:ℝ) 1,radialWeight s*(graphRadial h s φ)^2
    have N:0≤E:=setIntegral_nonneg measurableSet_Ioo fun x X=>
      mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _)
    change (∫t in Ioo (0:ℝ) δ,(h t φ)^2)≤δ*(-log (1-δ))*E
    have P:(∫t in Ioo (0:ℝ) δ,(h t φ)^2)≤∫t in Ioo (0:ℝ) δ,E*(-log (1-δ)):=by
      apply integral_mono_ae K (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
      have F:=physical_graph_radial_hardy_point H φ ⟨T.1,T.2.trans D1⟩ L
      have W: -log (1-t)≤ -log (1-δ):=neg_le_neg (log_le_log (by linarith only [D1]) (by linarith only [T.2]))
      exact F.trans (mul_le_mul_of_nonneg_left W N)
    rw [setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal D.le,smul_eq_mul] at P
    convert P using 1 <;> ring
  apply B.trans
  apply mul_le_mul_of_nonneg_left _ E0
  unfold graphQuadValue;rw [←integral_const_mul]
  apply integral_mono_ae J (H.finiteQuad.const_mul 2)
  filter_upwards [ae_actual_depth] with x X
  have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold fullQuad quadratic
  nlinarith only [mul_nonneg W (sq_nonneg (measuredGraphA h x))]

def restrictPhysicalHeightToRim {δ : ℝ} (D : δ≤1) : DiskGradientL2 →L[ℝ] Lp ℝ 2 (physicalRimMeasure δ) :=
  Lp.LpToLpOfMeasureLeSMul (c:=1) (by norm_num) (by simpa only [one_smul] using physical_rim_measure_le D)

theorem actual_physical_rim_norm_exact {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {δ : ℝ} (D : δ≤1):
    ‖restrictPhysicalHeightToRim D (diskPhysicalHeightL2 H)‖^2=∫x,(measuredGraphHeight h x)^2 ∂physicalRimMeasure δ := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have M:physicalRimMeasure δ≤diskMeasure:=physical_rim_measure_le D
  have A:(restrictPhysicalHeightToRim D (diskPhysicalHeightL2 H))=ᵐ[physicalRimMeasure δ] diskPhysicalHeightL2 H:=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c:=1) (by norm_num) (by simpa only [one_smul] using M) _
  have B:(diskPhysicalHeightL2 H)=ᵐ[physicalRimMeasure δ] measuredGraphHeight h:=
    ((physical_graph_height_memLp H).coeFn_toLp).filter_mono (ae_mono M)
  filter_upwards [A.trans B] with x X
  rw [X,RCLike.inner_apply];simp [sq]

theorem reconstructed_height_averaged_rim_bound {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {v : DiskEnergyHilbert} (V : v∈physicalGradientClosure) {δ : ℝ} (D : 0<δ) (D1 : δ<1):
    ‖restrictPhysicalHeightToRim D1.le (physicalClosureHeight H V)‖^2≤δ*(-log (1-δ))*‖v‖^2 := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H V
  have A:=physical_closure_height_actual_limit H V g L
  have C:Continuous (restrictPhysicalHeightToRim D1.le):=(restrictPhysicalHeightToRim D1.le).continuous
  have E:=((C.continuousAt.tendsto.comp A).norm).pow 2
  have F:=(L.norm.pow 2).const_mul (δ*(-log (1-δ)))
  apply le_of_tendsto_of_tendsto E F
  exact Eventually.of_forall fun n=>by
    change ‖restrictPhysicalHeightToRim D1.le (diskPhysicalHeightL2 (g n).2)‖^2≤δ*(-log (1-δ))*‖diskEnergyVector (g n).2‖^2
    rw [actual_physical_rim_norm_exact (g n).2 D1.le,disk_energy_norm_exact (g n).2]
    exact actual_physical_height_rim_integral_bound (g n).2 D D1

#print axioms reconstructed_height_averaged_rim_bound
end AdS4CFT3.DiskQES.Angular

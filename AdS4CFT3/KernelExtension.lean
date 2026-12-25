import AdS4CFT3.KernelPDE
import AdS4CFT3.ScalarBoundaryTrace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # From the position-space kernel to classical solutions with boundary data

The field equation of an integral is not inferred from the pointwise field
equation alone. Compact support of the continuous boundary data gives uniform
domination of two genuine bulk derivatives near every positive bulk height.
This allows us to pass the Laplacian through the Bochner integral. -/
namespace AdS4CFT3.CFT.Position
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section

private theorem compact_hasDerivative {U : Set ℝ} {k : Set E3} {t : ℝ}
    (hU : IsOpen U) (ht : t∈U) (hk : IsCompact k)
    (F D : ℝ → E3 → ℝ)
    (hF : ContinuousOn F.uncurry (U ×ˢ k))
    (hD : ContinuousOn D.uncurry (U ×ˢ k))
    (hFD : ∀ q∈U, ∀ y∈k, HasDerivAt (fun p => F p y) (D q y) q) :
    IntegrableOn (D t) k ∧
    HasDerivAt (fun q => ∫ y in k, F q y) (∫ y in k, D t y) t := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU t ht
  let V := Metric.closedBall t (ε/2)
  have hV : V ∈ 𝓝 t := Metric.closedBall_mem_nhds _ (by positivity)
  have hVU : V ⊆ U := (Metric.closedBall_subset_ball (by linarith : ε/2 < ε)).trans hball
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t (ε/2)).prod hk).bddAbove_image
    (hD.norm.mono (prod_mono_left hVU))
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict k) (bound:=fun _ => B) (F':=D) hV
  · filter_upwards [hU.mem_nhds ht] with q hq
    exact (hF.uncurry_left q hq).aestronglyMeasurable hk.measurableSet
  · exact (hF.uncurry_left t ht).integrableOn_compact hk
  · exact (hD.uncurry_left t ht).aestronglyMeasurable hk.measurableSet
  · filter_upwards [ae_restrict_mem (μ:=volume) hk.measurableSet] with y hy
    exact fun q hq => hB ⟨(q,y),⟨hq,hy⟩,rfl⟩
  · exact integrableOn_const hk.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem (μ:=volume) hk.measurableSet] with y hy
    exact fun q hq => hFD q (hVU hq) y hy

private def slope (F : ℝ→E3→ℝ) (t : ℝ) (y : E3) := deriv (fun p => F p y) t

private theorem slope_smooth {U : Set ℝ} {k : Set E3} (hU : IsOpen U)
    {n : ℕ∞ω} {F : ℝ→E3→ℝ} (hF : ContDiffOn ℝ (n+1) F.uncurry (U ×ˢ k)) :
    ContDiffOn ℝ n (slope F).uncurry (U ×ˢ k) :=
  (hF.fderiv_left hU).clm_apply contDiffOn_const

private theorem slope_has {U : Set ℝ} {k : Set E3} (hU : IsOpen U)
    {F : ℝ→E3→ℝ} (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ k)) {t : ℝ} (ht : t∈U)
    {y : E3} (hy : y∈k) : HasDerivAt (fun p => F p y) (slope F t y) t := by
  have hd : DifferentiableOn ℝ (fun p => F p y) U :=
    hF.differentiableOn_one.comp (by fun_prop : DifferentiableOn ℝ (fun p : ℝ => (p,y)) U)
    (fun p hp => ⟨hp,hy⟩)
  exact (hd t ht).differentiableAt (hU.mem_nhds ht) |>.hasDerivAt

/-- Two bulk derivatives commute with a compact boundary integral. Only the
    kernel needs differentiability, not the datum g. -/
private theorem compact_jets {U : Set ℝ} {k : Set E3} (hU : IsOpen U) (hk : IsCompact k)
    (F : ℝ → E3 → ℝ) (g : E3 → ℝ) (hg : Continuous g)
    (hF : ContDiffOn ℝ 2 F.uncurry (U ×ˢ k)) {t : ℝ} (ht : t ∈ U) :
    let H := fun p => ∫ y in k, F p y * g y
    (deriv H t = ∫ y in k, slope F t y * g y) ∧
    (deriv (deriv H) t = ∫ y in k, slope (slope F) t y * g y) ∧
    IntegrableOn (fun y => slope F t y * g y) k ∧
    IntegrableOn (fun y => slope (slope F) t y * g y) k := by
  dsimp only
  have hF1 : ContDiffOn ℝ 1 (slope F).uncurry (U ×ˢ k) :=
    slope_smooth (n:=1) hU hF
  have hF2 : ContDiffOn ℝ 0 (slope (slope F)).uncurry (U ×ˢ k) :=
    slope_smooth (n:=0) hU hF1
  have hcg : ContinuousOn (fun p : ℝ×E3 => g p.2) (U ×ˢ k) :=
    (hg.comp continuous_snd).continuousOn
  have h0 (q : ℝ) (hq : q∈U) := compact_hasDerivative hU hq hk
    (fun p y => F p y * g y) (fun p y => slope F p y * g y)
    (hF.continuousOn.mul hcg) (hF1.continuousOn.mul hcg)
    (fun p hp y hy => (slope_has hU (hF.of_le (by norm_num)) hp hy).mul_const (g y))
  have h1 := compact_hasDerivative hU ht hk
    (fun p y => slope F p y * g y) (fun p y => slope (slope F) p y * g y)
    (hF1.continuousOn.mul hcg) (hF2.continuousOn.mul hcg)
    (fun p hp y hy => (slope_has hU hF1 hp hy).mul_const (g y))
  have he : deriv (fun p => ∫ y in k, F p y*g y) =ᶠ[𝓝 t]
      (fun p => ∫ y in k, slope F p y*g y) :=
    (show ∀ᶠ q in 𝓝 t, q∈U from hU.mem_nhds ht).mono (fun _ hq => (h0 _ hq).2.deriv)
  exact ⟨(h0 t ht).2.deriv,he.deriv_eq.trans h1.2.deriv, (h0 t ht).1,h1.1⟩

private def shiftedKernel (dim z a b c : ℝ) (y : E3) : ℝ :=
  (sectionValue z (a-y 0) (b-y 1) (c-y 2))^(-dim)

private theorem shifted_eq (dim : ℝ) {z : ℝ} (hz : 0<z) (a b c : ℝ) (y : E3) :
    shiftedKernel dim z a b c y = scalarBulkKernel dim z (displacement a b c) y := by
  have he : displacement (a-y 0) (b-y 1) (c-y 2)+y = displacement a b c := by
    ext i; fin_cases i <;> simp [displacement]
  rw [← he,ambient_scalar_eq dim y hz]
  rfl

private theorem shiftD2 (f : ℝ→ℝ) (a x : ℝ) :
    deriv (deriv (fun t => f (t-a))) x = deriv (deriv f) (x-a) := by
  simp_rw [show deriv (fun t => f (t-a)) = fun t => deriv f (t-a) from
    funext (deriv_comp_sub_const f a)]
  exact deriv_comp_sub_const (deriv f) a x

private theorem shifted_KG (dim : ℝ) {z : ℝ} (hz : 0<z) (a b c : ℝ) (y : E3) :
    laplacian (fun t i j l => shiftedKernel dim t i j l y) z a b c =
      dim*(dim-3)*shiftedKernel dim z a b c y := by
  let K : ℝ→ℝ→ℝ→ℝ→ℝ := fun t x u v => (sectionValue t x u v)^(-dim)
  have hi := power_profile_KG dim hz (a-y 0) (b-y 1) (c-y 2)
  change laplacian (fun t i j l => K t (i-y 0) (j-y 1) (l-y 2)) z a b c = _
  unfold laplacian
  rw [shiftD2 (fun i => K z i (b-y 1) (c-y 2)) (y 0) a,
    shiftD2 (fun i => K z (a-y 0) i (c-y 2)) (y 1) b,
    shiftD2 (fun i => K z (a-y 0) (b-y 1) i) (y 2) c]
  exact hi

private theorem smoothSlices (dim : ℝ) (U : Set ℝ) (k : Set E3) (Z X Y W : ℝ→ℝ)
    (hZ : ContDiff ℝ 2 Z) (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) (hW : ContDiff ℝ 2 W)
    (hp : ∀ t∈U, 0<Z t) :
    ContDiffOn ℝ 2 (fun p : ℝ×E3 => shiftedKernel dim (Z p.1) (X p.1) (Y p.1) (W p.1) p.2)
      (U ×ˢ k) := by
  have hs (G : ℝ→ℝ) (hG : ContDiff ℝ 2 G) : ContDiffOn ℝ 2 (fun p : ℝ×E3 => G p.1) (U ×ˢ k) :=
    (hG.comp contDiff_fst).contDiffOn
  have hpY (i : Fin 3) : ContDiffOn ℝ 2 (fun p : ℝ×E3 => p.2 i) (U ×ˢ k) :=
    (((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).contDiff).comp contDiff_snd).contDiffOn
  have hz' : ∀ p∈U ×ˢ k, Z p.1 ≠ 0 := fun p h => (hp p.1 h.1).ne'
  apply ContDiffOn.rpow_const_of_ne
  · exact (hs Z hZ).add (((((hs X hX).sub (hpY 0)).pow 2).add
      (((hs Y hY).sub (hpY 1)).pow 2) |>.add (((hs W hW).sub (hpY 2)).pow 2)).div (hs Z hZ) hz')
  · intro p h
    exact (sectionValue_pos (hp p.1 h.1) _ _ _).ne'

/-- The potential with kernel K and source supported in a measurable compact
    k. Using k directly avoids treating zero-volume or boundary points specially. -/
def potentialOn (k : Set E3) (dim : ℝ) (g : E3→ℝ) (z a b c : ℝ) : ℝ :=
  ∫ y in k, shiftedKernel dim z a b c y * g y

set_option maxHeartbeats 1000000 in
/-- The conformal mass equation is preserved by actual boundary integration.
    No smoothness of the boundary datum is needed beyond continuity. -/
theorem potentialOn_KG (k : Set E3) (hk : IsCompact k) (dim : ℝ)
    (g : E3→ℝ) (hg : Continuous g) {z : ℝ} (hz : 0<z) (a b c : ℝ) :
    laplacian (potentialOn k dim g) z a b c = dim*(dim-3)*potentialOn k dim g z a b c := by
  let Z := fun t => shiftedKernel dim t a b c
  let A := fun t => shiftedKernel dim z t b c
  let B := fun t => shiftedKernel dim z a t c
  let C := fun t => shiftedKernel dim z a b t
  have hZ : ContDiffOn ℝ 2 Z.uncurry (Ioi 0 ×ˢ k) := smoothSlices dim _ k id
    (fun _ => a) (fun _ => b) (fun _ => c) contDiff_id contDiff_const contDiff_const contDiff_const
    (fun _ ht => ht)
  have hA : ContDiffOn ℝ 2 A.uncurry (univ ×ˢ k) := smoothSlices dim _ k (fun _ => z)
    id (fun _ => b) (fun _ => c) contDiff_const contDiff_id contDiff_const contDiff_const (fun _ _ => hz)
  have hB : ContDiffOn ℝ 2 B.uncurry (univ ×ˢ k) := smoothSlices dim _ k (fun _ => z)
    (fun _ => a) id (fun _ => c) contDiff_const contDiff_const contDiff_id contDiff_const (fun _ _ => hz)
  have hC : ContDiffOn ℝ 2 C.uncurry (univ ×ˢ k) := smoothSlices dim _ k (fun _ => z)
    (fun _ => a) (fun _ => b) id contDiff_const contDiff_const contDiff_const contDiff_id (fun _ _ => hz)
  obtain ⟨jZ,jZZ,hjZ,hjZZ⟩ := compact_jets isOpen_Ioi hk Z g hg hZ hz
  obtain ⟨_,jAA,_,hjAA⟩ := compact_jets isOpen_univ hk A g hg hA (mem_univ a)
  obtain ⟨_,jBB,_,hjBB⟩ := compact_jets isOpen_univ hk B g hg hB (mem_univ b)
  obtain ⟨_,jCC,_,hjCC⟩ := compact_jets isOpen_univ hk C g hg hC (mem_univ c)
  let U := fun y => slope (slope Z) z y * g y
  let V := fun y => slope (slope A) a y * g y
  let W := fun y => slope (slope B) b y * g y
  let T := fun y => slope (slope C) c y * g y
  let S := fun y => slope Z z y * g y
  let f := fun y => shiftedKernel dim z a b c y*g y
  have he (y : E3) : z^2*(U y+V y+W y+T y)-2*z*S y = dim*(dim-3)*f y := by
    calc
      _ = laplacian (fun t i j l => shiftedKernel dim t i j l y) z a b c * g y := by
        dsimp [U,V,W,T,S,slope,Z,A,B,C,laplacian]
        ring
      _ = _ := by rw [shifted_KG dim hz]; dsimp [f]; ring
  have hint := integral_congr_ae (μ:=volume.restrict k) (Eventually.of_forall he)
  rw [integral_sub,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add,integral_add,integral_add] at hint
  · calc
      _ = z^2*((∫ y in k, U y)+(∫ y in k,V y)+(∫ y in k,W y)+(∫ y in k,T y))-2*z*(∫ y in k,S y) := by
        unfold laplacian potentialOn
        rw [jZZ,jAA,jBB,jCC,jZ]
      _ = _ := hint
  all_goals first
    | exact hjZZ | exact hjAA | exact hjBB | exact hjCC
    | exact hjZZ.add hjAA | exact (hjZZ.add hjAA).add hjBB
    | exact hjZ.const_mul _ | exact (((hjZZ.add hjAA).add hjBB).add hjCC).const_mul _

/-- Classical source extension with the constant fixed by unit mass on the
    boundary, not a free proportionality. The support restriction is immaterial
    at positive bulk height (see the actual ambient-kernel identity below). -/
def extension (dim : ℝ) (f : E3→ℝ) : ℝ→ℝ→ℝ→ℝ→ℝ :=
  potentialOn (tsupport f) dim (fun y => f y / AdS4CFT3.Scalar.kernelMass dim)

theorem extension_eq_kernel_integral (dim : ℝ) (f : E3→ℝ) {z : ℝ} (hz : 0<z) (a b c : ℝ) :
    extension dim f z a b c =
      ∫ y : E3, scalarBulkKernel dim z (displacement a b c) y * f y / AdS4CFT3.Scalar.kernelMass dim := by
  unfold extension potentialOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy])]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by dsimp only; rw [shifted_eq dim hz]; ring

/-- For continuous compactly supported data, the *same* explicit classical
    bulk field solves KG and has the prescribed source. Only the trace needs
    Δ>3/2; neither part assumes the desired conclusions or an ABJM equality.
    This is existence of an extension, not uniqueness among all solutions. -/
theorem solves_KG_with_source {dim : ℝ} (hd : 3/2 < dim) {f : E3 → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∀ z, 0<z → ∀ a b c, laplacian (extension dim f) z a b c =
      dim*(dim-3)*extension dim f z a b c) ∧
    (∀ a b c, Tendsto (fun z : ℝ => z^(dim-3)*extension dim f z a b c)
      (𝓝[>] 0) (𝓝 (f (displacement a b c)))) := by
  constructor
  · intro z hz a b c
    exact potentialOn_KG _ hc dim _ (hf.div_const _) hz a b c
  · intro a b c
    have h := AdS4CFT3.Scalar.boundary_source_recovered hd (hf.integrable_of_hasCompactSupport hc)
      (hf.continuousAt (x:=displacement a b c))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [extension_eq_kernel_integral dim f (show 0<z from hz),← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by unfold AdS4CFT3.Scalar.boundaryPeak; ring

end
end AdS4CFT3.CFT.Position

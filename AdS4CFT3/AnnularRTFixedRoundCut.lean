import AdS4CFT3.AnnularRTCoareaAssembly
import Mathlib.Analysis.Convex.Continuous

/-!
# Finite-height circular Plateau data and the exact regulator limit

At fixed physical height δ the two round rims have *constant* polar
vertices on every angular slice. The full coarea lower bound passes to
the physical perimeter subtraction directly, before any angular limit
is exchanged. There is no fiberwise dominated-convergence hypothesis
in this finite-circle version. A surface not presented as such an
assembly still needs the geometric coarea/regular-fiber representation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def sphereRadius (r δ : ℝ) := sqrt (r^2+δ^2)
def circularRim (r δ : ℝ) : FiberEnd := ⟨δ/sphereRadius r δ,log (sphereRadius r δ)⟩
def cutoffWidth (r R δ : ℝ) := ((circularRim R δ).scale-(circularRim r δ).scale)/2
def boundaryWidth (r R : ℝ) := (log R-log r)/2

theorem circular_rim_height {r δ : ℝ} (rp : 0<r) (dp : 0<δ) : (circularRim r δ).height∈Ioo (0:ℝ) 1 := by
  have d : δ<sphereRadius r δ := (lt_sqrt (by exact dp.le)).mpr (by linarith only [sq_pos_of_pos rp])
  exact ⟨div_pos dp (dp.trans d),(div_lt_one (dp.trans d)).mpr d⟩

theorem actual_circular_rim {r δ : ℝ} (rp : 0<r) (dp : 0<δ) :
    rho (circularRim r δ).height (circularRim r δ).scale=r ∧ depth (circularRim r δ).height (circularRim r δ).scale=δ := by
  let B := sphereRadius r δ
  have b : 0<B := sqrt_pos.mpr (add_pos (sq_pos_of_pos rp) (sq_pos_of_pos dp))
  have norm : B^2=r^2+δ^2 := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have I : δ/B∈Ioo (0:ℝ) 1 := circular_rim_height rp dp
  change exp (log B)*sqrt (ang (δ/B))=r ∧ exp (log B)*(δ/B)=δ
  rw [exp_log b]; constructor
  · apply (sq_eq_sq₀ (mul_nonneg b.le (sqrt_nonneg _)) rp.le).mp
    rw [mul_pow,sq_sqrt (ang_pos I).le]
    unfold ang; field_simp [b.ne']; nlinarith only [norm]
  · field_simp [b.ne']

theorem cutoff_modulus_positive {r R δ : ℝ} (r0 : 0<r) (sep : r<R) : 0<cutoffWidth r R δ := by
  have sm : sphereRadius r δ<sphereRadius R δ := by
    apply sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)); nlinarith only [sq_lt_sq₀ r0.le (r0.trans sep).le |>.mpr sep]
  exact half_pos (sub_pos.mpr (strictMonoOn_log (sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) (sq_nonneg _)))
      (sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (r0.trans sep)) (sq_nonneg _))) sm))

theorem boundary_modulus_positive {r R : ℝ} (rp : 0<r) (sep : r<R) : 0<boundaryWidth r R :=
  half_pos (sub_pos.mpr (strictMonoOn_log rp (rp.trans sep) sep))

theorem true_counter_excess {r δ : ℝ} (rp : 0<r) (dp : 0<δ) :
    1/(circularRim r δ).height-r/δ=δ/(sphereRadius r δ+r) := by
  let b := sphereRadius r δ
  have bp : 0<b := sqrt_pos.mpr (add_pos (sq_pos_of_pos rp) (sq_pos_of_pos dp))
  have h : b^2=r^2+δ^2 := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change 1/(δ/b)-r/δ=δ/(b+r)
  field_simp [dp.ne',bp.ne',(add_pos bp rp).ne']; linarith only [h]

theorem radius_cont (r : ℝ) : Continuous (sphereRadius r) := (continuous_const.add (continuous_id.pow 2)).sqrt
theorem radius_at_rim {r : ℝ} (rp : 0<r) : sphereRadius r 0=r := by simp [sphereRadius,sqrt_sq rp.le]

theorem cutoff_width_tends {r R : ℝ} (rp : 0<r) (sep : r<R) :
    Tendsto (cutoffWidth r R) (𝓝[>] 0) (𝓝 (boundaryWidth r R)) := by
  have C (z : ℝ) (h : 0<z) : ContinuousAt (fun δ=>log (sphereRadius z δ)) 0 :=
    ((radius_cont z).continuousAt.log (by rw [radius_at_rim h]; exact h.ne'))
  have H := ((C R (rp.trans sep)).sub (C r rp)).div_const 2
  have F := H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  change Tendsto (fun δ=>(log (sphereRadius R δ)-log (sphereRadius r δ))/2) (𝓝[>] 0) (𝓝 ((log R-log r)/2))
  simpa only [Pi.sub_apply,radius_at_rim rp,radius_at_rim (rp.trans sep)] using F

theorem counter_excess_tends {r : ℝ} (rp : 0<r) :
    Tendsto (fun δ=>1/(circularRim r δ).height-r/δ) (𝓝[>] 0) (𝓝 0) := by
  have C : ContinuousAt (fun δ=>δ/(sphereRadius r δ+r)) 0 :=
    continuousAt_id.div ((radius_cont r).continuousAt.add continuousAt_const) (by
      change sphereRadius r 0+r≠0; rw [radius_at_rim rp]; linarith)
  have H := C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [zero_div] at H
  apply H.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
  exact (true_counter_excess rp D).symm

theorem fixed_round_cut_minimum {r R area : ℝ} (rp : 0<r) (sep : r<R) (raw : ℝ→ℝ)
    (geom : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃S : CoareaAssembly (circularRim r δ) (circularRim R δ),S.area=raw δ)
    (finite : Tendsto (fun δ=>raw δ/(2*π)-(r+R)/δ) (𝓝[>] 0) (𝓝 area)) :
    2*optimizedHalf (boundaryWidth r R)≤area := by
  have wp := boundary_modulus_positive rp sep
  have CO : ContinuousOn optimizedHalf (Ioi (0:ℝ)) := optimizer_concave.continuousOn isOpen_Ioi
  have v := (CO.continuousAt (isOpen_Ioi.mem_nhds wp)).tendsto.comp (cutoff_width_tends rp sep)
  have lower := ((v.const_mul 2).add (counter_excess_tends rp)).add (counter_excess_tends (rp.trans sep))
  simp only [add_zero] at lower
  apply le_of_tendsto_of_tendsto lower finite
  filter_upwards [geom,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ G d
  obtain ⟨S,e⟩ := G
  have H := coarea_assembly_bound (circular_rim_height rp d) (circular_rim_height (rp.trans sep) d)
    (cutoff_modulus_positive rp sep) (show (circularRim R δ).scale-(circularRim r δ).scale=2*cutoffWidth r R δ by unfold cutoffWidth; ring) S
  rw [e] at H; dsimp only [Function.comp_apply]; rw [add_div]; linarith

#print axioms actual_circular_rim
#print axioms fixed_round_cut_minimum
end AdS4CFT3.AnnularRT

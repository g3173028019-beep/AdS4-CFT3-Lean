import AdS4CFT3.BulkBallCartesianFirstLaw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# A genuine moving-domain chart for the disk canonical energy

An affine dilation by R and planar translation sends the unit upper
half-ball exactly to the upper half-ball over the physical disk. Its
Jacobian is R³, including for points near the equatorial UV edge. The
last lemma differentiates integrals on this fixed chart under ordinary
joint continuity of the parameter derivative, using a compact uniform
majorant instead of assuming a Reynolds transport equation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Pointwise
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def center (a b : ℝ) : Three := ![a,b,0]
def put (a b R : ℝ) (p : Three) := center a b+R • p

theorem shift_domain (a b R : ℝ) :
    (fun p:Three=>center a b+p) ⁻¹' capRegion a b R=capRegion 0 0 R := by
  ext p
  have p0 : Matrix.vecHead p=p 0 := rfl
  have p1 : Matrix.vecHead (Matrix.vecTail p)=p 1 := rfl
  have p2 : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail p))=p 2 := rfl
  simp [capRegion,center,Set.preimage,p0,p1,p2]

theorem scaling_domain {R : ℝ} (rp : 0<R) : R • capRegion 0 0 1=capRegion 0 0 R := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ rp.ne']
  change (0<R⁻¹*p 2 ∧ ((R⁻¹*p 0)-0)^2+((R⁻¹*p 1)-0)^2+(R⁻¹*p 2)^2<(1:ℝ)^2) ↔
    0<p 2 ∧ (p 0-0)^2+(p 1-0)^2+(p 2)^2<R^2
  simp only [sub_zero,one_pow,mul_pos_iff_of_pos_left (inv_pos.mpr rp),mul_pow,←mul_add,inv_pow]
  rw [←div_eq_inv_mul,div_lt_one (sq_pos_of_pos rp)]

theorem affine_volume {R : ℝ} (rp : 0<R) (a b : ℝ) (f : Three→ℝ) :
    (∫p in capRegion a b R,f p)=R^3*∫u in capRegion 0 0 1,f (put a b R u) := by
  have S:=Measure.setIntegral_comp_smul_of_pos (volume : Measure Three)
    (fun p:Three=>f (center a b+p)) (capRegion 0 0 1) rp
  have rank : Module.finrank ℝ Three=3 := by simp [Three]
  rw [rank,scaling_domain rp,smul_eq_mul] at S
  have T:=(measurePreserving_add_left (volume : Measure Three) (center a b)).setIntegral_preimage_emb
    (Homeomorph.addLeft (center a b)).toMeasurableEquiv.measurableEmbedding f (capRegion a b R)
  rw [shift_domain] at T
  change (∫u in capRegion 0 0 1,f (put a b R u))=(R^3)⁻¹*(∫p in capRegion 0 0 R,f (center a b+p)) at S
  rw [S,T]; field_simp [rp.ne']

def enclosing : Set Three := Icc (fun _=>-1) (fun _=>1)
theorem unit_enclosed : capRegion 0 0 1⊆enclosing := by
  intro p hp
  have h:=hp.2
  simp only [sub_zero,one_pow] at h
  have b (i:Fin 3) : -(1:ℝ)<p i ∧ p i<1 := by
    apply abs_lt_of_sq_lt_sq' _ (by norm_num)
    fin_cases i
    · change (p 0)^2 < (1:ℝ)^2; nlinarith only [h,sq_nonneg (p 1),sq_nonneg (p 2)]
    · change (p 1)^2 < (1:ℝ)^2; nlinarith only [h,sq_nonneg (p 0),sq_nonneg (p 2)]
    · change (p 2)^2 < (1:ℝ)^2; nlinarith only [h,sq_nonneg (p 0),sq_nonneg (p 1)]
  exact ⟨fun i=>(b i).1.le,fun i=>(b i).2.le⟩

theorem unit_meas_finite : volume (capRegion 0 0 1)<⊤ :=
  lt_of_le_of_lt (measure_mono unit_enclosed) (show IsCompact enclosing from isCompact_Icc).measure_lt_top

theorem unit_derivative (f g : ℝ→Three→ℝ) (t : ℝ) (C : Continuous f.uncurry)
    (V : Continuous g.uncurry) (D : ∀s p,HasDerivAt (fun r=>f r p) (g s p) s) :
    HasDerivAt (fun s=>∫p in capRegion 0 0 1,f s p) (∫p in capRegion 0 0 1,g t p) t := by
  let J:=Icc (t-1) (t+1)
  let K:=capRegion 0 0 1
  have hJ : J∈𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have comp : IsCompact (J ×ˢ enclosing) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,bd⟩:=comp.exists_bound_of_continuousOn V.continuousOn
  have F : IntegrableOn (f t) K := ((C.uncurry_left t).continuousOn.integrableOn_compact
    (show IsCompact enclosing from isCompact_Icc)).mono_set unit_enclosed
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict K) (F:=f) (F':=g)
    (bound:=fun _=>M) hJ (Eventually.of_forall (fun s=>(C.uncurry_left s).aestronglyMeasurable)) F
    (V.uncurry_left t).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (capRegion_meas 0 0 1)] with p hp s hs using bd (s,p) ⟨hs,unit_enclosed hp⟩)
    (integrableOn_const unit_meas_finite.ne)
    (ae_of_all _ (fun p s _=>D s p))).2

#print axioms affine_volume
#print axioms unit_derivative
end AdS4CFT3.ScalarPacket.Shape

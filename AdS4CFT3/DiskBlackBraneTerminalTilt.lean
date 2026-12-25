import AdS4CFT3.DiskBlackBraneDepthCap

/-!
# Terminal slope separation of the actual dimensional disks

Comparing at the smaller turning depth, rather than at a common
angular parameter, the inner disk's cylindrical slope goes to
negative infinity while the outer disk has finite continuous slope.
Thus the terminal ordering needed by the displaced-disk comparison
is a derived fact, not an extra regularity or convexity premise.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def transverseSlope (M R z : ℝ) := slopeAtDepth (M*R^3) (z/R)

theorem capDepth_positive {M R : ℝ} (hR : 0<R) : 0<capDepth M R := by
  rw [capDepth_eq_ray]; exact rayLength_pos hR _

theorem fixedDepth_dimension_derivative {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    HasDerivAt (transverseExtent M R) (transverseSlope M R z) z := by
  have H : z/R∈Ioo (0:ℝ) (diskHeight (M*R^3) 1) := ⟨div_pos hz.1 hR,(div_lt_iff₀ hR).mpr (by simpa [capDepth,mul_comm R] using hz.2)⟩
  have A := (radiusAtDepth_d (mul_nonneg hM (pow_nonneg hR.le 3)) H).comp z ((hasDerivAt_id' z).div_const R)
  apply (A.const_mul R).congr_deriv
  unfold transverseSlope; field_simp [hR.ne']

theorem transverseSlope_contAt {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    ContinuousAt (transverseSlope M R) z := by
  have H : z/R∈Ioo (0:ℝ) (diskHeight (M*R^3) 1) := ⟨div_pos hz.1 hR,(div_lt_iff₀ hR).mpr (by simpa [capDepth,mul_comm R] using hz.2)⟩
  have J : ContinuousAt (fun x:ℝ=>x/R) z := continuousAt_id.div_const R
  exact (slopeAtDepth_contAt (mul_nonneg hM (pow_nonneg hR.le 3)) H).comp (x:=z) J

theorem transverseSlope_terminal {M R : ℝ} (hM : 0≤M) (hR : 0<R) :
    Tendsto (transverseSlope M R) (𝓝[<] (capDepth M R)) atBot := by
  apply (slopeAtDepth_tip_limit (mul_nonneg hM (pow_nonneg hR.le 3))).comp
  apply tendsto_nhdsWithin_iff.mpr; constructor
  · have T := (continuousAt_id.div_const R).tendsto (x:=capDepth M R)
    have q : capDepth M R/R=diskHeight (M*R^3) 1 := by unfold capDepth; field_simp [hR.ne']
    rw [←q]; exact T.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change z/R<diskHeight (M*R^3) 1
    exact (div_lt_iff₀ hR).mpr ((show z<capDepth M R from hz).trans_eq (mul_comm R _))

theorem actual_terminal_tilt_order {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    ∀ᶠ z in 𝓝[<] (capDepth M r), transverseSlope M r z<transverseSlope M R z := by
  have I : capDepth M r∈Ioo (0:ℝ) (capDepth M R) := ⟨capDepth_positive hr,capDepth_strict hM hr rR⟩
  let S := transverseSlope M R (capDepth M r)
  have C := (transverseSlope_contAt hM (hr.trans rR) I).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (capDepth M r)))
  have L := (transverseSlope_terminal hM hr).eventually (eventually_lt_atBot (S-1))
  have B := C.eventually_const_lt (show S-1<S by linarith)
  filter_upwards [L,B] with z l b; exact l.trans b

#print axioms actual_terminal_tilt_order
end AdS4CFT3.DiskThermal.BlackBrane

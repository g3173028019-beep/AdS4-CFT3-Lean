import AdS4CFT3.HydroElectricRNShearUVNoEuclideanNodes
import AdS4CFT3.HydroElectricRNShearUVClassicalMinimum
/-!
# Transferring the horizon-selected physical shear into Schwarzschild z

The oriented Schwarzschild flux equals minus the outward areal flux.
At a positive Euclidean k with k>3−a, filling the endpoint by zero is
justified for the field, its slope, its flux, and its flux derivative.
The coordinate transfer supplies the exact RN momentum and source
equations used by the optimal variational calibration.
-/
noncomputable section
set_option maxHeartbeats 390000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def cap (F:ℝ→ℝ) (z:ℝ):ℝ:=if z=1 then 0 else F (1/z)
theorem cap_at (F:ℝ→ℝ) : cap F 1=0:=by simp [cap]
theorem inside_cap {z:ℝ} (hz:z<1) (F:ℝ→ℝ):cap F z=F (1/z):=if_neg hz.ne
theorem inverse_domain {z:ℝ} (zp:0<z) (hz:z<1):1<1/z:=(lt_div_iff₀ zp).mpr (by simpa only [one_mul] using hz)
theorem inverse_jet {z:ℝ} (zp:0<z):HasDerivAt (fun x:ℝ=>1/x) (-1/z^2) z:=by
  apply ((hasDerivAt_const z (1:ℝ)).fun_div (hasDerivAt_id' z) zp.ne').congr_deriv;ring

theorem inverse_horizon:Tendsto (fun z:ℝ=>1/z) (𝓝[<]1) (𝓝[>]1):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have C:ContinuousAt (fun z:ℝ=>1/z) 1:=(inverse_jet zero_lt_one).continuousAt
    simpa only [div_one] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with z h using inverse_domain h.1 h.2

theorem cap_continuous {δ:ℝ} (dp:0<δ) {F:ℝ→ℝ} (co:ContinuousOn F (Ioi 1))
    (zero:Tendsto F (𝓝[>](1:ℝ)) (𝓝 0)):ContinuousOn (cap F) (Icc δ 1):=by
  intro z h;rcases h.2.lt_or_eq with hz|rfl
  · have zp:=dp.trans_le h.1
    have c:ContinuousAt (fun x=>F (1/x)) z:=(co.continuousAt (Ioi_mem_nhds (inverse_domain zp hz))).comp (inverse_jet zp).continuousAt
    apply (c.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hz] with x hx using inside_cap hx F
  · have a:ContinuousWithinAt (cap F) (Iio 1) 1:=by
      change Tendsto _ _ (𝓝 (cap F 1));rw [cap_at]
      apply (zero.comp inverse_horizon).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx using (inside_cap hx F).symm
    exact (continuousWithinAt_Iio_iff_Iic.mp a).mono (fun _ hx=>hx.2)

def compactField {a:ℝ} (hot:a<3) (k:ℝ):ℝ→ℝ:=cap (wave hot k)
def compactD {a:ℝ} (hot:a<3) (k:ℝ):ℝ→ℝ:=cap (fun r=> -r^2*waveD hot k r)
def compactP {a:ℝ} (hot:a<3) (k:ℝ):ℝ→ℝ:=cap (fun r=> -waveP hot k r)
def compactQ {a:ℝ} (hot:a<3) (k:ℝ):ℝ→ℝ:=cap (fun r=>r^2*wavePD hot k r)

theorem compact_continuity {a k δ:ℝ} (hot:a<3) (high:3-a<k) (dp:0<δ):
    ContinuousOn (compactField hot k) (Icc δ 1) ∧ ContinuousOn (compactD hot k) (Icc δ 1) ∧
    ContinuousOn (compactP hot k) (Icc δ 1) ∧ ContinuousOn (compactQ hot k) (Icc δ 1):=by
  have kp:0<k:=(sub_pos.mpr hot).trans high
  have w:ContinuousOn (wave hot k) (Ioi 1):=fun _ h=>(real_radial_system hot kp h).1.continuousAt.continuousWithinAt
  have p:ContinuousOn (waveP hot k) (Ioi 1):=fun _ h=>(real_radial_system hot kp h).2.continuousAt.continuousWithinAt
  have s:ContinuousOn (speed a) (Ioi 1):=fun _ h=>(speed_jet (zero_lt_one.trans h) a).continuousAt.continuousWithinAt
  have X:ContinuousOn (fun r:ℝ=>r^2) (Ioi 1):=continuousOn_id.pow 2
  have d:ContinuousOn (waveD hot k) (Ioi 1):=p.div (X.mul s)
    (fun r h=>mul_ne_zero (pow_ne_zero 2 (zero_lt_one.trans (show 1<r from h)).ne') (speed_positive hot h).ne')
  have q:ContinuousOn (wavePD hot k) (Ioi 1):=((continuousOn_const.mul X).mul w).div s (fun _ h=>(speed_positive hot h).ne')
  have L:=strongly_regular_horizon hot high
  have R:Tendsto (fun r:ℝ=>r) (𝓝[>]1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨cap_continuous dp w L.1,cap_continuous dp (X.neg.mul d) ?_,cap_continuous dp p.neg ?_,
    cap_continuous dp (X.mul q) ?_⟩
  · simpa only [mul_zero] using (R.pow 2).neg.mul L.2.2.1
  · simpa only [neg_zero] using L.2.1.neg
  · simpa only [mul_zero] using (R.pow 2).mul L.2.2.2

theorem compact_system {a k z:ℝ} (hot:a<3) (kp:0<k) (zp:0<z) (hz:z<1):
    HasDerivAt (compactField hot k) (compactD hot k z) z ∧
    HasDerivAt (compactP hot k) (compactQ hot k z) z ∧
    compactP hot k z=Tensor.black a z*compactD hot k z/z^2 ∧
    compactQ hot k z=k^2*compactField hot k z/(Tensor.black a z*z^2):=by
  have hr:=inverse_domain zp hz;obtain ⟨W,P⟩:=real_radial_system hot kp hr
  have near (F:ℝ→ℝ):cap F=ᶠ[𝓝 z]fun x=>F (1/x):=by
    filter_upwards [Iio_mem_nhds hz] with x hx using inside_cap hx F
  have f:=Tensor.black_positive hot ⟨zp.le,hz⟩
  have geom: speed a (1/z)=(1/z)^2*Tensor.black a z:=by simpa only [one_div_one_div] using (speed_geometry (one_div_pos.mpr zp) a).1
  refine ⟨?_,?_,?_,?_⟩
  · apply ((W.comp z (inverse_jet zp)).congr_of_eventuallyEq (near _)).congr_deriv
    unfold compactD;rw [inside_cap hz];ring
  · apply ((P.neg.comp z (inverse_jet zp)).congr_of_eventuallyEq (near _)).congr_deriv
    unfold compactQ;rw [inside_cap hz];ring
  · unfold compactP compactD;rw [inside_cap hz,inside_cap hz];unfold waveD
    rw [geom];field_simp [zp.ne',f.ne'] <;>ring
  · unfold compactQ compactField;rw [inside_cap hz,inside_cap hz];unfold wavePD
    rw [geom];field_simp [zp.ne',f.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

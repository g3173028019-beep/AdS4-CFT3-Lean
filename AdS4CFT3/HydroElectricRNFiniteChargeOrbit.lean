import AdS4CFT3.HydroElectricRNChargeReservoirSelection
import AdS4CFT3.HydroElectricRNChargeSlabInverse

/-!
# A nonlinear charged RN profile throughout a finite drift-coordinate front

The unique finite-flux drift is not obtained by inserting two prescribed
horizon values into a formal jump. The bounded solution is constructed
by contraction, shown to stay on the physical branch everywhere, and
differentiated back into the original horizon charge at every point.
Reservoir data are values of the drive; they never prescribe the
interior charge or its derivative.
-/
noncomputable section
set_option maxHeartbeats 470000
set_option backward.isDefEq.respectTransparency false
open Real Set Filter BoundedContinuousFunction
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

structure NonlinearDrift (drive q : ℝ→ℝ) (lo hi L R : ℝ) : Prop where
  range : ∀z,q z∈Icc lo hi
  left : Tendsto q atBot (𝓝 L)
  right : Tendsto q atTop (𝓝 R)
  ode : ∀z,HasDerivAt q ((normalizedNumber (q z)-drive z)/mobilitySlope (q z)) z

theorem finite_charge_drift {M lo hi L R:ℝ} (lp:0<lo) (lh:lo≤hi) (hm:hi<M) (hot:M^2<3)
    (drive:Trace) (bounds:∀z,drive z∈Icc (normalizedNumber lo) (normalizedNumber hi))
    (hL:L∈Icc lo hi) (hR:R∈Icc lo hi) (left:Tendsto drive atBot (𝓝 (normalizedNumber L)))
    (right:Tendsto drive atTop (𝓝 (normalizedNumber R))) :
    ∃q:ℝ→ℝ,NonlinearDrift drive q lo hi L R := by
  have mp:0≤M := lp.le.trans (lh.trans hm.le)
  have sl:Icc lo hi⊆Icc 0 M := Icc_subset_Icc lp.le hm.le
  have loS:lo∈Icc 0 M := ⟨lp.le,lh.trans hm.le⟩;have hiS:hi∈Icc 0 M := ⟨lp.le.trans lh,hm.le⟩
  let V:=mobilityCoordinate
  have inc:=mobility_strict hot;have v0:V 0=0 := mobility_zero
  have vpos:0<V lo := v0 ▸ inc (show 0∈Icc 0 M from ⟨le_rfl,mp⟩) loS lp
  have vmax:V hi<V M := inc hiS ⟨mp,le_rfl⟩ hm
  have ordered:V lo≤V hi := inc.monotoneOn loS hiS lh
  obtain ⟨G,lip,agree⟩:=correction_extension mp hot
  let k:ℝ≥0:=1/2;have small:k<1 := by norm_num [k]
  let f:=boundedCharge G small lip drive
  have mid {y:ℝ} (hy:y∈Icc (V lo) (V hi)):y∈Ioo 0 (V M) := ⟨vpos.trans_le hy.1,hy.2.trans_lt vmax⟩
  have invers {y:ℝ} (hy:y∈Icc (V lo) (V hi)):chargeInverse M y∈Icc lo hi := by
    obtain ⟨mem,E⟩:=charge_inverse_spec mp (Ioo_subset_Icc_self (mid hy))
    exact ⟨(inc.le_iff_le loS mem).mp (by rw [E];exact hy.1),(inc.le_iff_le mem hiS).mp (by rw [E];exact hy.2)⟩
  have hG {y:ℝ} (hy:y∈Icc (V lo) (V hi)) : G y=correction (chargeInverse M y) := by
    obtain ⟨mem,E⟩:=charge_inverse_spec mp (Ioo_subset_Icc_self (mid hy));rw [←agree _ mem,E]
  have slab (z y:ℝ) (hy:y∈Icc (V lo) (V hi)):G y+drive z∈Icc (V lo) (V hi) := by
    let q:=chargeInverse M y;have qq:q∈Icc lo hi := invers hy
    have a:=half_contraction_secant lp.le qq.1 (hot_slab hot (sl qq))
    have c:=half_contraction_secant (sl qq).1 qq.2 (hot_slab hot hiS)
    rw [hG hy];change V lo≤correction q+drive z ∧ correction q+drive z≤V hi
    have e:V lo=correction lo+normalizedNumber lo := by unfold V correction;ring
    have e':V hi=correction hi+normalizedNumber hi := by unfold V correction;ring
    rw [e,e'];exact ⟨add_le_add (sub_nonneg.mp a.1) (bounds z).1,add_le_add (sub_nonneg.mp c.1) (bounds z).2⟩
  have ms:∀z,f z∈Icc (V lo) (V hi) := fixed_inside_slab small lip drive ordered slab
  have equilibr {s:ℝ} (h:s∈Icc lo hi):G (V s)+normalizedNumber s=V s := by rw [agree _ (sl h)];unfold V correction;ring
  have fL:Tendsto f atBot (𝓝 (V L)) := fixed_end small lip drive left (equilibr hL) (fun t=>tendsto_atBot_add_const_right atBot t tendsto_id)
  have fR:Tendsto f atTop (𝓝 (V R)) := fixed_end small lip drive right (equilibr hR) (fun t=>tendsto_atTop_add_const_right atTop t tendsto_id)
  have interior {s:ℝ} (h:s∈Icc lo hi):V s∈Ioo 0 (V M) := mid ⟨inc.monotoneOn loS (sl h) h.1,inc.monotoneOn (sl h) hiS h.2⟩
  let q:=chargeInverse M ∘ f
  have d:= (boundedCharge_equation small lip drive).1
  refine ⟨q,fun z=>invers (ms z),?_,?_,?_⟩
  · have E:chargeInverse M (V L)=L := inverse_at_charge hot (sl hL)
    exact E ▸ (inverse_mobility_derivative mp hot (interior hL)).continuousAt.tendsto.comp fL
  · have E:chargeInverse M (V R)=R := inverse_at_charge hot (sl hR)
    exact E ▸ (inverse_mobility_derivative mp hot (interior hR)).continuousAt.tendsto.comp fR
  · intro z;apply ((inverse_mobility_derivative mp hot (mid (ms z))).comp z (d z)).congr_deriv
    have e:= (charge_inverse_spec mp (Ioo_subset_Icc_self (mid (ms z)))).2
    change (mobilitySlope (q z))⁻¹*(f z-G (f z)-drive z)=_
    rw [hG (ms z)];change (mobilitySlope (q z))⁻¹*(f z-(mobilityCoordinate (q z)-normalizedNumber (q z))-drive z)=_
    rw [show mobilityCoordinate (q z)=f z from e];ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

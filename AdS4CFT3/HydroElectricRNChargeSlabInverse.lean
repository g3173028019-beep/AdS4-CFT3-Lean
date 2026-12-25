import AdS4CFT3.HydroElectricRNPhysicalChargeSlab

/-!
# Smooth inverse charge readout inside the physical RN slab

A merely set-theoretic inverse of the constitutive coordinate would
not allow the physical charge to be differentiated. On a compact
hot interval its strictly positive bulk Jacobian has a uniform floor.
This supplies a Lipschitz inverse and then an actual inverse derivative
at every interior point, without differentiating a choice function
outside its physical range.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Filter Set
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem mobility_floor {M:ℝ} (mp:0≤M) (hot:M^2<3) :
    ∃δ>0,∀a∈Icc 0 M,∀b∈Icc 0 M,a≤b → δ*(b-a)≤mobilityCoordinate b-mobilityCoordinate a := by
  obtain ⟨q,hq,mn⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr mp) continuous_mobility_slope.continuousOn
  refine ⟨mobilitySlope q,(constitutive_slope (hot_slab hot hq)).1,?_⟩
  apply (convex_Icc (0:ℝ) M).mul_sub_le_image_sub_of_le_deriv
    (fun z _=>(mobility_derivative z).continuousAt.continuousWithinAt)
    (fun z _=>(mobility_derivative z).differentiableAt.differentiableWithinAt)
  intro z hz;rw [(mobility_derivative z).deriv];exact mn (interior_subset hz)

theorem charge_inverse_lipschitz {M:ℝ} (mp:0≤M) (hot:M^2<3) :
    ∃k:ℝ≥0,LipschitzOnWith k (chargeInverse M) (Icc 0 (mobilityCoordinate M)) := by
  obtain ⟨δ,dp,bound⟩:=mobility_floor mp hot
  let k:ℝ≥0:=⟨δ⁻¹,inv_nonneg.mpr dp.le⟩
  have one {s t:ℝ} (hs:s∈Icc 0 (mobilityCoordinate M)) (ht:t∈Icc 0 (mobilityCoordinate M)) (st:s≤t) :
      dist (chargeInverse M s) (chargeInverse M t)≤(k:ℝ)*dist s t := by
    obtain ⟨a,A⟩:=charge_inverse_spec mp hs;obtain ⟨b,B⟩:=charge_inverse_spec mp ht
    have ab:chargeInverse M s≤chargeInverse M t := ((mobility_strict hot).le_iff_le a b).mp (by rw [A,B];exact st)
    have E:=bound _ a _ b ab;rw [A,B] at E
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ab),abs_of_nonpos (sub_nonpos.mpr st),neg_sub,neg_sub]
    change _≤δ⁻¹*(t-s);rw [←div_eq_inv_mul];exact (le_div_iff₀ dp).mpr (by simpa only [mul_comm] using E)
  refine ⟨k,LipschitzOnWith.of_dist_le_mul ?_⟩;intro s hs t ht;rcases le_total s t with st|ts
  · exact one hs ht st
  · rw [dist_comm (chargeInverse M s),dist_comm s];exact one ht hs ts

theorem inverse_mobility_derivative {M y:ℝ} (mp:0≤M) (hot:M^2<3) (hy:y∈Ioo 0 (mobilityCoordinate M)) :
    HasDerivAt (chargeInverse M) (mobilitySlope (chargeInverse M y))⁻¹ y := by
  have m:=Icc_mem_nhds hy.1 hy.2
  obtain ⟨k,L⟩:=charge_inverse_lipschitz mp hot
  obtain ⟨q,_⟩:=charge_inverse_spec mp (Ioo_subset_Icc_self hy)
  apply HasDerivAt.of_local_left_inverse ((L.continuousOn _ (Ioo_subset_Icc_self hy)).continuousAt m)
    (mobility_derivative _) (constitutive_slope (hot_slab hot q)).1.ne'
  filter_upwards [m] with t ht;exact (charge_inverse_spec mp ht).2

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

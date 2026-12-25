import AdS4CFT3.HydroElectricRNChargeMobilityCoordinate
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The true subextremal constitutive graph has a global contraction extension

This extension is only an existence tool on the Banach space of
bounded functions. Agreement of the fixed profile with an RN state
is proved using an invariant interval on which the extension equals
the original composition law.
-/
noncomputable section
set_option maxHeartbeats 430000
open Real Set Filter
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

@[simp] theorem mobility_zero : mobilityCoordinate 0=0 := by simp [mobilityCoordinate,lengthOf]
@[simp] theorem number_zero : normalizedNumber 0=0 := by simp [normalizedNumber]
@[simp] theorem correction_zero : correction 0=0 := by simp [correction]

theorem hot_slab {M q:ℝ} (hot:M^2<3) (h:q∈Icc 0 M) : q^2<3 :=
  (sq_le_sq' (by linarith only [h.1,h.2]) h.2).trans_lt hot

theorem mobility_strict {M:ℝ} (hot:M^2<3) : StrictMonoOn mobilityCoordinate (Icc 0 M) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun q _=>(mobility_derivative q).continuousAt.continuousWithinAt)
  intro q h;rw [(mobility_derivative q).deriv];exact (constitutive_slope (hot_slab hot (interior_subset h))).1

theorem number_strict {M:ℝ} (hot:M^2<3) : StrictMonoOn normalizedNumber (Icc 0 M) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun q _=>(normalized_deriv q).continuousAt.continuousWithinAt)
  intro q h;rw [(normalized_deriv q).deriv];have p:=sub_pos.mpr (hot_slab hot (interior_subset h))
  unfold numberSlope;positivity

def chargeInverse (M y : ℝ) := by
  classical
  exact if h:∃q∈Icc 0 M,mobilityCoordinate q=y then Classical.choose h else 0

theorem charge_inverse_spec {M y:ℝ} (mp:0≤M) (hy:y∈Icc 0 (mobilityCoordinate M)) :
    chargeInverse M y∈Icc 0 M ∧ mobilityCoordinate (chargeInverse M y)=y := by
  have cont:Continuous mobilityCoordinate := continuous_iff_continuousAt.mpr (fun _=>(mobility_derivative _).continuousAt)
  have member:y∈Icc (mobilityCoordinate 0) (mobilityCoordinate M) := by simpa using hy
  obtain ⟨q,hq,eq⟩:=intermediate_value_Icc mp cont.continuousOn member
  have has:∃q∈Icc 0 M,mobilityCoordinate q=y := ⟨q,hq,eq⟩
  unfold chargeInverse;rw [dif_pos has];exact Classical.choose_spec has

theorem charge_mapped {M q:ℝ} (hot:M^2<3) (hq:q∈Icc 0 M) :
    mobilityCoordinate q∈Icc 0 (mobilityCoordinate M) := by
  have mp:0≤M := hq.1.trans hq.2
  have inc:MonotoneOn mobilityCoordinate (Icc 0 M) := (mobility_strict hot).monotoneOn
  refine ⟨?_,inc hq ⟨mp,le_rfl⟩ hq.2⟩;simpa using inc (show 0∈Icc 0 M from ⟨le_rfl,mp⟩) hq hq.1

theorem inverse_at_charge {M q:ℝ} (hot:M^2<3) (hq:q∈Icc 0 M) : chargeInverse M (mobilityCoordinate q)=q := by
  obtain ⟨h,e⟩:=charge_inverse_spec (hq.1.trans hq.2) (charge_mapped hot hq)
  exact (mobility_strict hot).injOn h hq e

theorem physical_correction_order {M s t:ℝ} (hot:M^2<3) (mp:0≤M)
    (hs:s∈Icc 0 (mobilityCoordinate M)) (ht:t∈Icc 0 (mobilityCoordinate M)) (st:s≤t) :
    0≤correction (chargeInverse M t)-correction (chargeInverse M s) ∧
    correction (chargeInverse M t)-correction (chargeInverse M s)≤(t-s)/2 := by
  obtain ⟨a,A⟩:=charge_inverse_spec mp hs;obtain ⟨b,B⟩:=charge_inverse_spec mp ht
  have ab:chargeInverse M s≤chargeInverse M t := ((mobility_strict hot).le_iff_le a b).mp (by rw [A,B];exact st)
  have E:=half_contraction_secant a.1 ab (hot_slab hot b);rw [A,B] at E;exact E

theorem correction_extension {M:ℝ} (mp:0≤M) (hot:M^2<3) : ∃G:ℝ→ℝ,
    LipschitzWith (1/2:ℝ≥0) G ∧ ∀q∈Icc 0 M,G (mobilityCoordinate q)=correction q := by
  let H:=fun s:ℝ=>correction (chargeInverse M s)
  have one {s t:ℝ} (hs:s∈Icc 0 (mobilityCoordinate M)) (ht:t∈Icc 0 (mobilityCoordinate M)) (st:s≤t) :
      dist (H s) (H t)≤((1/2:ℝ≥0):ℝ)*dist s t := by
    obtain ⟨u,v⟩:=physical_correction_order hot mp hs ht st
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp u)),abs_of_nonpos (sub_nonpos.mpr st)]
    norm_num;linarith only [v]
  have lip:LipschitzOnWith (1/2:ℝ≥0) H (Icc 0 (mobilityCoordinate M)) := by
    apply LipschitzOnWith.of_dist_le_mul;intro s hs t ht;rcases le_total s t with st|ts
    · exact one hs ht st
    · rw [dist_comm (H s),dist_comm s];exact one ht hs ts
  obtain ⟨G,lip,eq⟩:=lip.extend_real
  refine ⟨G,lip,?_⟩;intro q h;rw [←eq (charge_mapped hot h)];unfold H;rw [inverse_at_charge hot h]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

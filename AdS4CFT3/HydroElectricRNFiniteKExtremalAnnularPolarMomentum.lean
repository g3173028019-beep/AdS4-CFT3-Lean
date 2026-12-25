import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularPolarShiftLimit
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal

theorem actual_extremal_polar_small_momentum {ι:Type*} {l:Filter ι} {K:ι→ℝ}
    (Kpos:∀i,0<K i) (L:Tendsto K l (𝓝 0)) {s:ℂ} (S:s∈closedPuncturedRight):
    Tendsto (fun i=>(K i:ℂ)*plusPolarTrace (Kpos i) s) l (𝓝 (-12/s^2))∧
    Tendsto (fun i=>minusPolarTrace (Kpos i) s) l (𝓝 ((1+thresholdOpticalGreen s)/s^2)):=by
  have s0:s≠0:=by simpa using S.2
  have D0:-(s^2)≠0:=neg_ne_zero.mpr (pow_ne_zero 2 s0)
  have k:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp L
  have p:=rootP_continuous_ext.continuousAt.tendsto.comp L
  rw [rootP_zero_ext] at p
  have P0:Tendsto (fun i=>(rootP 3 (K i):ℂ)) l (𝓝 12):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp p
  obtain ⟨AP,AM⟩:=actual_extremal_axial_root_limits L S
  obtain ⟨BP,BM,α⟩:=small_K_shift_limits Kpos L
  obtain ⟨DP,DM⟩:=small_K_partner_den_limits Kpos L S
  let dp:=fun i=>annularPartnerDenominator (K i) (rootP 3 (K i)) s
  let dm:=fun i=>annularPartnerDenominator (K i) (rootM 3 (K i)) s
  have nP:∀ᶠ i in l,dp i≠0:=DP.eventually (isOpen_ne.mem_nhds D0)
  have nM:∀ᶠ i in l,dm i≠0:=DM.eventually (isOpen_ne.mem_nhds D0)
  constructor
  · have N:=((k.mul BP).add P0).sub (k.mul AP)
    simp only [zero_mul,zero_add,sub_zero] at N
    have T:=N.div DP D0
    rw [div_neg_eq_neg_div,←neg_div] at T
    apply T.congr'
    filter_upwards [nP] with i I
    have X:=actual_annular_Darboux_identity (Kpos i) (roots (by norm_num:0≤(3:ℝ)) (Kpos i).le).1 S
    change dp i*plusPolarTrace (Kpos i) s=annularPartnerNumerator (K i) (rootP 3 (K i)) s at X
    have k0:(K i:ℂ)≠0:=ofReal_ne_zero.mpr (Kpos i).ne'
    apply (div_eq_iff I).mpr
    unfold annularPartnerNumerator at X
    push_cast at X
    field_simp [k0] at X
    linear_combination (norm:=ring) -X
  · have N:=(BM.add α).sub AM
    simp only [zero_add] at N
    have T:=N.div DM D0
    have eq:((-1:ℂ)-thresholdOpticalGreen s)/(-(s^2))=(1+thresholdOpticalGreen s)/s^2:=by field_simp [s0];ring
    rw [eq] at T
    apply T.congr'
    filter_upwards [nM] with i I
    have X:=actual_annular_Darboux_identity (Kpos i) (roots (by norm_num:0≤(3:ℝ)) (Kpos i).le).2 S
    change dm i*minusPolarTrace (Kpos i) s=annularPartnerNumerator (K i) (rootM 3 (K i)) s at X
    apply (div_eq_iff I).mpr
    unfold annularPartnerNumerator at X
    exact X.symm.trans (mul_comm _ _)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

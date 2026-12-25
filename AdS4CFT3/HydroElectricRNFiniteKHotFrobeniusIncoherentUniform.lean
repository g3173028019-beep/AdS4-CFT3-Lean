import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentDeterminant
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentDomain
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-!
# Negative diffusion contour with algebraically special factor excluded
The continued genuine Robin source/ K² has a quadratic
limit. On disks within Re ell<0 we may divide by the
strictly nonvanishing limiting factor B−ell, producing the
simple affine limit ell+D_inc. The actual polar boundary
value/K remains uniformly nonzero there.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotPhotonHydro

def incoherentQNMCenter (a:ℝ):ℂ:= -(incoherentD a:ℂ)
def incoherentNegativeSet:Set ℂ:={z|z.re<0}
def incoherentAffineSource (a:ℝ) (ha:0≤a) (hot:a<3) (K:ℝ) (ell:ℂ):ℂ:=
  incoherentScaledSource a ha hot K ell/((specialScale a:ℂ)-ell)

lemma incoherent_special_ne_negative {a:ℝ} (ha:0<a) {ell:ℂ} (E:ell.re<0):
    (specialScale a:ℂ)-ell≠0:=by
  intro H
  have L:=congrArg Complex.re H
  simp only [sub_re,ofReal_re,zero_re] at L
  linarith [specialScale_pos ha]

lemma incoherent_disk_negative {a r:ℝ} (r0:r < incoherentD a) {z:ℂ}
    (Z:z∈closedBall (incoherentQNMCenter a) r):z.re<0:=by
  have T:‖z-incoherentQNMCenter a‖≤r:=by simpa only [mem_closedBall,dist_eq_norm] using Z
  have B:=Complex.re_le_norm (z-incoherentQNMCenter a)
  unfold incoherentQNMCenter at T
  simp only [sub_re,incoherentQNMCenter,neg_re,ofReal_re] at B
  linarith

theorem actual_incoherent_affine_locally_uniform {a:ℝ} (ha:0<a) (hot:a<3):
    TendstoLocallyUniformlyOn (incoherentAffineSource a ha.le hot) (fun ell=>ell+(incoherentD a:ℂ))
      (𝓝[>] (0:ℝ)) incoherentNegativeSet:=by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro ell E
  let L:Filter (ℝ × ℂ):=(𝓝[>] 0) ×ˢ 𝓝[incoherentNegativeSet] ell
  have KP:∀ᶠ z:ℝ × ℂ in L,0<z.1:=tendsto_fst.eventually self_mem_nhdsWithin
  have KL:Tendsto (fun z:ℝ × ℂ=>z.1) L (𝓝 0):=tendsto_fst.mono_right nhdsWithin_le_nhds
  have EL:Tendsto (fun z:ℝ × ℂ=>z.2) L (𝓝 ell):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have D:=(actual_continued_incoherent_det_limit ha hot KP KL EL).1
  have B:Tendsto (fun z:ℝ × ℂ=>(specialScale a:ℂ)-z.2) L (𝓝 ((specialScale a:ℂ)-ell)):=
    tendsto_const_nhds.sub EL
  have N:=incoherent_special_ne_negative ha E
  have T:=D.div B N
  rw [mul_div_cancel_left₀ _ N] at T
  have U:Tendsto (fun z:ℝ × ℂ=>incoherentAffineSource a ha.le hot z.1 z.2) L
      (𝓝 (ell+(incoherentD a:ℂ))):=T
  have V:Tendsto (fun z:ℝ × ℂ=>z.2+(incoherentD a:ℂ)) L (𝓝 (ell+(incoherentD a:ℂ))):=
    EL.add tendsto_const_nhds
  exact (V.prodMk_nhds U).mono_right (nhds_le_uniformity _)

theorem actual_incoherent_value_locally_uniform {a:ℝ} (ha:0<a) (hot:a<3):
    TendstoLocallyUniformlyOn (incoherentScaledValue a ha.le hot)
      (fun ell=>opticalIncoherentResidue a*(ell-(specialScale a:ℂ))) (𝓝[>] (0:ℝ)) univ:=by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro ell _
  let L:Filter (ℝ × ℂ):=(𝓝[>] 0) ×ˢ 𝓝[univ] ell
  have KP:∀ᶠ z:ℝ × ℂ in L,0<z.1:=tendsto_fst.eventually self_mem_nhdsWithin
  have KL:Tendsto (fun z:ℝ × ℂ=>z.1) L (𝓝 0):=tendsto_fst.mono_right nhdsWithin_le_nhds
  have EL:Tendsto (fun z:ℝ × ℂ=>z.2) L (𝓝 ell):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have U:=(actual_continued_incoherent_det_limit ha hot KP KL EL).2
  have V:Tendsto (fun z:ℝ × ℂ=>opticalIncoherentResidue a*(z.2-(specialScale a:ℂ))) L
      (𝓝 (opticalIncoherentResidue a*(ell-(specialScale a:ℂ)))):=(EL.sub_const _).const_mul _
  exact (V.prodMk_nhds U).mono_right (nhds_le_uniformity _)

theorem actual_incoherent_affine_uniform_disk {a r:ℝ} (ha:0<a) (hot:a<3) (r0:r < incoherentD a):
    TendstoUniformlyOn (incoherentAffineSource a ha.le hot) (fun ell=>ell+(incoherentD a:ℂ))
      (𝓝[>] (0:ℝ)) (closedBall (incoherentQNMCenter a) r):=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp
    ((actual_incoherent_affine_locally_uniform ha hot).mono (fun _ Z=>incoherent_disk_negative r0 Z))

theorem actual_incoherent_affine_analytic_disk {a r:ℝ} (ha:0<a) (hot:a<3) (r0:r < incoherentD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀ell∈closedBall (incoherentQNMCenter a) r,
      AnalyticAt ℂ (incoherentAffineSource a ha.le hot K) ell:=by
  filter_upwards [photon_physical_disk_eventual ha.le (photon_joint_domain_mem_nhds ha.le hot)
    (incoherentQNMCenter a) r] with K P
  intro ell E
  have A:AnalyticAt ℂ (incoherentRobinSource a K ha.le hot) (ell*(K:ℂ)):=
    (incoherent_robin_analytic ha.le hot (P ell E)).1
  have B:AnalyticAt ℂ (fun z:ℂ=>z*(K:ℂ)) ell:=analyticAt_id.mul analyticAt_const
  have C:AnalyticAt ℂ (incoherentScaledSource a ha.le hot K) ell:=
    (A.comp (f:=fun z:ℂ=>z*(K:ℂ)) B).div_const
  exact C.div (analyticAt_const.sub analyticAt_id) (incoherent_special_ne_negative ha (incoherent_disk_negative r0 E))

lemma incoherent_residue_nonzero {a:ℝ} (ha:0<a) (hot:a<3):opticalIncoherentResidue a≠0:=by
  unfold opticalIncoherentResidue
  apply pow_ne_zero
  intro e
  have H:=congrArg Complex.re e
  simp only [sub_re,one_re,ofReal_re,zero_re] at H
  linarith [(hot_gamma_range ha hot).2]

theorem actual_incoherent_value_nonzero_disk {a r:ℝ} (ha:0<a) (hot:a<3) (r0:r < incoherentD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀ell∈closedBall (incoherentQNMCenter a) r,
      incoherentRobinValue a K ha.le hot (ell*(K:ℂ))≠0:=by
  have L:TendstoUniformlyOn (incoherentScaledValue a ha.le hot)
    (fun ell=>opticalIncoherentResidue a*(ell-(specialScale a:ℂ))) (𝓝[>] (0:ℝ))
      (closedBall (incoherentQNMCenter a) r):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp
      ((actual_incoherent_value_locally_uniform ha hot).mono (subset_univ _))
  let M:=‖opticalIncoherentResidue a‖*specialScale a
  have M0:0<M:=mul_pos (norm_pos_iff.mpr (incoherent_residue_nonzero ha hot)) (specialScale_pos ha)
  rw [Metric.tendstoUniformlyOn_iff] at L
  filter_upwards [L (M/2) (by positivity)] with K E
  intro ell EL Zero
  have B:=E ell EL
  unfold incoherentScaledValue at B
  rw [Zero,zero_div,dist_zero_right,norm_mul] at B
  have X:=Complex.re_le_norm ((specialScale a:ℂ)-ell)
  simp only [sub_re,ofReal_re] at X
  rw [norm_sub_rev] at X
  have G:specialScale a≤‖ell-(specialScale a:ℂ)‖:=by
    linarith [incoherent_disk_negative r0 EL]
  have H:M≤‖opticalIncoherentResidue a‖*‖ell-(specialScale a:ℂ)‖:=
    mul_le_mul_of_nonneg_left G (norm_nonneg _)
  linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

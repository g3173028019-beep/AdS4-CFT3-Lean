import AdS4CFT3.HydroSpectralGlobalRNExperiment
import AdS4CFT3.HydroSpectralGlobalRNEuclideanPositive

/-!
# Hydrodynamic weak limit of the actual mixed retarded spectral measures

The three verified charged hydrodynamic peaks exhaust the full static
budget as momentum tends to zero. Consequently any bounded detector
continuous at the origin measures a point mass at zero, including
signed stress-current entries. The auxiliary thermal unit β=2 merely
identifies the Kubo-weighted measure with Imχ/ω; no limiting microscopic
thermal state is assumed here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem diagonal_weak {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (v : Source)
    {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0))
    {φ : ℝ → ℝ} (meas : AEStronglyMeasurable φ volume) (ct : ContinuousAt φ 0)
    {C : ℝ} (cn : 0≤C) (bd : ∀ω,‖φ ω‖≤C) :
    Tendsto (fun n=>∫ω:ℝ,φ ω*staticSpectrum ha ν v v (q n) ω) atTop
      (𝓝 (φ 0*(Real.pi*covariance a ν v v))) := by
  let f:=boundary ha ν v v; let N:=noise ha ν 2 v v; let B:=reverseNoise ha ν 2 v v
  let h:=v.2*RN.horizonOverlap a
  let b:=RN.soundWeight a*(acousticCharge a ν v)^2
  let c:=Real.sqrt (1/2)
  have bp:0≤b := by unfold b RN.soundWeight; positivity
  have hp:(0:ℝ)<2 := by norm_num
  have cp:0<c := Real.sqrt_pos.mpr (by norm_num)
  have cs:c^2=1/2 := Real.sq_sqrt (by norm_num)
  have G : sameResponse f (measuredResponse ap ha ν v v) := exact_germ ap ha vn v v
  have run:Run 2 h b (RN.diffWidth a) (RN.soundWidth a) c f N B q :=
    ⟨G.rays (diagonal_rays ap ha vn v),hp,bp,RN.diff_width_pos ap,RN.sound_width_pos ap,
      cp,cs,ordinary_measurement ap ha vn hp v v,qp,qz,
      fun n=>noise_nonnegative ap ha hp (qp n).ne' v⟩
  let D:=realized_dispersion ap ha vn hp v v q (fun n=>(qp n).ne')
  have mass : modeMass 2 h b (RN.diffWidth a)=Real.pi*covariance a ν v v := by
    unfold modeMass h b covariance heatWeight; ring
  have K:=G.static qz (mixed_static ap ha vn v v qp qz)
  have L:=D.limiting_budget hp K
  have bud:Tendsto (fun n=>∫ω:ℝ,weigh (Kubo.kernel 2) N (q n) ω) atTop (𝓝 (modeMass 2 h b (RN.diffWidth a))) := by
    rw [mass]; simpa only [mul_div_cancel_left₀ Real.pi (by norm_num : (2:ℝ)≠0)] using L
  let W:=fun ω:ℝ=>φ ω*Kubo.kernel 2 ω
  have eq (n:ℕ) : weigh W N (q n) =ᵐ[volume] fun ω:ℝ=>φ ω*staticSpectrum ha ν v v (q n) ω := by
    filter_upwards [D.weighted_ae hp n] with ω e
    change Kubo.kernel 2 ω*N (q n) ω=2/2*staticSpectrum ha ν v v (q n) ω at e
    change φ ω*Kubo.kernel 2 ω*N (q n) ω=_
    rw [mul_assoc,e]; ring
  have I (n:ℕ) : Integrable (fun ω:ℝ=>φ ω*staticSpectrum ha ν v v (q n) ω) :=
    ((physical_dispersion ap ha (qp n).ne' vn v v).1).bdd_mul meas (ae_of_all _ bd)
  have r:=run.detector_limit (φ:=W) (ct.mul (Kubo.kernel_continuous hp).continuousAt) cn (by
    intro ω; unfold W; rw [abs_mul,abs_of_pos (Kubo.kernel_positive hp ω)]
    exact mul_le_mul_of_nonneg_right (bd ω) (Kubo.kernel_positive hp ω).le)
    (fun n=>(I n).congr (eq n).symm) (D.weighted_integrable hp) bud
  rw [mass] at r
  simp only [W,Kubo.kernel_zero,mul_one] at r
  exact r.congr (fun n=>integral_congr_ae (eq n))

theorem covariance_pairing (a ν : ℝ) (u v : Source) :
    covariance a ν (u+v) (u+v)-covariance a ν (u-v) (u-v)=4*covariance a ν u v := by
  unfold covariance acousticCharge; dsimp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

theorem static_pairing {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (u v : Source) (ω : ℝ) :
    staticSpectrum ha ν (u+v) (u+v) q ω-staticSpectrum ha ν (u-v) (u-v) q ω=
      4*staticSpectrum ha ν u v q ω := by
  unfold staticSpectrum; simp only [boundary_optical ap ha vn qn]
  unfold slopes gram Optical.vertex
  dsimp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

/-- Genuine weak convergence against any bounded, measurable detector
continuous at zero, including off-diagonal pairs by polarization. -/
theorem mixed_weak {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source)
    {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0))
    {φ : ℝ → ℝ} (meas : AEStronglyMeasurable φ volume) (ct : ContinuousAt φ 0)
    {C : ℝ} (cn : 0≤C) (bd : ∀ω,‖φ ω‖≤C) :
    Tendsto (fun n=>∫ω:ℝ,φ ω*staticSpectrum ha ν u v (q n) ω) atTop
      (𝓝 (φ 0*(Real.pi*covariance a ν u v))) := by
  let I:=fun (p r:Source) (n:ℕ) (ω:ℝ)=>φ ω*staticSpectrum ha ν p r (q n) ω
  have it (p r:Source) (n:ℕ) : Integrable (I p r n) :=
    ((physical_dispersion ap ha (qp n).ne' vn p r).1).bdd_mul meas (ae_of_all _ bd)
  have e (n:ℕ) : (fun ω=>I (u+v) (u+v) n ω-I (u-v) (u-v) n ω)=fun ω=>4*I u v n ω := by
    funext ω; unfold I; rw [←mul_sub,static_pairing ap ha (qp n).ne' vn]; ring
  have p:=diagonal_weak ap ha vn (u+v) qp qz meas ct cn bd
  have m:=diagonal_weak ap ha vn (u-v) qp qz meas ct cn bd
  have z:=(p.sub m).div_const 4
  rw [show (φ 0*(Real.pi*covariance a ν (u+v) (u+v))-φ 0*(Real.pi*covariance a ν (u-v) (u-v)))/4=
      φ 0*(Real.pi*covariance a ν u v) by linear_combination (norm:=ring) (φ 0*Real.pi/4)*covariance_pairing a ν u v] at z
  apply z.congr; intro n
  change ((∫ω,I (u+v) (u+v) n ω)-(∫ω,I (u-v) (u-v) n ω))/4=∫ω,I u v n ω
  rw [←integral_sub (it ..) (it ..),e,integral_const_mul]; ring

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN

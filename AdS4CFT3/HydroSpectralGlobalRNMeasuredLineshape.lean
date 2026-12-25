import AdS4CFT3.HydroSpectralGlobalRNLineshapeNorm
import AdS4CFT3.HydroSpectralGlobalRNUniformHydrodynamics

/-!
# Full-line total-variation law for the genuine RN absorptive matrix

The *integrable* real-frequency observable is Imχ/ω, not the bare
Wightman noise. Its entire profile, not just the masses of three finite
window measurements, converges in L¹ to the sum of the three correctly
normalized moving Lorentzians. The full-line result extends to signed
stress/charge cross-correlations using source polarization.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed Windows

def acousticResidue (a ν : ℝ) (u v : Source) :=
  RN.soundWeight a*acousticCharge a ν u*acousticCharge a ν v

def spectralProfile (a ν c : ℝ) (u v : Source) (q : ℝ) : ℝ → ℝ :=
  let A:=line (acousticResidue a ν u v) (RN.soundWidth a)
  let H:=line (centralVertex a u v/RN.diffWidth a) (RN.diffWidth a)
  packets A H A q c

theorem profile_integrable {a ν c q : ℝ} (ap : 0<a) (qn : q≠0) (u v : Source) :
    Integrable (spectralProfile a ν c u v q) := by
  have A:=line_integrable (acousticResidue a ν u v) (RN.sound_width_pos ap)
  have H:=line_integrable (centralVertex a u v/RN.diffWidth a) (RN.diff_width_pos ap)
  exact ((packet_integrable A qn (-c)).add (packet_integrable H qn 0)).add (packet_integrable A qn c)

theorem diagonal_full_line {a ν c : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (cp : 0<c) (cs : c^2=1/2) (v : Source) {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>∫ω:ℝ,|staticSpectrum ha ν v v (q n) ω-spectralProfile a ν c v v (q n) ω|)
      atTop (𝓝 0) := by
  let h:=v.2*RN.horizonOverlap a; let b:=RN.soundWeight a*(acousticCharge a ν v)^2
  let d:=RN.diffWidth a; let g:=RN.soundWidth a
  let A:=line b g; let H:=line (h^2/d) d
  let src:=noise ha ν 2 v v
  let F:=weigh (Kubo.kernel 2) src
  have G:sameResponse (boundary ha ν v v) (measuredResponse ap ha ν v v) := exact_germ ap ha vn v v
  have hp:(0:ℝ)<2 := by norm_num
  have dp:0<d := RN.diff_width_pos ap; have gp:0<g := RN.sound_width_pos ap
  have bp:0≤b := by unfold b RN.soundWeight; positivity
  have D:=realized_dispersion ap ha vn hp v v q (fun n=>(qp n).ne')
  have K:=weighted_pair (ordinary_measurement ap ha vn hp v v) (Kubo.kernel 2)
  have R:=weighted_rays (G.rays (diagonal_rays ap ha vn v)) (Kubo.kernel_continuous hp).continuousAt (Kubo.kernel_zero 2)
  have I:∀n,Integrable (F (q n)) := D.weighted_integrable hp
  have P:∀n ω,0≤F (q n) ω := fun n ω=>mul_nonneg (Kubo.kernel_positive hp ω).le (noise_nonnegative ap ha hp (qp n).ne' v ω)
  have Z:Tendsto q atTop realPunct:=tendsto_nhdsWithin_iff.mpr ⟨qz,Eventually.of_forall fun n=>(qp n).ne'⟩
  have M:∀n,F (q n) =ᵐ[volume] staticSpectrum ha ν v v (q n) := by
    intro n; filter_upwards [D.weighted_ae hp n] with ω w
    change F (q n) ω=2/2*staticSpectrum ha ν v v (q n) ω at w; simpa using w
  have ray:∀ᵐ u:ℝ,Tendsto (fun n=>pull (F (q n)) (q n) (-c) u) atTop (𝓝 (A u)) ∧
      Tendsto (fun n=>pull (F (q n)) (q n) 0 u) atTop (𝓝 (H u)) ∧
      Tendsto (fun n=>pull (F (q n)) (q n) c u) atTop (𝓝 (A u)) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with u un
    have side (s:ℝ) (sc:s^2=1/2) : Tendsto (fun n=>pull (F (q n)) (q n) s u) atTop (𝓝 (A u)) := by
      have t:=(side_line R gp hp sc u K).comp Z
      have e:brillouin 2 b g u=A u := by simp [brillouin,A]
      change Tendsto _ _ (𝓝 (brillouin 2 b g u)) at t
      rw [e] at t; apply t.congr; intro n
      change (q n)^2*F (q n) (soundFreq s u (q n))=(q n)^2*F (q n) (chart (q n) s u)
      congr 2; unfold soundFreq chart; ring
    refine ⟨side (-c) (by simpa using cs),?_,side c cs⟩
    have t:=(central_line R dp hp un K).comp Z
    have e:rayleigh 2 h d u=H u := by simp [rayleigh,H]
    change Tendsto _ _ (𝓝 (rayleigh 2 h d u)) at t
    rw [e] at t; apply t.congr; intro n
    change (q n)^2*F (q n) (heatFreq u (q n))=(q n)^2*F (q n) (chart (q n) 0 u)
    simp [heatFreq,chart]
  have V:π*covariance a ν v v=(∫u,A u)+(∫u,H u)+(∫u,A u) := by
    unfold A H; rw [line_mass _ gp,line_mass _ dp]
    unfold covariance heatWeight h b d; ring
  have total:=D.limiting_budget hp (zero_frequency_longwave ap ha vn v v qp qz)
  rw [show 2*π/2=π by ring,V] at total
  have T:=full_line_shape cp qp qz I P (line_integrable b gp) (line_integrable (h^2/d) dp) (line_integrable b gp)
    (fun u=>by unfold line; positivity) (fun u=>by unfold line; positivity)
    (fun u=>by unfold line; positivity) ray total
  have eq (n):spectralProfile a ν c v v (q n)=packets A H A (q n) c := by
    unfold spectralProfile acousticResidue centralVertex A H b h d g
    rw [mul_assoc (RN.soundWeight a),←sq,mul_pow,←sq v.2]
  apply T.congr; intro n; rw [eq]
  apply integral_congr_ae; filter_upwards [M n] with ω m; rw [m]

theorem profile_pairing (a ν c q ω : ℝ) (u v : Source) :
    spectralProfile a ν c (u+v) (u+v) q ω-spectralProfile a ν c (u-v) (u-v) q ω=
      4*spectralProfile a ν c u v q ω := by
  unfold spectralProfile packets packet line acousticResidue centralVertex acousticCharge
  dsimp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

/-- A signed full-spectrum statement. It includes preassigned, moving,
and arbitrarily shaped real-frequency regions through the consequent
total-variation error bound. -/
theorem physical_full_line {a ν c : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (cp : 0<c) (cs : c^2=1/2) (u v : Source) {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>∫ω:ℝ,|staticSpectrum ha ν u v (q n) ω-spectralProfile a ν c u v (q n) ω|)
      atTop (𝓝 0) := by
  let E:=fun (p r:Source) (n:ℕ) (ω:ℝ)=>staticSpectrum ha ν p r (q n) ω-spectralProfile a ν c p r (q n) ω
  have I (p r:Source) (n:ℕ) : Integrable (E p r n) :=
    ((physical_dispersion ap ha (qp n).ne' vn p r).1).sub (profile_integrable ap (qp n).ne' p r)
  have l:=diagonal_full_line ap ha vn cp cs (u+v) qp qz
  have r:=diagonal_full_line ap ha vn cp cs (u-v) qp qz
  have T:=(l.add r).div_const 4; rw [add_zero,zero_div] at T
  apply squeeze_zero' (Eventually.of_forall fun n=>integral_nonneg (fun _=>abs_nonneg _)) _ T
  apply Eventually.of_forall; intro n
  have i (ω:ℝ) : |E u v n ω|≤(|E (u+v) (u+v) n ω|+|E (u-v) (u-v) n ω|)/4 := by
    have eq:E (u+v) (u+v) n ω-E (u-v) (u-v) n ω=4*E u v n ω := by
      unfold E; linear_combination (norm:=ring) static_pairing ap ha (qp n).ne' vn u v ω-profile_pairing a ν c (q n) ω u v
    have b:=abs_sub (E (u+v) (u+v) n ω) (E (u-v) (u-v) n ω)
    rw [eq,abs_mul] at b; apply (le_div_iff₀ (by norm_num)).mpr
    simpa only [abs_of_pos (by norm_num : (0:ℝ)<4),mul_comm (4:ℝ)] using b
  have t:=integral_mono (I u v n).abs (((I (u+v) (u+v) n).abs.add (I (u-v) (u-v) n).abs).div_const 4) i
  change (∫ω,|E u v n ω|)≤((∫ω,|E (u+v) (u+v) n ω|)+(∫ω,|E (u-v) (u-v) n ω|))/4
  exact t.trans_eq (by rw [integral_div,integral_add' (I (u+v) (u+v) n).abs (I (u-v) (u-v) n).abs])

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN

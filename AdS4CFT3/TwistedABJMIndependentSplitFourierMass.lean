import AdS4CFT3.TwistedABJMPhysicalSplitDisk
import AdS4CFT3.TwistedPolylog
import AdS4CFT3.TwistedDilogAngle
/-! # Exact principal-chamber mass of both physical split kernels
The Fourier representation is the original microscopic Taylor
series of the complex logarithm. It controls each chiral channel
independently, including the saturated endpoints, then gives
the exact two signed integrated coefficients. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.RadialBethe
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.ContinuumSplits

def diskMajorant (s:ℝ):ℝ:=realLog 0 (-s)
theorem disk_log_ae_series (θ:ℝ):
    (fun s:ℝ=>realLog θ (-s))=ᵐ[volume.restrict (Ioi 0)] damped 1 (fun n=>cos (n*θ)):=by
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  have P:0<s:=hs
  simpa [damped,dampTerm,neg_mul,mul_neg] using (real_log_series (θ:=θ) (neg_lt_zero.mpr P)).tsum_eq.symm

theorem single_disk_integral {θ:ℝ}(hin:θ∈Icc 0 (2*π)):
    (∫s:ℝ in Ioi 0,diskLog θ s)=chordDiskMass θ:=by
  have H:=microscopic_bethe_kernel hin.1 hin.2
  have E:2*(∫s:ℝ in Ioi 0,realLog θ (-s))=gp 1 π θ:=by
    rw [integral_congr_ae (disk_log_ae_series θ)]
    exact H.2
  have A:(∫s:ℝ in Ioi 0,diskLog θ s)= -(∫s:ℝ in Ioi 0,realLog θ (-s)):=by
    rw [←integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun s=>by unfold diskLog realLog;ring)
  rw [A]
  unfold chordDiskMass gp at *
  linarith

theorem disk_log_uniform_majorant (θ:ℝ){s:ℝ}(S:0<s):
    |diskLog θ s|≤diskMajorant s:=by
  let f θ (n:ℕ):ℝ:=cos (n*θ)/(n:ℝ)*exp (n*(-s))
  have H(θ:ℝ):HasSum (f θ) (realLog θ (-s)):=real_log_series (neg_lt_zero.mpr S)
  rw [show diskLog θ s= -(realLog θ (-s)) by unfold diskLog realLog;ring]
  unfold diskMajorant
  rw [abs_neg]
  apply abs_le.mpr
  constructor
  · apply hasSum_le _ (H 0).neg (H θ)
    intro n
    dsimp [f]
    rw [mul_zero,cos_zero,←neg_mul,←neg_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (neg_one_le_cos _) (Nat.cast_nonneg _)) (exp_pos _).le
  · apply hasSum_le _ (H θ) (H 0)
    intro n
    dsimp [f]
    rw [mul_zero,cos_zero]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (cos_le_one _) (Nat.cast_nonneg _)) (exp_pos _).le

theorem diskMajorant_integral : (∫s:ℝ in Ioi 0,diskMajorant s)=π^2/6:=by
  unfold diskMajorant
  rw [integral_congr_ae (disk_log_ae_series 0)]
  have H:0≤(2*π):=by positivity
  have E:2*(∫s:ℝ in Ioi 0,damped 1 (fun n=>cos (n*0)) s)=gp 1 π 0:=
    (microscopic_bethe_kernel le_rfl H).2
  unfold gp at E;linarith

theorem diskMajorant_integrable:IntegrableOn diskMajorant (Ioi (0:ℝ)):=by
  apply Integrable.of_integral_ne_zero
  rw [diskMajorant_integral]
  positivity

set_option maxHeartbeats 800000 in
theorem disk_log_integrable (θ:ℝ):IntegrableOn (diskLog θ) (Ioi (0:ℝ)):=by
  have e:Continuous (fun s:ℝ=>(Real.exp (-s):ℂ)):=Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  have C:Continuous (fun s:ℝ=>node θ (-s)):=continuous_const.sub (e.mul continuous_const)
  have m:Measurable (diskLog θ):=Real.measurable_log.comp C.norm.measurable
  apply diskMajorant_integrable.mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  simpa only [Real.norm_eq_abs] using disk_log_uniform_majorant θ hs

theorem split_disk_integrable (α β q:ℝ):
    IntegrableOn (firstKernel α q) (Ioi (0:ℝ)) ∧ IntegrableOn (secondKernel β q) (Ioi (0:ℝ)):=
  ⟨(disk_log_integrable _).sub (disk_log_integrable _),(disk_log_integrable _).sub (disk_log_integrable _)⟩

theorem physical_closed_chiral_angles {α β q:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (Q:q∈closedChamber α β):
    lowLeft α q∈Icc 0 (2*π) ∧ lowRight α q∈Icc 0 (2*π) ∧
      highLeft β q∈Icc 0 (2*π) ∧ highRight β q∈Icc 0 (2*π):=by
  have lo:=Q.1
  have hi:=Q.2
  change α-π/2≤q at lo
  change q≤π/2-β at hi
  unfold lowLeft lowRight highLeft highRight
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem two_principal_split_disk_masses {α β q:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (Q:q∈closedChamber α β):
    (∫s:ℝ in Ioi 0,firstKernel α q s)=α*(π/2-q) ∧
    (∫s:ℝ in Ioi 0,secondKernel β q s)=β*(π/2+q):=by
  have ⟨a,b,c,d⟩:=physical_closed_chiral_angles A B S Q
  unfold firstKernel secondKernel
  rw [integral_sub (disk_log_integrable _) (disk_log_integrable _),
    integral_sub (disk_log_integrable _) (disk_log_integrable _),
    single_disk_integral a,single_disk_integral b,single_disk_integral d,single_disk_integral c]
  exact ⟨first_disk_mass_difference α q,second_disk_mass_difference β q⟩

#print axioms two_principal_split_disk_masses
#print axioms diskMajorant_integrable
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk


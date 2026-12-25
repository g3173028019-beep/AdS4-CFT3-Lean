import AdS4CFT3.TwistedFlavorHandleContinuumCoefficient
/-!
# The second tangent kernel is the actual four chiral disk force

Independently integrate the *signed* disk logs, including the closed
wall endpoint. Their doubled mass is precisely the off-diagonal force
density entering the continuum residual. This fixes both coefficients
in the local two-observable comparison without differentiating a
non-uniform limiting series.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter MeasureTheory Chamber Chamber.Homotopy Independent Baryonic RadialBethe FlavorCertificate

def signedDisk (p:Region) (q s:ℝ) : ℝ := channels p q (fun θ=>realLog θ (-s))
def signedMode (p:Region) (q:ℝ) (n:ℕ) : ℝ := channels p q (fun θ=>cos (n*θ))

theorem signed_mode_bound (p:Region) (q:ℝ) (n:ℕ) : |signedMode p q n|≤4 := by
  have bound (θ:ℝ): -1≤cos (n*θ) ∧ cos (n*θ)≤1:=abs_le.mp (Real.abs_cos_le_one _)
  obtain ⟨a,A⟩:=bound (cPlus p q);obtain ⟨b,B⟩:=bound (cMinus p q)
  obtain ⟨c,C⟩:=bound (aMinus p q);obtain ⟨d,D⟩:=bound (aPlus p q)
  unfold signedMode channels
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem signed_disk_series (p:Region) (q:ℝ) {s:ℝ} (hs:0<s) :
    HasSum (fun n:ℕ=>signedMode p q n/(n:ℝ)*Real.exp (-(n:ℝ)*s)) (signedDisk p q s) := by
  let W:=fun θ (n:ℕ)=>cos ((n:ℝ)*θ)/(n:ℝ)*Real.exp (n*(-s))
  have E(θ:ℝ):HasSum (W θ) (realLog θ (-s)):=real_log_series (neg_lt_zero.mpr hs)
  have z:=(((E (cPlus p q)).add (E (cMinus p q))).sub (E (aMinus p q))).sub (E (aPlus p q))
  convert z using 1;funext n;dsimp [signedMode,channels,W];rw [neg_mul,mul_neg];ring
  rfl

theorem signed_mass_series {p:Region} {η v:ℝ} (h:volt (sortedD p η) v) :
    let D:=sortedD p η;let q:=η-v
    HasSum (fun n:ℕ=>signedMode p q n/(n:ℝ)^2) ((D.e-D.sum*v)/2) := by
  let q:=η-v
  obtain ⟨a,b,c,d⟩:=closed_phases ((sorted_volt p η v).mp h)
  have E(θ:ℝ)(ht:θ∈Icc 0 (2*Real.pi)):=di_fourier ht.1 ht.2
  have z:=(((E _ a).add (E _ b)).sub (E _ c)).sub (E _ d)
  convert z using 1
  · funext n;dsimp [signedMode,channels];ring
  · unfold sortedD Charges.e Charges.sum cPlus cMinus aMinus aPlus gp;dsimp;ring

theorem true_signed_disk_mass {p:Region} {η v:ℝ} (h:volt (sortedD p η) v) :
    let D:=sortedD p η
    2*(∫s:ℝ in Ioi 0,signedDisk p (η-v) s)=D.e-D.sum*v := by
  let q:=η-v;let D:=sortedD p η;let f:=fun n=>signedMode p q n/4
  have B(n:ℕ):|f n|≤1:=by
    dsimp [f];rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    exact (div_le_one (by norm_num)).mpr (signed_mode_bound p q n)
  have eq:(fun s:ℝ=>signedDisk p q s)=ᵐ[volume.restrict (Ioi 0)] fun s=>4*damped 1 f s:=by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    have z:=((signed_disk_series p q hs).div_const 4).tsum_eq
    have A:damped 1 f s=signedDisk p q s/4:=by
      rw [←z];unfold damped;apply tsum_congr;intro n;dsimp [f,dampTerm];ring
    rw [A];ring
  change 2*(∫s:ℝ in Ioi 0,signedDisk p q s)=_
  rw [integral_congr_ae eq,integral_const_mul,integrated_series (by norm_num : 0<1) f B]
  have z:=((signed_mass_series h).div_const 4).tsum_eq
  have A:(∑' n:ℕ,f n/(n:ℝ)^(1+1))=((D.e-D.sum*v)/2)/4:=by
    rw [←z];apply tsum_congr;intro n;dsimp [f,q];ring
  rw [A];change 2*(4*((D.e-D.sum*v)/2/4))=D.e-D.sum*v;ring

theorem original_off_force_disk {n k:ℕ} {p:Region} {η:ℝ} (hk:0<k) {w:Point n}
    (S:State p (levelTime k hk) η w) (i j:Fin n) :
    radK p (rpart w i-rpart w j) (apart w i+apart w j)=
      signedDisk p (apart w i+apart w j) |rpart w i-rpart w j| := by
  rw [signedDisk,modulus_force (halfOk S i j)]
  rcases le_total 0 (rpart w i-rpart w j) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,rad_even (halfOk S i j)]

/-- Both local functionals expressed *solely* as integrals of the signed
and unsigned original disk channels with their original multiplicities. -/
theorem local_density_from_disk_integrals {p:Region} {η k t r v:ℝ} (hv:volt (sortedD p η) v) :
    localHandleDensity p η k t r v=
      2*r^2*(∫s:ℝ in Ioi 0,pairDiskKernel p (η-v) 0 s)+
      r*|k*t+r*(2*(∫s:ℝ in Ioi 0,signedDisk p (η-v) s))| := by
  rw [true_signed_disk_mass hv,
    physical_kernel_mass ((sorted_volt p η v).mp hv) (by simp;positivity)]
  unfold localHandleDensity;dsimp only;rw [mul_comm r ((sortedD p η).e-(sortedD p η).sum*v)]

#print axioms true_signed_disk_mass
#print axioms local_density_from_disk_integrals
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

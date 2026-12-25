import AdS4CFT3.PairContinuum
import AdS4CFT3.RankOneMassWard

/-! # Actual large-rank mass Hessian and the graviton stress coefficient
The finite-rank derivative is evaluated **first**, at exactly zero real mass.
Only then is N sent to infinity.  The unsmeared Hessian limit is unconditional
for the localized canonical matrix integral. The microscopic CFT central charge
additionally requires the stated supersymmetric Ward identity. -/
noncomputable section
namespace AdS4CFT3.MassGas.Centered
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

lemma hessian_pair {k:ℕ} (hk:0<k) (n:ℕ) :
    deriv (deriv (MassGas.free k n)) 0=(π/2)^2*((n:ℝ)+2*Mirror.pairMean k n) := by
  rw [susceptibility hk,variance_of_integral_eq_zero (@total_cont n).measurable.aemeasurable (total_centered hk n)]
  exact Mirror.centered_pair_identity hk n

lemma spectral_prefactor {k:ℕ} (hk:0<k) : Spectral.v k 0=sqrt (2*(k:ℝ))/(3*π) := by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have h2:0<2*(k:ℝ):=by positivity
  have hs:=Real.sq_sqrt h2.le
  have hD:sqrt (2*Spectral.D k)=π*sqrt (2*(k:ℝ)) := by
    unfold Spectral.D;rw [show 2*(π^2*k)=π^2*(2*(k:ℝ)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq Real.pi_pos.le]
  unfold Spectral.v;rw [hD];simp only [modeRate,oddFreq,Nat.cast_zero,mul_zero,zero_add]
  field_simp [Real.pi_pos.ne',(Real.sqrt_pos.mpr h2).ne',hk'.ne'];nlinarith only [hs]

lemma diagonal_vanishes : Tendsto (fun n:ℕ=>(n:ℝ)/Tilt.size n) atTop (𝓝 0) := by
  have hroot:=tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop hroot).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp:0<(n:ℝ):=by exact_mod_cast hn
  unfold Tilt.size;field_simp [(sqrt_pos.mpr hp).ne',hp.ne'];rfl

/-- The unperturbed *actual finite-rank* second derivative of minus the logarithm.
No differentiability of a limiting partition function has been used to infer this. -/
theorem hessian_limit {k:ℕ} (hk:0<k) :
    Tendsto (fun n:ℕ=>deriv (deriv (MassGas.free k n)) 0/Tilt.size n) atTop (𝓝 (Tilt.rate k)) := by
  have H:=(diagonal_vanishes.add ((Spectral.pair_limit hk).const_mul 2)).const_mul ((π/2)^2)
  have hval:(π/2)^2*(0+2*(2*Spectral.v k 0))=Tilt.rate k := by
    rw [spectral_prefactor hk];unfold Tilt.rate;field_simp [Real.pi_pos.ne'];ring
  rw [hval] at H;apply H.congr;intro n
  rw [hessian_pair hk];ring

/-- CFT bootstrap convention, one unit per free real scalar. Only this last
normalization invokes the supersymmetric mass Ward bridge. -/
theorem bootstrap_limit {k:ℕ} (hk:0<k) {c:ℕ→ℝ} (hW:∀n,MassWard k n (c n)) :
    Tendsto (fun n=>c n/Tilt.size n) atTop (𝓝 (64*sqrt (2*(k:ℝ))/(3*π))) := by
  have H:=(hessian_limit hk).const_mul (64/π^2)
  have he:64/π^2*Tilt.rate k=64*sqrt (2*(k:ℝ))/(3*π) := by unfold Tilt.rate;field_simp [Real.pi_pos.ne']
  rw [he] at H;apply H.congr;intro n;rw [hW n];ring

/-- In the position-space stress convention used by the TT Einstein calculation. -/
theorem position_limit {k:ℕ} (hk:0<k) {c:ℕ→ℝ} (hW:∀n,MassWard k n (c n)) :
    Tendsto (fun n=>(3/(32*π^2)*c n)/Tilt.size n) atTop (𝓝 (2/π^3*sqrt (2*(k:ℝ)))) := by
  have H:=(bootstrap_limit hk hW).const_mul (3/(32*π^2))
  have he:3/(32*π^2)*(64*sqrt (2*(k:ℝ))/(3*π))=2/π^3*sqrt (2*(k:ℝ)) := by field_simp [pi_pos.ne'];ring
  rw [he] at H;apply H.congr;intro n;ring

/-- The difference between the microscopic Ward-normalized coefficient and the
flux-quantized classical graviton coefficient is genuinely o(N^{3/2}). -/
theorem graviton_match {k:ℕ} (hk:0<k) {c R:ℕ→ℝ} {ell:ℝ} (hW:∀n,MassWard k n (c n))
    (he:0<ell) (hR:∀n,0<n→0<R n)
    (hflux:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n) :
    Tendsto (fun n=>(3/(32*π^2)*c n-CFT.Stress.central (R n/2) (Gravity.reducedNewton ell (R n) k))/Tilt.size n) atTop (𝓝 0) := by
  let C:=2/π^3*sqrt (2*(k:ℝ))
  have hbulk : ∀ᶠ n:ℕ in atTop,CFT.Stress.central (R n/2) (Gravity.reducedNewton ell (R n) k)/Tilt.size n=C := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp:0<(n:ℝ):=by exact_mod_cast hn
    rw [CFT.Stress.m2_stress_coefficient hk (hR n hn) he (hflux n hn),
      Real.sqrt_mul (show 0≤2*(k:ℝ) by positivity),pow_succ (n:ℝ) 2,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
    unfold C Tilt.size;field_simp [hp.ne',(sqrt_pos.mpr hp).ne']
  have hb:Tendsto (fun n=>CFT.Stress.central (R n/2) (Gravity.reducedNewton ell (R n) k)/Tilt.size n) atTop (𝓝 C) := (tendsto_const_nhds (x:=C)).congr' (hbulk.mono fun _ hx=>hx.symm)
  have H:=(position_limit hk hW).sub hb
  simpa only [C,sub_self,sub_div] using H

end AdS4CFT3.MassGas.Centered

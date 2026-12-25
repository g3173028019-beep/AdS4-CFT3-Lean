import AdS4CFT3.TwistedFlavorRadialLaw
/-! # Signed force measure on the genuine unequal-flavor vacuum
The full finite logarithmic force (including all diagonal pole approaches)
is compared with the locally integrated four-channel kernel. The latter is
computed on the *closed* voltage interval, not by differentiating through
a wall. No local spacing or diagonal-dominance assumption is made. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Filter Finset MeasureTheory Chamber Chamber.Homotopy Independent RadialBethe FlavorCertificate
open scoped Topology
def wallLog (p:Region)(s q:ℝ):ℝ:=channels p q (fun θ=>realLog θ (-s))
theorem log_ae (θ:ℝ):(fun s:ℝ=>realLog θ (-s))=ᵐ[volume.restrict (Ioi 0)] damped 1 (fun n=>Real.cos (n*θ)):=by
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  have E:0<s:=hs
  simpa [damped,dampTerm,neg_mul,mul_neg] using (real_log_series (θ:=θ) (neg_lt_zero.mpr E)).tsum_eq.symm
theorem single_log_mass {θ:ℝ}(h:θ∈Icc 0 (2*Real.pi)):
    2*(∫s:ℝ in Ioi 0,realLog θ (-s))=gp 1 Real.pi θ:=by
  rw [integral_congr_ae (log_ae θ)];exact (microscopic_bethe_kernel h.1 h.2).2
theorem single_log_dominated (θ:ℝ){s:ℝ}(hs:0<s):|realLog θ (-s)|≤realLog 0 (-s):=by
  let y:=fun (θ:ℝ)(n:ℕ)=>Real.cos (n*θ)/(n:ℝ)*Real.exp (n*(-s))
  have S(θ:ℝ):HasSum (y θ) (realLog θ (-s)):=real_log_series (neg_lt_zero.mpr hs)
  apply abs_le.mpr;constructor
  · apply hasSum_le _ (S 0).neg (S θ);intro n
    dsimp [y];rw [mul_zero,Real.cos_zero,←neg_mul,←neg_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.neg_one_le_cos _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  · apply hasSum_le _ (S θ) (S 0);intro n
    dsimp [y];rw [mul_zero,Real.cos_zero]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.cos_le_one _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
theorem single_log_integrable (θ:ℝ):IntegrableOn (fun s:ℝ=>realLog θ (-s)) (Ioi 0):=by
  have p:IntegrableOn (fun s:ℝ=>realLog 0 (-s)) (Ioi 0):=by
    by_contra h
    have eq:=single_log_mass (θ:=0) (show (0:ℝ)∈Icc 0 (2*Real.pi) from ⟨le_rfl,by positivity⟩)
    rw [integral_undef h] at eq
    simp [gp] at eq
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have z:Continuous (fun t:ℝ=>(Real.exp (-t):ℂ)):=Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  have C:Continuous (fun t:ℝ=>node θ (-t)):=continuous_const.sub (z.mul continuous_const)
  have m:Measurable (fun t:ℝ=>realLog θ (-t)):=Real.measurable_log.comp C.norm.measurable |>.neg
  apply p.mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  simpa only [Real.norm_eq_abs] using single_log_dominated θ hs
theorem wallLog_integrable (p:Region)(q:ℝ):IntegrableOn (fun s=>wallLog p s q) (Ioi 0):=
  (((single_log_integrable _).add (single_log_integrable _)).sub (single_log_integrable _)).sub (single_log_integrable _)
theorem wallLog_mass {p:Region}{η v:ℝ}(h:volt (sortedD p η) v):
    2*(∫s:ℝ in Ioi 0,wallLog p s (η-v))=(sortedD p η).e-(sortedD p η).sum*v:=by
  let q:=η-v
  obtain ⟨A,B,C,D⟩:=closed_phases ((sorted_volt p η v).1 h)
  have add:IntegrableOn (fun s:ℝ=>realLog (cPlus p q) (-s)+realLog (cMinus p q) (-s)) (Ioi 0):=(single_log_integrable _).add (single_log_integrable _)
  have sub:IntegrableOn (fun s:ℝ=>realLog (cPlus p q) (-s)+realLog (cMinus p q) (-s)-realLog (aMinus p q) (-s)) (Ioi 0):=add.sub (single_log_integrable _)
  change 2*(∫s:ℝ in Ioi 0,realLog (cPlus p q) (-s)+realLog (cMinus p q) (-s)-realLog (aMinus p q) (-s)-realLog (aPlus p q) (-s))=_
  rw [integral_sub sub (single_log_integrable _),integral_sub add (single_log_integrable _),integral_add (single_log_integrable _) (single_log_integrable _),mul_sub,mul_sub,mul_add,single_log_mass A,single_log_mass B,single_log_mass C,single_log_mass D]
  unfold gp cPlus cMinus aMinus aPlus sortedD Charges.e Charges.sum;dsimp;ring
def actualForce {N:ℕ}(p:Region)(w:Point N)(f:ℝ→ℝ):ℝ:=
  (∑i,f (position w i)*∑j,wallLog p |rpart w i-rpart w j| (apart w i+apart w j))/((N:ℝ)*Real.sqrt N)
theorem force_test {N k:ℕ}(hk:0<k){p:Region}{η:ℝ}{w:Point N}(S:Baryonic.State p (levelTime k hk) η w)(f:ℝ→ℝ):
    actualForce p w f= -(k:ℝ)*empirical (position w) (fun t=>f t*t):=by
  have kp:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have E(i j:Fin N):wallLog p |rpart w i-rpart w j| (apart w i+apart w j)=radK p (rpart w i-rpart w j) (apart w i+apart w j):=by
    rw [wallLog,modulus_force (Baryonic.halfOk S i j)]
    rcases le_total 0 (rpart w i-rpart w j) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,rad_even (Baryonic.halfOk S i j)]
  have R(i:Fin N):(∑j,radK p (rpart w i-rpart w j) (apart w i+apart w j))=(k:ℝ)*rpart w i:=by
    have e:=Baryonic.radialEq S i
    change rpart w i=(k:ℝ)⁻¹*_ at e
    field_simp [kp] at e;linear_combination -e
  unfold actualForce empirical;simp_rw [E,R]
  rw [mul_div_assoc',div_mul_eq_div_div,div_right_comm,Finset.sum_div,Finset.mul_sum]
  apply congrArg (fun z:ℝ=>z/↑N);apply Finset.sum_congr rfl;intro i _
  unfold position;ring
theorem genuine_force_law {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N))(f:ℝ→ℝ)(hf:Continuous f){B:ℝ}(bd:∀t,|f t*t|≤B):
    Tendsto (fun N=>actualForce p (w N) f) atTop (𝓝 (-(k:ℝ)*average (sortedD p η) k (fun t=>f t*t))):=by
  simp_rw [force_test hk (S _)];exact (genuine_radial_law hk h w S (hf.mul continuous_id) bd).const_mul _
#print axioms wallLog_mass
#print axioms genuine_force_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

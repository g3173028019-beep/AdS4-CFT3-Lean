import AdS4CFT3.CenteredStressLimit

/-! # Exponential tail input for spectral linear statistics
Unlike a bound on a mean, this estimate controls the actual Laplace transform
of the finite matrix ensemble at a nonzero source of either sign. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

def fee (k n l:ℕ) (θ:ℝ) := canonicalFree k n-cgf (@y n k l) (ensemble k n) (-θ)
def feeL (k l:ℕ) (t:ℝ) := sqrt (2*(D k+2*t/modeRate k l))/3
lemma mgf_int {k:ℕ} (hk:0<k) (n l:ℕ) (θ:ℝ) :
    Integrable (fun x:Vec n=>exp (-θ*y k l x)) (ensemble k n) := by
  have := probability hk n
  apply (integrable_const (μ:=ensemble k n) (exp (|θ| * (n:ℝ)^2))).mono'
    (continuous_exp.comp (continuous_const.mul (y_cont k n l))).aestronglyMeasurable
  exact .of_forall fun x=>by change ‖exp (-θ*y k l x)‖≤_; rw [Real.norm_of_nonneg (exp_pos _).le];exact exp_bound hk n l θ x

lemma integral_id {k:ℕ} (hk:0<k) (n l:ℕ) (θ:ℝ) :
    fredholmCoefficient k n*mgf (@y n k l) (ensemble k n) (-θ)=(∫x:Vec n,mask k l θ x)/(n.factorial:ℝ) := by
  rw [mgf,ensemble_integral hk]
  have hh (x:Vec n):(minor k x/mass k n) • exp (-θ*y k l x)=mask k l θ x/mass k n := by unfold mask;rw [smul_eq_mul];ring
  simp_rw [hh,integral_div];change (mass k n/(n.factorial:ℝ))*( _ /mass k n)=_
  field_simp [(mass_pos hk n).ne']

lemma fee_lower {k l m:ℕ} (hk:0<k) {θ:ℝ} (ht:good l θ) (hl:l<m) (n:ℕ) {A s:ℝ}
    (hA:0≤A) (hs:0≤s) (hs':s<1) :
    cert k l θ m n s A-(n:ℝ)*log (1/(π*k*(1-s)))≤fee k n l θ := by
  have := probability hk n
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hf:1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq:0<1/(π*k*(1-s)) := by positivity
  have h:=((integral_id hk n l θ).le.trans (integral_le hk ht hl n hA hs hs')).trans (div_le_self (mul_nonneg (exp_pos _).le (pow_nonneg hq.le _)) hf)
  have hm := mgf_pos (mgf_int hk n l θ)
  have H:=log_le_log (mul_pos (fredholm_pos hk n) hm) h
  rw [log_mul (fredholm_pos hk n).ne' hm.ne',log_mul (exp_pos _).ne' (pow_pos hq _).ne',log_exp,log_pow] at H
  unfold fee cgf canonicalFree;linarith
theorem fixed_fee {k l m:ℕ} (hk:0<k) {θ:ℝ} (ht:good l θ) (hl:l<m) {s T b : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) (hT : 0 ≤ T) (hb : b < leadP k l θ m s T) :
    ∀ᶠ n : ℕ in atTop, b < (fee k n l θ) / ((n:ℝ)*Real.sqrt n) := by
  let X : ℝ := S l θ m/2 + Real.log (1/(Real.pi*k*(1-s)))
  let Y : ℝ := (s/M k l θ m)^2*T/2*B k l θ m
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => X/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnat)
  have h₂ : Tendsto (fun n : ℕ => Y/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hlim : Tendsto (fun n : ℕ => leadP k l θ m s T-X/Real.sqrt n-Y/(n:ℝ)) atTop
      (𝓝 (leadP k l θ m s T)) := by simpa using (tendsto_const_nhds.sub h₁).sub h₂
  filter_upwards [hlim.eventually (Ioi_mem_nhds hb), eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have hsN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  apply lt_of_lt_of_le (show b < leadP k l θ m s T-X/Real.sqrt n-Y/(n:ℝ) from hn)
  have h := fee_lower hk ht hl n (show 0 ≤ T*Real.sqrt n from mul_nonneg hT (Real.sqrt_nonneg _)) hs hs'
  apply (le_div_iff₀ (mul_pos hnR hsN)).mpr
  apply le_trans _ h
  apply le_of_eq
  rw [sub_mul,sub_mul]
  have hX : X/Real.sqrt n*((n:ℝ)*Real.sqrt n)=X*n := by field_simp
  have hY : Y/(n:ℝ)*((n:ℝ)*Real.sqrt n)=Y*Real.sqrt n := by field_simp
  rw [hX,hY]
  have hcube : (T*Real.sqrt n)^3 = T^3*((n:ℝ)*Real.sqrt n) := by
    rw [mul_pow, pow_succ (Real.sqrt (n:ℝ)) 2,Real.sq_sqrt hnR.le]
  unfold cert leadP
  rw [hcube]
  dsimp only [X,Y]
  ring

/-- The sharp large-N lower bound for the exact Fredholm/reduced-matrix free energy,
without input about the quantum spectral Weyl law. Equivalently liminf F_N/N^(3/2)
is at least (π/3)√(2k). -/
theorem eventual_fee {k l:ℕ} (hk:0<k) {θ:ℝ} (ht:good l θ) (hDpos:0<Real.pi^2*(k:ℝ)+2*θ/modeRate k l) {b:ℝ}
    (hb : b < Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))/3) :
    ∀ᶠ n : ℕ in atTop, b < (fee k n l θ) / ((n:ℝ)*Real.sqrt n) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let T := Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))
  let s (m : ℕ) : ℝ := 1-1/((m:ℝ)+1)
  let D := Real.pi^2*(k:ℝ)+2*θ/modeRate k l
  have hD : 0 < D := hDpos
  have hT : 0 ≤ T := sqrt_nonneg _
  have hT2 : T^2=2*D := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hDpos.le)
  have hs (m : ℕ) : 0 ≤ s m ∧ s m < 1 := by
    have h : 0 < (m:ℝ)+1 := by positivity
    have h1 : 1/((m:ℝ)+1) ≤ 1 := (div_le_iff₀ h).2 (by push_cast; linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))])
    dsimp [s]; constructor <;> linarith [one_div_pos.mpr h]
  have hnat : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hsLim : Tendsto s atTop (𝓝 1) := by simpa [s] using (tendsto_const_nhds (x:=(1:ℝ))).sub hzero
  have hM : Tendsto (M k l θ) atTop (𝓝 D) := M_tendsto hk' l θ
  have hvalue : 1*T/2 - (1/D)^2*T^3/12*D = Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))/3 := by
    rw [pow_succ T 2,hT2]
    calc _ = T/3 := by field_simp; ring
         _ = _ := rfl
  have hL : Tendsto (fun m => leadP k l θ m (s m) T) atTop (𝓝 (Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))/3)) := by
    rw [← hvalue]
    exact (((hsLim.mul_const T).div_const 2).sub (((((hsLim.div hM hD.ne').pow 2).mul_const (T^3)).div_const 12).mul hM))
  obtain ⟨m,hm,hb'⟩ := ((eventually_gt_atTop l).and (hL.eventually (Ioi_mem_nhds hb))).exists
  exact fixed_fee hk ht hm (hs m).1 (hs m).2 hT hb'



lemma feeL_zero {k:ℕ} (hk:0<k) (l:ℕ) : feeL k l 0=Tilt.rate k := by
  unfold feeL Tilt.rate D;simp only [mul_zero,zero_div,add_zero]
  rw [show 2*(π^2*k)=π^2*(2*(k:ℝ)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pi_pos.le];ring
lemma feeL_deriv {k:ℕ} (hk:0<k) (l:ℕ) : HasDerivAt (feeL k l) (v k l) 0 := by
  let c:=modeRate k l;have hc:0<c:=rate_pos (by exact_mod_cast hk) _
  have hD:0<D k:=by unfold D;positivity
  have h:=((hasDerivAt_id' (0:ℝ)).const_mul 2 |>.div_const c).const_add (D k)
  apply (((h.const_mul 2).sqrt (by dsimp;positivity)).div_const 3).congr_deriv
  simp only [mul_zero,zero_div,add_zero,mul_one,v,c];field_simp
lemma admissible {k:ℕ} (hk:0<k) (l:ℕ) :
    ∀ᶠ t:ℝ in 𝓝 0,good l t ∧ 0<D k+2*t/modeRate k l := by
  have hs:0<strength l := div_pos (by norm_num) (oddFreq_pos _)
  have hD:0<D k:=by unfold D;positivity
  have h₁:∀ᶠ t:ℝ in 𝓝 0,good l t := Ioi_mem_nhds (neg_lt_zero.mpr hs)
  have hc:Continuous (fun t:ℝ=>D k+2*t/modeRate k l) := by fun_prop
  exact h₁.and (hc.continuousAt.tendsto.eventually (Ioi_mem_nhds (by simpa using hD)))

end AdS4CFT3.MassGas.Spectral

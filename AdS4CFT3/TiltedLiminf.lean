import AdS4CFT3.TiltedLowerPartition

/-! # Sharp liminf of the actual tilted finite-rank free energies
A finite spectral cutoff gives a valid uniform matrix-energy lower
bound before the thermodynamic limit. The cutoff is removed last. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology
def leadW (w k : ℝ) (m : ℕ) (s T : ℝ) : ℝ :=
  s*T/2 - (s/partialMass k m)^2*T^3/(12*gap w)*partialMass k m

theorem fixed_lower {w:ℝ} (hw:|w|<1) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {s T b : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) (hT : 0 ≤ T) (hb : b < leadW w k m s T) :
    ∀ᶠ n : ℕ in atTop, b < free k n w / ((n:ℝ)*Real.sqrt n) := by
  let X : ℝ := selfCost m/2 + Real.log (1/(Real.pi*k*(1-s)*(1-|w|)))
  let Y : ℝ := (s/partialMass k m)^2*T/2*boundaryCost k m
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => X/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnat)
  have h₂ : Tendsto (fun n : ℕ => Y/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hlim : Tendsto (fun n : ℕ => leadW w k m s T-X/Real.sqrt n-Y/(n:ℝ)) atTop
      (𝓝 (leadW w k m s T)) := by simpa using (tendsto_const_nhds.sub h₁).sub h₂
  filter_upwards [hlim.eventually (Ioi_mem_nhds hb), eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have hsN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  apply lt_of_lt_of_le (show b < leadW w k m s T-X/Real.sqrt n-Y/(n:ℝ) from hn)
  have h := free_lower hw hk hm n (show 0 ≤ T*Real.sqrt n from mul_nonneg hT (Real.sqrt_nonneg _)) hs hs'
  apply (le_div_iff₀ (mul_pos hnR hsN)).mpr
  apply le_trans _ h
  apply le_of_eq
  rw [sub_mul,sub_mul]
  have hX : X/Real.sqrt n*((n:ℝ)*Real.sqrt n)=X*n := by field_simp
  have hY : Y/(n:ℝ)*((n:ℝ)*Real.sqrt n)=Y*Real.sqrt n := by field_simp
  rw [hX,hY]
  have hcube : (T*Real.sqrt n)^3 = T^3*((n:ℝ)*Real.sqrt n) := by
    rw [mul_pow, pow_succ (Real.sqrt (n:ℝ)) 2,Real.sq_sqrt hnR.le]
  unfold cert leadW
  rw [hcube]
  dsimp only [X,Y]
  ring

/-- The sharp large-N lower bound for the exact Fredholm/reduced-matrix free energy,
without input about the quantum spectral Weyl law. Equivalently liminf F_N/N^(3/2)
is at least (π/3)√(2k). -/
theorem largeN_lower {w:ℝ} (hw:|w|<1) {k : ℕ} (hk : 0 < k) {b : ℝ}
    (hb : b < (Real.pi/3)*Real.sqrt (2*(k:ℝ)*gap w)) :
    ∀ᶠ n : ℕ in atTop, b < free k n w / ((n:ℝ)*Real.sqrt n) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hg:= (slopes hw).2.2
  let T := Real.pi*Real.sqrt (2*(k:ℝ)*gap w)
  let s (m : ℕ) : ℝ := 1-1/((m:ℝ)+1)
  let D := Real.pi^2*(k:ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hT2 : T^2=2*D*gap w := by
    unfold T D; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have hs (m : ℕ) : 0 ≤ s m ∧ s m < 1 := by
    have h : 0 < (m:ℝ)+1 := by positivity
    have h1 : 1/((m:ℝ)+1) ≤ 1 := (div_le_iff₀ h).2 (by push_cast; linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))])
    dsimp [s]; constructor <;> linarith [one_div_pos.mpr h]
  have hnat : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hsLim : Tendsto s atTop (𝓝 1) := by simpa [s] using (tendsto_const_nhds (x:=(1:ℝ))).sub hzero
  have hM : Tendsto (partialMass k) atTop (𝓝 D) := partialMass_tendsto hk'
  have hvalue : 1*T/2 - (1/D)^2*T^3/(12*gap w)*D = (Real.pi/3)*Real.sqrt (2*(k:ℝ)*gap w) := by
    rw [pow_succ T 2,hT2]
    calc _ = T/3 := by field_simp; ring
         _ = _ := by dsimp only [T]; ring
  have hL : Tendsto (fun m => leadW w k m (s m) T) atTop (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)*gap w))) := by
    rw [← hvalue]
    exact (((hsLim.mul_const T).div_const 2).sub (((((hsLim.div hM hD.ne').pow 2).mul_const (T^3)).div_const (12*gap w)).mul hM))
  obtain ⟨m,hm,hb'⟩ := ((eventually_gt_atTop (0:ℕ)).and (hL.eventually (Ioi_mem_nhds hb))).exists
  exact fixed_lower hw hk hm (hs m).1 (hs m).2 hT hb'
end AdS4CFT3.MassGas.Tilt

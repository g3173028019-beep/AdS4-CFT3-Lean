import AdS4CFT3.QuantumCoercivity
import AdS4CFT3.FermiGas

/-! # Lower free-energy bounds from the exact finite-N reduced ABJM integral

This part does not identify the classical phase count with any quantum spectrum.
It starts from the actual fermionic density determinant and its real matrix-gas
representation. Truncation discards only nonnegative modes off the collision set.
-/
noncomputable section
namespace AdS4CFT3.QuantumGas
open Set MeasureTheory Filter
open scoped Topology

def pairSum {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j

theorem pairSum_succ {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    pairSum f = (∑ j : Fin n, f 0 j.succ) + pairSum (fun i j : Fin n => f i.succ j.succ) := by
  unfold pairSum
  rw [Fin.sum_univ_succ]
  simp only [Finset.sum_filter, Fin.sum_univ_succ, lt_irrefl, Fin.not_lt_zero,
    ↓reduceIte, Fin.succ_pos, Fin.succ_lt_succ_iff, zero_add]

private theorem diagonal_pairs {n : ℕ} (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i)+2*pairSum f := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    rw [pairSum_succ]
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, f i.succ 0) = ∑ i : Fin n, f 0 i.succ :=
      Finset.sum_congr rfl fun i _ => hs _ _
    rw [hswap, ih (fun i j : Fin n => f i.succ j.succ) (fun i j => hs _ _)]
    ring

def modeRate (k : ℝ) (j : ℕ) := oddFreq j/k
def strength (j : ℕ) := 4/oddFreq j
def partialMass (k : ℝ) (m : ℕ) := ∑ j ∈ Finset.range m, 2*strength j/modeRate k j
def boundaryCost (k : ℝ) (m : ℕ) := ∑ j ∈ Finset.range m, strength j/(modeRate k j)^3
def selfCost (m : ℕ) := ∑ j ∈ Finset.range m, strength j

theorem partialMass_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (partialMass k) atTop (𝓝 (Real.pi^2*k)) := by
  have hm := odd_inv_square.mul_left (8*k)
  rw [show Real.pi^2*k=(8*k)*(Real.pi^2/8) by ring]
  apply HasSum.tendsto_sum_nat
  apply hm.congr_fun
  intro j
  unfold strength modeRate
  have := oddFreq_pos j
  field_simp
  norm_num

theorem partialMass_pos {k : ℝ} (hk : 0 < k) {m : ℕ} (hm : 0 < m) :
    0 < partialMass k m := by
  unfold partialMass
  apply Finset.sum_pos
  · intro j _; unfold strength modeRate; have := oddFreq_pos j; positivity
  · exact ⟨0,Finset.mem_range.mpr hm⟩

private theorem single_mode_bound {k A : ℝ} (hk : 0 < k) (hA : 0 ≤ A) {n : ℕ}
    (x : Fin n → ℝ) (v : ℝ) (j : ℕ) :
    v*(2*strength j/modeRate k j)/2*(∑ i, tent A (x i))
      -v^2*A/2*(strength j/modeRate k j^3)
      -v^2*A^3/12*(2*strength j/modeRate k j)
      -(n:ℝ)/2*strength j ≤ pairSum (fun i l => mode k j (x i - x l)) := by
  let c := modeRate k j
  let a := strength j
  have hc : 0 < c := div_pos (oddFreq_pos _) hk
  have ha : 0 < a := div_pos (by norm_num) (oddFreq_pos _)
  let K (i l : Fin n) := Real.exp (-c*|x i-x l|)
  have hS (i l : Fin n) : K i l = K l i := by unfold K; rw [abs_sub_comm]
  have hZ : (∑ i, ∑ l, K i l) = (n:ℝ)+2*pairSum K := by
    rw [diagonal_pairs K hS]; simp [K]
  have h := mul_le_mul_of_nonneg_left (exponential_tent_bound hc hA x (v/c)) ha.le
  change a*(_ - _) ≤ a*((∑ i, ∑ l, K i l)/2) at h
  rw [hZ] at h
  have hp : pairSum (fun i l => mode k j (x i - x l)) = a*pairSum K := by
    simp only [pairSum,mode,a,K,c,strength,modeRate,Finset.mul_sum]
  rw [hp]
  change v*(2*a/c)/2*_ - v^2*A/2*(a/c^3) - v^2*A^3/12*(2*a/c) -
    (n:ℝ)/2*a ≤ a*pairSum K
  field_simp at h ⊢
  nlinarith only [h]

/-- Sharp coefficient and explicit finite-configuration error; applies to the *exact* logarithm
of the pair factor. No empirical measure limit, equilibrium assumption, or Weyl law is postulated. -/
theorem interaction_tent_bound {k A : ℝ} (hk : 0 < k) (hA : 0 ≤ A) {n : ℕ}
    (x : Fin n → ℝ) (hx : Function.Injective x) (v : ℝ) (m : ℕ) :
    v*partialMass k m/2*(∑ i, tent A (x i))
      -v^2*A/2*boundaryCost k m -v^2*A^3/12*partialMass k m
      -(n:ℝ)/2*selfCost m ≤ pairSum (fun i j => interaction k (x i-x j)) := by
  have hb := Finset.sum_le_sum (s := Finset.range m) (fun j _ => single_mode_bound hk hA x v j)
  have hle : (∑ j ∈ Finset.range m, pairSum fun i l => mode k j (x i-x l)) ≤
      pairSum (fun i l => interaction k (x i-x l)) := by
    unfold pairSum
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro l hl
    have hil : i < l := (Finset.mem_filter.mp hl).2
    exact finite_modes_le hk (sub_ne_zero.mpr (fun h => hil.ne (hx h))) m
  apply le_trans _ (hb.trans hle)
  unfold partialMass boundaryCost selfCost
  simp only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div,Finset.sum_mul,
    mul_div_assoc]
  apply le_of_eq
  ring_nf
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
  ring

/-- Deterministic energy inequality in the rescaled linear trap. -/
theorem exact_trap_energy_lower {k A : ℝ} (hk : 0 < k) (hA : 0 ≤ A) {n m : ℕ}
    (hm : 0 < m) (x : Fin n → ℝ) (hx : Function.Injective x) (s : ℝ) (hs : 0 ≤ s) :
    s*(n:ℝ)*A/2 - (s/partialMass k m)^2*A/2*boundaryCost k m
      -(s/partialMass k m)^2*A^3/12*partialMass k m -(n:ℝ)/2*selfCost m ≤
      s/2*(∑ i, |x i|)+pairSum (fun i j => interaction k (x i-x j)) := by
  have h := interaction_tent_bound hk hA x hx (s/partialMass k m) m
  have hm' := partialMass_pos hk hm
  rw [div_mul_cancel₀ _ hm'.ne'] at h
  have ht : (n:ℝ)*A ≤ (∑ i, |x i|) + ∑ i, tent A (x i) := by
    rw [← Finset.sum_add_distrib]
    calc (n:ℝ)*A = ∑ _i : Fin n, A := by simp
         _ ≤ _ := Finset.sum_le_sum (fun i _ => by unfold tent; linarith [le_max_left (A-|x i|) 0])
  nlinarith only [h,mul_le_mul_of_nonneg_left ht hs]

#print axioms exact_trap_energy_lower

def matrixEnergy {n : ℕ} (k : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, AdS4CFT3.FermiGas.potential (x i)) + pairSum fun i j => interaction k (x i-x j)

theorem minor_eq_boltzmann {k n : ℕ} (hk : 0 < k) {x : Fin n → ℝ} (hx : Function.Injective x) :
    minor k x = (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-matrixEnergy k x) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw (y : ℝ) : weight k y = (4*Real.pi*(k:ℝ))⁻¹ * Real.exp (-AdS4CFT3.FermiGas.potential y) := by
    unfold weight boltz AdS4CFT3.FermiGas.potential
    rw [Real.exp_neg,Real.exp_log (by positivity)]; ring
  have hp : Real.exp (-pairSum (fun i j => interaction k (x i-x j))) =
      pairProd (fun i j => Real.tanh ((x j-x i)/(2*(k:ℝ))))^2 := by
    unfold pairProd pairSum
    simp only [← Finset.sum_neg_distrib,Real.exp_sum,← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro i _
    apply Finset.prod_congr rfl; intro j hj
    have hneq := (Finset.mem_filter.mp hj).2.ne
    rw [show interaction k (x i-x j) = interaction k (x j-x i) by
      unfold interaction; rw [abs_sub_comm]]
    exact exp_neg_interaction hk' (sub_ne_zero.mpr fun h => hneq (hx h.symm))
  rw [minor_eq_reduced hk]
  unfold reducedIntegrand matrixEnergy
  rw [neg_add_rev,Real.exp_add,hp]
  simp_rw [hw]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Real.exp_sum,Finset.sum_neg_distrib]
  ring

theorem minor_zero_of_collision {k n : ℕ} {x : Fin n → ℝ} (hx : ¬ Function.Injective x) :
    minor k x = 0 := by
  by_contra h0
  apply hx; intro i j hEq; by_contra hne
  apply h0
  apply Matrix.det_zero_of_row_eq hne
  funext l; simp [hEq]

theorem fredholm_pos {k : ℕ} (hk : 0 < k) (n : ℕ) : 0 < fredholmCoefficient k n := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let x (i : Fin n) : ℝ := i.val
  have hx : Function.Injective x := by
    intro i j h; apply Fin.ext; dsimp [x] at h; exact_mod_cast h
  have hpos : 0 < minor k x := by rw [minor_eq_boltzmann hk hx]; positivity
  unfold fredholmCoefficient
  exact div_pos (integral_pos_of_integrable_nonneg_ne_zero (continuous_minor hk)
    (minor_integrable hk) (fun y => (minor_bounds hk y).1) hpos.ne') (by positivity)

def certificate (k : ℝ) (m n : ℕ) (s A : ℝ) : ℝ :=
  s*(n:ℝ)*A/2 - (s/partialMass k m)^2*A/2*boundaryCost k m -
    (s/partialMass k m)^2*A^3/12*partialMass k m - (n:ℝ)/2*selfCost m

theorem minor_le_trap {k m n : ℕ} (hk : 0 < k) (hm : 0 < m) {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (x : Fin n → ℝ) :
    minor k x ≤ (4*Real.pi*(k:ℝ))⁻¹ ^ n *
      Real.exp (-certificate k m n s A - ((1-s)/2)*(∑ i, |x i|)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  by_cases hx : Function.Injective x
  · rw [minor_eq_boltzmann hk hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hl := exact_trap_energy_lower hk' hA hm x hx s hs
    have hp : (∑ i, |x i|)/2 ≤ ∑ i, AdS4CFT3.FermiGas.potential (x i) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum (fun i _ => (AdS4CFT3.FermiGas.potential_bounds (x i)).1)
    unfold certificate matrixEnergy
    linarith only [hl,hp]
  · rw [minor_zero_of_collision hx]
    positivity

private theorem exp_abs_integral {d : ℝ} (hd : 0 < d) :
    (∫ t : ℝ, Real.exp (-d*|t|)) = 2/d := by
  rw [integral_comp_abs (f := fun t : ℝ => Real.exp (-d*t)),
      integral_exp_mul_Ioi (neg_neg_of_pos hd),mul_zero,Real.exp_zero]
  field_simp

private theorem exp_abs_integrable {d : ℝ} (hd : 0 < d) : Integrable (fun t : ℝ => Real.exp (-d*|t|)) := by
  by_contra h; have he := integral_undef h; rw [exp_abs_integral hd] at he
  exact (by positivity : 0 < 2/d).ne' he

/-- Upper bound on the *actual convergent finite-N partition integral*, retaining an arbitrary
fraction `1-s` of the linear trap for tail integration. -/
theorem fredholm_le_certificate {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hs' : s < 1) :
    fredholmCoefficient k n ≤
      Real.exp (-certificate k m n s A) * (1/(Real.pi*k*(1-s)))^n/(n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let d : ℝ := (1-s)/2
  let pref : ℝ := (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-certificate k m n s A)
  have hd : 0 < d := by dsimp [d]; linarith
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-d*|x i|)) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (y : ℝ) => Real.exp (-d*|y|))
      (μ := fun _ : Fin n => volume) (fun _ => exp_abs_integrable hd)
  have hmany (x : Fin n → ℝ) : (∏ i, Real.exp (-d*|x i|)) = Real.exp (-d*(∑ i, |x i|)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hmj (x : Fin n → ℝ) : minor k x ≤ pref * ∏ i, Real.exp (-d*|x i|) := by
    apply (minor_le_trap hk hm hA hs x).trans_eq
    rw [hmany]
    dsimp only [pref]
    rw [show -certificate k m n s A - (1-s)/2*(∑ i, |x i|) =
        -certificate k m n s A+(-d*(∑ i, |x i|)) by dsimp [d]; ring,Real.exp_add]
    ring
  have hv : (∫ x : Fin n → ℝ, pref * ∏ i, Real.exp (-d*|x i|)) = pref*(2/d)^n := by
    rw [integral_const_mul,integral_fintype_prod_volume_eq_pow (ι := Fin n)
      (fun t : ℝ => Real.exp (-d*|t|)),exp_abs_integral hd,Fintype.card_fin]
  have hfactor : (4*Real.pi*(k:ℝ))⁻¹ * (2/d) = 1/(Real.pi*k*(1-s)) := by
    dsimp only [d]
    field_simp
    ring
  have hc : pref*(2/d)^n = Real.exp (-certificate k m n s A) * (1/(Real.pi*k*(1-s)))^n := by
    rw [← hfactor,mul_pow]; dsimp only [pref]; ring
  exact div_le_div_of_nonneg_right ((integral_mono (minor_integrable hk) (hp.const_mul pref)
    hmj).trans_eq (hv.trans hc)) (by positivity)

#print axioms fredholm_le_certificate

/-- Canonical quantum free energy attached to the exact finite-dimensional integral. -/
def canonicalFree (k n : ℕ) : ℝ := -Real.log (fredholmCoefficient k n)

theorem free_ge_certificate {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hs' : s < 1) :
    certificate k m n s A - (n:ℝ)*Real.log (1/(Real.pi*k*(1-s))) ≤ canonicalFree k n := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq : 0 < 1/(Real.pi*k*(1-s)) := by positivity
  have h := (fredholm_le_certificate hk hm n hA hs hs').trans
    (div_le_self (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq.le _)) hf)
  have hlog := Real.log_le_log (fredholm_pos hk n) h
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hq _).ne',Real.log_exp,Real.log_pow] at hlog
  unfold canonicalFree
  linarith only [hlog]

def lead (k : ℝ) (m : ℕ) (s T : ℝ) : ℝ :=
  s*T/2 - (s/partialMass k m)^2*T^3/12*partialMass k m

theorem fixed_cutoff_eventual_lower {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {s T b : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) (hT : 0 ≤ T) (hb : b < lead k m s T) :
    ∀ᶠ n : ℕ in atTop, b < canonicalFree k n / ((n:ℝ)*Real.sqrt n) := by
  let X : ℝ := selfCost m/2 + Real.log (1/(Real.pi*k*(1-s)))
  let Y : ℝ := (s/partialMass k m)^2*T/2*boundaryCost k m
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => X/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnat)
  have h₂ : Tendsto (fun n : ℕ => Y/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hlim : Tendsto (fun n : ℕ => lead k m s T-X/Real.sqrt n-Y/(n:ℝ)) atTop
      (𝓝 (lead k m s T)) := by simpa using (tendsto_const_nhds.sub h₁).sub h₂
  filter_upwards [hlim.eventually (Ioi_mem_nhds hb), eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have hsN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  apply lt_of_lt_of_le (show b < lead k m s T-X/Real.sqrt n-Y/(n:ℝ) from hn)
  have h := free_ge_certificate hk hm n (show 0 ≤ T*Real.sqrt n from mul_nonneg hT (Real.sqrt_nonneg _)) hs hs'
  apply (le_div_iff₀ (mul_pos hnR hsN)).mpr
  apply le_trans _ h
  apply le_of_eq
  rw [sub_mul,sub_mul]
  have hX : X/Real.sqrt n*((n:ℝ)*Real.sqrt n)=X*n := by field_simp
  have hY : Y/(n:ℝ)*((n:ℝ)*Real.sqrt n)=Y*Real.sqrt n := by field_simp
  rw [hX,hY]
  have hcube : (T*Real.sqrt n)^3 = T^3*((n:ℝ)*Real.sqrt n) := by
    rw [mul_pow, pow_succ (Real.sqrt (n:ℝ)) 2,Real.sq_sqrt hnR.le]
  unfold certificate lead
  rw [hcube]
  dsimp only [X,Y]
  ring

/-- The sharp large-N lower bound for the exact Fredholm/reduced-matrix free energy,
without input about the quantum spectral Weyl law. Equivalently liminf F_N/N^(3/2)
is at least (π/3)√(2k). -/
theorem canonical_free_eventual_lower {k : ℕ} (hk : 0 < k) {b : ℝ}
    (hb : b < (Real.pi/3)*Real.sqrt (2*(k:ℝ))) :
    ∀ᶠ n : ℕ in atTop, b < canonicalFree k n / ((n:ℝ)*Real.sqrt n) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let T := Real.pi*Real.sqrt (2*(k:ℝ))
  let s (m : ℕ) : ℝ := 1-1/((m:ℝ)+1)
  let D := Real.pi^2*(k:ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hT2 : T^2=2*D := by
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
  have hvalue : 1*T/2 - (1/D)^2*T^3/12*D = (Real.pi/3)*Real.sqrt (2*(k:ℝ)) := by
    rw [pow_succ T 2,hT2]
    calc _ = T/3 := by field_simp; ring
         _ = _ := by dsimp only [T]; ring
  have hL : Tendsto (fun m => lead k m (s m) T) atTop (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)))) := by
    rw [← hvalue]
    exact (((hsLim.mul_const T).div_const 2).sub (((((hsLim.div hM hD.ne').pow 2).mul_const (T^3)).div_const 12).mul hM))
  obtain ⟨m,hm,hb'⟩ := ((eventually_gt_atTop (0:ℕ)).and (hL.eventually (Ioi_mem_nhds hb))).exists
  exact fixed_cutoff_eventual_lower hk hm (hs m).1 (hs m).2 hT hb'

#print axioms canonical_free_eventual_lower
/-! Reusable exact finite-particle identities, preserving the original proof objects. -/
alias diagonal_pair_decomposition := diagonal_pairs
alias exp_abs_integral_posRate := exp_abs_integral
alias exp_abs_integrable_posRate := exp_abs_integrable

end AdS4CFT3.QuantumGas

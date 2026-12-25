import AdS4CFT3.TiltedEnergyLower

/-! # Finite-N global upper bound of the real tilted partition. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology

def cert (w k:ℝ) (m n:ℕ) (s A:ℝ) :=
  s*(n:ℝ)*A/2-(s/partialMass k m)^2*A/2*boundaryCost k m-
    (s/partialMass k m)^2*A^3/(12*gap w)*partialMass k m-(n:ℝ)/2*selfCost m

lemma trap_sum {n:ℕ} (w:ℝ) (x:Vec n) :
    (∑i,trap w (x i))=(∑i,|x i|)-w*total x := by simp [trap,total,Finset.sum_sub_distrib,Finset.mul_sum]

theorem mask_lower {w:ℝ} (hw:|w|<1) {k m n:ℕ} (hk:0<k) (hm:0<m) {A s:ℝ}
    (hA:0≤A) (hs:0≤s) (hs':s≤1) (x:Vec n) :
    maskedMinor k w x≤(4*π*(k:ℝ))⁻¹^n * exp (-cert w k m n s A-(1-s)*(1-|w|)/2*(∑i,|x i|)) := by
  by_cases hx:Function.Injective x
  · rw [energy_eq hk hx];apply mul_le_mul_of_nonneg_left _ (by positivity);apply exp_le_exp.mpr
    have h:=trap_energy_W hw (by exact_mod_cast hk : 0<(k:ℝ)) hA hm x hx s hs
    have hp : (∑i,|x i|)/2 ≤ ∑i,AdS4CFT3.FermiGas.potential (x i) := by
      rw [Finset.sum_div];exact Finset.sum_le_sum (fun i _=>(AdS4CFT3.FermiGas.potential_bounds _).1)
    have ht:(1-|w|)*(∑i,|x i|)≤∑i,trap w (x i) := by rw [Finset.mul_sum];exact Finset.sum_le_sum fun i _=>trap_lo w (x i)
    have hmj:=mul_le_mul_of_nonneg_left ht (show 0≤(1-s)/2 by linarith)
    rw [trap_sum] at h hmj;unfold matrixEnergy cert;nlinarith only [h,hp,hmj]
  · rw [maskedMinor,minor_zero_of_collision hx,mul_zero];positivity

theorem Zupper {w:ℝ} (hw:|w|<1) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hs' : s < 1) :
    Z k n w ≤
      Real.exp (-cert w k m n s A) * (1/(Real.pi*k*(1-s)*(1-|w|)))^n/(n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let d : ℝ := (1-s)*(1-|w|)/2
  let pref : ℝ := (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-cert w k m n s A)
  have hd : 0 < d := by dsimp [d];positivity
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-d*|x i|)) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (y : ℝ) => Real.exp (-d*|y|))
      (μ := fun _ : Fin n => volume) (fun _ => exp_abs_integrable_posRate hd)
  have hmany (x : Fin n → ℝ) : (∏ i, Real.exp (-d*|x i|)) = Real.exp (-d*(∑ i, |x i|)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hmj (x : Fin n → ℝ) : maskedMinor k w x ≤ pref * ∏ i, Real.exp (-d*|x i|) := by
    apply (mask_lower hw hk hm hA hs hs'.le x).trans_eq
    rw [hmany]
    dsimp only [pref]
    rw [show -cert w k m n s A - (1-s)*(1-|w|)/2*(∑ i, |x i|) =
        -cert w k m n s A+(-d*(∑ i, |x i|)) by dsimp [d]; ring,Real.exp_add]
    ring
  have hv : (∫ x : Fin n → ℝ, pref * ∏ i, Real.exp (-d*|x i|)) = pref*(2/d)^n := by
    rw [integral_const_mul,integral_fintype_prod_volume_eq_pow (ι := Fin n)
      (fun t : ℝ => Real.exp (-d*|t|)),exp_abs_integral_posRate hd,Fintype.card_fin]
  have hw' : 0<1-|w| := sub_pos.mpr hw
  have hfactor : (4*Real.pi*(k:ℝ))⁻¹ * (2/d) = 1/(Real.pi*k*(1-s)*(1-|w|)) := by
    dsimp only [d]
    field_simp
    ring
  have hc : pref*(2/d)^n = Real.exp (-cert w k m n s A) * (1/(Real.pi*k*(1-s)*(1-|w|)))^n := by
    rw [← hfactor,mul_pow]; dsimp only [pref]; ring
  exact div_le_div_of_nonneg_right ((integral_mono (mask_int hk n hw) (hp.const_mul pref)
    hmj).trans_eq (hv.trans hc)) (by positivity)

#print axioms fredholm_le_certificate



theorem free_lower {w:ℝ} (hw:|w|<1) {k m:ℕ} (hk:0<k) (hm:0<m) (n:ℕ) {A s:ℝ}
    (hA:0≤A) (hs:0≤s) (hs':s<1) :
    cert w k m n s A-(n:ℝ)*log (1/(π*k*(1-s)*(1-|w|)))≤free k n w := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hf : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq : 0<1/(π*k*(1-s)*(1-|w|)) := by positivity
  have h:=(Zupper hw hk hm n hA hs hs').trans (div_le_self (mul_nonneg (exp_pos _).le (pow_nonneg hq.le _)) hf)
  have H:=Real.log_le_log (Zpos hk n hw) h
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hq _).ne',Real.log_exp,Real.log_pow] at H
  unfold free;linarith

end AdS4CFT3.MassGas.Tilt

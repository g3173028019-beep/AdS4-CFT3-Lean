import AdS4CFT3.MixedCoercive
import AdS4CFT3.MixedModel
import AdS4CFT3.TiltedLowerPartition
/-! # Finite-rank mixed canonical free-energy lower bound -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology
theorem mask_lower {w a:ℝ} (hw:|w|<1) (ha:0≤a) {k m n:ℕ} (hk:0<k) (hm:0<m) {A s:ℝ}
    (hA:0<A) (hs:0≤s) (hs':s≤1) (x:Vec n) :
    mask w a k x≤(4*π*(k:ℝ))⁻¹^n * exp (-cert w k a m n s A-(1-s)*(1-|w|)/2*(∑i,|x i|)) := by
  by_cases hx:Function.Injective x
  · rw [mask_boltz hk hx];apply mul_le_mul_of_nonneg_left _ (by positivity);apply exp_le_exp.mpr
    have h:=energy_bound hw ha (by exact_mod_cast hk : 0<(k:ℝ)) hA hm x hx s hs
    have hp : (∑i,|x i|)/2 ≤ ∑i,AdS4CFT3.FermiGas.potential (x i) := by
      rw [Finset.sum_div];exact Finset.sum_le_sum (fun i _=>(AdS4CFT3.FermiGas.potential_bounds _).1)
    have ht:(1-|w|)*(∑i,|x i|)≤∑i,Tilt.trap w (x i) := by rw [Finset.mul_sum];exact Finset.sum_le_sum fun i _=>Tilt.trap_lo w (x i)
    have hmj:=mul_le_mul_of_nonneg_left ht (show 0≤(1-s)/2 by linarith)
    rw [Tilt.trap_sum] at h hmj;unfold matrixEnergy;nlinarith only [h,hp,hmj]
  · rw [mask,Tilt.maskedMinor,minor_zero_of_collision hx,mul_zero,zero_mul];positivity

theorem Zupper {w a:ℝ} (hw:|w|<1) (ha:0≤a) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) {A s : ℝ}
    (hA : 0 < A) (hs : 0 ≤ s) (hs' : s < 1) :
    Z w a k n ≤
      Real.exp (-cert w k a m n s A) * (1/(Real.pi*k*(1-s)*(1-|w|)))^n/(n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let d : ℝ := (1-s)*(1-|w|)/2
  let pref : ℝ := (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-cert w k a m n s A)
  have hd : 0 < d := by dsimp [d];positivity
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-d*|x i|)) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (y : ℝ) => Real.exp (-d*|y|))
      (μ := fun _ : Fin n => volume) (fun _ => exp_abs_integrable_posRate hd)
  have hmany (x : Fin n → ℝ) : (∏ i, Real.exp (-d*|x i|)) = Real.exp (-d*(∑ i, |x i|)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hmj (x : Fin n → ℝ) : mask w a k x ≤ pref * ∏ i, Real.exp (-d*|x i|) := by
    apply (mask_lower hw ha hk hm hA hs hs'.le x).trans_eq
    rw [hmany]
    dsimp only [pref]
    rw [show -cert w k a m n s A - (1-s)*(1-|w|)/2*(∑ i, |x i|) =
        -cert w k a m n s A+(-d*(∑ i, |x i|)) by dsimp [d]; ring,Real.exp_add]
    ring
  have hv : (∫ x : Fin n → ℝ, pref * ∏ i, Real.exp (-d*|x i|)) = pref*(2/d)^n := by
    rw [integral_const_mul,integral_fintype_prod_volume_eq_pow (ι := Fin n)
      (fun t : ℝ => Real.exp (-d*|t|)),exp_abs_integral_posRate hd,Fintype.card_fin]
  have hw' : 0<1-|w| := sub_pos.mpr hw
  have hfactor : (4*Real.pi*(k:ℝ))⁻¹ * (2/d) = 1/(Real.pi*k*(1-s)*(1-|w|)) := by
    dsimp only [d]
    field_simp
    ring
  have hc : pref*(2/d)^n = Real.exp (-cert w k a m n s A) * (1/(Real.pi*k*(1-s)*(1-|w|)))^n := by
    rw [← hfactor,mul_pow]; dsimp only [pref]; ring
  exact div_le_div_of_nonneg_right ((integral_mono (Mixed.mask_int hk hw a n) (hp.const_mul pref)
    hmj).trans_eq (hv.trans hc)) (by positivity)





theorem free_lower {w a:ℝ} (hw:|w|<1) (ha:0≤a) {k m:ℕ} (hk:0<k) (hm:0<m) (n:ℕ) {A s:ℝ}
    (hA:0<A) (hs:0≤s) (hs':s<1) :
    cert w k a m n s A-(n:ℝ)*log (1/(π*k*(1-s)*(1-|w|)))≤free w a k n := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hf : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq : 0<1/(π*k*(1-s)*(1-|w|)) := by positivity
  have h:=(Zupper hw ha hk hm n hA hs hs').trans (div_le_self (mul_nonneg (exp_pos _).le (pow_nonneg hq.le _)) hf)
  have H:=Real.log_le_log (Zpos hk hw a n) h
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hq _).ne',Real.log_exp,Real.log_pow] at H
  unfold free;linarith

end AdS4CFT3.MassGas.Mixed

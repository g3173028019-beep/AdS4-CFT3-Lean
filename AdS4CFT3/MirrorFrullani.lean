import AdS4CFT3.CenteredStressLimit
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

/-! # Positive Gram factor of the complete real-mass pair potential
On logarithmic coordinates a difference of two Gumbel distribution functions
has exactly computable mass and overlap, by Frullani's integral. -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

def fr (p q t:ℝ) := exp (-p*exp t)-exp (-q*exp t)
lemma fr_nonneg {p q:ℝ} (hpq:p≤q) (t:ℝ) : 0≤fr p q t := sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) (exp_pos t).le]))
lemma fr_bound {p q:ℝ} (hp:0<p) (h:p≤q) (t:ℝ) :
    fr p q t≤(q+p⁻¹)*exp (-|t|) := by
  have hq:=hp.trans_le h
  have he:=exp_pos t
  by_cases ht:0≤t
  · rw [abs_of_nonneg ht,exp_neg]
    have hu:0<p*exp t:=mul_pos hp he
    have h1:exp (-(p*exp t))≤(p*exp t)⁻¹ := by
      rw [exp_neg];apply inv_anti₀ hu;linarith only [Real.add_one_le_exp (p*exp t)]
    unfold fr;rw [neg_mul];rw [mul_inv_rev] at h1
    nlinarith only [h1,(exp_pos (-q*exp t)).le,mul_nonneg hq.le (inv_nonneg.mpr he.le)]
  · rw [abs_of_nonpos (le_of_not_ge ht),neg_neg];unfold fr
    have h1:exp (-p*exp t)≤1:=exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hp.le he.le])
    have h2:=Real.add_one_le_exp (-q*exp t)
    nlinarith only [h1,h2,mul_nonneg (inv_nonneg.mpr hp.le) he.le]

lemma fr_int {p q:ℝ} (hp:0<p) (hpq:p≤q) : Integrable (fr p q) := by
  have hI:Integrable (fun t:ℝ=>exp (-|t|)) := by simpa using exp_abs_integrable_posRate (show (0:ℝ)<1 by norm_num)
  apply (hI.const_mul (q+p⁻¹)).mono' (show Continuous (fr p q) by unfold fr;fun_prop).aestronglyMeasurable
  exact .of_forall fun t=>by rw [Real.norm_of_nonneg (fr_nonneg hpq t)];exact fr_bound hp hpq t

lemma fr_moment {p q:ℝ} (hp:0<p) (hpq:p≤q) : Integrable (fun t:ℝ=>|t| *fr p q t) := by
  have hI:=exp_abs_integrable_posRate (show (0:ℝ)<1/2 by norm_num)
  apply (hI.const_mul (2*(q+p⁻¹))).mono' (show Continuous (fun t:ℝ=>|t| *fr p q t) by unfold fr;fun_prop).aestronglyMeasurable
  apply Eventually.of_forall;intro t;rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (fr_nonneg hpq _))]
  have ht:|t|≤2*exp (|t|/2) := by linarith only [Real.add_one_le_exp (|t|/2)]
  have H:=mul_le_mul ht (fr_bound hp hpq t) (fr_nonneg hpq _) (mul_nonneg (by norm_num) (exp_pos _).le)
  apply H.trans_eq
  calc _ = (2*(q+p⁻¹))*(exp (|t|/2)*exp (-|t|)) := by ring
       _ = _ := by rw [←exp_add];congr 2;ring

lemma fr_integral {p q:ℝ} (hp:0<p) (hpq:p≤q) : (∫t,fr p q t)=log (q/p) := by
  have hq:=hp.trans_le hpq
  let f (s:ℝ):=exp (-s)
  let g (s:ℝ):=s⁻¹ • (f (p*s)-f (q*s))
  have he : (fun t:ℝ=>exp t • g (exp t))=fr p q := by funext t;unfold g f fr;simp only [smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',one_mul,neg_mul]
  have hI:IntegrableOn g (Ioi 0) := (MeasureTheory.integrable_comp_exp g).mp (he.symm ▸ fr_int hp hpq)
  have hc:Continuous f := by unfold f;fun_prop
  have h0:Tendsto f (𝓝[>] 0) (𝓝 1) := by simpa [f] using (hc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hi:Tendsto f atTop (𝓝 0) := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have H:=Frullani.integral_Ioi_eq (hc.locallyIntegrable.locallyIntegrableOn (Ioi 0)) hp hq h0 hi hI
  rw [←he,MeasureTheory.integral_comp_exp];simpa [g] using H

def low (a:ℝ) := exp (-a)
def high (a:ℝ) := exp a
def feat (a t:ℝ) := fr (low a) (high a) t
lemma ordered {a:ℝ} (ha:0≤a) : low a≤high a := exp_le_exp.mpr (by linarith)
lemma feat_pos {a:ℝ} (ha:0≤a) (t:ℝ) : 0≤feat a t := fr_nonneg (ordered ha) t
lemma feat_int {a:ℝ} (ha:0≤a) : Integrable (feat a) := fr_int (exp_pos _) (ordered ha)
lemma feat_moment {a:ℝ} (ha:0≤a) : Integrable (fun t:ℝ=>|t| *feat a t) := fr_moment (exp_pos _) (ordered ha)
lemma feat_mass {a:ℝ} (ha:0≤a) : (∫t,feat a t)=2*a := by
  rw [show feat a=fr (low a) (high a) by rfl,fr_integral (p:=low a) (q:=high a) (exp_pos _) (ordered ha)]
  unfold high low;rw [log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp];ring

end AdS4CFT3.MassGas.RealMass

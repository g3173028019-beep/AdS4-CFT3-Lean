import AdS4CFT3.SpectralPerturbation
/-! # Jensen certificate for the expected pair profile in the original ensemble
No differentiation is taken at this stage. The inequality holds on both sides
of the origin of a single spectral-mode source. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

def E (k n l:ℕ) := ∫x:Vec n,y k l x ∂ensemble k n
def mask {n:ℕ} (k l:ℕ) (θ:ℝ) (x:Vec n) := minor k x*exp (-θ*y k l x)
lemma y_cont (k:ℝ) (n l:ℕ) : Continuous (@y n k l) := by unfold y pairSum profile;fun_prop
lemma y_bounds {k:ℝ} (hk:0<k) {n:ℕ} (l:ℕ) (x:Vec n) : 0≤y k l x ∧ y k l x≤(n:ℝ)^2 := by
  have hh (i j:Fin n): profile k l (x i-x j)≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos hk _).le) (abs_nonneg _))
  unfold y pairSum;constructor
  · exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>(exp_pos _).le
  · calc _ ≤ ∑i:Fin n,∑_j∈Finset.univ.filter (i<·),(1:ℝ) := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hh i j))
         _ ≤ ∑_i:Fin n,∑_j:Fin n,(1:ℝ) := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by norm_num))
         _ = _ := by simp [sq]

lemma exp_bound {k:ℕ} (hk:0<k) (n l:ℕ) (θ:ℝ) (x:Vec n) :
    exp (-θ*y k l x)≤exp (|θ| *(n:ℝ)^2) := by
  have hy:=y_bounds (by exact_mod_cast hk : 0<(k:ℝ)) l x
  apply exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (neg_le_abs θ) hy.1).trans (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))
lemma mask_int {k:ℕ} (hk:0<k) (n l:ℕ) (θ:ℝ) : Integrable (@mask n k l θ) := by
  have hc:Continuous (@mask n k l θ) := (continuous_minor hk).mul (continuous_exp.comp (continuous_const.mul (y_cont k n l)))
  apply ((minor_integrable (n:=n) hk).mul_const (exp (|θ| *(n:ℝ)^2))).mono' hc.aestronglyMeasurable
  exact .of_forall fun x=>by rw [Real.norm_of_nonneg (show 0≤mask k l θ x from mul_nonneg (minor_bounds hk _).1 (exp_pos _).le)]
                             exact mul_le_mul_of_nonneg_left (exp_bound hk n l θ x) (minor_bounds hk x).1

lemma Jensen {k:ℕ} (hk:0<k) (n l:ℕ) (θ:ℝ) :
    fredholmCoefficient k n * exp (-θ*E k n l) ≤ (∫x:Vec n,mask k l θ x)/(n.factorial:ℝ) := by
  let := probability hk n; let μ:=ensemble k n
  have hy:=y_bounds (n:=n) (by exact_mod_cast hk : 0<(k:ℝ)) l
  have hI : Integrable (@y n k l) μ := (integrable_const (μ:=μ) ((n:ℝ)^2)).mono' (y_cont k n l).aestronglyMeasurable
    (.of_forall fun x=>by rw [Real.norm_of_nonneg (hy x).1];exact (hy x).2)
  have hJ : Integrable (fun x:Vec n=>exp (-θ*y k l x)) μ := (integrable_const (μ:=μ) (exp (|θ| *(n:ℝ)^2))).mono'
    (continuous_exp.comp (continuous_const.mul (y_cont k n l))).aestronglyMeasurable
    (.of_forall fun x=>by rw [Real.norm_of_nonneg (exp_pos _).le];exact exp_bound hk n l θ x)
  have H:=convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (.of_forall fun x:Vec n=>Set.mem_univ (-θ*y k l x)) (hI.const_mul (-θ)) hJ
  change exp (∫x:Vec n,(-θ)*y k l x ∂ensemble k n)≤∫x:Vec n,exp (-θ*y k l x) ∂ensemble k n at H
  rw [integral_const_mul] at H
  change exp (-θ*E k n l)≤∫x:Vec n,exp (-θ*y k l x) ∂ensemble k n at H
  rw [ensemble_integral (f:=fun x:Vec n=>exp (-θ*y k l x)) hk] at H
  have hh (x:Vec n) : (minor k x/mass k n) • exp (-θ*y k l x)=mask k l θ x/mass k n := by unfold mask;rw [smul_eq_mul];ring
  simp_rw [hh,integral_div] at H
  have H':=mul_le_mul_of_nonneg_left H (fredholm_pos hk n).le
  apply H'.trans_eq;change (mass k n/(n.factorial:ℝ))*( _ /mass k n)=_
  field_simp [(mass_pos hk n).ne']

lemma mask_le {k l m n:ℕ} (hk:0<k) {θ:ℝ} (ht:good l θ) (hl:l<m) {A s:ℝ}
    (hA:0≤A) (hs:0≤s) (x:Vec n) :
    mask k l θ x≤(4*π*(k:ℝ))⁻¹^n*exp (-cert k l θ m n s A-(1-s)/2*(∑i,|x i|)) := by
  by_cases hx:Function.Injective x
  · rw [mask,minor_eq_boltzmann hk hx,mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity);apply exp_le_exp.mpr
    have H:=trap_bound (by exact_mod_cast hk : 0<(k:ℝ)) hA ht hl x hx s hs
    have hp : (∑i,|x i|)/2≤∑i,AdS4CFT3.FermiGas.potential (x i) := by
      rw [Finset.sum_div];exact Finset.sum_le_sum fun i _=>(AdS4CFT3.FermiGas.potential_bounds _).1
    unfold matrixEnergy;linarith only [H,hp]
  · rw [mask,minor_zero_of_collision hx,zero_mul];positivity

theorem integral_le {k l m : ℕ} (hk : 0 < k) {θ:ℝ} (ht:good l θ) (hl:l<m) (n : ℕ) {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hs' : s < 1) :
    (∫x:Vec n,mask k l θ x)/(n.factorial:ℝ) ≤
      Real.exp (-cert k l θ m n s A) * (1/(Real.pi*k*(1-s)))^n/(n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let d : ℝ := (1-s)/2
  let pref : ℝ := (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-cert k l θ m n s A)
  have hd : 0 < d := by dsimp [d]; linarith
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-d*|x i|)) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (y : ℝ) => Real.exp (-d*|y|))
      (μ := fun _ : Fin n => volume) (fun _ => exp_abs_integrable_posRate hd)
  have hmany (x : Fin n → ℝ) : (∏ i, Real.exp (-d*|x i|)) = Real.exp (-d*(∑ i, |x i|)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hmj (x : Fin n → ℝ) : mask k l θ x ≤ pref * ∏ i, Real.exp (-d*|x i|) := by
    apply (mask_le hk ht hl hA hs x).trans_eq
    rw [hmany]
    dsimp only [pref]
    rw [show -cert k l θ m n s A - (1-s)/2*(∑ i, |x i|) =
        -cert k l θ m n s A+(-d*(∑ i, |x i|)) by dsimp [d]; ring,Real.exp_add]
    ring
  have hv : (∫ x : Fin n → ℝ, pref * ∏ i, Real.exp (-d*|x i|)) = pref*(2/d)^n := by
    rw [integral_const_mul,integral_fintype_prod_volume_eq_pow (ι := Fin n)
      (fun t : ℝ => Real.exp (-d*|t|)),exp_abs_integral_posRate hd,Fintype.card_fin]
  have hfactor : (4*Real.pi*(k:ℝ))⁻¹ * (2/d) = 1/(Real.pi*k*(1-s)) := by
    dsimp only [d]
    field_simp
    ring
  have hc : pref*(2/d)^n = Real.exp (-cert k l θ m n s A) * (1/(Real.pi*k*(1-s)))^n := by
    rw [← hfactor,mul_pow]; dsimp only [pref]; ring
  exact div_le_div_of_nonneg_right ((integral_mono (mask_int hk n l θ) (hp.const_mul pref)
    hmj).trans_eq (hv.trans hc)) (by positivity)


theorem lower {k l m:ℕ} (hk:0<k) {θ:ℝ} (ht:good l θ) (hl:l<m) (n:ℕ) {A s:ℝ}
    (hA:0≤A) (hs:0≤s) (hs':s<1) :
    cert k l θ m n s A-(n:ℝ)*log (1/(π*k*(1-s)))≤canonicalFree k n+θ*E k n l := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hf:1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq:0<1/(π*k*(1-s)) := by positivity
  have h:=((Jensen hk n l θ).trans (integral_le hk ht hl n hA hs hs')).trans (div_le_self (mul_nonneg (exp_pos _).le (pow_nonneg hq.le _)) hf)
  have H:=log_le_log (mul_pos (fredholm_pos hk n) (exp_pos _)) h
  rw [log_mul (fredholm_pos hk n).ne' (exp_pos _).ne',log_mul (exp_pos _).ne' (pow_pos hq _).ne',log_exp,log_exp,log_pow] at H
  unfold canonicalFree;linarith

end AdS4CFT3.MassGas.Spectral

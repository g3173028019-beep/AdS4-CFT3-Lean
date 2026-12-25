import AdS4CFT3.RealMassTrial
import AdS4CFT3.TiltedUpperPartition
/-! # Jensen upper bound for the actual fixed real-mass free energy -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

def potential (a t:ℝ) := AdS4CFT3.FermiGas.potential t+log (cosh a)
lemma pot_meas (a:ℝ) : Measurable (potential a) := by unfold potential AdS4CFT3.FermiGas.potential;fun_prop
lemma pot_nneg (a t:ℝ) : 0≤potential a t := add_nonneg (le_trans (by positivity) (AdS4CFT3.FermiGas.potential_bounds t).1) (log_nonneg (one_le_cosh _))
lemma pot_expect (a:ℝ) {A:ℝ} (hA:0<A) :
    Integrable (potential a) (trialMeasure A) ∧ (∫t,potential a t ∂trialMeasure A)≤A/6+log 2+log (cosh a) := by
  let := trial_probability hA
  have H:=trial_potential_energy hA;refine ⟨H.1.add (integrable_const _),?_⟩
  unfold potential;rw [integral_add H.1 (integrable_const _),integral_const,probReal_univ,one_smul];linarith only [H.2]
def energy {n:ℕ} (a k:ℝ) (x:Vec n) := (∑i,potential a (x i))+pairSum (fun i j=>pair k a (x i-x j))
lemma energy_relation {n:ℕ} (a k:ℝ) (x:Vec n) : energy a k x=matrixEnergy k x+delta a k x := by
  simp only [energy,potential,pair,matrixEnergy,delta,pairSum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
lemma energy_nonneg {k n:ℕ} (a:ℝ) (hk:0<k) (x:Vec n) : 0≤energy a (k:ℝ) x :=
  add_nonneg (Finset.sum_nonneg fun i _=>pot_nneg _ _) (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>pair_nonneg (by exact_mod_cast hk) _ _)
def ceiling (a k:ℝ) (n:ℕ) (A:ℝ) := (n:ℝ)*(A/6+Real.log 2+log (cosh a))+(n:ℝ)^2/2*(full k a*(2/(3*A)))
theorem expectedEnergy {a:ℝ} (ha:0≤a) {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Integrable (energy (n:=n) a k) (trialProduct A n) ∧
    (∫ x, energy a k x ∂trialProduct A n) ≤ ceiling a k n A := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let := trial_probability hA
  let μ := trialMeasure A
  have hV:=pot_meas a
  have hM : Measurable (fun z : ℝ×ℝ => pair k a (z.1-z.2)) :=
    (pair_meas k a).comp (measurable_fst.sub measurable_snd)
  have hP := pot_expect a hA
  have hW := pair_expectation hk' ha hA
  have hvI (i : Fin n) : Integrable (fun x : Fin n → ℝ => (potential a) (x i)) (trialProduct A n) :=
    (measurePreserving_eval (fun _ : Fin n => trialMeasure A) i).integrable_comp_of_integrable (g := (potential a)) hP.1
  have hvE (i : Fin n) : (∫ x : Fin n → ℝ, (potential a) (x i) ∂trialProduct A n) ≤
      A/6+Real.log 2+log (cosh a) := (integral_measure_preserving (measurePreserving_eval (fun _ : Fin n => trialMeasure A) i) hV).le.trans hP.2
  have hwI (i j : Fin n) (hij : i ≠ j) :
      Integrable (fun x : Fin n → ℝ => pair k a (x i-x j)) (trialProduct A n) :=
    (pairCoordinates_preserving (trialMeasure A) hij).integrable_comp_of_integrable (g := fun z : ℝ×ℝ => pair k a (z.1-z.2)) hW.1
  have hwE (i j : Fin n) (hij : i ≠ j) :
      (∫ x : Fin n → ℝ, pair k a (x i-x j) ∂trialProduct A n) ≤ full k a*(2/(3*A)) :=
    (integral_measure_preserving (pairCoordinates_preserving (trialMeasure A) hij) hM).le.trans hW.2
  have hsv := integrable_finsetSum Finset.univ (fun i _ => hvI i)
  have hpair (i : Fin n) := integrable_finsetSum (Finset.univ.filter (i<·))
    (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  have hsw := integrable_finsetSum Finset.univ (fun i _ => hpair i)
  refine ⟨hsv.add hsw,?_⟩
  unfold energy pairSum
  rw [integral_add hsv hsw,integral_finsetSum _ (fun i _ => hvI i),
    integral_finsetSum _ (fun i _ => hpair i)]
  have hpairInt (i : Fin n) : (∫ x : Fin n → ℝ, ∑ j ∈ Finset.univ.filter (i < ·),
      pair k a (x i-x j) ∂trialProduct A n) =
      ∑ j ∈ Finset.univ.filter (i < ·), ∫ x : Fin n → ℝ, pair k a (x i-x j) ∂trialProduct A n :=
    integral_finsetSum (Finset.univ.filter (i<·)) (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  simp_rw [hpairInt]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hvE i)
  have h₂ : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i<·),
        ∫ x : Fin n → ℝ, pair k a (x i-x j) ∂trialProduct A n) ≤
      pairSum (fun _ _ : Fin n => full k a*(2/(3*A))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hwE i j (Finset.mem_filter.mp hj).2.ne
  rw [pairSum_constant] at h₂
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  unfold ceiling
  have hgap:=full_pos hk' a
  have hpos : 0 ≤ (n:ℝ)*(full k a*(2/(3*A))) := by positivity
  nlinarith only [h₁,h₂,hpos]


theorem Zlower {a:ℝ} (ha:0≤a) {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-ceiling a k n A)/(n.factorial:ℝ) ≤
      Z a k n := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA' : 0 < A := by linarith
  let := trial_probability hA'
  let μ := trialProduct A n
  have hE := expectedEnergy ha hk hA' n
  have hNN (x : Fin n → ℝ) : 0 ≤ energy a (k:ℝ) x := energy_nonneg a hk x
  have heg : Integrable (fun x : Fin n → ℝ => Real.exp (-energy a k x)) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hE.1.neg.aestronglyMeasurable)
    exact .of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNN x))
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun x : Fin n → ℝ => Set.mem_univ (-energy a k x)) hE.1.neg heg
  change Real.exp (∫ x, -energy a k x ∂μ) ≤ ∫ x, Real.exp (-energy a k x) ∂μ at hJ
  rw [integral_neg] at hJ
  have hmI : (∫ x, masked a k x ∂μ) =
      (4*Real.pi*(k:ℝ))⁻¹^n*(∫ x, Real.exp (-energy a k x) ∂μ) := by
    calc _ = ∫ x, (4*Real.pi*(k:ℝ))⁻¹^n*Real.exp (-energy a k x) ∂μ :=
           integral_congr_ae ((Tilt.product_injective (trialMeasure A) (trial_measure_le hA) n).mono fun x hx => by change masked a k x=(4*π*(k:ℝ))⁻¹^n*exp (-energy a k x);rw [energy_relation];exact masked_boltz hk hx a)
         _ = _ := integral_const_mul _ _
  have hs := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hE.2)).trans hJ)
    (show 0 ≤ (4*Real.pi*(k:ℝ))⁻¹^n by positivity)
  rw [← hmI] at hs
  have hd := integral_mono_measure (Tilt.product_domination (trialMeasure A) (trial_measure_le hA) n) (.of_forall fun x=>masked_nonneg hk a x) (masked_int hk a n)
  exact div_le_div_of_nonneg_right (hs.trans hd) (by positivity)

theorem free_upper {a:ℝ} (ha:0≤a) {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    free a k n ≤ ceiling a k n A + (n:ℝ)*Real.log (4*Real.pi*k) + Real.log (n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_log (by positivity) (Zlower ha hk n hA)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow,Real.log_inv,Real.log_exp] at h
  unfold free
  linarith


end AdS4CFT3.MassGas.RealMass

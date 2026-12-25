import AdS4CFT3.MixedModel
import AdS4CFT3.RealMassTrial
import AdS4CFT3.TiltedUpperPartition
/-! # Direct Jensen upper bound on the mixed free energy
Use a biased triangular trial product measure, never an independent-particle
assumption on the interacting canonical gas. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas RealMass Tilt Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
def pot (w a t:ℝ):=Tilt.pot w t+log (cosh a)
lemma pot_meas (w a:ℝ):Measurable (pot w a):=(Tilt.pot_meas w).add measurable_const
lemma pot_expect {w:ℝ} (hw:|w|<1) (a:ℝ) {A:ℝ} (hA:0<A) :
    Integrable (pot w a) (trialLaw w A) ∧ (∫t,pot w a t ∂trialLaw w A)≤A/6+log 2+log (cosh a) := by
  let := probTrial hw hA
  have H:=Tilt.pot_expect hw hA;refine ⟨H.1.add (integrable_const _),?_⟩
  unfold pot;rw [integral_add H.1 (integrable_const _),integral_const,probReal_univ,one_smul];linarith only [H.2]
lemma pair_expectation {w k a A:ℝ} (hw:|w|<1) (hk:0<k) (ha:0≤a) (hA:0<A) :
    let U:=fun z:ℝ×ℝ=>pair k a (z.1-z.2)
    Integrable U ((trialLaw w A).prod (trialLaw w A)) ∧
       (∫z,U z ∂(trialLaw w A).prod (trialLaw w A))≤full k a*(gap w*(2/(3*A))) := by
  have h:=kernel_trial (rho_cont w A) (rho_nonneg hw A) (rho_square hw hA).1 (pair k a) (pair_meas k a) (pair_parts hk ha).1 (pair_nonneg hk _) (pair_even k a)
  rw [(pair_parts hk ha).2,(rho_square hw hA).2] at h;exact h
def energy {n:ℕ} (w a k:ℝ) (x:Vec n):=(∑i,pot w a (x i))+pairSum (fun i j=>pair k a (x i-x j))
lemma energy_relation {n:ℕ} (w a k:ℝ) (x:Vec n):energy w a k x=matrixEnergy k x-w*total x/2+delta a k x:=by
  rw [←Tilt.energy_relation];simp only [energy,pot,pair,Tilt.energy,delta,pairSum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
lemma energy_nonneg {w:ℝ} (hw:|w|<1) (a:ℝ) {n k:ℕ} (hk:0<k) (x:Vec n):0≤energy w a k x:=by
  rw [energy_relation,←Tilt.energy_relation];exact add_nonneg (Tilt.energy_nonneg hw hk x) (delta_nonneg ..)
def ceiling (w a k:ℝ) (n:ℕ) (A:ℝ):=(n:ℝ)*(A/6+log 2+log (cosh a))+(n:ℝ)^2/2*(full k a*(gap w*(2/(3*A))))
theorem expectedEnergy {w a:ℝ} (hw:|w|<1) (ha:0≤a) {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Integrable (energy (n:=n) w a k) (Tilt.productLaw w A n) ∧
    (∫ x, energy w a k x ∂Tilt.productLaw w A n) ≤ ceiling w a k n A := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let := Tilt.probTrial hw hA
  let μ := Tilt.trialLaw w A
  have hV:=pot_meas w a
  have hM : Measurable (fun z : ℝ×ℝ => pair k a (z.1-z.2)) :=
    (pair_meas k a).comp (measurable_fst.sub measurable_snd)
  have hP := pot_expect hw a hA
  have hW := pair_expectation hw hk' ha hA
  have hvI (i : Fin n) : Integrable (fun x : Fin n → ℝ => (pot w a) (x i)) (Tilt.productLaw w A n) :=
    (measurePreserving_eval (fun _ : Fin n => Tilt.trialLaw w A) i).integrable_comp_of_integrable (g := (pot w a)) hP.1
  have hvE (i : Fin n) : (∫ x : Fin n → ℝ, (pot w a) (x i) ∂Tilt.productLaw w A n) ≤
      A/6+Real.log 2+log (cosh a) := (integral_measure_preserving (measurePreserving_eval (fun _ : Fin n => Tilt.trialLaw w A) i) hV).le.trans hP.2
  have hwI (i j : Fin n) (hij : i ≠ j) :
      Integrable (fun x : Fin n → ℝ => pair k a (x i-x j)) (Tilt.productLaw w A n) :=
    (pairCoordinates_preserving (Tilt.trialLaw w A) hij).integrable_comp_of_integrable (g := fun z : ℝ×ℝ => pair k a (z.1-z.2)) hW.1
  have hwE (i j : Fin n) (hij : i ≠ j) :
      (∫ x : Fin n → ℝ, pair k a (x i-x j) ∂Tilt.productLaw w A n) ≤ full k a*(gap w*(2/(3*A))) :=
    (integral_measure_preserving (pairCoordinates_preserving (Tilt.trialLaw w A) hij) hM).le.trans hW.2
  have hsv := integrable_finsetSum Finset.univ (fun i _ => hvI i)
  have hpair (i : Fin n) := integrable_finsetSum (Finset.univ.filter (i<·))
    (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  have hsw := integrable_finsetSum Finset.univ (fun i _ => hpair i)
  refine ⟨hsv.add hsw,?_⟩
  unfold energy pairSum
  rw [integral_add hsv hsw,integral_finsetSum _ (fun i _ => hvI i),
    integral_finsetSum _ (fun i _ => hpair i)]
  have hpairInt (i : Fin n) : (∫ x : Fin n → ℝ, ∑ j ∈ Finset.univ.filter (i < ·),
      pair k a (x i-x j) ∂Tilt.productLaw w A n) =
      ∑ j ∈ Finset.univ.filter (i < ·), ∫ x : Fin n → ℝ, pair k a (x i-x j) ∂Tilt.productLaw w A n :=
    integral_finsetSum (Finset.univ.filter (i<·)) (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  simp_rw [hpairInt]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hvE i)
  have h₂ : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i<·),
        ∫ x : Fin n → ℝ, pair k a (x i-x j) ∂Tilt.productLaw w A n) ≤
      pairSum (fun _ _ : Fin n => full k a*(gap w*(2/(3*A)))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hwE i j (Finset.mem_filter.mp hj).2.ne
  rw [pairSum_constant] at h₂
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  unfold ceiling
  have hD:=full_pos hk' a;have hgap:0<gap w:=(slopes hw).2.2
  have hpos : 0 ≤ (n:ℝ)*(full k a*(gap w*(2/(3*A)))) := by positivity
  nlinarith only [h₁,h₂,hpos]


theorem Zlower {w a:ℝ} (hw:|w|<1) (ha:0≤a) {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-ceiling w a k n A)/(n.factorial:ℝ) ≤
      Z w a k n := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA' : 0 < A := by linarith
  let := Tilt.probTrial hw hA'
  let μ := Tilt.productLaw w A n
  have hE := expectedEnergy hw ha hk hA' n
  have hNN (x : Fin n → ℝ) : 0 ≤ energy w a (k:ℝ) x := energy_nonneg hw a hk x
  have heg : Integrable (fun x : Fin n → ℝ => Real.exp (-energy w a k x)) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hE.1.neg.aestronglyMeasurable)
    exact .of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNN x))
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun x : Fin n → ℝ => Set.mem_univ (-energy w a k x)) hE.1.neg heg
  change Real.exp (∫ x, -energy w a k x ∂μ) ≤ ∫ x, Real.exp (-energy w a k x) ∂μ at hJ
  rw [integral_neg] at hJ
  have hmI : (∫ x, mask w a k x ∂μ) =
      (4*Real.pi*(k:ℝ))⁻¹^n*(∫ x, Real.exp (-energy w a k x) ∂μ) := by
    calc _ = ∫ x, (4*Real.pi*(k:ℝ))⁻¹^n*Real.exp (-energy w a k x) ∂μ :=
           integral_congr_ae ((Tilt.product_injective (Tilt.trialLaw w A) (Tilt.trial_le_vol hw hA) n).mono fun x hx => by change mask w a k x=(4*π*(k:ℝ))⁻¹^n*exp (-energy w a k x);rw [energy_relation];exact mask_boltz hk hx w a)
         _ = _ := integral_const_mul _ _
  have hs := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hE.2)).trans hJ)
    (show 0 ≤ (4*Real.pi*(k:ℝ))⁻¹^n by positivity)
  rw [← hmI] at hs
  have hd := integral_mono_measure (Tilt.product_domination (Tilt.trialLaw w A) (Tilt.trial_le_vol hw hA) n) (.of_forall fun x=>nonneg hk w a x) (Mixed.mask_int hk hw a n)
  exact div_le_div_of_nonneg_right (hs.trans hd) (by positivity)

theorem free_upper {w a:ℝ} (hw:|w|<1) (ha:0≤a) {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    free w a k n ≤ ceiling w a k n A + (n:ℝ)*Real.log (4*Real.pi*k) + Real.log (n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_log (by positivity) (Zlower hw ha hk n hA)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow,Real.log_inv,Real.log_exp] at h
  unfold free
  linarith


end AdS4CFT3.MassGas.Mixed

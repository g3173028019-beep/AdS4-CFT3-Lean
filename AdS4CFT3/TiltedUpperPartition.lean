import AdS4CFT3.TiltedTrialPair
import AdS4CFT3.QuantumLimit

/-! # Genuine finite-N lower bound by Jensen in the tilted model
Independence concerns only the selected product trial law. It is never
attributed to the interacting canonical eigenvalue measure. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

abbrev productLaw (w A:ℝ) (n:ℕ) := Measure.pi (fun _:Fin n=>trialLaw w A)
theorem product_domination (μ : Measure ℝ) [IsProbabilityMeasure μ] (H:μ≤volume) (n:ℕ) :
    Measure.pi (fun _:Fin n=>μ) ≤ volume := by
  have h : ((Measure.pi (fun _:Fin n=>μ))).toOuterMeasure ≤
      OuterMeasure.pi (fun _ : Fin n => (volume : Measure ℝ).toOuterMeasure) := by
    rw [OuterMeasure.le_pi]
    intro s _
    change (Measure.pi (fun _:Fin n=>μ)) (univ.pi s) ≤ ∏ i, (volume : Measure ℝ) (s i)
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ => H (s i)
  apply Measure.le_iff.2; intro t ht
  calc ((Measure.pi (fun _:Fin n=>μ))) t ≤ OuterMeasure.pi (fun _ : Fin n => (volume : Measure ℝ).toOuterMeasure) t :=
          h t
       _ = volume t := by
         change _ = (Measure.pi fun _ : Fin n => volume) t
         rw [Measure.pi,toMeasure_apply _ _ ht]


theorem product_injective (μ : Measure ℝ) [IsProbabilityMeasure μ] (H:μ≤volume) (n:ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _:Fin n=>μ),Function.Injective x := by
  have hp : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    apply Filter.Eventually.of_forall
    intro t
    apply (show ∀ᵐ y : ℝ, t ≠ y by rw [ae_iff]; simp).filter_mono (ae_mono H)
  have h : ∀ᵐ x ∂Measure.pi (fun _:Fin n=>μ), ∀ i j, i ≠ j → x i ≠ x j := by
    apply ae_all_iff.2; intro i; apply ae_all_iff.2; intro j
    by_cases hij : i=j
    · simp [hij]
    · have hp' := (pairCoordinates_preserving μ hij).quasiMeasurePreserving.ae hp
      exact hp'.mono fun _ he _ => he
  exact h.mono fun _ hx i j hije => Classical.byContradiction (fun hne => hx i j hne hije)


def energy {n:ℕ} (w k:ℝ) (x:Fin n→ℝ) := (∑i,pot w (x i))+pairSum (fun i j=>interaction k (x i-x j))
lemma energy_relation {n:ℕ} (w k:ℝ) (x:Fin n→ℝ) : energy w k x=matrixEnergy k x-w*total x/2 := by
  simp [energy,pot,matrixEnergy,total,Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum];ring
lemma energy_nonneg {n k:ℕ} {w:ℝ} (hw:|w|<1) (hk:0<k) (x:Fin n→ℝ) : 0≤energy w k x := by
  have h:0<(k:ℝ):=by exact_mod_cast hk
  unfold energy pairSum
  exact add_nonneg (Finset.sum_nonneg fun i _=>(pot_bounds hw.le _).1)
    (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>interaction_nonneg h _)
def ceiling (w k:ℝ) (n:ℕ) (A:ℝ) := (n:ℝ)*(A/6+Real.log 2)+(n:ℝ)^2/2*(Real.pi^2*k*(gap w*(2/(3*A))))
theorem expectedEnergy {w:ℝ} (hw:|w|<1) {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Integrable (energy (n:=n) w k) (productLaw w A n) ∧
    (∫ x, energy w k x ∂productLaw w A n) ≤ ceiling w k n A := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let := probTrial hw hA
  let μ := trialLaw w A
  have hV:=pot_meas w
  have hM : Measurable (fun z : ℝ×ℝ => interaction k (z.1-z.2)) :=
    (interaction_measurable k).comp (measurable_fst.sub measurable_snd)
  have hP := pot_expect hw hA
  have hW := pair_expect hw hA hk'
  have hvI (i : Fin n) : Integrable (fun x : Fin n → ℝ => (pot w) (x i)) (productLaw w A n) :=
    (measurePreserving_eval (fun _ : Fin n => trialLaw w A) i).integrable_comp_of_integrable (g := (pot w)) hP.1
  have hvE (i : Fin n) : (∫ x : Fin n → ℝ, (pot w) (x i) ∂productLaw w A n) ≤
      A/6+Real.log 2 := (integral_measure_preserving (measurePreserving_eval (fun _ : Fin n => trialLaw w A) i) hV).le.trans hP.2
  have hwI (i j : Fin n) (hij : i ≠ j) :
      Integrable (fun x : Fin n → ℝ => interaction k (x i-x j)) (productLaw w A n) :=
    (pairCoordinates_preserving (trialLaw w A) hij).integrable_comp_of_integrable (g := fun z : ℝ×ℝ => interaction k (z.1-z.2)) hW.1
  have hwE (i j : Fin n) (hij : i ≠ j) :
      (∫ x : Fin n → ℝ, interaction k (x i-x j) ∂productLaw w A n) ≤ Real.pi^2*k*(gap w*(2/(3*A))) :=
    (integral_measure_preserving (pairCoordinates_preserving (trialLaw w A) hij) hM).le.trans hW.2
  have hsv := integrable_finsetSum Finset.univ (fun i _ => hvI i)
  have hpair (i : Fin n) := integrable_finsetSum (Finset.univ.filter (i<·))
    (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  have hsw := integrable_finsetSum Finset.univ (fun i _ => hpair i)
  refine ⟨hsv.add hsw,?_⟩
  unfold energy pairSum
  rw [integral_add hsv hsw,integral_finsetSum _ (fun i _ => hvI i),
    integral_finsetSum _ (fun i _ => hpair i)]
  have hpairInt (i : Fin n) : (∫ x : Fin n → ℝ, ∑ j ∈ Finset.univ.filter (i < ·),
      interaction k (x i-x j) ∂productLaw w A n) =
      ∑ j ∈ Finset.univ.filter (i < ·), ∫ x : Fin n → ℝ, interaction k (x i-x j) ∂productLaw w A n :=
    integral_finsetSum (Finset.univ.filter (i<·)) (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  simp_rw [hpairInt]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hvE i)
  have h₂ : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i<·),
        ∫ x : Fin n → ℝ, interaction k (x i-x j) ∂productLaw w A n) ≤
      pairSum (fun _ _ : Fin n => Real.pi^2*k*(gap w*(2/(3*A)))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hwE i j (Finset.mem_filter.mp hj).2.ne
  rw [pairSum_constant] at h₂
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  unfold ceiling
  have hgap:0<gap w := (slopes hw).2.2
  have hpos : 0 ≤ (n:ℝ)*(Real.pi^2*k*(gap w*(2/(3*A)))) := by positivity
  nlinarith only [h₁,h₂,hpos]


theorem Zlower {w:ℝ} (hw:|w|<1) {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-ceiling w k n A)/(n.factorial:ℝ) ≤
      Z k n w := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA' : 0 < A := by linarith
  let := probTrial hw hA'
  let μ := productLaw w A n
  have hE := expectedEnergy hw hk hA' n
  have hNN (x : Fin n → ℝ) : 0 ≤ energy w (k:ℝ) x := energy_nonneg hw hk x
  have heg : Integrable (fun x : Fin n → ℝ => Real.exp (-energy w k x)) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hE.1.neg.aestronglyMeasurable)
    exact .of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNN x))
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun x : Fin n → ℝ => Set.mem_univ (-energy w k x)) hE.1.neg heg
  change Real.exp (∫ x, -energy w k x ∂μ) ≤ ∫ x, Real.exp (-energy w k x) ∂μ at hJ
  rw [integral_neg] at hJ
  have hmI : (∫ x, maskedMinor k w x ∂μ) =
      (4*Real.pi*(k:ℝ))⁻¹^n*(∫ x, Real.exp (-energy w k x) ∂μ) := by
    calc _ = ∫ x, (4*Real.pi*(k:ℝ))⁻¹^n*Real.exp (-energy w k x) ∂μ :=
           integral_congr_ae ((product_injective (trialLaw w A) (trial_le_vol hw hA) n).mono fun x hx => by change maskedMinor k w x=(4*π*(k:ℝ))⁻¹^n*exp (-energy w k x);rw [energy_relation];exact energy_eq hk hx w)
         _ = _ := integral_const_mul _ _
  have hs := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hE.2)).trans hJ)
    (show 0 ≤ (4*Real.pi*(k:ℝ))⁻¹^n by positivity)
  rw [← hmI] at hs
  have hd := integral_mono_measure (product_domination (trialLaw w A) (trial_le_vol hw hA) n) (.of_forall fun x => mul_nonneg (exp_pos _).le (minor_bounds hk x).1) (mask_int hk n hw)
  exact div_le_div_of_nonneg_right (hs.trans hd) (by positivity)

theorem free_upper {w:ℝ} (hw:|w|<1) {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    free k n w ≤ ceiling w k n A + (n:ℝ)*Real.log (4*Real.pi*k) + Real.log (n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_log (by positivity) (Zlower hw hk n hA)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow,Real.log_inv,Real.log_exp] at h
  unfold free
  linarith


end AdS4CFT3.MassGas.Tilt

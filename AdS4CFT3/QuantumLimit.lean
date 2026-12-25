import AdS4CFT3.QuantumTrial
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Sharp large-N asymptotic of the exact reduced ABJM partition integral
The upper inequality uses a product trial law and Jensen's inequality on the
genuine many-body integral. No spectral count, Airy formula, saddle-point
concentration, continuum-density ansatz or strong gauge/gravity duality is assumed.
-/
noncomputable section
namespace AdS4CFT3.QuantumGas
open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

abbrev trialProduct (A : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => trialMeasure A)

private theorem product_trial_le {A : ℝ} (hA : 1 ≤ A) (n : ℕ) :
    trialProduct A n ≤ volume := by
  let := trial_probability (by linarith : 0 < A)
  have h : (trialProduct A n).toOuterMeasure ≤
      OuterMeasure.pi (fun _ : Fin n => (volume : Measure ℝ).toOuterMeasure) := by
    rw [OuterMeasure.le_pi]
    intro s _
    change trialProduct A n (univ.pi s) ≤ ∏ i, (volume : Measure ℝ) (s i)
    rw [trialProduct,Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ => trial_measure_le hA (s i)
  apply Measure.le_iff.2; intro t ht
  calc (trialProduct A n) t ≤ OuterMeasure.pi (fun _ : Fin n => (volume : Measure ℝ).toOuterMeasure) t :=
          h t
       _ = volume t := by
         change _ = (Measure.pi fun _ : Fin n => volume) t
         rw [Measure.pi,toMeasure_apply _ _ ht]

private theorem pair_preserving {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin n → ℝ => (x i,x j)) (Measure.pi fun _ => μ) (μ.prod μ) := by
  constructor
  · fun_prop
  · have hi := (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ x => x)
      (fun _ => aemeasurable_id)).indepFun hij
    have hE (i : Fin n) := (measurePreserving_eval (fun _ : Fin n => μ) i)
    have hev (i : Fin n) : Measure.map (fun x : Fin n → ℝ => x i) (Measure.pi fun _ : Fin n => μ) = μ :=
      (hE i).map_eq
    have h := IndepFun.map_prod_eq_prod_map_map (hE i).measurable.aemeasurable (hE j).measurable.aemeasurable hi
    exact h.trans (congrArg₂ Measure.prod (hev i) (hev j))

private theorem integral_under {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (hT : MeasurePreserving T μ ν)
    {f : Y → ℝ} (hf : Measurable f) : (∫ x, f (T x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem trial_injective {A : ℝ} (hA : 1 ≤ A) (n : ℕ) :
    ∀ᵐ x ∂trialProduct A n, Function.Injective x := by
  let := trial_probability (by linarith : 0 < A)
  have hp : ∀ᵐ z ∂(trialMeasure A).prod (trialMeasure A), z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    apply Filter.Eventually.of_forall
    intro t
    apply (show ∀ᵐ y : ℝ, t ≠ y by rw [ae_iff]; simp).filter_mono (ae_mono (trial_measure_le hA))
  have h : ∀ᵐ x ∂trialProduct A n, ∀ i j, i ≠ j → x i ≠ x j := by
    apply ae_all_iff.2; intro i; apply ae_all_iff.2; intro j
    by_cases hij : i=j
    · simp [hij]
    · have hp' := (pair_preserving (trialMeasure A) hij).quasiMeasurePreserving.ae hp
      exact hp'.mono fun _ he _ => he
  exact h.mono fun _ hx i j hije => Classical.byContradiction (fun hne => hx i j hne hije)

private theorem count_pairs (n : ℕ) (z : ℝ) :
    pairSum (fun _ _ : Fin n => z) = (n:ℝ)*((n:ℝ)-1)/2*z := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    rw [pairSum_succ,ih]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    ring

def trialCeiling (k : ℝ) (n : ℕ) (A : ℝ) : ℝ :=
  (n:ℝ)*(A/6+Real.log 2) + (n:ℝ)^2/2*(Real.pi^2*k*(2/(3*A)))

theorem matrixEnergy_trial {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Integrable (matrixEnergy (n:=n) k) (trialProduct A n) ∧
    (∫ x, matrixEnergy k x ∂trialProduct A n) ≤ trialCeiling k n A := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let := trial_probability hA
  let μ := trialMeasure A
  have hV : Measurable AdS4CFT3.FermiGas.potential := Real.measurable_log.comp
    (show Measurable (fun t : ℝ => 2*Real.cosh (t/2)) by fun_prop)
  have hM : Measurable (fun z : ℝ×ℝ => interaction k (z.1-z.2)) :=
    (interaction_measurable k).comp (measurable_fst.sub measurable_snd)
  have hP := trial_potential_energy hA
  have hW := trial_pair_energy hk' hA
  have hvI (i : Fin n) : Integrable (fun x : Fin n → ℝ => AdS4CFT3.FermiGas.potential (x i)) (trialProduct A n) :=
    (measurePreserving_eval (fun _ : Fin n => trialMeasure A) i).integrable_comp_of_integrable (g := AdS4CFT3.FermiGas.potential) hP.1
  have hvE (i : Fin n) : (∫ x : Fin n → ℝ, AdS4CFT3.FermiGas.potential (x i) ∂trialProduct A n) ≤
      A/6+Real.log 2 := (integral_under (measurePreserving_eval (fun _ : Fin n => trialMeasure A) i) hV).le.trans hP.2
  have hwI (i j : Fin n) (hij : i ≠ j) :
      Integrable (fun x : Fin n → ℝ => interaction k (x i-x j)) (trialProduct A n) :=
    (pair_preserving (trialMeasure A) hij).integrable_comp_of_integrable (g := fun z : ℝ×ℝ => interaction k (z.1-z.2)) hW.1
  have hwE (i j : Fin n) (hij : i ≠ j) :
      (∫ x : Fin n → ℝ, interaction k (x i-x j) ∂trialProduct A n) ≤ Real.pi^2*k*(2/(3*A)) :=
    (integral_under (pair_preserving (trialMeasure A) hij) hM).le.trans hW.2
  have hsv := integrable_finsetSum Finset.univ (fun i _ => hvI i)
  have hpair (i : Fin n) := integrable_finsetSum (Finset.univ.filter (i<·))
    (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  have hsw := integrable_finsetSum Finset.univ (fun i _ => hpair i)
  refine ⟨hsv.add hsw,?_⟩
  unfold matrixEnergy pairSum
  rw [integral_add hsv hsw,integral_finsetSum _ (fun i _ => hvI i),
    integral_finsetSum _ (fun i _ => hpair i)]
  have hpairInt (i : Fin n) : (∫ x : Fin n → ℝ, ∑ j ∈ Finset.univ.filter (i < ·),
      interaction k (x i-x j) ∂trialProduct A n) =
      ∑ j ∈ Finset.univ.filter (i < ·), ∫ x : Fin n → ℝ, interaction k (x i-x j) ∂trialProduct A n :=
    integral_finsetSum (Finset.univ.filter (i<·)) (fun j hj => hwI i j (Finset.mem_filter.mp hj).2.ne)
  simp_rw [hpairInt]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hvE i)
  have h₂ : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i<·),
        ∫ x : Fin n → ℝ, interaction k (x i-x j) ∂trialProduct A n) ≤
      pairSum (fun _ _ : Fin n => Real.pi^2*k*(2/(3*A))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hwE i j (Finset.mem_filter.mp hj).2.ne
  rw [count_pairs] at h₂
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  unfold trialCeiling
  have hpos : 0 ≤ (n:ℝ)*(Real.pi^2*k*(2/(3*A))) := by positivity
  nlinarith only [h₁,h₂,hpos]

private theorem matrixEnergy_nonneg {k : ℕ} (hk : 0 < k) {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ matrixEnergy k x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold matrixEnergy pairSum
  exact add_nonneg (Finset.sum_nonneg fun i _ => (by positivity : 0 ≤ |x i|/2).trans
    (AdS4CFT3.FermiGas.potential_bounds _).1)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => interaction_nonneg hk' _)

theorem fredholm_ge_trial {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    (4*Real.pi*(k:ℝ))⁻¹ ^ n * Real.exp (-trialCeiling k n A)/(n.factorial:ℝ) ≤
      fredholmCoefficient k n := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA' : 0 < A := by linarith
  let := trial_probability hA'
  let μ := trialProduct A n
  have hE := matrixEnergy_trial hk hA' n
  have hNN (x : Fin n → ℝ) : 0 ≤ matrixEnergy (k:ℝ) x := matrixEnergy_nonneg hk x
  have heg : Integrable (fun x : Fin n → ℝ => Real.exp (-matrixEnergy k x)) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hE.1.neg.aestronglyMeasurable)
    exact .of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNN x))
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun x : Fin n → ℝ => Set.mem_univ (-matrixEnergy k x)) hE.1.neg heg
  change Real.exp (∫ x, -matrixEnergy k x ∂μ) ≤ ∫ x, Real.exp (-matrixEnergy k x) ∂μ at hJ
  rw [integral_neg] at hJ
  have hmI : (∫ x, minor k x ∂μ) =
      (4*Real.pi*(k:ℝ))⁻¹^n*(∫ x, Real.exp (-matrixEnergy k x) ∂μ) := by
    calc _ = ∫ x, (4*Real.pi*(k:ℝ))⁻¹^n*Real.exp (-matrixEnergy k x) ∂μ :=
           integral_congr_ae ((trial_injective hA n).mono fun _ hx => minor_eq_boltzmann hk hx)
         _ = _ := integral_const_mul _ _
  have hs := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hE.2)).trans hJ)
    (show 0 ≤ (4*Real.pi*(k:ℝ))⁻¹^n by positivity)
  rw [← hmI] at hs
  have hd := integral_mono_measure (product_trial_le hA n) (.of_forall fun x => (minor_bounds hk x).1) (minor_integrable hk)
  exact div_le_div_of_nonneg_right (hs.trans hd) (by positivity)

theorem free_le_trial {k : ℕ} (hk : 0 < k) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    canonicalFree k n ≤ trialCeiling k n A + (n:ℝ)*Real.log (4*Real.pi*k) + Real.log (n.factorial:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_log (by positivity) (fredholm_ge_trial hk n hA)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow,Real.log_inv,Real.log_exp] at h
  unfold canonicalFree
  linarith

#print axioms free_le_trial

/-- Sharp canonical limit, for the *exact* Fredholm coefficient at fixed integer level. -/
theorem canonical_free_large_N {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => canonicalFree k n / ((n:ℝ)*Real.sqrt n)) atTop
      (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)))) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let T := Real.pi*Real.sqrt (2*(k:ℝ))
  let C := (Real.pi/3)*Real.sqrt (2*(k:ℝ))
  let B := Real.log 2+Real.log (4*Real.pi*k)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT2 : Real.pi^2*k = T^2/2 := by
    dsimp only [T]; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have hC : C = T/3 := by dsimp [C,T]; ring
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hroot := Real.tendsto_sqrt_atTop.comp hnat
  have hwidth : Tendsto (fun n : ℕ => T*Real.sqrt n) atTop atTop := hroot.const_mul_atTop hT
  have hlogR : Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).tendsto_div_nhds_zero
  have hlog : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := hlogR.comp hnat
  have hconst : Tendsto (fun n : ℕ => B / Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hroot
  have hU : Tendsto (fun n : ℕ => C + B/Real.sqrt n + Real.log n/Real.sqrt n) atTop (𝓝 C) := by
    simpa using ((tendsto_const_nhds (x:=C)).add hconst).add hlog
  have hcomp : ∀ᶠ n : ℕ in atTop, canonicalFree k n / ((n:ℝ)*Real.sqrt n) ≤
      C + B/Real.sqrt n + Real.log n/Real.sqrt n := by
    filter_upwards [hwidth.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℕ)] with n hA hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    let r := Real.sqrt (n:ℝ)
    have hr : 0 < r := Real.sqrt_pos.mpr hn'
    have hr2 : (n:ℝ) = r^2 := (Real.sq_sqrt hn'.le).symm
    have hCeil : trialCeiling k n (T*r) = C*((n:ℝ)*r)+(n:ℝ)*Real.log 2 := by
      unfold trialCeiling
      rw [hC,hT2,hr2]
      field_simp
      ring
    have hF := free_le_trial hk n (show 1 ≤ T*r from hA)
    rw [hCeil] at hF
    have hfac : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have hlfac := Real.log_le_log (by positivity) hfac
    rw [Real.log_pow] at hlfac
    change canonicalFree k n/((n:ℝ)*r) ≤ C+B/r+Real.log n/r
    apply (div_le_iff₀ (mul_pos hn' hr)).mpr
    calc canonicalFree k n ≤ C*((n:ℝ)*r)+(n:ℝ)*B+(n:ℝ)*Real.log n := by
            dsimp only [B]; linarith only [hF,hlfac]
         _ = _ := by field_simp
  apply tendsto_order.2
  refine ⟨fun b hb => canonical_free_eventual_lower hk hb, fun b hb => ?_⟩
  filter_upwards [hcomp, hU.eventually (Iio_mem_nhds hb)] with n hl hu
  exact lt_of_le_of_lt hl hu

/-- The exact same limit stated directly for the reduced real matrix integral (not a Weyl spectrum). -/
theorem reduced_partition_large_N {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => -Real.log (reducedPartition k n) / ((n:ℝ)*Real.sqrt n)) atTop
      (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)))) := by
  simpa only [canonicalFree,fredholm_eq_reduced hk] using canonical_free_large_N hk

/-- Equality of leading free energies, expressed as a ratio tending to one. The bulk quantity is
the renormalized Einstein action on the positive-radius Freund–Rubin branch. Its flux quantization,
classical Newton normalization and the field-theory localization identification remain distinct
physical inputs; the asymptotic analysis of the reduced matrix integral is proved above. -/
theorem quantum_to_bulk_ratio {k : ℕ} (hk : 0 < k) (R ell : ℕ → ℝ)
    (hR : ∀ n, 0 < n → 0 < R n) (he : ∀ n, 0 < n → 0 < ell n)
    (hflux : ∀ n, 0 < n → (6/R n)*((R n)^7*AdS4CFT3.Gravity.unitLensVolume k) =
      (2*Real.pi*ell n)^6*(n:ℝ)) :
    Tendsto (fun n : ℕ => -Real.log (reducedPartition k n) /
      (Real.pi*(R n/2)^2/(2*AdS4CFT3.Gravity.reducedNewton (ell n) (R n) k))) atTop (𝓝 1) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let C := (Real.pi/3)*Real.sqrt (2*(k:ℝ))
  have hc : 0 < C := by dsimp [C]; positivity
  have hN : Tendsto (fun n : ℕ => (-Real.log (reducedPartition k n)/((n:ℝ)*Real.sqrt n))/C)
      atTop (𝓝 1) := by
    simpa only [div_self hc.ne'] using (show Tendsto (fun n : ℕ => -Real.log (reducedPartition k n) /
      ((n:ℝ)*Real.sqrt n)) atTop (𝓝 C) from reduced_partition_large_N hk).div_const C
  apply hN.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [AdS4CFT3.Gravity.m2_classical_coefficient hk (hR n hn) (he n hn) (hflux n hn)]
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hden : (Real.pi/3)*Real.sqrt (2*(k:ℝ)*(n:ℝ)^3) = C*((n:ℝ)*Real.sqrt n) := by
    rw [Real.sqrt_mul (by positivity),pow_succ (n:ℝ) 2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn']
    dsimp only [C]; ring
  rw [hden,div_div]; congr 1; ring

#print axioms canonical_free_large_N
#print axioms quantum_to_bulk_ratio

/-! Public reusable measure and pair-counting API for further finite-rank
external-potential deformations. No underlying proofs are changed. -/
alias pairCoordinates_preserving := pair_preserving
alias integral_measure_preserving := integral_under
alias pairSum_constant := count_pairs

end AdS4CFT3.QuantumGas

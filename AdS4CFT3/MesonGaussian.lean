import AdS4CFT3.HarmonicNorm

/-! # Complex Gaussian correlators of neutral mesons.
We integrate against an explicit finite product probability measure. The separated-point
application realizes the correlations of free complex scalars; it does not construct an
interacting continuum ABJM path integral. -/
namespace AdS4CFT3.MesonGaussian
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate NNReal ENNReal
/-- Density of a circular complex normal of covariance one against ordinary complex area. -/
def density (z : ℂ) : ℝ≥0 := (Real.pi⁻¹ * Real.exp (-(‖z‖^2))).toNNReal

def standard : Measure ℂ := volume.withDensity fun z => (density z : ℝ≥0∞)

theorem density_measurable : Measurable density := by
  unfold density
  fun_prop

theorem even_moment (m : ℕ) :
    (∫ z : ℂ, ‖z‖^(2*m) ∂standard) = (m.factorial : ℝ) := by
  unfold standard
  rw [integral_withDensity_eq_integral_smul density_measurable]
  change (∫ z : ℂ, (density z : ℝ) * ‖z‖^(2*m)) = _
  simp only [density, Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.exp_pos _).le) ]
  simp_rw [show ∀ z : ℂ, Real.pi⁻¹ * Real.exp (-(‖z‖^2)) * ‖z‖^(2*m) =
      Real.pi⁻¹ * (‖z‖^(2*m)*Real.exp (-(‖z‖^2))) from fun z => by ring]
  rw [integral_const_mul,HarmonicNorm.gaussian_one_complex]
  field_simp [Real.pi_ne_zero]

instance : IsProbabilityMeasure standard := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [measureReal_def] using even_moment 0

theorem scalar_integrable (a b : ℕ) :
    Integrable (fun z : ℂ => z^a * conj (z^b)) standard := by
  have hr : Integrable (fun z : ℂ => ‖z‖^(2*(a+b))) standard :=
    Integrable.of_integral_ne_zero (by rw [even_moment]; positivity)
  apply ((integrable_const (μ := standard) (1:ℝ)).add hr).mono'
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · filter_upwards with z
    simp only [norm_mul, norm_pow, RCLike.norm_conj, ← pow_add,Pi.add_apply]
    change ‖z‖^(a+b) ≤ 1 + ‖z‖^(2*(a+b))
    rw [Nat.mul_comm 2, pow_mul]
    nlinarith [sq_nonneg (‖z‖^(a+b)-1)]

def scalar (a b : ℕ) (z : ℂ) := z^a * conj (z^b)

theorem scalar_moment (a b : ℕ) :
    (∫ z, scalar a b z ∂standard) = if a=b then (a.factorial : ℂ) else 0 := by
  split_ifs with h
  · subst b
    have he (z : ℂ) : scalar a a z = (↑(‖z‖^(2*a)):ℂ) := by
      rw [scalar,map_pow,← mul_pow,Complex.mul_conj',← pow_mul,Complex.ofReal_pow]
    simp_rw [he]
    rw [integral_complex_ofReal,even_moment]
    norm_cast
  · by_contra h₀
    apply h
    have hc : (a:ℤ) - b = 0 := (ABJM.Hilbert.circle_character_zero_iff _).mp <| by
      intro t
      have hr (z : ℂ) : density (rotation t z) = density z := by simp [density]
      have hp (z : ℂ) : scalar a b (rotation t z) = (t:ℂ)^((a:ℤ)-b) * scalar a b z := by
        rw [rotation_apply,scalar,mul_pow,mul_pow,map_mul,← HarmonicNorm.phase_pair]
        unfold scalar;ring
      let F (z : ℂ) := (density z : ℝ) • scalar a b z
      have hF : (∫ z, F z) = ∫ z, scalar a b z ∂standard := by
        symm;exact integral_withDensity_eq_integral_smul density_measurable _
      have ht := (rotation t).measurePreserving.integral_comp (rotation t).toHomeomorph.measurableEmbedding F
      change (∫ z, F (rotation t z)) = ∫ z, F z at ht
      have hf (z : ℂ) : F (rotation t z) = (t:ℂ)^((a:ℤ)-b) * F z := by
        simp only [F,hr,hp,Complex.real_smul];ring
      simp_rw [hf] at ht
      rw [integral_const_mul,hF] at ht
      exact mul_right_cancel₀ h₀ (ht.trans (one_mul _).symm)
    omega

/-- Independent covariance-one circular complex Gaussian samples. -/
def samples (ι : Type*) [Fintype ι] : Measure (ι → ℂ) := Measure.pi fun _ => standard

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (samples ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι => standard))

def multi {ι : Type*} [Fintype ι] (p q : ι → ℕ) (z : ι → ℂ) := ∏ i, scalar (p i) (q i) (z i)

theorem multi_integrable {ι : Type*} [Fintype ι] (p q : ι → ℕ) :
    Integrable (multi p q) (samples ι) := Integrable.fintype_prod fun i => scalar_integrable (p i) (q i)

theorem multi_moment {ι : Type*} [Fintype ι] (p q : ι → ℕ) :
    (∫ z, multi p q z ∂samples ι) = if p=q then ∏ i, ((p i).factorial:ℂ) else 0 := by
  classical
  unfold multi samples
  rw [integral_fintype_prod_eq_prod]
  simp_rw [scalar_moment]
  split_ifs with h
  · subst q;simp
  · obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by simpa [funext_iff] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def slot {ι : Type*} {m : ℕ} (I J : Fin m → ι) (z : ι → ℂ) : ℂ :=
  (∏ r, z (I r)) * conj (∏ r, z (J r))

theorem slot_eq_multi {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (I J : Fin m → ι) (z : ι → ℂ) :
    slot I J z = multi (HarmonicNorm.occupation I) (HarmonicNorm.occupation J) z := by
  have h (K : Fin m → ι) : (∏ i, (z i)^(HarmonicNorm.occupation K i)) = ∏ r, z (K r) := by
    simpa [HarmonicNorm.occupation,Fintype.card_subtype] using Finset.prod_fiberwise' Finset.univ K z
  simp only [slot,multi,scalar,Finset.prod_mul_distrib,← map_prod,h]

theorem slot_moment {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (I J : Fin m → ι) :
    (∫ z, slot I J z ∂samples ι) = (Fintype.card (HarmonicNorm.Match I J) : ℂ) := by
  simp_rw [slot_eq_multi,multi_moment,HarmonicNorm.matching_count]
  split_ifs <;> simp

theorem slot_integrable {ι : Type*} [Fintype ι] {m : ℕ} (I J : Fin m → ι) :
    Integrable (slot I J) (samples ι) := by
  classical
  exact (multi_integrable (HarmonicNorm.occupation I) (HarmonicNorm.occupation J)).congr
    (Filter.Eventually.of_forall fun z => (slot_eq_multi I J z).symm)

def field {ι : Type*} [Fintype ι] (A z : ι → ℂ) := ∑ j, A j * z j

def covariance {ι : Type*} [Fintype ι] (A B : ι → ℂ) := ∑ j, A j * conj (B j)

def balance {ι : Type*} [Fintype ι] {m : ℕ} (A B : Fin m → ι → ℂ) (z : ι → ℂ) :=
  (∏ r, field (A r) z) * conj (∏ r, field (B r) z)

def coefficient {ι : Type*} {m : ℕ} (A : Fin m → ι → ℂ) (I : Fin m → ι) := ∏ r, A r (I r)

theorem balance_expand {ι : Type*} [Fintype ι] {m : ℕ} (A B : Fin m → ι → ℂ) (z : ι → ℂ) :
    balance A B z = ∑ I : Fin m → ι, ∑ J : Fin m → ι,
      (coefficient A I * conj (coefficient B J)) * slot I J z := by
  classical
  simp only [balance,field,Fintype.prod_sum,Finset.prod_mul_distrib,map_sum,Finset.sum_mul,
    Finset.mul_sum,map_mul,slot,coefficient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro I _
  apply Finset.sum_congr rfl;intro J _
  ring

theorem balance_integrable {ι : Type*} [Fintype ι] {m : ℕ} (A B : Fin m → ι → ℂ) :
    Integrable (balance A B) (samples ι) := by
  simp_rw [show balance A B = _ from funext (balance_expand A B)]
  exact integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => (slot_integrable I J).const_mul _

theorem match_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (I J : Fin m → ι) :
    (Fintype.card (HarmonicNorm.Match I J) : ℂ) =
      ∑ π : Equiv.Perm (Fin m), if I ∘ π.symm = J then (1:ℂ) else 0 := by
  have he (π : Equiv.Perm (Fin m)) : J ∘ π = I ↔ I ∘ π.symm = J := by
    constructor
    · intro h;funext r
      simpa using (congrFun h (π.symm r)).symm
    · intro h;funext r
      simpa using (congrFun h (π r)).symm
  simp [HarmonicNorm.Match,Fintype.card_subtype,he,Finset.sum_boole]
/-- Wick's balanced moment formula for arbitrary finite joint complex linear fields.
No permutation law is assumed in the measure or in this statement's hypotheses. -/
theorem gaussian_wick {ι : Type*} [Fintype ι] {m : ℕ} (A B : Fin m → ι → ℂ) :
    (∫ z, balance A B z ∂samples ι) =
      ∑ π : Equiv.Perm (Fin m), ∏ r, covariance (A r) (B (π r)) := by
  classical
  have hsum (I : Fin m → ι) :
      Integrable (fun z => ∑ J : Fin m → ι, (coefficient A I * conj (coefficient B J)) * slot I J z) (samples ι) :=
    integrable_finsetSum _ fun J _ => (slot_integrable I J).const_mul _
  simp_rw [balance_expand]
  rw [integral_finsetSum _ (fun I _ => hsum I)]
  simp_rw [integral_finsetSum _ (fun J _ => (slot_integrable _ J).const_mul _), integral_const_mul,
    slot_moment,match_indicator,Finset.mul_sum]
  have swapSums (f : (Fin m → ι) → (Fin m → ι) → Equiv.Perm (Fin m) → ℂ) :
      (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
    calc _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
         _ = _ := Finset.sum_comm
  rw [swapSums (fun I J π => coefficient A I * conj (coefficient B J) * (if I ∘ π.symm = J then 1 else 0))]
  apply Finset.sum_congr rfl; intro π _
  have hcollapse (I : Fin m → ι) :
      (∑ J : Fin m → ι, coefficient A I * conj (coefficient B J) *
        (if I ∘ π.symm = J then 1 else 0)) =
      coefficient A I * conj (coefficient B (I ∘ π.symm)) := by
    simp [mul_ite]
  simp_rw [hcollapse]
  unfold covariance
  rw [Fintype.prod_sum];apply Finset.sum_congr rfl;intro I _
  have he := Equiv.prod_comp π (fun r => B r ((I ∘ π.symm) r))
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at he
  simp only [coefficient,Function.comp_apply,Finset.prod_mul_distrib, ← map_prod]
  rw [← he]

/-- Noise and SU(4) flavor indices are independent. -/
def flavorRow {ι : Type*} (u : ι → ℂ) (a : Fin 4) (p : ι × Fin 4) : ℂ :=
  if p.2=a then u p.1 else 0

theorem flavor_covariance {ι : Type*} [Fintype ι] (u v : ι → ℂ) (a b : Fin 4) :
    covariance (flavorRow u a) (flavorRow v b) = if a=b then covariance u v else 0 := by
  classical
  have he (i : ι) (c : Fin 4) : flavorRow u a (i,c) * conj (flavorRow v b (i,c)) =
      if c=a then (if a=b then u i * conj (v i) else 0) else 0 := by
    by_cases hc:c=a
    · subst c;by_cases h : a=b <;> simp [flavorRow,h]
    · simp [flavorRow,hc]
  simp only [covariance,Fintype.sum_prod_type,he,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- Exactly the original rank-one ABJM bilinear evaluated on the free Gaussian random fields. -/
def meson {ι : Type*} [Fintype ι] (u : ι → ℂ) (A : ABJM.ColorMatrix 4) (z : ι × Fin 4 → ℂ) : ℂ :=
  ABJM.mixedEval (fun a => field (flavorRow u a) z) (ABJM.flavorPoly A)

def matrixCoeff {m : ℕ} (D : Fin m → ABJM.ColorMatrix 4) (I J : Fin m → Fin 4) :=
  ∏ r, D r (I r) (J r)

def flavorRows {ι : Type*} {m : ℕ} (u : Fin m → ι → ℂ) (I : Fin m → Fin 4) :=
  fun r => flavorRow (u r) (I r)

theorem meson_expand {ι : Type*} [Fintype ι] {m : ℕ}
    (u : Fin m → ι → ℂ) (D : Fin m → ABJM.ColorMatrix 4) (z : ι × Fin 4 → ℂ) :
    (∏ r, meson (u r) (D r) z) =
    ∑ I : Fin m → Fin 4, ∑ J : Fin m → Fin 4,
      matrixCoeff D I J * balance (flavorRows u I) (flavorRows u J) z := by
  classical
  simp_rw [meson,ABJM.flavorPoly_eval]
  change (∏ r, ∑ a, ∑ b, D r a b *
    (field (flavorRow (u r) a) z * conj (field (flavorRow (u r) b) z))) = _
  simp only [Fintype.prod_sum,Finset.prod_mul_distrib,← map_prod,matrixCoeff,balance,flavorRows]

/-- Flavor contraction for one permutation; each cycle gives a matrix trace. -/
def cycleTrace {m : ℕ} (D : Fin m → ABJM.ColorMatrix 4) (π : Equiv.Perm (Fin m)) :=
  ∑ I : Fin m → Fin 4, matrixCoeff D I (I ∘ π.symm)

def edges {ι : Type*} [Fintype ι] {m : ℕ} (u : Fin m → ι → ℂ) (π : Equiv.Perm (Fin m)) :=
  ∏ r, covariance (u r) (u (π r))

theorem match_flavor {ι : Type*} [Fintype ι] {m : ℕ} (u : Fin m → ι → ℂ)
    (I J : Fin m → Fin 4) (π : Equiv.Perm (Fin m)) :
    (∏ r, covariance (flavorRows u I r) (flavorRows u J (π r))) =
      if I ∘ π.symm = J then edges u π else 0 := by
  simp only [flavorRows,flavor_covariance,Fintype.prod_ite_zero,edges]
  have he : (∀ r, I r=J (π r)) ↔ I ∘ π.symm = J := by
    constructor
    · intro h;funext r;simpa using h (π.symm r)
    · intro h r;simpa using congrFun h (π r)
  simp only [he]

/-- Integrated all-order neutral-meson correlator. The permutation is a Wick pairing of actual
finite-dimensional complex Gaussians, and its weight is a product of cross-site covariances. -/
theorem meson_wick {ι : Type*} [Fintype ι] {m : ℕ} (u : Fin m → ι → ℂ)
    (D : Fin m → ABJM.ColorMatrix 4) :
    (∫ z, ∏ r, meson (u r) (D r) z ∂samples (ι × Fin 4)) =
      ∑ π : Equiv.Perm (Fin m), cycleTrace D π * edges u π := by
  classical
  have hh (I J : Fin m → Fin 4) := (balance_integrable (flavorRows u I) (flavorRows u J)).const_mul
    (matrixCoeff D I J)
  simp_rw [meson_expand]
  rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hh I J]
  simp_rw [integral_finsetSum _ fun J _ => hh _ J,integral_const_mul,gaussian_wick,Finset.mul_sum,match_flavor]
  let v := fun (I J : Fin m → Fin 4) (π : Equiv.Perm (Fin m)) =>
    matrixCoeff D I J * (if I ∘ π.symm = J then edges u π else 0)
  change (∑ I, ∑ J, ∑ π, v I J π) = _
  calc _ = ∑ I, ∑ π, ∑ J, v I J π := Finset.sum_congr rfl fun I _ => Finset.sum_comm
       _ = ∑ π, ∑ I, ∑ J, v I J π := Finset.sum_comm
       _ = _ := by
         apply Finset.sum_congr rfl;intro π _
         rw [cycleTrace,Finset.sum_mul]
         apply Finset.sum_congr rfl;intro I _
         simp [v,mul_ite]

theorem sum_tuple2 (F : (Fin 2 → Fin 4) → ℂ) : ∑ I, F I = ∑ a, ∑ b, F ![a,b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 4)).symm F,Fintype.sum_prod_type]
  rfl

theorem sum_tuple3 (F : (Fin 3 → Fin 4) → ℂ) : ∑ I, F I = ∑ a, ∑ b, ∑ c, F ![a,b,c] := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 3 => Fin 4)) F,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro a _
  rw [sum_tuple2];rfl

theorem cycle2_id (A B : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B] 1 = A.trace * B.trace := by
  simp only [cycleTrace,sum_tuple2,matrixCoeff,Fin.prod_univ_two]
  change (∑ a, ∑ b, A a a * B b b) = _
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  rfl

theorem cycle2_swap (A B : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B] (Equiv.swap 0 1) = (A*B).trace := by
  simp only [cycleTrace,sum_tuple2,matrixCoeff,Fin.prod_univ_two]
  rfl

/-- Full two-point moment, including the removable disconnected self-contractions. -/
theorem two_meson {ι : Type*} [Fintype ι] (u v : ι → ℂ) (A B : ABJM.ColorMatrix 4) :
    (∫ z, meson u A z * meson v B z ∂samples (ι × Fin 4)) =
    A.trace * B.trace * (covariance u u * covariance v v) +
      (A*B).trace * (covariance u v * covariance v u) := by
  have hw := meson_wick ![u,v] ![A,B]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1,Equiv.swap 0 1} := by decide
  rw [hu,Finset.sum_pair (by decide : (1:Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    cycle2_id,cycle2_swap] at hw
  simpa only [Fin.prod_univ_two,edges,Equiv.Perm.one_apply,Equiv.swap_apply_left,Equiv.swap_apply_right, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] using hw

abbrev s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
abbrev s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
abbrev rot3 : Equiv.Perm (Fin 3) := s01*s12
abbrev rev3 : Equiv.Perm (Fin 3) := s12*s01

theorem cycle3_id (A B C : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B,C] 1 = A.trace * B.trace * C.trace := by
  simp only [cycleTrace,sum_tuple3,matrixCoeff,Fin.prod_univ_three]
  change (∑ a, ∑ b, ∑ c, A a a * B b b * C c c) = _
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul]
  rfl

theorem cycle3_s01 (A B C : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B,C] s01 = (A*B).trace * C.trace := by
  simp only [cycleTrace,sum_tuple3,matrixCoeff,Fin.prod_univ_three]
  change (∑ a, ∑ b, ∑ c, A a b * B b a * C c c) = _
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  rfl

theorem cycle3_s12 (A B C : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B,C] s12 = A.trace * (B*C).trace := by
  simp only [cycleTrace,sum_tuple3,matrixCoeff,Fin.prod_univ_three]
  change (∑ a, ∑ b, ∑ c, A a a * B b c * C c b) = _
  simp_rw [mul_assoc,← Finset.mul_sum,← Finset.sum_mul]
  rfl

theorem cycle3_s02 (A B C : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B,C] s02 = (A*C).trace * B.trace := by
  simp only [cycleTrace,sum_tuple3,matrixCoeff,Fin.prod_univ_three]
  change (∑ a, ∑ b, ∑ c, A a c * B b b * C c a) = _
  calc _ = ∑ a, ∑ c, ∑ b, (A a c * C c a) * B b b := by
         apply Finset.sum_congr rfl;intro a _
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl;intro c _
         apply Finset.sum_congr rfl;intro b _;ring
       _ = _ := by simp_rw [← Finset.mul_sum,← Finset.sum_mul];rfl

theorem cycle3_rot (A B C : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B,C] rot3 = (A*C*B).trace := by
  simp only [cycleTrace,sum_tuple3,matrixCoeff,Fin.prod_univ_three]
  change (∑ a, ∑ b, ∑ c, A a c * B b a * C c b) = _
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro c _
  apply Finset.sum_congr rfl;intro b _;ring

theorem cycle3_rev (A B C : ABJM.ColorMatrix 4) :
    cycleTrace ![A,B,C] rev3 = (A*B*C).trace := by
  simp only [cycleTrace,sum_tuple3,matrixCoeff,Fin.prod_univ_three]
  change (∑ a, ∑ b, ∑ c, A a b * B b c * C c a) = _
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum,mul_assoc]

theorem sum_perm3 (F : Equiv.Perm (Fin 3) → ℂ) :
    (∑ p, F p) = F 1 + (F s01 + (F s12 + (F s02 + (F rot3 + F rev3)))) := by
  have ht : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1,s01,s12,s02,rot3,rev3} := by decide
  rw [ht, Finset.sum_insert (by decide : (1 : Equiv.Perm (Fin 3)) ∉ ({s01,s12,s02,rot3,rev3}:Finset _)),
    Finset.sum_insert (by decide : s01 ∉ ({s12,s02,rot3,rev3}:Finset _)),
    Finset.sum_insert (by decide : s12 ∉ ({s02,rot3,rev3}:Finset _)),
    Finset.sum_insert (by decide : s02 ∉ ({rot3,rev3}:Finset _)),
    Finset.sum_pair (by decide : rot3 ≠ rev3)]

/-- Three traceless mesons leave exactly the two oriented triangle contractions.
The site covariance may be complex, so the orientations cannot in general be combined. -/
theorem three_meson {ι : Type*} [Fintype ι] (u v w : ι → ℂ) (A B C : ABJM.ColorMatrix 4)
    (hA : A.trace=0) (hB : B.trace=0) (hC : C.trace=0) :
    (∫ z, meson u A z * meson v B z * meson w C z ∂samples (ι × Fin 4)) =
    (A*C*B).trace * (covariance u v * covariance v w * covariance w u) +
    (A*B*C).trace * (covariance u w * covariance v u * covariance w v) := by
  have hw := meson_wick ![u,v,w] ![A,B,C]
  rw [sum_perm3,cycle3_id,cycle3_s01,cycle3_s12,cycle3_s02,cycle3_rot,cycle3_rev,hA,hB,hC] at hw
  simpa only [zero_mul,mul_zero,zero_add,Fin.prod_univ_three,edges,
    show rot3 0=1 by decide,show rot3 1=2 by decide,show rot3 2=0 by decide,
    show rev3 0=2 by decide,show rev3 1=0 by decide,show rev3 2=1 by decide,
    show (![u,v,w] : Fin 3 → ι → ℂ) 2 = w by rfl, show (![A,B,C] : Fin 3 → ABJM.ColorMatrix 4) 2 = C by rfl,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] using hw

/-- Explicit covariance realization. The unconstrained finite diagonal entries are regulators,
and never occur in connected two- and three-point functions of traceless mesons. -/
def u₀ : Fin 3 → ℂ := ![1,0,0]
def u₁ (a : ℝ) : Fin 3 → ℂ := ![(a:ℂ),1,0]
def u₂ (a b c : ℝ) : Fin 3 → ℂ := ![(c:ℂ),(b-a*c:ℝ),1]

theorem triangle_gram (a b c : ℝ) :
    covariance u₀ (u₁ a)=a ∧ covariance (u₁ a) u₀=a ∧
    covariance (u₁ a) (u₂ a b c)=b ∧ covariance (u₂ a b c) (u₁ a)=b ∧
    covariance (u₂ a b c) u₀=c ∧ covariance u₀ (u₂ a b c)=c := by
  simp [covariance,u₀,u₁,u₂,Fin.sum_univ_three];ring

abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Canonical Euclidean 3d free massless complex-scalar propagator away from coincidence. -/
def green (x y : E3) := (4*Real.pi*‖x-y‖)⁻¹

structure Pair where
  x : E3
  y : E3
  apart : x≠y

structure Triangle extends Pair where
  z : E3
  yz : y≠z
  zx : z≠x

def pairData (p : Pair) : Fin 3 → ℂ := u₁ (green p.x p.y)
def triData (p : Triangle) : Fin 3 → ℂ := u₂ (green p.x p.y) (green p.y p.z) (green p.z p.x)

/-- Separated-point rank-one free scalar correlator, computed from the explicit measure. -/
theorem separated_two (p : Pair) (A B : ABJM.ColorMatrix 4) (hA:A.trace=0) :
    (∫ z, meson u₀ A z * meson (pairData p) B z ∂samples (Fin 3 × Fin 4)) =
      (A*B).trace * (green p.x p.y:ℂ)^2 := by
  let a := green p.x p.y
  obtain ⟨h₀,h₁,_⟩ := triangle_gram a 0 0
  rw [pairData,two_meson,hA,zero_mul,zero_mul,zero_add]
  change _ * (covariance u₀ (u₁ a) * covariance (u₁ a) u₀) = _
  rw [h₀,h₁];ring

/-- The two orientations give the symmetric cubic flavor tensor and the conformal
three-point denominator |x−y||y−z||z−x|. No self-variance or UV limit is used. -/
theorem separated_three (p : Triangle) (A B C : ABJM.ColorMatrix 4)
    (hA : A.trace=0) (hB : B.trace=0) (hC : C.trace=0) :
    (∫ z, meson u₀ A z * meson (pairData p.toPair) B z * meson (triData p) C z
      ∂samples (Fin 3 × Fin 4)) =
    ((A*B*C).trace+(A*C*B).trace) *
      ((green p.x p.y:ℂ) * (green p.y p.z:ℂ) * (green p.z p.x:ℂ)) := by
  let a := green p.x p.y;let b := green p.y p.z;let c := green p.z p.x
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := triangle_gram a b c
  rw [pairData,triData,three_meson _ _ _ _ _ _ hA hB hC]
  change _ * (covariance u₀ (u₁ a) * covariance (u₁ a) (u₂ a b c) * covariance (u₂ a b c) u₀) +
    _ * (covariance u₀ (u₂ a b c) * covariance (u₁ a) u₀ * covariance (u₂ a b c) (u₁ a)) = _ * ((a:ℂ)*b*c)
  rw [h₀,h₁,h₂,h₃,h₄,h₅];ring


end
end AdS4CFT3.MesonGaussian
#print axioms AdS4CFT3.MesonGaussian.gaussian_wick
#print axioms AdS4CFT3.MesonGaussian.meson_wick
#print axioms AdS4CFT3.MesonGaussian.separated_three


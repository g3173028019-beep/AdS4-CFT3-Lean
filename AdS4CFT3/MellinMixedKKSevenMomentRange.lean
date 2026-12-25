import AdS4CFT3.MellinMixedKKRadauSevenSharpness
/-!
# Complete Born-compatible range of the next finite optical angular moment

The previous two endpoint measures are on finite angle labels. Pushing
their masses to the actual angular-parameter interval and taking a
convex mixture gives *every* intervening value as a genuine Borel law.
The continuous bulk angular law selects one interior point. Knowing
only this finite data does not determine its full cut distribution.
-/
namespace AdS4CFT3.MellinMixedKKSevenMomentRange
open MeasureTheory Finset Set
open MellinMixedKKAtomicSaturation (Rule)
open MellinMixedKKRadauSevenWeights (moment d)
open MellinMixedKKRadauSevenSharpness (Extremal value construct)
open MellinMixedKKSevenMomentCone (data seven next)
open MellinMixedKKSixMomentAngularEnvelope (Supported)
noncomputable section
def atoms (r:Rule 4) (c:ℝ):Measure ℝ:=∑i,ENNReal.ofReal (c*r.weight i) • Measure.dirac (r.node i)
theorem mass (r:Rule 4) {c:ℝ} (hc:0≤c): atoms r c univ=ENNReal.ofReal c := by
  unfold atoms;rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg hc (r.positive i).le),←mul_sum,r.unit_mass,mul_one]

theorem supported (r:Rule 4) (c:ℝ):Supported id (atoms r c) := by
  unfold Supported atoms
  rw [ae_finsetSum_measure_iff]
  intro i _;exact Measure.ae_smul_measure (by simpa using r.allowed i) _
theorem integrable_atoms (r:Rule 4) (c:ℝ) (f:ℝ→ℝ):Integrable f (atoms r c) := by
  apply integrable_finsetSum_measure.2
  intro i _;exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem integrate (r:Rule 4) {c:ℝ} (hc:0≤c) (f:ℝ→ℝ):
    (∫y,f y ∂atoms r c)=c*∑i,r.weight i*f (r.node i) := by
  unfold atoms
  have atom (i:Fin 4):Integrable f (ENNReal.ofReal (c*r.weight i) • Measure.dirac (r.node i)):=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun i _=>atom i),mul_sum]
  apply sum_congr rfl;intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (mul_nonneg hc (r.positive i).le)]
  simp [smul_eq_mul,mul_assoc]

def mixture (a b:Rule 4) (t:ℝ):Measure ℝ:=atoms a (1-t)+atoms b t

theorem probability (a b:Rule 4) {t:ℝ} (ht:t∈Set.Icc 0 1) : IsProbabilityMeasure (mixture a b t) := by
  constructor
  rw [mixture,Measure.add_apply,mass a (sub_nonneg.mpr ht.2),mass b ht.1,
    ←ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,ENNReal.ofReal_one]
theorem mix_supported (a b:Rule 4) (t:ℝ) : Supported id (mixture a b t) :=
  ae_add_measure_iff.2 ⟨supported _ _,supported _ _⟩
theorem mix_integral (a b:Rule 4) {t:ℝ} (ht:t∈Set.Icc 0 1) (k:ℕ) :
    (∫y:ℝ,y^k ∂mixture a b t)=(1-t)*moment a.node a.weight k+t*moment b.node b.weight k := by
  unfold mixture
  rw [integral_add_measure (integrable_atoms ..) (integrable_atoms ..),integrate a (sub_nonneg.mpr ht.2),integrate b ht.1]
  rfl

theorem mix_data (a:Extremal .lower) (b:Extremal .upper) {t:ℝ} (ht:t∈Set.Icc 0 1) :
    seven id (mixture a.rule b.rule t) ∧ next id (mixture a.rule b.rule t)=
    (1-t)*value .lower+t*value .upper := by
  constructor
  · intro i;change (∫y:ℝ,y^(i:ℕ) ∂_)=_
    rw [mix_integral _ _ ht,a.seven _ (by omega),b.seven _ (by omega),MellinMixedKKRadauSevenWeights.fits]
    ring
  · change (∫y:ℝ,y^7 ∂_)=_
    rw [mix_integral _ _ ht,a.exact,b.exact]

def Feasible (x:ℝ) : Prop:=∃μ:Measure ℝ,IsProbabilityMeasure μ ∧ Supported id μ ∧ seven id μ ∧ next id μ=x

theorem sharp_iff (x:ℝ): Feasible x ↔ x∈Set.Icc (408406/2760615) (2858872/19324305) := by
  constructor
  · rintro ⟨μ,P,U,M,H⟩
    letI:IsProbabilityMeasure μ:=P
    rw [←H];exact MellinMixedKKSevenMomentCone.sandwich measurable_id U M
  · intro H
    obtain ⟨a⟩:=construct .lower;obtain ⟨b⟩:=construct .upper
    let L:=value .lower;let R:=value .upper
    have strict:L<R:=by norm_num [L,R,value]
    let t:=(x-L)/(R-L)
    have ht:t∈Set.Icc 0 1:=⟨div_nonneg (sub_nonneg.mpr H.1) (sub_pos.mpr strict).le,
      (div_le_one (sub_pos.mpr strict)).2 (sub_le_sub_right (show x≤R from H.2) L)⟩
    obtain ⟨M,N⟩:=mix_data a b ht
    refine ⟨mixture a.rule b.rule t,probability _ _ ht,mix_supported _ _ _,M,N.trans ?_⟩
    change (1-(x-L)/(R-L))*L+(x-L)/(R-L)*R=x
    field_simp [(sub_pos.mpr strict).ne'] <;> ring
#print axioms sharp_iff
end
end AdS4CFT3.MellinMixedKKSevenMomentRange

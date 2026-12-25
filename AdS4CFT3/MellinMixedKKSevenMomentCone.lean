import AdS4CFT3.MellinMixedKKSixMomentAngularEnvelope
/-!
# An eighth-moment consistency window from seven 11D angular coefficients

This test uses arbitrary positive Borel laws on the correct support,
not a polynomial Ansatz for a density. The two sextic-square endpoint
separators yield rational lower and upper limits for the next unseen
coefficient. Only the optical subsystem, not the full higher-twist CFT,
has supplied all seven input moments unconditionally.
-/
namespace AdS4CFT3.MellinMixedKKSevenMomentCone
open MeasureTheory Set Finset
open MellinMixedKKSixMomentAngularEnvelope (Supported powers)
noncomputable section
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
def data : Fin 7 → ℝ := ![1,(2/3),(7/15),(12/35),(83/315),(146/693),(523/3003)]
def seven (U:Ω→ℝ) (μ:Measure Ω) : Prop :=
  ∀i:Fin 7,(∫a,U a^(i:ℕ) ∂μ)=data i
def next (U:Ω→ℝ) (μ:Measure Ω) : ℝ := ∫a,U a^7 ∂μ
def low (y:ℝ) : ℝ := (y-1/2)*(429*y^3-990*y^2+747*y-184)^2
def high (y:ℝ) : ℝ := (1-y)*(429*y^3-891*y^2+603*y-133)^2
def coeffLow : Fin 8→ℝ := ![-16928,171304,(-1472121/2),1740795,-2447445,2045736,(-1882881/2),184041]
def coeffHigh : Fin 8→ℝ := ![17689,-178087,761013,-1789275,2499915,-2075733,948519,-184041]
def eval (c:Fin 8→ℝ) (y:ℝ) : ℝ := ∑i:Fin 8,c i*y^(i:ℕ)
theorem low_eq (y:ℝ) : low y=eval coeffLow y :=by norm_num [low,eval,coeffLow,Fin.sum_univ_succ];ring
theorem high_eq (y:ℝ) : high y=eval coeffHigh y :=by norm_num [high,eval,coeffHigh,Fin.sum_univ_succ];ring
theorem read {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (c:Fin 8→ℝ) :
    (∫a,eval c (U a) ∂μ)=∑i:Fin 8,c i*(∫a,U a^(i:ℕ) ∂μ) := by
  unfold eval
  rw [integral_finsetSum _ (fun i _=>(powers M S _).const_mul (c i))]
  simp only [integral_const_mul]
theorem attach {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (H:seven U μ) (c:Fin 8→ℝ) :
    (∫a,eval c (U a) ∂μ)=(∑i:Fin 7,c i.castSucc * data i)+ c (Fin.last 7)*next U μ := by
  rw [read M S,Fin.sum_univ_castSucc]
  have D (i:Fin 7) : (∫a,U a^(i:ℕ) ∂μ)=data i := H i
  simp only [Fin.val_castSucc,Fin.val_last,D,next]
theorem lower_value {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (H:seven U μ) :
    (∫a,low (U a) ∂μ)=184041*(next U μ-408406/2760615) := by
  simp only [low_eq]
  rw [attach M S H];norm_num [coeffLow,data,Fin.sum_univ_succ];ring
theorem upper_value {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (H:seven U μ) :
    (∫a,high (U a) ∂μ)=184041*(2858872/19324305-next U μ) := by
  simp only [high_eq]
  rw [attach M S H];norm_num [coeffHigh,data,Fin.sum_univ_succ];ring
theorem sandwich {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (H:seven U μ) :
    408406/2760615 ≤ next U μ ∧ next U μ ≤ 2858872/19324305 := by
  have L:0≤∫a,low (U a) ∂μ:=integral_nonneg_of_ae (S.mono (fun a ha=>
    mul_nonneg (sub_nonneg.mpr ha.1) (sq_nonneg _)))
  have R:0≤∫a,high (U a) ∂μ:=integral_nonneg_of_ae (S.mono (fun a ha=>
    mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg _)))
  rw [lower_value M S H] at L
  rw [upper_value M S H] at R
  constructor <;> linarith
theorem actual_optical_margin :
    (952/6435:ℝ)-408406/2760615=2/2760615 ∧ 2858872/19324305-(952/6435:ℝ)=16/19324305 := by
  norm_num
#print axioms sandwich
end
end AdS4CFT3.MellinMixedKKSevenMomentCone

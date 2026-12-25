import AdS4CFT3.AnnularRTFluxBarrier

/-!
# Calibration along arbitrary folded meridians

The two signed supports have exact primitives on the open polar-sine
chart. One may change the support sign at *any* maximum of the actual
path. The resulting lower bound depends solely on the two boundary
log radii, the two cutoff heights and the maximum reached. It does not
require monotonicity, stationarity, or reflection symmetry of the path.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def chargePrimitive (q t : ℝ) := ∫z in (1/2:ℝ)..t,intercept z q

theorem polar_interval {e t : ℝ} (E : e∈Ioo (0:ℝ) 1) (T : t∈Ioo (0:ℝ) 1) :
    uIcc e t⊆Ioo (0:ℝ) 1 := by
  rcases le_total e t with h|h
  · rw [uIcc_of_le h]; exact Icc_subset_Ioo E.1 T.2
  · rw [uIcc_of_ge h]; exact Icc_subset_Ioo T.1 E.2

theorem intercept_cont (q : ℝ) : ContinuousOn (fun t=>intercept t q) (Ioo (0:ℝ) 1) := by
  have g : Continuous ang := continuous_const.sub (continuous_id.pow 2)
  have m : Continuous (fun t=>margin t q) := g.sub (continuous_const.mul (continuous_id.pow 4))
  exact m.sqrt.continuousOn.div ((continuous_id.pow 2).mul g.sqrt).continuousOn
    (fun t T=>(mul_pos (sq_pos_of_pos T.1) (sqrt_pos.mpr (ang_pos T))).ne')

theorem primitive_d {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (chargePrimitive q) (intercept t q) t := by
  have C := intercept_cont q
  exact intervalIntegral.integral_hasDerivAt_right
    ((C.mono (polar_interval (by constructor <;> norm_num : (1/2:ℝ)∈Ioo (0:ℝ) 1) T)).intervalIntegrable)
    (C.stronglyMeasurableAtFilter isOpen_Ioo t T) (C.continuousAt (isOpen_Ioo.mem_nhds T))

structure MeridianCurve where
  height : ℝ→ℝ
  logScale : ℝ→ℝ
  heightRate : ℝ→ℝ
  scaleRate : ℝ→ℝ

def MeridianCurve.smoothOn (c : MeridianCurve) (S : Set ℝ) : Prop :=
  (∀s∈S,HasDerivAt c.height (c.heightRate s) s ∧ HasDerivAt c.logScale (c.scaleRate s) s) ∧
  ContinuousOn c.heightRate S ∧ ContinuousOn c.scaleRate S

theorem MeridianCurve.smooth_mono {c : MeridianCurve} {S T : Set ℝ} (C : c.smoothOn T)
    (h : S⊆T) : c.smoothOn S := ⟨fun s hs=>C.1 s (h hs),C.2.1.mono h,C.2.2.mono h⟩

def MeridianCurve.cost (c : MeridianCurve) (s : ℝ) := meridianLength (c.height s) (c.heightRate s) (c.scaleRate s)

theorem MeridianCurve.cost_cont {c : MeridianCurve} {S : Set ℝ} (C : c.smoothOn S) (p : ∀s∈S,0<c.height s) :
    ContinuousOn c.cost S := by
  have H : ContinuousOn c.height S := fun s hs=>(C.1 s hs).1.continuousAt.continuousWithinAt
  have G : ContinuousOn (fun s=>ang (c.height s)) S := continuousOn_const.sub (H.pow 2)
  exact ((C.2.1.pow 2).add (G.mul (C.2.2.pow 2))).sqrt.div (H.pow 2) (fun s hs=>pow_ne_zero 2 (p s hs).ne')

theorem charged_leg {a l h : ℝ} (A : a∈Ioo (0:ℝ) 1) (O : l≤h) (c : MeridianCurve)
    (C : c.smoothOn (Icc l h)) (T : ∀s∈Icc l h,c.height s∈Ioc (0:ℝ) a) {σ : ℝ} (sign : σ=1 ∨ σ= -1) :
    waistCharge a*(c.logScale h-c.logScale l)+σ*(chargePrimitive (waistCharge a) (c.height h)-
      chargePrimitive (waistCharge a) (c.height l)) ≤ ∫s in l..h,c.cost s := by
  let q := waistCharge a
  let g := fun s=>q*c.scaleRate s+σ*(intercept (c.height s) q*c.heightRate s)
  let f := fun s=>q*c.logScale s+σ*chargePrimitive q (c.height s)
  have TI (s : ℝ) (I : s∈Icc l h) : c.height s∈Ioo (0:ℝ) 1 := ⟨(T s I).1,(T s I).2.trans_lt A.2⟩
  have H : ContinuousOn c.height (Icc l h) := fun s hs=>(C.1 s hs).1.continuousAt.continuousWithinAt
  have J : ContinuousOn g (uIcc l h) := by
    rw [uIcc_of_le O]
    exact (continuousOn_const.mul C.2.2).add (continuousOn_const.mul (((intercept_cont q).comp H TI).mul C.2.1))
  have F (s : ℝ) (I : s∈uIcc l h) : HasDerivAt f (g s) s := by
    rw [uIcc_of_le O] at I
    exact ((C.1 s I).2.const_mul q).fun_add (((primitive_d (TI s I) q).comp s (C.1 s I).1).const_mul σ)
  have D := intervalIntegral.integral_eq_sub_of_hasDerivAt F J.intervalIntegrable
  have K : ContinuousOn c.cost (uIcc l h) := by rw [uIcc_of_le O]; exact MeridianCurve.cost_cont C (fun s hs=>(T s hs).1)
  have M := intervalIntegral.integral_mono_on (μ:=volume) O J.intervalIntegrable K.intervalIntegrable (fun s S=>by
    have P := signed_supports A (T s S) (c.heightRate s) (c.scaleRate s)
    rcases sign with e|e <;> rw [show g s=q*c.scaleRate s+σ*(intercept (c.height s) q*c.heightRate s) from rfl,e]
    · simpa only [one_mul,q,MeridianCurve.cost] using P.1
    · simpa only [neg_one_mul,sub_eq_add_neg,q,MeridianCurve.cost] using P.2)
  rw [D] at M; dsimp [f,q] at M; linarith

theorem max_cutoff_comparison {a l m h : ℝ} (A : a∈Ioo (0:ℝ) 1) (O : l≤m) (P : m≤h)
    (c : MeridianCurve) (C : c.smoothOn (Icc l h)) (T : ∀s∈Icc l h,c.height s∈Ioc (0:ℝ) a) (top : c.height m=a) :
    waistCharge a*(c.logScale h-c.logScale l)+
      (2*chargePrimitive (waistCharge a) a-chargePrimitive (waistCharge a) (c.height l)-chargePrimitive (waistCharge a) (c.height h))
        ≤ ∫s in l..h,c.cost s := by
  have L : Icc l m⊆Icc l h := Icc_subset_Icc_right P
  have R : Icc m h⊆Icc l h := Icc_subset_Icc_left O
  have U := charged_leg A O c (MeridianCurve.smooth_mono C L) (fun s hs=>T s (L hs)) (σ:=1) (Or.inl rfl)
  have V := charged_leg A P c (MeridianCurve.smooth_mono C R) (fun s hs=>T s (R hs)) (σ:= -1) (Or.inr rfl)
  have K := MeridianCurve.cost_cont C (fun s hs=>(T s hs).1)
  have kl : ContinuousOn c.cost (uIcc l m) := by rw [uIcc_of_le O]; exact K.mono L
  have kr : ContinuousOn c.cost (uIcc m h) := by rw [uIcc_of_le P]; exact K.mono R
  rw [←intervalIntegral.integral_add_adjacent_intervals kl.intervalIntegrable kr.intervalIntegrable]
  rw [top] at U V; linarith

#print axioms max_cutoff_comparison
end AdS4CFT3.AnnularRT

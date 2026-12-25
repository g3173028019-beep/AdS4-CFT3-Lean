import AdS4CFT3.DiskQESSemiclassicalExpansion

/-!
# Nonlinear QES radial current inversion on the actual disk normal graph

The actual area density has conserved momentum p(t)h'/sqrt(1+a(t)h'²),
p=a/t², a=1−t². With affine bulk shape source j and semiclassical
coupling eps=4G/L², quantum extremality is (flux)'=epsj, with zero axis
current and fixed conformal rim. For every source satisfying the strict
subcritical pointwise flux condition throughout the closed hemisphere,
invert the actual nonlinear density without a Taylor approximation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT

def sourceSquare (j : ℝ→ℝ) (t : ℝ) := ang t*(slope j t)^2
def discriminant (eps : ℝ) (j : ℝ→ℝ) (t : ℝ) := 1-eps^2*sourceSquare j t
def nonlinearSlope (eps : ℝ) (j : ℝ→ℝ) (t : ℝ) :=
  eps*slope j t/sqrt (discriminant eps j t)
def nonlinearShape (eps : ℝ) (j : ℝ→ℝ) (t : ℝ) := ∫s in (0:ℝ)..t,nonlinearSlope eps j s

def Subcritical (eps : ℝ) (j : ℝ→ℝ) : Prop :=
  ∀t∈Icc (0:ℝ) 1, 0<discriminant eps j t

theorem sourceSquare_cont {j : ℝ→ℝ} (J : Continuous j) : Continuous (sourceSquare j) := by
  unfold sourceSquare ang; exact (continuous_const.sub (continuous_id.pow 2)).mul ((slope_regular J).pow 2)

theorem sourceSquare_nonneg {j : ℝ→ℝ} {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    0≤sourceSquare j t := by
  have A : 0≤ang t := by unfold ang; nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith [T.1])]
  unfold sourceSquare; positivity

theorem discriminant_cont {j : ℝ→ℝ} (J : Continuous j) (eps : ℝ) :
    Continuous (discriminant eps j) :=
  continuous_const.sub ((sourceSquare_cont J).const_mul _)

theorem exists_subcritical_interval {j : ℝ→ℝ} (J : Continuous j) :
    ∃δ>0, ∀eps:ℝ, |eps|<δ → Subcritical eps j := by
  obtain ⟨t,T,H⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) (sourceSquare_cont J).continuousOn
  let M:= max 1 (sourceSquare j t)
  have MP : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1/(M+1),by positivity,?_⟩
  intro eps L x X
  have B : sourceSquare j x≤M := (H X).trans (le_max_right _ _)
  have F : |eps| *(M+1)<1 := by
    have E:= (lt_div_iff₀ (show 0<M+1 by positivity)).mp L
    exact E
  have epsB : |eps|<1 := by nlinarith only [F,mul_nonneg (abs_nonneg eps) MP.le]
  have E1 : |eps| *M<1 := by nlinarith only [F,abs_nonneg eps]
  have E2 : |eps| *(|eps| *sourceSquare j x)<1 := by
    have K : |eps| *sourceSquare j x≤|eps| *M:=mul_le_mul_of_nonneg_left B (abs_nonneg eps)
    have K0 : 0≤|eps| *sourceSquare j x:=by exact mul_nonneg (abs_nonneg eps) (sourceSquare_nonneg X)
    calc _≤1*(|eps| *sourceSquare j x):=mul_le_mul_of_nonneg_right epsB.le K0
         _<1:=by simpa using K.trans_lt E1
  unfold discriminant
  rw [←sq_abs eps,pow_two,mul_assoc]; linarith only [E2]

theorem inverse_regular {j : ℝ→ℝ} (J : Continuous j) {eps : ℝ} (H : Subcritical eps j) :
    ContinuousOn (nonlinearSlope eps j) (Icc (0:ℝ) 1) := by
  unfold nonlinearSlope
  exact ((slope_regular J).const_mul eps).continuousOn.div
    ((continuous_sqrt.comp (discriminant_cont J eps)).continuousOn) fun t T=>(sqrt_pos.mpr (H t T)).ne'

theorem center_and_rim {j : ℝ→ℝ} (eps : ℝ) :
    nonlinearSlope eps j 0=0 ∧ nonlinearSlope eps j 1= -eps*j 1/2 := by
  rw [nonlinearSlope,(slopes_at_ends j).1,nonlinearSlope,(slopes_at_ends j).2]
  constructor
  · simp
  · simp [discriminant,sourceSquare,ang]; ring

theorem inverse_root {j : ℝ→ℝ} {eps t : ℝ} (T : t∈Ioo (0:ℝ) 1) (H : Subcritical eps j) :
    gramRoot t (nonlinearSlope eps j t) 0=1/sqrt (discriminant eps j t) := by
  have D:=H t (Ioo_subset_Icc_self T)
  have B : 0<sqrt (discriminant eps j t):=sqrt_pos.mpr D
  have S:=sq_sqrt D.le
  have R:=root_sq T (nonlinearSlope eps j t) 0
  have A : 0<gramRoot t (nonlinearSlope eps j t) 0:=root_pos T _ _
  have E : gramRoot t (nonlinearSlope eps j t) 0^2*(discriminant eps j t)=1 := by
    rw [R]; unfold nonlinearSlope K
    simp only [zero_pow (by norm_num : 2≠0),zero_div,add_zero]
    rw [div_pow,S]
    field_simp [D.ne']; unfold discriminant sourceSquare; ring
  have Z : (gramRoot t (nonlinearSlope eps j t) 0*sqrt (discriminant eps j t))^2=1 := by
    rw [mul_pow,S,E]
  apply (eq_div_iff B.ne').mpr
  nlinarith only [Z,mul_pos A B]

theorem physical_current {j : ℝ→ℝ} {eps t : ℝ} (T : t∈Ioo (0:ℝ) 1) (H : Subcritical eps j) :
    flux t (nonlinearSlope eps j t)= -eps*tailSource j t := by
  have B : 0<sqrt (discriminant eps j t):=sqrt_pos.mpr (H t (Ioo_subset_Icc_self T))
  unfold flux; rw [inverse_root T H]; unfold nonlinearSlope
  field_simp [B.ne']
  have E:=radial_current T.1 j
  linear_combination eps*E

theorem actual_nonlinear_equation {j : ℝ→ℝ} (J : Continuous j) {eps t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (H : Subcritical eps j) :
    HasDerivAt (fun t=>flux t (nonlinearSlope eps j t)) (eps*j t) t := by
  have D:=(tail_d J t).const_mul (-eps)
  have D0 : HasDerivAt (fun t=> -eps*tailSource j t) (eps*j t) t := by
    apply D.congr_deriv; ring
  apply D0.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with u U using physical_current U H

theorem nonlinear_shape_d {j : ℝ→ℝ} (J : Continuous j) {eps t : ℝ}
    (H : Subcritical eps j) (T : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (nonlinearShape eps j) (nonlinearSlope eps j t) t := by
  have C:=inverse_regular J H
  have I : IntervalIntegrable (nonlinearSlope eps j) volume 0 t :=
    (C.mono (Icc_subset_Icc_right T.2.le)).intervalIntegrable_of_Icc T.1.le
  have D : ContinuousAt (nonlinearSlope eps j) t :=
    (C t (Ioo_subset_Icc_self T)).continuousAt (Icc_mem_nhds T.1 T.2)
  have B : Measurable (nonlinearSlope eps j) := by
    unfold nonlinearSlope
    exact ((slope_regular J).const_mul eps).measurable.div (continuous_sqrt.comp (discriminant_cont J eps)).measurable
  exact intervalIntegral.integral_hasDerivAt_right I B.stronglyMeasurable.stronglyMeasurableAtFilter D

theorem nonlinear_shape_cont {j : ℝ→ℝ} (J : Continuous j) {eps : ℝ} (H : Subcritical eps j) :
    ContinuousOn (nonlinearShape eps j) (Icc (0:ℝ) 1) := by
  have I : IntegrableOn (nonlinearSlope eps j) (Icc (0:ℝ) 1) :=
    (inverse_regular J H).integrableOn_compact isCompact_Icc
  rw [←uIcc_of_le zero_le_one] at I ⊢
  exact intervalIntegral.continuousOn_primitive_interval I

@[simp] theorem anchored_shape (eps : ℝ) (j : ℝ→ℝ) : nonlinearShape eps j 0=0 := by simp [nonlinearShape]

#print axioms exists_subcritical_interval
#print axioms physical_current
#print axioms actual_nonlinear_equation
#print axioms nonlinear_shape_d
end AdS4CFT3.DiskQES.Nonlinear

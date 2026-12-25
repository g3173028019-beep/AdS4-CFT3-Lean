import AdS4CFT3.DiskQESNonlinearRegularUniqueness

/-!
# Uniform subcritical inverse bounds for state-dependent QES force

A nonlinear bulk entropy Hessian feeds back into the radial source.
To solve the exact area equation by contraction, bound the already
derived local inverse on |v|≤1/2 and a=1−t²∈[0,1]. Its exact
slope map has Lipschitz constant at most four there, and its value
is bounded by twice the unsaturated current. These estimates are
uniform at both singular graph endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT

def inverseCurrent (a v : ℝ) := v/sqrt (1-a*v^2)

theorem inverse_denominator_lower {a v : ℝ} (A : a∈Icc (0:ℝ) 1) (V : |v|≤1/2) :
    (1/2:ℝ)≤sqrt (1-a*v^2) := by
  have V2 : v^2≤1/4 := by
    have H:=abs_le.mp V
    nlinarith only [mul_nonneg (sub_nonneg.mpr H.2) (sub_nonneg.mpr H.1)]
  have E : a*v^2≤1/4 := (mul_le_of_le_one_left (sq_nonneg v) A.2).trans V2
  calc
    (1/2:ℝ)=sqrt (1/4) := by norm_num
    _≤sqrt (1-a*v^2):=sqrt_le_sqrt (by linarith only [E])

theorem inverse_current_bound {a v : ℝ} (A : a∈Icc (0:ℝ) 1) (V : |v|≤1/2) :
    |inverseCurrent a v|≤2*|v| := by
  have D:=inverse_denominator_lower A V
  have d : 0<sqrt (1-a*v^2) := by linarith only [D]
  unfold inverseCurrent; rw [abs_div,abs_of_pos d]
  apply (div_le_iff₀ d).mpr
  nlinarith only [mul_nonneg (abs_nonneg v) (show 0≤2*sqrt (1-a*v^2)-1 by linarith only [D])]

theorem inverse_root_difference {a v w : ℝ} (A : a∈Icc (0:ℝ) 1)
    (V : |v|≤1/2) (W : |w|≤1/2) :
    |sqrt (1-a*v^2)-sqrt (1-a*w^2)|≤|v-w| := by
  let d:=sqrt (1-a*v^2); let e:=sqrt (1-a*w^2)
  have D : 1/2≤d:=inverse_denominator_lower A V
  have E : 1/2≤e:=inverse_denominator_lower A W
  have S : 1≤d+e:=by linarith only [D,E]
  have D2 : d^2=1-a*v^2 := by
    have P : 0<d:=by linarith only [D]
    by_contra! B
    have B0 : ¬0≤1-a*v^2 := fun N=>B (sq_sqrt N)
    have Z : d=0:=sqrt_eq_zero_of_nonpos (lt_of_not_ge B0).le
    linarith only [P,Z]
  have E2 : e^2=1-a*w^2 := by
    have P : 0<e:=by linarith only [E]
    by_contra! B
    have B0 : ¬0≤1-a*w^2 := fun N=>B (sq_sqrt N)
    have Z : e=0:=sqrt_eq_zero_of_nonpos (lt_of_not_ge B0).le
    linarith only [P,Z]
  have K : (d-e)*(d+e)= -a*(v-w)*(v+w) := by nlinarith only [D2,E2]
  have B : |v+w|≤1 := (abs_add_le v w).trans (by linarith only [V,W])
  have J : |d-e| *(d+e)=a*|v-w| *|v+w| := by
    rw [←abs_of_nonneg (show 0≤d+e by linarith only [S]),←abs_mul,K,abs_mul,abs_mul,abs_neg,abs_of_nonneg A.1]
  calc
    _≤|d-e| *(d+e):=by nlinarith only [mul_nonneg (abs_nonneg (d-e)) (sub_nonneg.mpr S)]
    _=a*|v-w| *|v+w|:=J
    _≤a*|v-w|:=mul_le_of_le_one_right (mul_nonneg A.1 (abs_nonneg _)) B
    _≤|v-w|:=mul_le_of_le_one_left (abs_nonneg _) A.2

theorem inverse_current_lipschitz {a v w : ℝ} (A : a∈Icc (0:ℝ) 1)
    (V : |v|≤1/2) (W : |w|≤1/2) :
    |inverseCurrent a v-inverseCurrent a w|≤4*|v-w| := by
  let d:=sqrt (1-a*v^2); let e:=sqrt (1-a*w^2)
  have D : 1/2≤d:=inverse_denominator_lower A V
  have E : 1/2≤e:=inverse_denominator_lower A W
  have d0 : 0<d:=by linarith only [D]
  have e0 : 0<e:=by linarith only [E]
  have DE : 1/4≤d*e := by nlinarith only [mul_le_mul D E (by norm_num : (0:ℝ)≤1/2) d0.le]
  have J : |d-e|≤|v-w|:=inverse_root_difference A V W
  have P : |v-w| /d≤2*|v-w| := by
    apply (div_le_iff₀ d0).mpr; nlinarith only [mul_nonneg (abs_nonneg (v-w)) (show 0≤2*d-1 by linarith only [D])]
  have T : |w| *|e-d| /(d*e)≤2*|v-w| := by
    have J1 : |e-d|≤|v-w| := by rwa [abs_sub_comm] at J
    have S : |w| *|e-d|≤(1/2)*|v-w| :=
      mul_le_mul W J1 (abs_nonneg _) (by norm_num)
    apply (div_le_iff₀ (mul_pos d0 e0)).mpr
    nlinarith only [S,mul_nonneg (abs_nonneg (v-w)) (sub_nonneg.mpr DE)]
  change |v/d-w/e|≤_
  rw [show v/d-w/e=(v-w)/d+w*(e-d)/(d*e) by field_simp [d0.ne',e0.ne']; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos d0,abs_div,abs_mul,abs_of_pos (mul_pos d0 e0)]
  linarith only [P,T]

theorem bounded_slope {j : ℝ→ℝ} {M : ℝ} (M0 : 0≤M) (H : ∀t∈Icc (0:ℝ) 1, |j t|≤M)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) : |slope j t|≤M := by
  have K : 0≤regularKernel t:=by unfold regularKernel; positivity
  have K1 : regularKernel t≤1 := by
    unfold regularKernel; rw [max_eq_right T.1]
    apply (div_le_iff₀ (by linarith only [T.1] : 0<1+t)).mpr
    nlinarith only [mul_nonneg T.1 (sub_nonneg.mpr T.2)]
  have E (s : ℝ) (S : s∈uIoc (0:ℝ) 1) : ‖j (t+(1-t)*s)‖≤M := by
    rw [uIoc_of_le zero_le_one] at S
    rw [Real.norm_eq_abs]
    apply H
    refine ⟨?_,?_⟩
    · nlinarith only [T.1,mul_nonneg (sub_nonneg.mpr T.2) S.1.le]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (sub_nonneg.mpr S.2)]
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const E
  rw [Real.norm_eq_abs] at I
  have B : |tailMean j t|≤M := by simpa [tailMean] using I
  unfold slope; rw [abs_mul,abs_neg,abs_of_nonneg K]
  exact (mul_le_mul_of_nonneg_left B K).trans (mul_le_of_le_one_left M0 K1)

theorem slope_sub {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k) (t : ℝ) :
    slope j t-slope k t=slope (fun x=>j x-k x) t := by
  have A : IntervalIntegrable (fun s=>j (t+(1-t)*s)) volume 0 1 := (J.comp (by fun_prop)).intervalIntegrable _ _
  have B : IntervalIntegrable (fun s=>k (t+(1-t)*s)) volume 0 1 := (K.comp (by fun_prop)).intervalIntegrable _ _
  unfold slope tailMean
  rw [intervalIntegral.integral_sub A B]; ring

theorem nonlinearSlope_from_inverse (eps : ℝ) (j : ℝ→ℝ) (t : ℝ) :
    nonlinearSlope eps j t=inverseCurrent (ang t) (eps*slope j t) := by
  unfold nonlinearSlope inverseCurrent discriminant sourceSquare
  congr 2; ring

#print axioms inverse_current_lipschitz
#print axioms bounded_slope
end AdS4CFT3.DiskQES.Nonlinear

import AdS4CFT3.DiskQESCovariantPoissonMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform O(t²) trace for general C¹,¹ null cuts

The principal odd shape displacement cancels in the actual convolution.
A Lipschitz first derivative bounds the symmetric second increment,
which is integrated against the *already normalized* angular kernel.
The bound is uniform in boundary angle and remains valid without a
Fourier truncation, small amplitude, analyticity, or a circular rim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

def symDiff (b : ℝ→ℝ) (φ θ : ℝ) := (b (φ+θ)+b (φ-θ))/2-b φ

theorem taylor_lipschitz {b d : ℝ→ℝ} (D : ∀x,HasDerivAt b (d x) x) {M : ℝ} (m : 0≤M)
    (L : ∀x y,|d x-d y|≤M*|x-y|) (φ h : ℝ) :
    |b (φ+h)-b φ-h*d φ|≤M*h^2 := by
  let f:=fun t:ℝ=>b (φ+t*h)-t*h*d φ
  let v:=fun t:ℝ=>h*(d (φ+t*h)-d φ)
  have V (t : ℝ) : HasDerivAt f (v t) t := by
    have P:=(hasDerivAt_id' t).mul_const h
    apply (((D (φ+t*h)).comp t (P.const_add φ)).fun_sub (P.mul_const (d φ))).congr_deriv
    unfold v; ring
  have E (t : ℝ) (T : t∈Ico (0:ℝ) 1) : ‖v t‖≤M*h^2 := by
    have B:=L (φ+t*h) φ
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg T.1] at B
    have H : t*|h|≤|h|:=mul_le_of_le_one_left (abs_nonneg _) T.2.le
    have K:=mul_le_mul_of_nonneg_left (B.trans (mul_le_mul_of_nonneg_left H m)) (abs_nonneg h)
    change |h * (d (φ+t*h)-d φ)| ≤ M*h^2
    rw [abs_mul]
    calc
      _ ≤ |h| * (M * |h|) := K
      _ = M * |h| ^ 2 := by ring
      _ = M*h^2 := by rw [sq_abs]
  have J:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=1)
    (fun t _=>(V t).hasDerivWithinAt) E 1 (right_mem_Icc.mpr zero_le_one)
  simp [f,Real.norm_eq_abs] at J
  convert J using 1 <;> congr 1 <;> ring

theorem second_difference {b d : ℝ→ℝ} (D : ∀x,HasDerivAt b (d x) x) {M : ℝ} (m : 0≤M)
    (L : ∀x y,|d x-d y|≤M*|x-y|) (φ : ℝ) {θ : ℝ} (T : |θ|≤π) :
    |symDiff b φ θ|≤(M*π^2/2)*(1-cos θ) := by
  have P:=taylor_lipschitz D m L φ θ; have N:=taylor_lipschitz D m L φ (-θ)
  have h : 2*symDiff b φ θ=(b (φ+θ)-b φ-θ*d φ)+(b (φ+(-θ))-b φ-(-θ)*d φ) := by
    unfold symDiff; rw [←sub_eq_add_neg]; ring
  have K:=abs_add_le (b (φ+θ)-b φ-θ*d φ) (b (φ+(-θ))-b φ-(-θ)*d φ)
  rw [←h,abs_mul,abs_of_pos two_pos] at K; rw [neg_sq] at N
  have C:=cos_le_one_sub_mul_cos_sq T
  have A : θ^2≤π^2/2*(1-cos θ) := by
    field_simp [pi_pos.ne'] at C; nlinarith only [C]
  nlinarith only [K,P,N,mul_le_mul_of_nonneg_left A m]

theorem cancel_odd {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) {b : ℝ→ℝ} (C : Continuous b) (φ : ℝ) :
    (∫θ in -π..π,K q θ*symDiff b φ θ)=
      (∫θ in -π..π,K q θ*b (φ+θ))-2*π*b φ := by
  let f:=fun θ=>K q θ*b (φ+θ); let g:=fun θ=>K q θ*b (φ-θ)
  have F : Continuous f := (kernel_cont Q).mul (C.comp (continuous_const.add continuous_id))
  have G : Continuous g := (kernel_cont Q).mul (C.comp (continuous_const.sub continuous_id))
  have D : ∀θ,K q θ*symDiff b φ θ=(f θ+g θ)/2-K q θ*b φ := by intro θ; unfold symDiff f g; ring
  have V:=intervalIntegral.integral_comp_neg (a:= -π) (b:=π) (f:=f)
  have W (θ:ℝ) : f (-θ)=g θ := by simp [f,g,K,sub_eq_add_neg]
  simp_rw [W] at V; rw [neg_neg] at V
  simp_rw [D]
  rw [intervalIntegral.integral_sub (f:=fun θ=>(f θ+g θ)/2) (g:=fun θ=>K q θ*b φ)
    (μ:=volume) (((F.add G).div_const 2).intervalIntegrable _ _)
    (((kernel_cont Q).mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_div,
    intervalIntegral.integral_add (F.intervalIntegrable _ _) (G.intervalIntegrable _ _),V,intervalIntegral.integral_mul_const,(probability Q).1]
  change _=(∫θ in -π..π,f θ)-_; ring

theorem quadratic_trace {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) {b d : ℝ→ℝ} (D : ∀x,HasDerivAt b (d x) x)
    {M : ℝ} (m : 0≤M) (L : ∀x y,|d x-d y|≤M*|x-y|) (φ : ℝ) :
    |extend q b φ-b φ|≤(M*π^2/2)*depth q^2 := by
  let Z:=M*π^2/2
  have Z0 : 0≤Z := by dsimp [Z]; positivity
  have C : Continuous b := continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
  have N : Continuous (fun θ=>K q θ*symDiff b φ θ) := by
    have J:=kernel_cont Q; unfold symDiff; fun_prop
  have H : Continuous (fun θ=>Z*(K q θ*(1-cos θ))) := by have J:=kernel_cont Q; fun_prop
  have I : |∫θ in -π..π,K q θ*symDiff b φ θ|≤Z*(2*π*(1-latitude q)) := by
    rw [←(probability Q).2,←intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs (by linarith only [pi_pos])).trans
    apply intervalIntegral.integral_mono_on (by linarith only [pi_pos]) (N.abs.intervalIntegrable _ _) (H.intervalIntegrable _ _)
    intro θ T; rw [abs_mul,abs_of_pos (kernel_pos Q θ),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (second_difference D m L φ (abs_le.mpr T)) (kernel_pos Q θ).le
  rw [cancel_odd Q C φ] at I
  have pos : 0<2*π := by positivity
  have E : extend q b φ-b φ=((∫θ in -π..π,K q θ*b (φ+θ))-2*π*b φ)/(2*π) := by
    unfold extend; field_simp [pos.ne']
  have J:=foliation Q; have O : 1-latitude q≤depth q^2 := by
    nlinarith only [J.2.2.2,mul_nonneg J.1 (sub_nonneg.mpr J.2.1.le)]
  rw [E,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  refine I.trans ?_
  change Z*(2*π*(1-latitude q)) ≤ Z*depth q^2*(2*π)
  calc
    _ = (Z*(1-latitude q))*(2*π) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left O Z0) pos.le

#print axioms cancel_odd
#print axioms quadratic_trace
end AdS4CFT3.DiskQES.ConeKernel

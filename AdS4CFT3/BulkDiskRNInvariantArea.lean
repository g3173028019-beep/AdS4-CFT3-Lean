import AdS4CFT3.BulkDiskRNCoordinates
import AdS4CFT3.BulkDiskRTRemovedCutoff

/-!
# Varying the actual RN wedge area in Schwarzschild coordinates

The vacuum hemisphere is parametrized by Z=Rt, ρ=R√(1−t²).
Unlike a Taylor-truncated FG metric, this area functional retains the
exact RN blackening factor in the radial metric, before differentiating
in η. A common Z cutoff on both metrics is essential. Rationalization
removes the divergent counterterm before the parameter derivative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.RN

def profile (m q R t : ℝ) := m*R^3*t-q*R^4*t^2
def blackening (m q R η t : ℝ) := 1+η*perturb m q (R*t)
def indRoot (m q R η t : ℝ) := t^2+(1-t^2)/blackening m q R η t
def rawArea (m q R η t : ℝ) := (sqrt (indRoot m q R η t)-1)/t^2
def actualArea (m q R η : ℝ) := ∫t in (0:ℝ)..1,rawArea m q R η t
def clipped (m q R η t : ℝ) := max (1/2) (blackening m q R η t)
def regularKernel (m q R η t : ℝ) := (1-t^2)*profile m q R t/
  (clipped m q R η t*(1+sqrt (t^2+(1-t^2)/clipped m q R η t)))
def linearDensity (m q R t : ℝ) := (1-t^2)*profile m q R t/2

theorem radial_perturbation (m q R t : ℝ) :
    perturb m q (R*t) = -t^2*profile m q R t := by unfold perturb profile; ring

theorem induced_gram {t R : ℝ} (T : t∈Ioo (0:ℝ) 1) (rp : 0<R)
    (m q η : ℝ) : let v:=sqrt (1-t^2)
    ((R^2/blackening m q R η t+(-R*t/v)^2)*(R*v)^2)/(R*t)^4=
      indRoot m q R η t/t^4 := by
  dsimp only
  have h : 0<1-t^2 := by nlinarith only [sq_lt_sq' (by linarith only [T.1]:-1<t) T.2]
  have V:=sq_sqrt h.le; have vp:=sqrt_pos.2 h
  unfold indRoot
  by_cases F:blackening m q R η t=0
  · rw [F]; simp; field_simp [rp.ne',T.1.ne',vp.ne'] <;> ring_nf <;> nlinarith only [V]
  · field_simp [rp.ne',T.1.ne',vp.ne',F] <;> ring_nf <;> rw [V] <;> ring

theorem small_exterior (m q R : ℝ) :
    ∀ᶠ η in 𝓝 (0:ℝ),∀t∈Icc (0:ℝ) 1,1/2<blackening m q R η t := by
  have C : Continuous (fun t:ℝ=> -2*profile m q R t) := by unfold profile; fun_prop
  filter_upwards [uniform_metric_neighborhood C] with η H
  intro t T; have A:=(H t T).1
  unfold blackening; rw [radial_perturbation]; nlinarith only [A]

theorem true_raw_area {t : ℝ} (T : t∈Ioo (0:ℝ) 1) {m q R η : ℝ} (F : 1/2<blackening m q R η t) :
    rawArea m q R η t=η*regularKernel m q R η t := by
  let f:=blackening m q R η t
  have fp : 0<f:=by dsimp [f]; linarith
  have a : 0≤1-t^2 := by nlinarith only [sq_lt_sq' (by linarith only [T.1]:-1<t) T.2]
  have s : 0≤t^2+(1-t^2)/f:=add_nonneg (sq_nonneg _) (div_nonneg a fp.le)
  let k:=sqrt (t^2+(1-t^2)/f)
  have kp : 0<1+k:=by dsimp [k]; positivity
  have P : k^2=t^2+(1-t^2)/f:=sq_sqrt s
  have E : (k-1)*(1+k)*f=η*t^2*(1-t^2)*profile m q R t := by
    calc _ = (t^2+(1-t^2)/f-1)*f := by rw [←P]; ring
         _ = (1-t^2)*(1-f) := by field_simp [fp.ne'] <;> ring
         _ = _ := by dsimp [f,blackening]; rw [radial_perturbation]; ring
  unfold rawArea indRoot regularKernel clipped; rw [max_eq_right F.le]
  change (k-1)/t^2=η*((1-t^2)*profile m q R t/(f*(1+k)))
  apply (div_eq_iff (pow_ne_zero 2 T.1.ne')).mpr
  field_simp [fp.ne',kp.ne']; linear_combination (norm:=ring_nf) E

theorem kernel_joint (m q R : ℝ) : Continuous (fun p:ℝ×ℝ=>regularKernel m q R p.1 p.2) := by
  have B (p : ℝ×ℝ) : 0<clipped m q R p.1 p.2 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
  have C : Continuous (fun p:ℝ×ℝ=>clipped m q R p.1 p.2) := by unfold clipped blackening perturb; fun_prop
  have U : Continuous (fun p:ℝ×ℝ=>p.2^2+(1-p.2^2)/clipped m q R p.1 p.2) := by
    exact (continuous_snd.pow 2).add (((continuous_const.sub (continuous_snd.pow 2))).div C (fun p=>(B p).ne'))
  change Continuous (fun p:ℝ×ℝ=>(1-p.2^2)*profile m q R p.2/(clipped m q R p.1 p.2*(1+sqrt (p.2^2+(1-p.2^2)/clipped m q R p.1 p.2))))
  have N : Continuous (fun p:ℝ×ℝ=>(1-p.2^2)*profile m q R p.2) := by unfold profile; fun_prop
  exact N.div (C.mul (continuous_const.add U.sqrt)) (fun p=>mul_ne_zero (B p).ne' (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _))))

theorem actual_metric_derivative (m q R : ℝ) :
    HasDerivAt (actualArea m q R) (∫t in (0:ℝ)..1,linearDensity m q R t) 0 := by
  have C:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=regularKernel m q R) (μ:=volume) (kernel_joint m q R) 0 1
  have I : (∫t in (0:ℝ)..1,regularKernel m q R 0 t)=(∫t in (0:ℝ)..1,linearDensity m q R t) := by
    apply intervalIntegral.integral_congr; intro t _; unfold regularKernel linearDensity clipped blackening
    norm_num
  have V : actualArea m q R 0=0 := by simp [actualArea,rawArea,indRoot,blackening]
  apply hasDerivAt_iff_tendsto_slope.mpr; rw [←I]
  apply (C.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,(small_exterior m q R).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))] with η N E
  have nz : η≠0:=by simpa using N
  have H : actualArea m q R η=η*∫t in (0:ℝ)..1,regularKernel m q R η t := by
    unfold actualArea; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro t T; rw [uIoo_of_le zero_le_one] at T
    exact true_raw_area T (E t (Ioo_subset_Icc_self T))
  rw [slope_def_field,H,V,sub_zero,sub_zero]; field_simp [nz]

#print axioms induced_gram
#print axioms actual_metric_derivative
end AdS4CFT3.BulkDiskModular.RN

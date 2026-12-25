import AdS4CFT3.DiskQESNonlinearFeedbackPhysical
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual quadratic nonlocal bulk entropy functional and shape derivative

The previous regular fixed point solves the true area equation with
force j₀ + K h. If the prescribed continuous entropy kernel K is
symmetric, this is the derivative of the genuine quadratic functional
S_bulk(h)=∫j₀h + (1/2)∫∫ K(t,s)h(t)h(s). The symmetry follows
through a justified Fubini exchange on the compact physical
hemisphere. The kernel is an explicit bulk-state entropy Hessian
input, not an assumed universal positivity or a QFT computation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

def kernelAct (d : FeedbackData) (h : ℝ→ℝ) (t : ℝ) := ∫s in (0:ℝ)..1,d.kernel (t,s)*h s
def kernelPair (d : FeedbackData) (h k : ℝ→ℝ) :=
  ∫t in (0:ℝ)..1,h t*kernelAct d k t
def linearEntropy (d : FeedbackData) (h : ℝ→ℝ) := ∫t in (0:ℝ)..1,d.base t*h t
def quadraticEntropy (d : FeedbackData) (h : ℝ→ℝ) :=
  linearEntropy d h+kernelPair d h h/2
def affinePath (h k : ℝ→ℝ) (s : ℝ) (t : ℝ) := h t+s*k t

def SymmetricKernel (d : FeedbackData) : Prop := ∀t s,d.kernel (t,s)=d.kernel (s,t)

theorem kernel_act_cont (d : FeedbackData) {h : ℝ→ℝ} (H : Continuous h) :
    Continuous (kernelAct d h) := by
  have C : Continuous (fun z:ℝ×ℝ=>d.kernel z*h z.2):=d.kernel_cont.mul (H.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) C 0 1

theorem kernel_action_add (d : FeedbackData) {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) (t : ℝ) :
    kernelAct d (fun x=>h x+k x) t=kernelAct d h t+kernelAct d k t := by
  have C : Continuous (fun s:ℝ=>d.kernel (t,s)):=
    d.kernel_cont.comp (continuous_const.prodMk continuous_id)
  unfold kernelAct; simp_rw [mul_add]
  rw [intervalIntegral.integral_add (f:=fun s=>d.kernel (t,s)*h s) (g:=fun s=>d.kernel (t,s)*k s) ((C.mul H).intervalIntegrable ..) ((C.mul K).intervalIntegrable ..)]

theorem kernel_action_scale (d : FeedbackData) (h : ℝ→ℝ) (c t : ℝ) :
    kernelAct d (fun x=>c*h x) t=c*kernelAct d h t := by
  unfold kernelAct
  simp_rw [show ∀x:ℝ,d.kernel (t,x)*(c*h x)=c*(d.kernel (t,x)*h x) by intro x; ring]
  rw [intervalIntegral.integral_const_mul]

theorem pair_add_left (d : FeedbackData) {h k v : ℝ→ℝ} (H : Continuous h) (K : Continuous k) (V : Continuous v) :
    kernelPair d (fun x=>h x+k x) v=kernelPair d h v+kernelPair d k v := by
  unfold kernelPair; simp_rw [add_mul]
  have C:=kernel_act_cont d V
  rw [intervalIntegral.integral_add (f:=fun t=>h t*kernelAct d v t) (g:=fun t=>k t*kernelAct d v t) ((H.mul C).intervalIntegrable ..) ((K.mul C).intervalIntegrable ..)]

theorem pair_add_right (d : FeedbackData) {h k v : ℝ→ℝ} (H : Continuous h) (K : Continuous k) (V : Continuous v) :
    kernelPair d h (fun x=>k x+v x)=kernelPair d h k+kernelPair d h v := by
  unfold kernelPair; simp_rw [kernel_action_add d K V,mul_add]
  rw [intervalIntegral.integral_add (f:=fun t=>h t*kernelAct d k t) (g:=fun t=>h t*kernelAct d v t) ((H.mul (kernel_act_cont d K)).intervalIntegrable ..)
    ((H.mul (kernel_act_cont d V)).intervalIntegrable ..)]

theorem pair_scale_left (d : FeedbackData) (h k : ℝ→ℝ) (c : ℝ) :
    kernelPair d (fun x=>c*h x) k=c*kernelPair d h k := by
  unfold kernelPair; simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]

theorem pair_scale_right (d : FeedbackData) (h k : ℝ→ℝ) (c : ℝ) :
    kernelPair d h (fun x=>c*k x)=c*kernelPair d h k := by
  unfold kernelPair; simp_rw [kernel_action_scale,show ∀x:ℝ,h x*(c*kernelAct d k x)=c*(h x*kernelAct d k x) by intro x; ring]
  rw [intervalIntegral.integral_const_mul]

theorem kernel_pair_symm (d : FeedbackData) {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k)
    (S : SymmetricKernel d) : kernelPair d h k=kernelPair d k h := by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  let F:=fun t s:ℝ=>d.kernel (t,s)*h t*k s
  have C : Continuous F.uncurry := by
    change Continuous (fun z:ℝ×ℝ=>d.kernel z*h z.1*k z.2)
    exact (d.kernel_cont.mul (H.comp continuous_fst)).mul (K.comp continuous_snd)
  have J : Integrable F.uncurry (μ.prod μ) := by
    unfold μ; rw [Measure.prod_restrict]
    exact (C.continuousOn.integrableOn_compact
      ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have E := integral_integral_swap J
  unfold kernelPair kernelAct; simp only [intervalIntegral.integral_of_le zero_le_one]
  calc
    (∫t in Ioc (0:ℝ) 1,h t*(∫s in Ioc (0:ℝ) 1,d.kernel (t,s)*k s))=
      ∫t,∫s,F t s ∂μ ∂μ := by
        unfold μ; apply setIntegral_congr_fun measurableSet_Ioc; intro t _
        dsimp only
        rw [←integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioc; intro s _; unfold F; ring
    _=∫s,∫t,F t s ∂μ ∂μ:=E
    _=_:=by
      unfold μ; apply setIntegral_congr_fun measurableSet_Ioc; intro s _
      dsimp only
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc; intro t _; dsimp only [F]; rw [S t s]; ring

theorem entropy_linear_add (d : FeedbackData) {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) :
    linearEntropy d (fun x=>h x+k x)=linearEntropy d h+linearEntropy d k := by
  unfold linearEntropy; simp_rw [mul_add]
  rw [intervalIntegral.integral_add (f:=fun t=>d.base t*h t) (g:=fun t=>d.base t*k t) ((d.base_cont.mul H).intervalIntegrable ..)
    ((d.base_cont.mul K).intervalIntegrable ..)]

theorem entropy_linear_scale (d : FeedbackData) (h : ℝ→ℝ) (c : ℝ) :
    linearEntropy d (fun x=>c*h x)=c*linearEntropy d h := by
  unfold linearEntropy; simp_rw [show ∀x:ℝ,d.base x*(c*h x)=c*(d.base x*h x) by intro x; ring]
  rw [intervalIntegral.integral_const_mul]

theorem source_work_split (d : FeedbackData) {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) :
    (∫t in (0:ℝ)..1,physicalSource d h t*k t)=linearEntropy d k+kernelPair d k h := by
  have C:=kernel_act_cont d H
  unfold physicalSource; change (∫t in (0:ℝ)..1,(d.base t+kernelAct d h t)*k t)=_
  simp_rw [add_mul,show ∀t:ℝ,kernelAct d h t*k t=k t*kernelAct d h t by intro t; ring]
  rw [intervalIntegral.integral_add (f:=fun t=>d.base t*k t) (g:=fun t=>k t*kernelAct d h t) ((d.base_cont.mul K).intervalIntegrable ..)
    ((K.mul C).intervalIntegrable ..)]
  rfl

theorem exact_entropy_path (d : FeedbackData) (S : SymmetricKernel d)
    {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) (s : ℝ) :
    quadraticEntropy d (affinePath h k s)=quadraticEntropy d h+
      s*(∫t in (0:ℝ)..1,physicalSource d h t*k t)+s^2*kernelPair d k k/2 := by
  unfold affinePath quadraticEntropy
  rw [entropy_linear_add d H (K.const_mul s),entropy_linear_scale,
    pair_add_left d (h:=h) (k:=fun t=>s*k t) (v:=fun t=>h t+s*k t) H (K.const_mul s) (H.add (K.const_mul s)),
    pair_add_right d (h:=h) (k:=h) (v:=fun t=>s*k t) H H (K.const_mul s),
    pair_add_right d (h:=fun t=>s*k t) (k:=h) (v:=fun t=>s*k t) (K.const_mul s) H (K.const_mul s),
    pair_scale_right,pair_scale_left,pair_scale_left,pair_scale_right,
    kernel_pair_symm d H K S,source_work_split d H K]
  ring

theorem actual_bulk_entropy_force (d : FeedbackData) (S : SymmetricKernel d)
    {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) :
    HasDerivAt (fun s=>quadraticEntropy d (affinePath h k s))
      (∫t in (0:ℝ)..1,physicalSource d h t*k t) 0 := by
  let A:=quadraticEntropy d h
  let B:=(∫t in (0:ℝ)..1,physicalSource d h t*k t)
  let C:=kernelPair d k k
  have E : (fun s=>quadraticEntropy d (affinePath h k s))=
      (fun s=>A+s*B+s^2*C/2) := funext (exact_entropy_path d S H K)
  rw [E]
  have D:=hasDerivAt_id' (0:ℝ)
  have Q:=((D.mul_const B).const_add A).fun_add (((D.fun_pow 2).mul_const C).div_const 2)
  simpa using Q

#print axioms kernel_pair_symm
#print axioms actual_bulk_entropy_force
end AdS4CFT3.DiskQES.Nonlinear

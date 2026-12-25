import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Finite transfer matrix data for a Jacobi-reduced BF mode

For y=ψ/f and j=p f² y′ the static-coordinate radial system has
integrable off-diagonal coefficients at the AdS boundary. We prove
that the two transfer data converge. An arbitrarily small tail of
the coefficient norm, and an exact maximum on each compact slab,
replace an assumption that the wave or its flux was bounded in advance.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology Interval

variable {a : ℝ} {A B Y J : ℝ→ℂ}

structure Transfer (a : ℝ) (A B Y J : ℝ→ℂ) : Prop where
  left : ∀ x,a<x → HasDerivAt Y (A x*J x) x
  right : ∀ x,a<x → HasDerivAt J (B x*Y x) x
  coeffA : ContinuousOn A (Ioi a)
  coeffB : ContinuousOn B (Ioi a)
  intA : IntegrableOn A (Ioi a)
  intB : IntegrableOn B (Ioi a)

def coeffCap (A B : ℝ→ℂ) (x : ℝ) := ‖A x‖+‖B x‖
def state (Y J : ℝ→ℂ) (x : ℝ) := (Y x,J x)

lemma Transfer.cap_int (S : Transfer a A B Y J) : IntegrableOn (coeffCap A B) (Ioi a) := S.intA.norm.add S.intB.norm
lemma cap_nonneg (A B : ℝ→ℂ) (x : ℝ) : 0≤coeffCap A B x := add_nonneg (norm_nonneg _) (norm_nonneg _)
lemma Transfer.jet (S : Transfer a A B Y J) {x : ℝ} (p : a<x) :
    HasDerivAt (state Y J) (A x*J x,B x*Y x) x := (S.left x p).prodMk (S.right x p)

lemma Transfer.growth (S : Transfer a A B Y J) {x : ℝ} (p : a<x) :
    ‖deriv (state Y J) x‖≤coeffCap A B x*‖state Y J x‖ := by
  rw [(S.jet p).deriv]; unfold state coeffCap
  simp only [Prod.norm_def,norm_mul]
  exact max_le (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (le_max_right ..) (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) (le_max_left ..) (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- The same cutoff can be used for a whole frequency window. Only the
integral of a common coefficient majorant determines the cutoff. -/
theorem Transfer.bounded_given_tail (S : Transfer a A B Y J) {d : ℝ} (da : a<d) {cap : ℝ→ℝ}
    (C0 : ∀ x,0≤cap x) (CI : IntegrableOn cap (Ioi d))
    (M : ∀ x,d<x → coeffCap A B x≤cap x) (half : (∫x in Ioi d,cap x)≤1/2) :
    ∀ r∈Ici d,‖state Y J r‖≤2*‖state Y J d‖ := by
  intro r hr
  have C:ContinuousOn (state Y J) (Icc d r):=fun x e=>(S.jet (da.trans_le e.1)).continuousAt.continuousWithinAt
  obtain ⟨v,vb,maximum⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) C.norm
  let K:=‖state Y J v‖
  have KP:0≤K:=norm_nonneg _
  have L:IntervalIntegrable cap volume d v:=(intervalIntegrable_iff_integrableOn_Ioc_of_le vb.1).mpr
    (CI.mono_set (fun _ e=>e.1))
  have I:=norm_sub_le_integral_of_norm_deriv_le_of_le (f:=state Y J) (B:=fun x=>K*cap x) vb.1
    (C.mono (fun _ h=>⟨h.1,h.2.trans vb.2⟩)) (fun x e=>(S.jet (da.trans e.1)).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun x i=>(S.growth (da.trans i.1)).trans (by
      rw [mul_comm K]; exact mul_le_mul (M x i.1) (maximum (show x∈Icc d r from ⟨i.1.le,i.2.le.trans vb.2⟩))
        (norm_nonneg _) (C0 x))))
    (L.const_mul K)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le vb.1] at I
  have Z:(∫x in Ioc d v,cap x)≤∫x in Ioi d,cap x:=setIntegral_mono_set CI
    (ae_of_all _ C0) (Eventually.of_forall (fun _ i=>i.1))
  have triangle:=norm_le_norm_sub_add (state Y J v) (state Y J d)
  have j:=mul_le_mul_of_nonneg_left (Z.trans half) KP
  have u:‖state Y J r‖≤K:=maximum (show r∈Icc d r from ⟨hr,le_rfl⟩)
  dsimp [K] at j u I; linarith

theorem Transfer.bounded_tail (S : Transfer a A B Y J) :
    ∃ d : ℝ,a<d ∧ ∀ x∈Ici d,‖state Y J x‖≤2*‖state Y J d‖ := by
  have T:Tendsto (fun d : ℝ=>∫x in Ioi d,coeffCap A B x) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨d,da,half⟩:=((eventually_gt_atTop a).and (T.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  exact ⟨d,da,S.bounded_given_tail da (cap_nonneg A B) (S.cap_int.mono_set (Ioi_subset_Ioi da.le))
    (fun _ _=>le_rfl) half.le⟩

theorem Transfer.limits (S : Transfer a A B Y J) :
    Tendsto Y atTop (𝓝 (limUnder atTop Y)) ∧ Tendsto J atTop (𝓝 (limUnder atTop J)) := by
  obtain ⟨d,ad,D⟩:=S.bounded_tail
  let K:=2*‖state Y J d‖
  have ld:ContinuousOn Y (Ioi d):=fun x e=>(S.left x (ad.trans e)).continuousAt.continuousWithinAt
  have rd:ContinuousOn J (Ioi d):=fun x e=>(S.right x (ad.trans e)).continuousAt.continuousWithinAt
  have sub:Ioi d⊆Ioi a:=Ioi_subset_Ioi ad.le
  constructor
  · apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun x e=>S.left x (ad.trans e))
    apply (((S.intA.mono_set sub).norm).mul_const K).mono'
      (((S.coeffA.mono sub).mul rd).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi d) measurableSet_Ioi] with x e
    change ‖A x*J x‖≤_; rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((le_max_right ‖Y x‖ ‖J x‖).trans (D x (show d<x from e).le)) (norm_nonneg _)
  · apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun x e=>S.right x (ad.trans e))
    apply (((S.intB.mono_set sub).norm).mul_const K).mono'
      (((S.coeffB.mono sub).mul ld).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi d) measurableSet_Ioi] with x e
    change ‖B x*Y x‖≤_; rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((le_max_left ‖Y x‖ ‖J x‖).trans (D x (show d<x from e).le)) (norm_nonneg _)

#print axioms Transfer.limits
end AdS4CFT3.Scalar.Thermal.Jost

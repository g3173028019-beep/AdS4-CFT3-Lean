import AdS4CFT3.DiskQESAngularGreen

/-!
# Smooth non-axisymmetric quantum entropy sources

For a Fourier component of the bulk entropy shape gradient with
closed support strictly inside the radial chart, the Green convolution
is an actual sourced, anchored Jacobi solution. Temporal/reflection
asymmetry and the matter calculation furnishing the gradient are not
assumed away: this is the spatial angular problem on the fixed slice.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

structure InteriorSource (j : ℝ→ℝ) : Prop where
  continuous : Continuous j
  support : tsupport j⊆Ioo 0 1

def fromRim (n : ℝ) (j : ℝ→ℝ) (t : ℝ) := ∫x in (0:ℝ)..t,anchorMode n x*j x
def toAxis (n : ℝ) (j : ℝ→ℝ) (t : ℝ) := ∫x in t..1,U n x*j x
def response (n : ℝ) (j : ℝ→ℝ) (t : ℝ) := -U n t*fromRim n j t-anchorMode n t*toAxis n j t
def responseSlope (n : ℝ) (j : ℝ→ℝ) (t : ℝ) := -vel n t*fromRim n j t-modeSlope n t*toAxis n j t
def responseFlux (n : ℝ) (j : ℝ→ℝ) (t : ℝ) := -J n t*fromRim n j t-anchorFlux n t*toAxis n j t

theorem supported_product {j : ℝ→ℝ} (S : InteriorSource j) {f : ℝ→ℝ} (F : ∀t∈Ioo (0:ℝ) 1,ContinuousAt f t) :
    Continuous (fun t=>f t*j t) := by
  apply continuous_iff_continuousAt.mpr; intro t
  by_cases ht : t∈tsupport j
  · exact (F t (S.support ht)).mul S.continuous.continuousAt
  · have e:=notMem_tsupport_iff_eventuallyEq.mp ht
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [e] with x hx; change j x=0 at hx; simp [hx]

theorem integrands_cont (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j) :
    Continuous (fun t=>anchorMode n t*j t) ∧ Continuous (fun t=>U n t*j t) :=
  ⟨supported_product S (fun _ h=>(anchor_deriv n h.1.le h.2).continuousAt),
   supported_product S (fun _ h=>(UD n h.1.le h.2).continuousAt)⟩

theorem coef_deriv (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j) (t : ℝ) :
    HasDerivAt (fromRim n j) (anchorMode n t*j t) t ∧ HasDerivAt (toAxis n j) (-(U n t*j t)) t := by
  obtain ⟨A,B⟩:=integrands_cont n S
  exact ⟨intervalIntegral.integral_hasDerivAt_right (A.intervalIntegrable _ _) A.aestronglyMeasurable.stronglyMeasurableAtFilter A.continuousAt,
    intervalIntegral.integral_hasDerivAt_left (B.intervalIntegrable _ _) B.aestronglyMeasurable.stronglyMeasurableAtFilter B.continuousAt⟩

theorem response_deriv (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (response n j) (responseSlope n j t) t := by
  obtain ⟨A,B⟩:=coef_deriv n S t
  apply ((((UD n h.1.le h.2).neg.fun_mul A).fun_sub ((anchor_deriv n h.1.le h.2).fun_mul B))).congr_deriv
  unfold responseSlope; simp only [Pi.neg_apply]; ring

theorem response_current (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    p t*deriv (response n j) t=responseFlux n j t := by
  rw [(response_deriv n S h).deriv]
  have A:=current n h.1 h.2; rw [(UD n h.1.le h.2).deriv] at A
  unfold responseSlope responseFlux; rw [←A,←anchor_current n h]; ring

theorem response_equation {n : ℝ} (hn : 1<n) {j : ℝ→ℝ} (S : InteriorSource j) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun x=>p x*deriv (response n j) x) (n^2*w t*response n j t+j t) t := by
  obtain ⟨A,B⟩:=coef_deriv n S t
  have D : HasDerivAt (responseFlux n j) (n^2*w t*response n j t+j t) t := by
    apply (((JD n h.1 h.2).neg.fun_mul A).fun_sub ((anchor_equation n h).fun_mul B)).congr_deriv
    unfold response; simp only [Pi.neg_apply]; linear_combination (j t)*flux_normalized hn h
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx using response_current n S hx

theorem response_endpoints {n : ℝ} (hn : 1<n) (j : ℝ→ℝ) : response n j 0=0 ∧ response n j 1=0 := by
  obtain ⟨a,b,_,_⟩:=regulated_anchors hn; simp [response,fromRim,toAxis,a,b]

/-- Compact interior support vanishes on a genuine neighborhood of an
endpoint. The totalized value of the singular companion at the endpoint
therefore has no influence on the limit of the convolution. -/
theorem tail_integral_zero {j : ℝ→ℝ} {a : ℝ} (H : a∉tsupport j) (f : ℝ→ℝ) :
    ∀ᶠ t in 𝓝 a,(∫x in t..a,f x*j x)=0 := by
  have E : {x | j x=0}∈𝓝 a := notMem_tsupport_iff_eventuallyEq.mp H
  obtain ⟨l,r,ha,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp E
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with t ht
  calc (∫x in t..a,f x*j x)=∫_x in t..a,(0:ℝ) := by
         apply intervalIntegral.integral_congr; intro x hx
         have z : x∈Ioo l r := ⟨(lt_min ht.1 ha.1).trans_le hx.1,hx.2.trans_lt (max_lt ht.2 ha.2)⟩
         change f x*j x=0; rw [show j x=0 from sub z,mul_zero]
       _=0 := by simp

theorem physical_anchors {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j) :
    Tendsto (response n j) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (response n j) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨a,b⟩:=response_endpoints N j
  have L : ContinuousAt (response n j) 0 :=
    (((UD n (x:=0) le_rfl zero_lt_one).continuousAt.neg.mul (coef_deriv n S 0).1.continuousAt).sub
      ((anchor_deriv n (t:=0) le_rfl zero_lt_one).continuousAt.mul (coef_deriv n S 0).2.continuousAt))
  have tail : ∀ᶠ t in 𝓝 (1:ℝ),toAxis n j t=0 :=
    tail_integral_zero (fun h=>(lt_irrefl (1:ℝ)) (S.support h).2) (U n)
  have A : ContinuousAt (response n j) 1 := by
    apply ((center (zero_lt_one.trans N)).1.neg.mul (coef_deriv n S 1).1.continuousAt).congr_of_eventuallyEq
    filter_upwards [tail] with t ht; simp [response,ht]
  have V : Tendsto (response n j) (𝓝[>] 0) (𝓝 (response n j 0)) := L.continuousWithinAt.tendsto
  have W : Tendsto (response n j) (𝓝[<] 1) (𝓝 (response n j 1)) := A.continuousWithinAt.tendsto
  exact ⟨by simpa only [a] using V,by simpa only [b] using W⟩

theorem convolution (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    (∫x in (0:ℝ)..1,green n t x*j x)=response n j t := by
  obtain ⟨A,B⟩:=integrands_cont n S
  let f:=fun x=>green n t x*j x
  let L:=fun x=> -U n t*(anchorMode n x*j x)
  let R:=fun x=> -anchorMode n t*(U n x*j x)
  have E (x:ℝ) (h:x≤t) : f x=L x := by dsimp [f,L]; rw [below n h]; ring
  have H (x:ℝ) (h:t≤x) : f x=R x := by dsimp [f,R]; rw [above n h]; ring
  have l : IntervalIntegrable f volume 0 t := ((A.const_mul (-U n t)).intervalIntegrable _ _).congr_uIoo
    (fun x hx=>by rw [uIoo_of_le h.1.le] at hx; exact (E x hx.2.le).symm)
  have r : IntervalIntegrable f volume t 1 := ((B.const_mul (-anchorMode n t)).intervalIntegrable _ _).congr_uIoo
    (fun x hx=>by rw [uIoo_of_le h.2.le] at hx; exact (H x hx.1.le).symm)
  change (∫x in (0:ℝ)..1,f x)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals l r,
    intervalIntegral.integral_congr_Ioo_of_le h.1.le (g:=L) (fun x hx=>E x hx.2.le),
    intervalIntegral.integral_congr_Ioo_of_le h.2.le (g:=R) (fun x hx=>H x hx.1.le)]
  unfold L R response fromRim toAxis; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]; ring

theorem positive_source_moves_inward {n : ℝ} (hn : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    (P : ∀x∈Ioo (0:ℝ) 1,0≤j x) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : response n j t≤0 := by
  rw [←convolution n S h,intervalIntegral.integral_of_le zero_le_one]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rcases hx.2.lt_or_eq with h1|e
  · exact mul_nonpos_of_nonpos_of_nonneg (green_strictly_negative hn h ⟨hx.1,h1⟩).le (P x ⟨hx.1,h1⟩)
  · subst x; rw [(fixed_ends hn ⟨h.1.le,h.2.le⟩).2,zero_mul]; exact le_rfl

#print axioms response_equation
#print axioms convolution
end AdS4CFT3.DiskQES.Angular

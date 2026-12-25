import AdS4CFT3.DiskQESAngularUVFlux

/-!
# The ring Green function solves the weak equation on the physical interval

The derivative of the Green field has a jump at the entropy source.
We integrate the actual Jacobi form, separately on both sides, not
a globally C¹ surrogate. At the boundary and at the axis the work
is evaluated in independent limits. The Hessian paired with an
anchored shape therefore equals minus its evaluation on the ring.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def pairDensity (n s : ℝ) (η g : ℝ→ℝ) (t : ℝ) :=
  p t*deriv (green n s) t*g t+n^2*w t*green n s t*η t
def paired (n s : ℝ) (η g : ℝ→ℝ) (a b : ℝ) := ∫t in a..b,pairDensity n s η g t

theorem weight_cont {x : ℝ} (h : x∈Ioo (0:ℝ) 1) : ContinuousAt w x := by
  unfold w; fun_prop (disch:=exact mul_ne_zero (pow_ne_zero 2 h.1.ne') (gap h.1.le h.2).ne')

theorem integrable_pair_branch (n : ℝ) {η g y F : ℝ→ℝ} (H : Continuous η) (V : Continuous g)
    (Y : ∀t∈Ioo (0:ℝ) 1,ContinuousAt y t) (J : ∀t∈Ioo (0:ℝ) 1,HasDerivAt F (n^2*w t*y t) t)
    {a b : ℝ} (a0 : 0<a) (ab : a≤b) (b1 : b<1) :
    IntervalIntegrable (fun t=>F t*g t+n^2*w t*y t*η t) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc ab; intro t ht
  have h : t∈Ioo (0:ℝ) 1 := ⟨a0.trans_le ht.1,ht.2.trans_lt b1⟩
  exact (((J t h).continuousAt.mul V.continuousAt).add ((((weight_cont h).const_mul (n^2)).mul (Y t h)).mul H.continuousAt)).continuousWithinAt

theorem branch_work (n : ℝ) {η g y F : ℝ→ℝ} (H : Continuous η) (V : Continuous g)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt η (g t) t) (Y : ∀t∈Ioo (0:ℝ) 1,ContinuousAt y t)
    (J : ∀t∈Ioo (0:ℝ) 1,HasDerivAt F (n^2*w t*y t) t) {a b : ℝ} (a0 : 0<a) (ab : a≤b) (b1 : b<1) :
    (∫t in a..b,F t*g t+n^2*w t*y t*η t)=F b*η b-F a*η a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x=>F x*η x) _ (integrable_pair_branch n H V Y J a0 ab b1)
  intro t ht; rw [uIcc_of_le ab] at ht; have h : t∈Ioo (0:ℝ) 1 := ⟨a0.trans_le ht.1,ht.2.trans_lt b1⟩
  apply ((J t h).fun_mul (D t h)).congr_deriv; ring

theorem cutoff_pair_data (n : ℝ) (hn : 1<n) {η g : ℝ→ℝ} (H : Continuous η) (V : Continuous g)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt η (g t) t) {a s b : ℝ}
    (a0 : 0<a) (low : a<s) (hi : s<b) (b1 : b<1) :
    IntervalIntegrable (pairDensity n s η g) volume a b ∧ paired n s η g a b=farFlux n s b*η b-nearFlux n s a*η a-η s := by
  let yl:=fun t=> -anchorMode n t*U n s; let yr:=fun t=> -anchorMode n s*U n t
  let fl:=nearFlux n s; let fr:=farFlux n s
  have cl (t:ℝ) (h:t∈Ioo (0:ℝ) 1) : ContinuousAt yl t :=
    (anchor_deriv n h.1.le h.2).continuousAt.neg.mul continuousAt_const
  have cr (t:ℝ) (h:t∈Ioo (0:ℝ) 1) : ContinuousAt yr t :=
    continuousAt_const.mul (UD n h.1.le h.2).continuousAt
  have dl (t:ℝ) (h:t∈Ioo (0:ℝ) 1) : HasDerivAt fl (n^2*w t*yl t) t := by
    apply ((anchor_equation n h).neg.mul_const (U n s)).congr_deriv; unfold yl; ring
  have dr (t:ℝ) (h:t∈Ioo (0:ℝ) 1) : HasDerivAt fr (n^2*w t*yr t) t := by
    apply ((JD n h.1 h.2).const_mul (-anchorMode n s)).congr_deriv; unfold yr; ring
  have hs : s∈Ioo (0:ℝ) 1 := ⟨a0.trans low,hi.trans b1⟩
  let l:=fun t=>fl t*g t+n^2*w t*yl t*η t; let r:=fun t=>fr t*g t+n^2*w t*yr t*η t
  have el (x:ℝ) (h:x∈Ioo a s) : pairDensity n s η g x=l x := by
    unfold pairDensity; rw [radial_flux_below n ⟨a0.trans h.1,h.2.trans hs.2⟩ h.2,below n h.2.le]
  have er (x:ℝ) (h:x∈Ioo s b) : pairDensity n s η g x=r x := by
    unfold pairDensity; rw [radial_flux_above n ⟨hs.1.trans h.1,h.2.trans b1⟩ h.1,above n h.1.le]
  have il : IntervalIntegrable (pairDensity n s η g) volume a s :=
    (integrable_pair_branch n H V cl dl a0 low.le hs.2).congr_uIoo (fun x hx=>by
      rw [uIoo_of_le low.le] at hx; exact (el x hx).symm)
  have ir : IntervalIntegrable (pairDensity n s η g) volume s b :=
    (integrable_pair_branch n H V cr dr hs.1 hi.le b1).congr_uIoo (fun x hx=>by
      rw [uIoo_of_le hi.le] at hx; exact (er x hx).symm)
  refine ⟨il.trans ir,?_⟩
  unfold paired; rw [←intervalIntegral.integral_add_adjacent_intervals il ir,
    intervalIntegral.integral_congr_Ioo_of_le low.le el,intervalIntegral.integral_congr_Ioo_of_le hi.le er]
  have L:=branch_work n H V D cl dl a0 low.le hs.2
  have R:=branch_work n H V D cr dr hs.1 hi.le b1
  change (∫t in a..s,l t)=_ at L; change (∫t in s..b,r t)=_ at R; rw [L,R]
  change nearFlux n s s*η s-nearFlux n s a*η a+(farFlux n s b*η b-farFlux n s s*η s)=_
  linear_combination -(η s)*jump hn hs

theorem weak_ring {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) {η g : ℝ→ℝ} (H : Continuous η)
    (V : Continuous g) (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt η (g t) t) (anchor : η 0=0) :
    Tendsto (fun x:ℝ×ℝ=>paired n s η g x.1 x.2) ((𝓝[>] 0) ×ˢ (𝓝[<] 1)) (𝓝 (-η s)) := by
  have LT:=((anchor_flux_limit hn).neg.mul_const (U n s)).mul (H.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ)))
  have RT:=((axis_current_zero hn).const_mul (-anchorMode n s)).mul (H.continuousAt.continuousWithinAt.tendsto (x:=1) (s:=Iio (1:ℝ)))
  rw [anchor,mul_zero] at LT; rw [mul_zero,zero_mul] at RT
  have A:=LT.comp (tendsto_fst (g:=𝓝[<] (1:ℝ)))
  have B:=RT.comp (tendsto_snd (f:=𝓝[>] (0:ℝ)))
  have J:=(B.sub A).sub_const (η s)
  rw [sub_zero,zero_sub] at J; apply J.congr'
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hs.1) (Ioo_mem_nhdsLT hs.2)] with x h
  exact (cutoff_pair_data n hn H V D h.1.1 h.1.2 h.2.1 h.2.2).2.symm

#print axioms cutoff_pair_data
#print axioms weak_ring
end AdS4CFT3.DiskQES.Angular

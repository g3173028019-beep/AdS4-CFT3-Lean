import AdS4CFT3.DiskQESAngularEndpointCurrent

/-! # Physical split Green energy from both independent radial endpoints
The UV charge is obtained in the imported endpoint analysis. Integrating
the actual Jacobi energy separately on both smooth arcs identifies the
uncoupled limit of the two cutoffs with the signed ring kernel. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def branchEnergy (n : ℝ) (f v : ℝ→ℝ) (t : ℝ) := p t*(v t)^2+n^2*w t*(f t)^2

theorem anchor_primitive (n : ℝ) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun x=>anchorMode n x*anchorFlux n x) (branchEnergy n (anchorMode n) (modeSlope n) t) t := by
  apply ((anchor_deriv n h.1.le h.2).fun_mul (anchor_equation n h)).congr_deriv
  rw [←anchor_current n h]; unfold branchEnergy; ring

theorem energy_integral_anchor (n : ℝ) {a s : ℝ} (a0 : 0<a) (as_ : a≤ s) (s1 : s<1) :
    (∫t in a..s,branchEnergy n (anchorMode n) (modeSlope n) t)=anchorMode n s*anchorFlux n s-anchorMode n a*anchorFlux n a := by
  have A (t:ℝ) (h:t∈Ioo (0:ℝ) 1) : ContinuousAt (modeSlope n) t := by
    have ca : ContinuousAt (B n) t := (BD n h.1.le h.2).continuousAt
    have cb : ContinuousAt (B (-n)) t := (BD (-n) h.1.le h.2).continuousAt
    unfold modeSlope vel; fun_prop (disch:=exact (gap h.1.le h.2).ne')
  have C : ContinuousOn (branchEnergy n (anchorMode n) (modeSlope n)) (Icc a s) := by
    intro t ht; have h : t∈Ioo (0:ℝ) 1 := ⟨a0.trans_le ht.1,ht.2.trans_lt s1⟩
    have cf:=(anchor_deriv n h.1.le h.2).continuousAt; have cg:=A t h
    have g:=(gap h.1.le h.2).ne'; have tn:=h.1.ne'
    have h2 : ContinuousAt (fun y:ℝ=>y^2) t := continuousAt_id.pow 2
    have hp : ContinuousAt p t := (continuousAt_const.sub h2).div h2 (pow_ne_zero 2 tn)
    have hw : ContinuousAt w t := continuousAt_const.div (h2.mul (continuousAt_const.sub h2)) (mul_ne_zero (pow_ne_zero 2 tn) g)
    exact ((hp.mul (cg.pow 2)).add ((hw.const_mul (n^2)).mul (cf.pow 2))).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>anchorMode n t*anchorFlux n t) _ (C.intervalIntegrable_of_Icc as_)
  intro t ht; rw [uIcc_of_le as_] at ht
  exact anchor_primitive n ⟨a0.trans_le ht.1,ht.2.trans_lt s1⟩

theorem integrand_cutoff_limit {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (fun a=>∫t in a..s,branchEnergy n (anchorMode n) (modeSlope n) t) (𝓝[>] 0)
      (𝓝 (anchorMode n s*anchorFlux n s)) := by
  have H:=(anchor_work_vanishes hn).const_sub (anchorMode n s*anchorFlux n s)
  rw [sub_zero] at H; apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT hs.1] with a ha using (energy_integral_anchor n ha.1 ha.2.le hs.2).symm

def cutoffEnergy (n s a b : ℝ) := (U n s)^2*(∫t in a..s,branchEnergy n (anchorMode n) (modeSlope n) t)+
  (anchorMode n s)^2*(∫t in s..b,energy n t)

theorem ring_energy {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (fun x:ℝ×ℝ=>cutoffEnergy n s x.1 x.2) ((𝓝[>] 0) ×ˢ (𝓝[<] 1)) (𝓝 (-green n s s)) := by
  have L:=((integrand_cutoff_limit hn hs).const_mul ((U n s)^2)).comp (tendsto_fst (g:=𝓝[<] (1:ℝ)))
  have R:=((cutoff_action (lt_trans zero_lt_one hn) hs.1 hs.2).const_mul ((anchorMode n s)^2)).comp (tendsto_snd (f:=𝓝[>] (0:ℝ)))
  have E : (U n s)^2*(anchorMode n s*anchorFlux n s)+(anchorMode n s)^2*endFlux n s= -green n s s := by
    rw [below n (le_refl s)]; unfold endFlux
    linear_combination (U n s*anchorMode n s)*flux_normalized hn hs
  rw [←E]; exact L.add R

#print axioms ring_energy
end AdS4CFT3.DiskQES.Angular

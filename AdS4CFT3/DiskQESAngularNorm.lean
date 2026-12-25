import AdS4CFT3.DiskQESAngularWeakRing

/-!
# The finite two-cutoff energy is the true norm of the angular Green graph

The kink at the source is harmless for the genuine radial derivative
inside the Bochner integral. Replacing it by either smooth branch at
the single interface is justified using interval-integral congruence.
For a finite-energy competitor there is a separate two-cutoff limit;
we do not assume the density is continuous through the UV/axis ends.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def modeNormDensity (n : ℝ) (h v : ℝ→ℝ) (t : ℝ) := p t*(v t)^2+n^2*w t*(h t)^2
def modeNorm (n : ℝ) (h v : ℝ→ℝ) := ∫t in (0:ℝ)..1,modeNormDensity n h v t
def physicalG (n s : ℝ) := modeNormDensity n (green n s) (deriv (green n s))

theorem anchor_energy_cont (n : ℝ) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    ContinuousAt (branchEnergy n (anchorMode n) (modeSlope n)) t := by
  have ca : ContinuousAt (B n) t := (BD n h.1.le h.2).continuousAt
  have cb : ContinuousAt (B (-n)) t := (BD (-n) h.1.le h.2).continuousAt
  have v : ContinuousAt (modeSlope n) t := by unfold modeSlope vel; fun_prop (disch:=exact (gap h.1.le h.2).ne')
  have u := (anchor_deriv n h.1.le h.2).continuousAt
  have W:=weight_cont h
  have h2 : ContinuousAt (fun x:ℝ=>x^2) t := continuousAt_id.pow 2
  have hp : ContinuousAt p t := (continuousAt_const.sub h2).div h2 (pow_ne_zero 2 h.1.ne')
  exact (hp.mul (v.pow 2)).add ((W.const_mul (n^2)).mul (u.pow 2))

theorem actual_green_norm {n a s b : ℝ} (a0 : 0<a) (low : a<s) (hi : s<b) (b1 : b<1) :
    IntervalIntegrable (physicalG n s) volume a b ∧ (∫t in a..b,physicalG n s t)=cutoffEnergy n s a b := by
  let left:=fun t=>(U n s)^2*branchEnergy n (anchorMode n) (modeSlope n) t
  let right:=fun t=>(anchorMode n s)^2*energy n t
  have el (x:ℝ) (h:x∈Ioo a s) : physicalG n s x=left x := by
    have X : x∈Ioo (0:ℝ) 1 := ⟨a0.trans h.1,h.2.trans (hi.trans b1)⟩
    unfold physicalG modeNormDensity left branchEnergy; rw [(below_slope n X h.2).deriv,below n h.2.le]; ring
  have er (x:ℝ) (h:x∈Ioo s b) : physicalG n s x=right x := by
    have X : x∈Ioo (0:ℝ) 1 := ⟨(a0.trans low).trans h.1,h.2.trans b1⟩
    unfold physicalG modeNormDensity right energy; rw [(above_slope n X h.1).deriv,above n h.1.le,(UD n X.1.le X.2).deriv]; ring
  have IL : IntervalIntegrable left volume a s := ContinuousOn.intervalIntegrable_of_Icc low.le (fun t ht=>
    ((anchor_energy_cont n ⟨a0.trans_le ht.1,ht.2.trans_lt (hi.trans b1)⟩).const_mul _).continuousWithinAt)
  have IR : IntervalIntegrable right volume s b := ContinuousOn.intervalIntegrable_of_Icc hi.le (fun t ht=>
    ((energy_cont n ((a0.trans low).trans_le ht.1) (ht.2.trans_lt b1)).const_mul _).continuousWithinAt)
  have I:=IL.congr_uIoo (g:=physicalG n s) (fun x hx=>by rw [uIoo_of_le low.le] at hx; exact (el x hx).symm)
  have J:=IR.congr_uIoo (g:=physicalG n s) (fun x hx=>by rw [uIoo_of_le hi.le] at hx; exact (er x hx).symm)
  refine ⟨I.trans J,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals I J,intervalIntegral.integral_congr_Ioo_of_le low.le el,
    intervalIntegral.integral_congr_Ioo_of_le hi.le er]
  unfold cutoffEnergy left right; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem limit_interval_energy {f : ℝ→ℝ} (I : IntervalIntegrable f volume 0 1) :
    Tendsto (fun z:ℝ×ℝ=>∫t in z.1..z.2,f t) ((𝓝[>] 0) ×ˢ (𝓝[<] 1)) (𝓝 (∫t in (0:ℝ)..1,f t)) := by
  let F:=fun b=>∫t in (0:ℝ)..b,f t
  have C : ContinuousOn F (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' I (a:=(0:ℝ)) left_mem_uIcc
  have L : (𝓝[>] (0:ℝ))≤𝓝[Icc 0 1] 0 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) (fun _ h=>⟨h.1.le,h.2.le⟩)))
  have R : (𝓝[<] (1:ℝ))≤𝓝[Icc 0 1] 1 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) (fun _ h=>⟨h.1.le,h.2.le⟩)))
  have A:=((C 0 (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).tendsto.mono_left L).comp (tendsto_fst (g:=𝓝[<] (1:ℝ)))
  have B:=((C 1 (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).tendsto.mono_left R).comp (tendsto_snd (f:=𝓝[>] (0:ℝ)))
  have J:=B.sub A; rw [show F 0=0 by simp [F],sub_zero] at J
  apply J.congr'
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (Ioo_mem_nhdsLT zero_lt_one)] with z h
  have l : z.1∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨h.1.1.le,h.1.2.le⟩
  have r : z.2∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨h.2.1.le,h.2.2.le⟩
  have Y:=intervalIntegral.integral_add_adjacent_intervals (I.mono_set (uIcc_subset_uIcc left_mem_uIcc l)) (I.mono_set (uIcc_subset_uIcc l r))
  change F z.2-F z.1=∫t in z.1..z.2,f t
  unfold F; linarith only [Y]

#print axioms actual_green_norm
#print axioms limit_interval_energy
end AdS4CFT3.DiskQES.Angular

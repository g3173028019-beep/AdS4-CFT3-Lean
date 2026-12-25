import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import AdS4CFT3.DiskQESAngularSusceptibility
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# No missing endpoint energy of the Green perturbation

The on-shell energy previously obtained from two arbitrary cutoffs is
the genuine Lebesgue integral of the graph derivative on (0,1).
The nonnegative density, its integrability on each compact subinterval,
and the convergent exhaustion imply absolute integrability on the
whole physical radial chart. In particular the singular ring solution
is in the natural finite-energy class even when its radial derivative
has a jump and it is not an everywhere-C¹ competitor.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def lowerEdge (s : ℝ) (k : ℕ) := s*(1/((k:ℝ)+2))
def upperEdge (s : ℝ) (k : ℕ) := 1-(1-s)*(1/((k:ℝ)+2))

theorem moving_edges {s : ℝ} (h : s∈Ioo (0:ℝ) 1) (k : ℕ) :
    lowerEdge s k∈Ioo 0 s ∧ upperEdge s k∈Ioo s 1 := by
  have P : 0<1/((k:ℝ)+2) := by positivity
  have K : 1/((k:ℝ)+2)<1 := (div_lt_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
  have M:=mul_lt_of_lt_one_right h.1 K
  have N:=mul_lt_of_lt_one_right (sub_pos.mpr h.2) K
  unfold lowerEdge upperEdge
  refine ⟨⟨mul_pos h.1 P,M⟩,⟨by linarith only [N],?_⟩⟩
  linarith only [mul_pos (sub_pos.mpr h.2) P]

theorem edge_filters {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (lowerEdge s) atTop (𝓝[>] 0) ∧ Tendsto (upperEdge s) atTop (𝓝[<] 1) := by
  have Z : Tendsto (fun k:ℕ=>1/((k:ℝ)+2)) atTop (𝓝 0) := by
    have Q:=tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
    have A:=Q.comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using A
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun k=>(moving_edges hs k).1.1)⟩,
          tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun k=>(moving_edges hs k).2.2)⟩⟩
  · change Tendsto (fun k:ℕ=>s*(1/((k:ℝ)+2))) atTop (𝓝 0)
    simpa only [mul_zero] using Z.const_mul s
  · change Tendsto (fun k:ℕ=>1-(1-s)*(1/((k:ℝ)+2))) atTop (𝓝 1)
    simpa only [mul_zero,sub_zero] using (Z.const_mul (1-s)).const_sub 1

theorem actual_green_integrable {n s : ℝ} (hn : 1<n) (h : s∈Ioo (0:ℝ) 1) :
    IntervalIntegrable (physicalG n s) volume 0 1 := by
  obtain ⟨L,R⟩:=edge_filters h
  have W (k:ℕ):=moving_edges h k
  have G (k:ℕ):=actual_green_norm (n:=n) (W k).1.1 (W k).1.2 (W k).2.1 (W k).2.2
  have J:=(ring_energy hn h).comp (L.prodMk R)
  obtain ⟨M,B⟩:=J.isBoundedUnder_le
  have IF : IntegrableOn (physicalG n s) (Ioc (0:ℝ) 1) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded (I:=M) (a:=lowerEdge s) (b:=upperEdge s)
      (fun k=>(G k).1.1) (L.mono_right nhdsWithin_le_nhds) (R.mono_right nhdsWithin_le_nhds)
    filter_upwards [B] with k Bk
    have ab:=((W k).1.2.trans (W k).2.1).le
    change cutoffEnergy n s (lowerEdge s k) (upperEdge s k)≤M at Bk
    rw [←(G k).2] at Bk
    rw [←intervalIntegral.integral_of_le ab]
    calc (∫x in lowerEdge s k..upperEdge s k,‖physicalG n s x‖)=∫x in lowerEdge s k..upperEdge s k,physicalG n s x := by
           apply intervalIntegral.integral_congr_Ioo_of_le ab
           intro t ht
           have I:t∈Ioo (0:ℝ) 1 := ⟨(W k).1.1.trans ht.1,ht.2.trans (W k).2.2⟩
           apply Real.norm_of_nonneg
           unfold physicalG modeNormDensity p w
           exact add_nonneg (mul_nonneg (div_nonneg (gap I.1.le I.2).le (sq_nonneg _)) (sq_nonneg _))
             (mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (gap I.1.le I.2).le))) (sq_nonneg _))
         _≤M := Bk
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr IF

theorem no_endpoint_defect {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) :
    modeNorm n (green n s) (deriv (green n s))= -green n s s := by
  apply tendsto_nhds_unique (limit_interval_energy (actual_green_integrable hn hs))
  apply (ring_energy hn hs).congr'
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hs.1) (Ioo_mem_nhdsLT hs.2)] with z h
  exact (actual_green_norm (n:=n) h.1.1 h.1.2 h.2.1 h.2.2).2.symm

#print axioms actual_green_integrable
#print axioms no_endpoint_defect
end AdS4CFT3.DiskQES.Angular

import AdS4CFT3.ThermalHairPolarUVMetricForce
import AdS4CFT3.ThermalHairPolarUVPowerTerminal

/-!
# The first gravitational normal coefficient and radial-gauge cancellation

H has a true 1/r coefficient. C+H/2 differs from its boundary value
by O(r⁻⁷ᐟ⁴), so precisely the opposite half of H contributes to the
first normal correction of the angular size. This is stronger than
decay of H and boundedness of C; it does not yet identify a renormalized
boundary stress tensor.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

theorem metric_normals {R : ℝ} {S : ℝ→ℝ} {z : ℂ} {y f : ℝ→Vec}
    (B : BoundedEvolution R y f) (F : MetricForce R S z y f) :
    let H:=limUnder atTop (fun r : ℝ=>(r:ℂ)*y r 0)
    let m:=limUnder atTop (fun r=>y r 2)
    Tendsto (fun r : ℝ=>(r:ℂ)*y r 0) atTop (𝓝 H) ∧ Tendsto (fun r : ℝ=>(r:ℂ)*(y r 2-m)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*(y r 2-y r 0/2-m)) atTop (𝓝 (-H/2)) := by
  obtain ⟨c,c1,rc,K,k,E⟩:=F.tail
  have cp:=zero_lt_one.trans c1
  let m:=limUnder atTop (fun r=>y r 2);let H:=limUnder atTop (fun r : ℝ=>(r:ℂ)*y r 0)
  have JH (r : ℝ) (e : c≤r):HasDerivAt (fun t : ℝ=>(t:ℂ)*y t 0) (f r 0) r:=by
    have J:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    apply (J.fun_mul (hasDerivAt_pi.mp (B.velocity r (rc.trans_le e)) 0)).congr_deriv
    dsimp [damp];field_simp [Complex.ofReal_ne_zero.mpr (cp.trans_le e).ne'] <;> ring
  have hc (r : ℝ) (e : c≤r):‖f r 0‖≤K*r^(-1-3/4:ℝ):=by
    rw [show (-1-3/4:ℝ)= -(7/4) by norm_num,Real.rpow_neg (cp.trans_le e).le,←div_eq_mul_inv]
    exact (E r e).1
  have Hlim:Tendsto (fun t : ℝ=>(t:ℂ)*y t 0) atTop (𝓝 H):=(terminal_power cp k (by norm_num : (0:ℝ)<3/4) JH hc).1
  let p:=fun r : ℝ=>(r:ℂ)⁻¹*f r 2
  have jp (r : ℝ) (e : c≤r):HasDerivAt (fun t=>y t 2) (p r) r:=by
    apply (hasDerivAt_pi.mp (B.velocity r (rc.trans_le e)) 2).congr_deriv
    change (r:ℂ)⁻¹*(0+f r 2)=_;rw [zero_add]
  have pb (r : ℝ) (e : c≤r):‖p r‖≤K*r^(-1-7/4:ℝ):=by
    have rp:=cp.trans_le e
    dsimp [p];rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    calc
      _ ≤ r⁻¹*(K/r^(7/4:ℝ)):=mul_le_mul_of_nonneg_left (E r e).2.1 (inv_nonneg.mpr rp.le)
      _ = _ := by rw [Real.rpow_sub rp (-1) (7/4),Real.rpow_neg_one];ring
  have M:=terminal_power cp k (by norm_num : (0:ℝ)<7/4) jp pb
  have rem:Tendsto (fun r : ℝ=>(r:ℂ)*(y r 2-m)) atTop (𝓝 0):=by
    have t:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
      (show Tendsto (fun r : ℝ=>(K/(7/4))*(r^(3/4:ℝ))⁻¹) atTop (𝓝 0) by simpa only [Function.comp_def,mul_zero] using t.const_mul (K/(7/4)))
    filter_upwards [eventually_ge_atTop c] with r e
    have rp:=cp.trans_le e
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    apply (mul_le_mul_of_nonneg_left (M.2.1 r e) rp.le).trans_eq
    rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add rp,Real.rpow_one]
    field_simp [rp.ne',(Real.rpow_pos_of_pos rp (3/4:ℝ)).ne'] <;> ring
  refine ⟨Hlim,rem,?_⟩
  apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(y r 2-m)-((r:ℂ)*y r 0)/2) atTop (𝓝 (-H/2)) by
    simpa only [zero_sub,neg_div] using rem.sub (Hlim.div_const 2)).congr'
  filter_upwards with r;ring

#print axioms metric_normals
end AdS4CFT3.Scalar.Thermal.Polar.UV

import AdS4CFT3.D4FluxM2TorusCriticalDensity
import AdS4CFT3.D4FluxRealizedGiantDictionary
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Explicit collapse charge and a quantitative GNO realization condition

The normalized integrated angular current tends to 4π√(w(1+2w)).
Despite the meridian's vanishing coordinate area this limit is positive:
neither setting the determinant to zero before differentiation nor
dropping the two equatorial folds gives the charge limit. Every charge
strictly above the collapse value is attained by a regular two-torus.
No claim here excludes additional solutions at or below that value. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusCriticalCharge
open Real Set Filter MeasureTheory
open D4FluxM2TorusMovingWindow (Modulus shell)
open D4FluxM2TorusCriticalDensity (limitDensity bottom)
open D4FluxM2TorusCosineChart (resolved)
open D4FluxM2TorusNoether (J)
open D4FluxM2TorusChargeRange (current)
open D4FluxM2TorusFiniteCharges (charge)
def threshold (w:ℝ):ℝ:=4*π*sqrt (w*(1+2*w))
theorem value (w:ℝ):threshold w=π*limitDensity w:=by unfold threshold limitDensity;ring
theorem threshold_pos {w:ℝ} (h:0<w):0<threshold w:=by unfold threshold;positivity
theorem boundary {ι:Type*} {L:Filter ι} {w:ℝ} (h:0<w) {c:ι→Modulus w}
    (hc:Tendsto (fun i=>(c i:ℝ)) L (nhds (bottom w))) :
    Tendsto (fun i=>current h (c i)) L (nhds (threshold w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let δ:=ε/(π+1)
  have δpos:0<δ:=div_pos e (by positivity)
  have small:π*δ<ε:=by
    have k:(π+1)*δ=ε:=by unfold δ;field_simp [(show 0<π+1 from by positivity).ne']
    linarith only [k,δpos]
  filter_upwards [D4FluxM2TorusCriticalDensity.uniform h hc δpos] with i U
  let W:=shell h (c i)
  let v:=limitDensity w
  have I:=D4FluxM2TorusCosineChart.integral h W
  have lower:∀t∈Ioo 0 π,v-δ≤resolved W t:=by
    intro t ht;have z:=U t ht;rw [Real.dist_eq,abs_lt] at z;change v-δ≤resolved (shell h (c i)) t;linarith [z.1]
  have upper:∀t∈Ioo 0 π,resolved W t≤v+δ:=by
    intro t ht;have z:=U t ht;rw [Real.dist_eq,abs_lt] at z;change resolved (shell h (c i)) t≤v+δ;linarith [z.2]
  have A:=intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le (intervalIntegrable_const (c:=v-δ)) I.1 lower
  have B:=intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le I.1 (intervalIntegrable_const (c:=v+δ)) upper
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,I.2] at A B
  rw [Real.dist_eq,abs_lt,value]
  change -ε<charge W J-π*v ∧ charge W J-π*v<ε
  constructor <;> nlinarith only [A,B,small]
def levels (w:ℝ) (n:ℕ):Modulus w:=⟨bottom w+1/((n:ℝ)+1),by change bottom w<bottom w+1/((n:ℝ)+1);exact lt_add_of_pos_right _ (by positivity)⟩
theorem approach (w:ℝ):Tendsto (fun n:ℕ=>(levels w n:ℝ)) atTop (nhds (bottom w)):=by
  simpa only [levels,add_zero] using (tendsto_const_nhds (x:=bottom w)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
theorem every_above {w:ℝ} (h:0<w) {Q:ℝ} (above:threshold w<Q):∃c:Modulus w,current h c=Q := by
  obtain ⟨n,H⟩:=((tendsto_order.mp (boundary h (approach w))).2 _ above).exists
  exact D4FluxM2TorusChargeRange.ray_from h (levels w n) H.le
theorem gno {k T:ℝ} (K:0<k) (norm:0<T) {s M:ℕ} (wind:0<s)
    (above:T*threshold ((s:ℝ)/k)<k*(M:ℝ)) :
    Nonempty (D4FluxRealizedGiantDictionary.Matched k T s M) := by
  let w:=(s:ℝ)/k
  have p:0<w:=div_pos (by exact_mod_cast wind) K
  have large:threshold w<k*M/T:=(lt_div_iff₀ norm).mpr (by dsimp [w];linarith only [above])
  obtain ⟨c,B⟩:=every_above p large
  refine ⟨⟨c,shell p c,?_⟩⟩
  change T*current p c=k*M;rw [B];field_simp [norm.ne']
end AdS4CFT3.D4FluxM2TorusCriticalCharge
#print axioms AdS4CFT3.D4FluxM2TorusCriticalCharge.boundary
#print axioms AdS4CFT3.D4FluxM2TorusCriticalCharge.gno

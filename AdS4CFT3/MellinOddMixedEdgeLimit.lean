import AdS4CFT3.MellinOddMixedEdgeRows
import AdS4CFT3.MellinMixedKKBulkEdge
/-! # First charge-resolved mixed-cut flat limit: a value and an inward derivative

At maximal odd KK charge and at its inward neighbor, the normalized
CFT tree-product divided by the normalized R⁴² tree-product tends to
7/8. Their first relative discrete slope tends to 2/3. Both agree
with the independently integrated nonlocal eleven-dimensional angular
density at x=1 from the interior. This is not a proof of the full weak
limit at 0<x<1. -/
namespace AdS4CFT3.MellinOddMixedEdgeLimit
open Real Filter
open MellinOddMixedEdgeRows (response edge step leading next)
open MellinOddMixedMeasure (x)
open MellinOddKKRadial (linear_ratio r)
open scoped Topology
noncomputable section
def E (v:ℝ):ℝ:=35*(1+2*v)*(1+3*v)*(2+v)/(4*(2+3*v)*(10+35*v+18*v^2))
theorem compact (m:ℕ):(edge m:ℝ)=E (1/((m:ℝ)+1)):=by
  unfold edge E MellinOddMixedRatio.d;push_cast
  field_simp (disch:=positivity) <;>ring
theorem limit0:Tendsto (fun m=>(response m m:ℝ)) atTop (𝓝 (7/8)):=by
  have z:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝 0):=
    (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have c:ContinuousAt E 0:=by unfold E;fun_prop (disch:=norm_num)
  simp only [leading,compact];convert! c.tendsto.comp z using 1 <;>norm_num [E]
theorem limit1:Tendsto (fun b:ℕ=>(response (b+1) b:ℝ)) atTop (𝓝 (7/8)):=by
  have q (b:ℕ):(step (b+1):ℝ)=r (19/6) (5/2) b:=by
    unfold step r;push_cast;field_simp (disch:=positivity) <;>ring
  have head:=limit0.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun b:ℕ=>(response (b+1) (b+1):ℝ)) _ _ at head
  simp only [leading] at head
  simp only [next,Rat.cast_mul,q]
  simpa using head.mul (linear_ratio (19/6) (5/2) (by norm_num))
def slope (b:ℕ):ℚ:=(response (b+1) b/response (b+1) (b+1)-1)/(1-x (b+1) b)
theorem slope_formula (b:ℕ):(slope b:ℝ)=(2/3)*r 3 (5/2) b:=by
  have e:0<edge (b+1):=by unfold edge MellinOddMixedRatio.d;positivity
  unfold slope;rw [next,leading,mul_div_cancel_left₀ _ e.ne'];unfold step x r;push_cast
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℝ) b]) <;>ring
theorem slope_limit:Tendsto (fun b=>(slope b:ℝ)) atTop (𝓝 (2/3)):=by
  simp only [slope_formula];simpa using (tendsto_const_nhds (x:=(2/3:ℝ))).mul (linear_ratio 3 (5/2) (by norm_num))
theorem holographic_edge:
    (Tendsto (fun m=>(response m m:ℝ)) atTop (𝓝 (7/8)) ∧ Tendsto MellinMixedKKBulkEdge.actual (𝓝[<] 1) (𝓝 (7/8))) ∧
    (Tendsto (fun b=>(slope b:ℝ)) atTop (𝓝 (2/3)) ∧
      Tendsto (fun x=>(MellinMixedKKBulkEdge.actual x/(7/8)-1)/(1-x)) (𝓝[<] 1) (𝓝 (2/3))):=
  ⟨⟨limit0,MellinMixedKKBulkEdge.limits.1⟩,⟨slope_limit,MellinMixedKKBulkEdge.limits.2⟩⟩
#print axioms limit1
#print axioms holographic_edge
end
end AdS4CFT3.MellinOddMixedEdgeLimit

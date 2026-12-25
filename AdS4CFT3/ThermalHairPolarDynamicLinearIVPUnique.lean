import Mathlib.Analysis.ODE.ExistUnique

/-! Uniqueness of a continuous linear evolution along any open radial exterior. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem continuous_linear_ODE_unique_on_exterior {E:Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {R:ℝ} {L:ℝ→E→L[ℂ]E} {u v:ℝ→E}
    (C:ContinuousOn L (Ioi R))
    (U:∀r>R,HasDerivAt u (L r (u r)) r) (V:∀r>R,HasDerivAt v (L r (v r)) r)
    {r₀:ℝ} (hr:R<r₀) (eq:u r₀=v r₀):
    ∀r>R,u r=v r:=by
  intro r h
  let a:ℝ:=(R+min r r₀)/2
  let b:ℝ:=max r r₀+1
  have Ra:R<a:=by dsimp [a];have k:=lt_min h hr;linarith
  have ar:a<r:=by dsimp [a];have k:=min_le_left r r₀;linarith
  have ar0:a<r₀:=by dsimp [a];have k:=min_le_right r r₀;linarith
  have rb:r<b:=by dsimp [b];have k:=le_max_left r r₀;linarith
  have rb0:r₀<b:=by dsimp [b];have k:=le_max_right r r₀;linarith
  have ab:a≤b:=(ar.trans rb).le
  have sub:Icc a b⊆Ioi R:=fun x hx=>Ra.trans_le hx.1
  obtain ⟨r1,hr1,max⟩:=isCompact_Icc.exists_isMaxOn ⟨a,le_rfl,ab⟩ ((C.mono sub).norm)
  let K:NNReal:=‖L r1‖₊
  have lip:∀t∈Ioo a b,LipschitzOnWith K (L t) (univ:Set E):=by
    intro t ht
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x _ y _
    rw [←map_sub]
    exact (L t).le_opNorm (x-y) |>.trans (mul_le_mul_of_nonneg_right
      (max ⟨ht.1.le,ht.2.le⟩) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Ioo lip ⟨ar0,rb0⟩
    (fun t ht=>⟨U t (Ra.trans ht.1),mem_univ _⟩)
    (fun t ht=>⟨V t (Ra.trans ht.1),mem_univ _⟩) eq ⟨ar,rb⟩

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart


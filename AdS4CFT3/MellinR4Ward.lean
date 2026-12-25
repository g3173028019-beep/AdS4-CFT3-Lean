import AdS4CFT3.MellinR4Vertex
/-! # Both Ward equations of the R⁴ contact vertices
For mixed external operators the gamma-density and external powers, rather
than just the O(8) polynomial, must be shifted into the identical Ward
coordinates; MellinR4Vertex.density proves that shift. -/
namespace AdS4CFT3.MellinR4Ward
open MellinWard MellinR4Vertex
noncomputable section
macro "ward_rfour" : tactic => `(tactic|
  (simp only [ward₀,ward₁,a00,a10,a20,a11,b00,b01,b02,r10,r11,r20,mixed,times,two,four,aa,ab,ba,bb,bc,bd]
   field_simp
   ring))
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
theorem identical (s t b:ℂ)(u₀:4-s-t≠0)(u₂:4-s-t+2≠0):
    ward₀ (two 1) s t b=0 ∧ ward₁ (two 1) s t b=0:=by constructor <;>ward_rfour
theorem inelastic (s t b:ℂ)(u₀:4-s-t≠0)(u₂:4-s-t+2≠0):
    ward₀ mixed s t b=0 ∧ ward₁ mixed s t b=0:=by constructor <;>ward_rfour
#print axioms inelastic
end
end AdS4CFT3.MellinR4Ward

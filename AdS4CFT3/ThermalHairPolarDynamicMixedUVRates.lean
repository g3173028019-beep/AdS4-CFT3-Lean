import AdS4CFT3.ThermalHairPolarDynamicMixedBFNormal
import AdS4CFT3.ThermalHairPolarDynamicUVRenormalizedEnergy

/-!
# Physical logarithmic mixed-source falloff in the coupled frame

A nonzero BF source means the weighted scalar grows like log r.
The true areal scalar W still satisfies rW→0, the normal P satisfies
P/r²→0, and the weighted metric correction is little-o of 1/log r.
These precise rates allow the real Robin imaginary-flux endpoint
without assuming the false Dirichlet bounded-weighted-scalar rate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Real Filter Set
open scoped Topology

structure LogBoundaryWeight (log weight:ℝ→ℂ):Prop extends BoundaryWeight log weight where
  logReal:∀ᶠ r in atTop,conj (log r)=log r
  logRatio:Tendsto (fun r:ℝ=>log r*((r:ℂ)/weight r)) atTop (𝓝 0)

theorem LogBoundaryWeight.log_weight_radius_square {log weight:ℝ→ℂ} (L:LogBoundaryWeight log weight):
    Tendsto (fun r:ℝ=>log r*(weight r/(r:ℂ)^2)) atTop (𝓝 0):=by
  apply L.logRatio.congr'
  filter_upwards [L.square,eventually_ne_atTop (0:ℝ),L.toBoundaryWeight.nonzero_weight] with r eq rn wn
  field_simp [Complex.ofReal_ne_zero.mpr rn,wn]
  rw [eq]

theorem mixed_BF_raw_scalar_decay {log weight s:ℝ→ℂ} (L:LogBoundaryWeight log weight)
    {w:ℝ→Cell} {α β:ℂ} (BF:BFPacket log weight s w α β):
    Tendsto (fun r:ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>weight r/(r:ℂ)^2*fieldX weight w r) atTop (𝓝 0):=by
  have H:=BF.scaled L.toBoundaryWeight.toScale
  refine ⟨?_,?_⟩
  · apply (show Tendsto (fun r:ℝ=>log r*((r:ℂ)/weight r)*(fieldX weight w r/log r)) atTop (𝓝 0)
      by simpa using L.logRatio.mul H).congr'
    filter_upwards [L.nonzero,L.toBoundaryWeight.nonzero_weight] with r rn wn
    dsimp [fieldX];field_simp [rn,wn] <;> ring
  · apply (show Tendsto (fun r:ℝ=>log r*(weight r/(r:ℂ)^2)*(fieldX weight w r/log r)) atTop (𝓝 0)
      by simpa using L.log_weight_radius_square.mul H).congr'
    filter_upwards [L.nonzero] with r rn
    field_simp [rn] <;> ring

theorem mixed_BF_normal_decay {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:LogBoundaryWeight log weight) {w:ℝ→Cell} {α β:ℂ}
    (BF:BFPacket log weight s w α β) (sn:∀ᶠ r in atTop,s r≠0):
    Tendsto (fun r:ℝ=>w r 4/(r:ℂ)^2) atTop (𝓝 0):=by
  obtain ⟨V,X⟩:=mixed_BF_raw_scalar_decay L BF
  have N:=strong_BF_normal_limit L.toBoundaryWeight BF
  have H:=G.speed.mul ((L.toBoundaryWeight.weight_radius_square.mul N).sub (X.const_mul (3/2)))
  apply (show Tendsto (fun r:ℝ=>s r/(r:ℂ)^2*(weight r/(r:ℂ)^2*fieldN weight s w r-
      (3/2)*(weight r/(r:ℂ)^2*fieldX weight w r))) atTop (𝓝 0) by simpa using H).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),L.square,sn] with r rn eq ss
  dsimp [fieldN,fieldX]
  field_simp [Complex.ofReal_ne_zero.mpr rn,ss]
  ring_nf
  rw [eq] <;> ring

def metricMatterError (weight p:ℝ→ℂ) (w:ℝ→Cell) (r:ℝ):ℂ:=weight r*(r:ℂ)*p r*w r 2

theorem mixed_BF_metric_error {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:LogBoundaryWeight log weight) {z h j:ℂ} {w:ℝ→Cell} (M:MetricTrace z w 0 h j):
    Tendsto (metricMatterError weight p w) atTop (𝓝 0) ∧
    Tendsto (fun r=>log r*metricMatterError weight p w r) atTop (𝓝 0):=by
  have C:Tendsto (fun r:ℝ=>(r:ℂ)*w r 2) atTop (𝓝 (-h/2)):=by simpa using M.size
  have A:=L.toBoundaryWeight.weight_radius_square
  have H:=L.log_weight_radius_square
  refine ⟨?_,?_⟩
  · apply (show Tendsto (fun r:ℝ=>weight r/(r:ℂ)^2*((r:ℂ)^2*p r)*((r:ℂ)*w r 2))
      atTop (𝓝 0) by simpa using (A.mul G.scalarGradient).mul C).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    dsimp [metricMatterError];field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring
  · apply (show Tendsto (fun r:ℝ=>log r*(weight r/(r:ℂ)^2)*((r:ℂ)^2*p r)*((r:ℂ)*w r 2))
      atTop (𝓝 0) by simpa using (H.mul G.scalarGradient).mul C).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    dsimp [metricMatterError];field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem mixed_BF_coordinate_decay {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:LogBoundaryWeight log weight) {z h j α β:ℂ} {w:ℝ→Cell}
    (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w α β):
    Tendsto (fun r:ℝ=>(r:ℂ)*(read r (s r) (p r) z (w r)).scalar) atTop (𝓝 0):=by
  obtain ⟨V,X⟩:=mixed_BF_raw_scalar_decay L BF
  apply (show Tendsto (fun r:ℝ=>(r:ℂ)*w r 3-(r:ℂ)^2*p r*w r 2)
      atTop (𝓝 0) by simpa using V.sub (G.scalarGradient.mul M.angular)).congr'
  filter_upwards with r
  dsimp [read];ring

theorem mixed_BF_grav_momentum_zero {d s Z p b log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:LogBoundaryWeight log weight) {γ lam z h j α β:ℂ} (ln:lam+2≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w α β)
    (sn:∀ᶠ r in atTop,s r≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z
      (read r (s r) (p r) z (w r))) atTop (𝓝 0):=by
  have V:=mixed_BF_coordinate_decay G L M BF
  have Q:=mixed_BF_normal_decay G L BF sn
  have H:=(((uv_formA_limit G γ lam ln B).mul M.angular).add
    ((uv_formB_scaled_limit G γ lam z ln B).mul V)).add
    ((uv_formC_scaled_limit G γ lam ln).mul Q)
  apply (show Tendsto (fun r:ℝ=>formA r (d r) (s r) (Z r) (p r) (b r) γ lam*w r 2+
      formB r (d r) (s r) (Z r) (p r) (b r) γ lam z/(r:ℂ)*
        ((r:ℂ)*(read r (s r) (p r) z (w r)).scalar)+
      ((r:ℂ)^2*formC r (d r) (s r) (Z r) (p r) γ lam)*(w r 4/(r:ℂ)^2))
      atTop (𝓝 0) by simpa using H).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
  dsimp [gravMomentum,read];field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

#print axioms mixed_BF_normal_decay
#print axioms mixed_BF_metric_error
#print axioms mixed_BF_grav_momentum_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

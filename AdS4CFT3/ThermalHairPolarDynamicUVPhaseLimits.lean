import AdS4CFT3.ThermalHairPolarDynamicUVFrame
import AdS4CFT3.ThermalHairPolarFluxUVScalar

/-!
# Canonical phase UV traces from source-free physical boundary data

The original size and current coefficients give a finite X limit.
With Dirichlet BF source α=0, the rescaled invariant W has limit β
without contamination by a metric-response term. The unshifted
scalar momentum does not vanish; its leading BF density is retained
and must be canceled by the renormalized momentum shift.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex ComplexConjugate
open scoped Topology

structure BoundaryWeight (log weight:ℝ→ℂ):Prop extends Scale log weight where
  real : ∀ᶠ r in atTop,conj (weight r)=weight r
  ratio : Tendsto (fun r:ℝ=>(r:ℂ)/weight r) atTop (𝓝 0)

theorem BoundaryWeight.weight_radius_square {log weight:ℝ→ℂ} (L:BoundaryWeight log weight):
    Tendsto (fun r:ℝ=>weight r/(r:ℂ)^2) atTop (𝓝 0):=by
  apply L.ratio.congr'
  filter_upwards [L.square,eventually_ne_atTop (0:ℝ)] with r eq rn
  have r0:=Complex.ofReal_ne_zero.mpr rn
  have w0:weight r≠0:=by intro w;rw [w,zero_pow (by norm_num)] at eq;exact (pow_ne_zero 3 r0) eq.symm
  field_simp [r0,w0];linear_combination -eq

theorem BoundaryWeight.nonzero_weight {log weight:ℝ→ℂ} (L:BoundaryWeight log weight):
    ∀ᶠ r in atTop,weight r≠0:=by
  filter_upwards [L.square,eventually_ne_atTop (0:ℝ)] with r h n
  intro e;rw [e,zero_pow (by norm_num)] at h
  exact (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr n)) h.symm

theorem scalar_BF_sourcefree_limits {log weight s:ℝ→ℂ} (L:BoundaryWeight log weight)
    {w:ℝ→Cell} {β:ℂ} (BF:BFPacket log weight s w 0 β):
    Tendsto (fun r=>weight r*w r 3) atTop (𝓝 β) ∧
    Tendsto (fieldN weight s w) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0):=by
  have X:Tendsto (fun r=>weight r*w r 3) atTop (𝓝 β):=by simpa using BF.response
  have N:=BF.normal.mul L.inverse
  refine ⟨X,?_,?_⟩
  · apply (show Tendsto (fun r=>log r*(weight r*((3/2)*w r 3+w r 4/((r:ℂ)*s r))-0)*(log r)⁻¹)
      atTop (𝓝 0) by simpa using N).congr'
    filter_upwards [L.nonzero] with r h
    dsimp [fieldN];field_simp [h] <;> ring
  · apply (show Tendsto (fun r:ℝ=>(r:ℂ)/weight r*(weight r*w r 3)) atTop (𝓝 0) by simpa using L.ratio.mul X).congr'
    filter_upwards [L.nonzero_weight] with r h
    field_simp [h]

theorem uv_grav_coordinate {d s Z p:ℝ→ℂ} (G:MetricInfinity d s Z p) {z h j:ℂ} (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j):
    Tendsto (fun r:ℝ=>(read r (s r) (p r) z (w r)).grav) atTop (𝓝 (-h/2-j/(2*z))):=by
  have C:Tendsto (fun r:ℝ=>(r:ℂ)*w r 2) atTop (𝓝 (-h/2)):=by simpa using M.size
  have J:Tendsto (fun r:ℝ=>(r:ℂ)^2*w r 1) atTop (𝓝 j):=by simpa using M.current
  have H:=C.sub ((G.speed.mul J).div_const (2*z))
  apply (show Tendsto (fun r:ℝ=>(r:ℂ)*w r 2-(s r/(r:ℂ)^2*((r:ℂ)^2*w r 1))/(2*z))
      atTop (𝓝 (-h/2-j/(2*z))) by simpa using H).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
  dsimp [read];field_simp [Complex.ofReal_ne_zero.mpr rn,zn] <;> ring

theorem uv_scalar_coordinate {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:BoundaryWeight log weight) {z h j β:ℂ}
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w 0 β):
    Tendsto (fun r:ℝ=>weight r*(read r (s r) (p r) z (w r)).scalar) atTop (𝓝 β) ∧
    Tendsto (fun r:ℝ=>(r:ℂ)*(read r (s r) (p r) z (w r)).scalar) atTop (𝓝 0):=by
  obtain ⟨X,N,V⟩:=scalar_BF_sourcefree_limits L BF
  have C:Tendsto (fun r:ℝ=>(r:ℂ)*w r 2) atTop (𝓝 (-h/2)):=by simpa using M.size
  have H:=X.sub ((L.weight_radius_square.mul G.scalarGradient).mul C)
  have J:=V.sub (G.scalarGradient.mul M.angular)
  refine ⟨?_,?_⟩
  · apply (show Tendsto (fun r:ℝ=>weight r*w r 3-weight r/(r:ℂ)^2*((r:ℂ)^2*p r)*((r:ℂ)*w r 2))
      atTop (𝓝 β) by simpa using H).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    dsimp [read];field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring
  · apply (show Tendsto (fun r:ℝ=>(r:ℂ)*w r 3-(r:ℂ)^2*p r*w r 2)
      atTop (𝓝 0) by simpa using J).congr'
    filter_upwards with r
    dsimp [read];ring

theorem uv_scalar_normal_scaled {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:BoundaryWeight log weight) {w:ℝ→Cell} {β:ℂ}
    (BF:BFPacket log weight s w 0 β) (sn:∀ᶠ r in atTop,s r≠0):
    Tendsto (fun r:ℝ=>w r 4/weight r) atTop (𝓝 (-(3/2)*β)) ∧
    Tendsto (fun r:ℝ=>w r 4/(r:ℂ)^2) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>(w r 4+(3/2)*(r:ℂ)*s r*w r 3)/weight r) atTop (𝓝 0):=by
  obtain ⟨X,N,V⟩:=scalar_BF_sourcefree_limits L BF
  have H:=G.speed.mul (N.sub (X.const_mul (3/2)))
  have A:Tendsto (fun r:ℝ=>w r 4/weight r) atTop (𝓝 (-(3/2)*β)):=by
    apply (show Tendsto (fun r:ℝ=>s r/(r:ℂ)^2*(fieldN weight s w r-(3/2)*(weight r*w r 3)))
        atTop (𝓝 (-(3/2)*β)) by simpa using H).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ),sn,L.square,L.nonzero_weight] with r rn sr eq wn
    dsimp [fieldN]
    field_simp [Complex.ofReal_ne_zero.mpr rn,sr,wn]
    rw [eq];ring
  refine ⟨A,?_,?_⟩
  · apply (show Tendsto (fun r:ℝ=>w r 4/weight r*(weight r/(r:ℂ)^2))
      atTop (𝓝 0) by simpa using A.mul L.weight_radius_square).congr'
    filter_upwards [L.nonzero_weight] with r wn
    field_simp [wn]
  · apply (show Tendsto (fun r:ℝ=>s r/(r:ℂ)^2*fieldN weight s w r)
      atTop (𝓝 0) by simpa using G.speed.mul N).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ),sn,L.square,L.nonzero_weight] with r rn sr eq wn
    dsimp [fieldN]
    field_simp [Complex.ofReal_ne_zero.mpr rn,sr,wn]
    rw [eq];ring

theorem uv_grav_momentum_zero {d s Z p b log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:BoundaryWeight log weight) {γ lam z h j β:ℂ} (ln:lam+2≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w 0 β)
    (sn:∀ᶠ r in atTop,s r≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z
      (read r (s r) (p r) z (w r))) atTop (𝓝 0):=by
  obtain ⟨W,V⟩:=uv_scalar_coordinate G L M BF
  obtain ⟨P,Q,U⟩:=uv_scalar_normal_scaled G L BF sn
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

#print axioms uv_scalar_coordinate
#print axioms uv_scalar_normal_scaled
#print axioms uv_grav_momentum_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

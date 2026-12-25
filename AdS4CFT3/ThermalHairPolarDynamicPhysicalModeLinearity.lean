import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularNoGrowth

/-!
# Physical mode linearity and normalization in a fixed frequency

The original five-row constrained Einstein–KG equation,
its frequency-reduced canonical chart, the metric trace,
and the true strong BF source/normal packet are all
linear. This permits normalizing a nonzero scalar source
and comparing physical Weyl solutions without assuming
a solution vector space independently of the actual fields.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

def cellCombine (a b:ℂ) (w v:Cell):Cell:=fun i=>a*w i+b*v i
def waveCombine (a b:ℂ) (w v:ℝ→Cell) (r:ℝ):Cell:=cellCombine a b (w r) (v r)

theorem physical_velocity_linear (r d s Z p V M γ l z a b:ℂ) (w v:Cell):
    velocity r d s Z p V M γ l z (cellCombine a b w v)=
      cellCombine a b (velocity r d s Z p V M γ l z w) (velocity r d s Z p V M γ l z v):=by
  funext i
  fin_cases i <;> dsimp [velocity,offSlope,cellCombine,pack] <;> ring

theorem physical_constraint_linear (r d s Z p V γ l z a b:ℂ) (w v:Cell):
    diagonal r d s Z p V γ l z (cellCombine a b w v)=
      a*diagonal r d s Z p V γ l z w+b*diagonal r d s Z p V γ l z v:=by
  unfold diagonal offSlope hamiltonLoad cellCombine
  ring

theorem original_OnShell_linear {R:ℝ} {d s Z p V M:ℝ→ℂ} {γ l z:ℂ} {w v:ℝ→Cell}
    (W:OnShell R d s Z p V M γ l z w) (V':OnShell R d s Z p V M γ l z v) (a b:ℂ):
    OnShell R d s Z p V M γ l z (waveCombine a b w v):=by
  constructor
  · intro r hr i
    have h:=((W.wave r hr i).const_mul a).add ((V'.wave r hr i).const_mul b)
    change HasDerivAt (fun t=>a*w t i+b*v t i)
      (velocity r (d r) (s r) (Z r) (p r) (V r) (M r) γ l z (cellCombine a b (w r) (v r)) i) r
    rw [physical_velocity_linear]
    exact h
  · intro r hr
    unfold waveCombine
    rw [physical_constraint_linear,W.hamiltonian r hr,V'.hamiltonian r hr,mul_zero,mul_zero,add_zero]

theorem reduced_canonical_linear (d s Z p b:ℝ→ℂ) (γ l z a c:ℂ) (w v:ℝ→Cell) (r:ℝ):
    ∀i,reducedCanonicalCurve d s Z p b γ l z (waveCombine a c w v) r i=
      a*reducedCanonicalCurve d s Z p b γ l z w r i+
      c*reducedCanonicalCurve d s Z p b γ l z v r i:=by
  intro i
  fin_cases i <;> dsimp [reducedCanonicalCurve,reducedCurve,read,encode,phasePack,
    gravMomentum,scalarMomentum,waveCombine,cellCombine] <;> ring

theorem incoming_curve_linear {R:ℝ} {d s Z p b:ℝ→ℂ} {γ l z:ℂ} {w v:ℝ→Cell}
    (W:∀i,Tendsto (fun r=>reducedCanonicalCurve d s Z p b γ l z w r i) (𝓝[>]R) (𝓝 0))
    (V:∀i,Tendsto (fun r=>reducedCanonicalCurve d s Z p b γ l z v r i) (𝓝[>]R) (𝓝 0))
    (a c:ℂ):
    ∀i,Tendsto (fun r=>reducedCanonicalCurve d s Z p b γ l z (waveCombine a c w v) r i)
      (𝓝[>]R) (𝓝 0):=by
  intro i
  simp_rw [reduced_canonical_linear]
  simpa only [mul_zero,add_zero] using ((W i).const_mul a).add ((V i).const_mul c)

theorem metric_trace_linear {z:ℂ} {w v:ℝ→Cell} {m₁ h₁ j₁ m₂ h₂ j₂:ℂ}
    (W:MetricTrace z w m₁ h₁ j₁) (V:MetricTrace z v m₂ h₂ j₂) (a b:ℂ):
    MetricTrace z (waveCombine a b w v) (a*m₁+b*m₂) (a*h₁+b*h₂) (a*j₁+b*j₂):=by
  constructor
  · exact (W.angular.const_mul a).add (V.angular.const_mul b)
  · convert (W.lapse.const_mul a).add (V.lapse.const_mul b) using 1
    funext r;dsimp [waveCombine,cellCombine];ring
  · convert (W.shift.const_mul a).add (V.shift.const_mul b) using 1
    · funext r;dsimp [waveCombine,cellCombine];ring
    · congr 1;ring
  · convert (W.size.const_mul a).add (V.size.const_mul b) using 1
    · funext r;dsimp [waveCombine,cellCombine];ring
    · congr 1;ring
  · convert (W.current.const_mul a).add (V.current.const_mul b) using 1
    funext r;dsimp [waveCombine,cellCombine];ring

theorem BF_packet_linear {log weight s:ℝ→ℂ} {w v:ℝ→Cell} {α₁ β₁ α₂ β₂:ℂ}
    (W:BFPacket log weight s w α₁ β₁) (V:BFPacket log weight s v α₂ β₂) (a b:ℂ):
    BFPacket log weight s (waveCombine a b w v) (a*α₁+b*α₂) (a*β₁+b*β₂):=by
  constructor
  · convert (W.response.const_mul a).add (V.response.const_mul b) using 1
    funext r;dsimp [waveCombine,cellCombine];ring
  · apply (show Tendsto (fun r=>a*(log r*(weight r*((3/2)*w r 3+w r 4/((r:ℂ)*s r))-α₁))+
        b*(log r*(weight r*((3/2)*v r 3+v r 4/((r:ℂ)*s r))-α₂))) atTop (𝓝 0) by
      simpa only [mul_zero,add_zero] using (W.normal.const_mul a).add (V.normal.const_mul b)).congr'
    filter_upwards with r
    dsimp [waveCombine,cellCombine];ring

theorem wave_combine_zero_sub (w v:ℝ→Cell) (r:ℝ)
    (H:waveCombine 1 (-1) w v r=0):w r=v r:=by
  funext i
  have j:=congrFun H i
  dsimp [waveCombine,cellCombine] at j
  rw [one_mul,neg_one_mul,←sub_eq_add_neg] at j
  exact sub_eq_zero.mp j

#print axioms original_OnShell_linear
#print axioms reduced_canonical_linear
#print axioms metric_trace_linear
#print axioms BF_packet_linear
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

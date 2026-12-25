import AdS4CFT3.ThermalHairPolarDynamicActualDrivenWeyl
import AdS4CFT3.ThermalHairPolarDynamicPhysicalModeLinearity

/-!
# Genuine physical mode packets for a fixed finite-hair spectral problem

The frequency-dependent solution space is defined directly
by original constrained five-row fields and true incoming,
metric and BF traces. The absence of a Dirichlet homogeneous
mode implies a unique normalized response. A nonzero real
Robin mode then exists exactly when this normalized Weyl
response equals the real prescribed coupling.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology

structure PhysicalWeylProblem where
  R : ℝ
  g : ℝ
  lam : ℝ
  mu : ℝ
  d : ℝ→ℝ
  s : ℝ→ℝ
  Z : ℝ→ℝ
  p : ℝ→ℝ
  b : ℝ→ℝ
  M : ℝ→ℝ

structure WeylBackground (P:PhysicalWeylProblem):Prop where
  jets : PhysicalJets (lam:=(P.lam:ℂ)) P.R (realLift P.d) (realLift P.s) (realLift P.Z)
    (realLift P.p) (realLift P.b) P.g
  geom : ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
    (realLift P.p) (realLift P.b) (realLift P.M) P.g
  smooth : SmoothBackground P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b)
  gpos : 0<P.g
  lampos : 0<P.lam
  mupos : 0<P.mu
  exterior : FiniteHairExterior P.R P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam)
  lapse : ∀r>P.R,P.d r≠0
  ell : ∀r>P.R,ell r (P.d r) (P.s r) (P.Z r) P.lam≠0
  metricInfinity : MetricInfinity (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p)
  gradientRate : Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 3))
    atTop (𝓝 0)

structure WeylPacket (P:PhysicalWeylProblem) (z α β:ℂ) (w:ℝ→Cell):Prop where
  onShell : OnShell P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b)
      (realLift P.M) P.g P.lam z w
  incoming : ∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift P.d) (realLift P.s) (realLift P.Z)
    (realLift P.p) (realLift P.b) P.g P.lam z w r i) (𝓝[>]P.R) (𝓝 0)
  metric : ∃h j:ℂ,MetricTrace z w 0 h j
  BF : BFPacket (dynBFLog P.mu) dynBFWeight (realLift P.s) w α β

theorem WeylPacket.linear {P:PhysicalWeylProblem} {z α₁ β₁ α₂ β₂:ℂ} {w v:ℝ→Cell}
    (W:WeylPacket P z α₁ β₁ w) (V:WeylPacket P z α₂ β₂ v) (a b:ℂ):
    WeylPacket P z (a*α₁+b*α₂) (a*β₁+b*β₂) (waveCombine a b w v):=by
  obtain ⟨h₁,j₁,M₁⟩:=W.metric
  obtain ⟨h₂,j₂,M₂⟩:=V.metric
  refine ⟨original_OnShell_linear W.onShell V.onShell a b,incoming_curve_linear W.incoming V.incoming a b,
    ⟨a*h₁+b*h₂,a*j₁+b*j₂,?_⟩,BF_packet_linear W.BF V.BF a b⟩
  simpa only [mul_zero,add_zero] using metric_trace_linear M₁ M₂ a b

def scaleWave (c:ℂ) (w:ℝ→Cell):ℝ→Cell:=fun r i=>c*w r i

theorem WeylPacket.scale {P:PhysicalWeylProblem} {z α β:ℂ} {w:ℝ→Cell}
    (W:WeylPacket P z α β w) (c:ℂ):
    WeylPacket P z (c*α) (c*β) (scaleWave c w):=by
  have H:waveCombine c 0 w w=scaleWave c w:=by
    funext r i;simp [waveCombine,cellCombine,scaleWave]
  simpa only [H,mul_zero,zero_mul,add_zero] using W.linear W c 0

def DirichletFree (P:PhysicalWeylProblem) (z:ℂ):Prop:=
  ∀{β:ℂ} {w:ℝ→Cell},WeylPacket P z 0 β w→∀r>P.R,w r=0

def UnitWeylSolved (P:PhysicalWeylProblem) (z β:ℂ):Prop:=∃w:ℝ→Cell,WeylPacket P z 1 β w
def RealRobinMode (P:PhysicalWeylProblem) (κ:ℝ) (z:ℂ):Prop:=
  ∃(α:ℂ) (w:ℝ→Cell),WeylPacket P z α ((κ:ℂ)*α) w∧∃r>P.R,w r≠0

theorem zero_wave_zero_dirichlet_response {P:PhysicalWeylProblem} {z β:ℂ} {w:ℝ→Cell}
    (W:WeylPacket P z 0 β w) (Z:∀r>P.R,w r=0):β=0:=by
  have A:Tendsto (fun r=>dynBFWeight r*w r 3-dynBFLog P.mu r*0) atTop (𝓝 (0:ℂ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop P.R] with r hr
    simp [Z r hr]
  exact tendsto_nhds_unique W.BF.response A

theorem dirichlet_free_weyl_unique {P:PhysicalWeylProblem} {z β₁ β₂:ℂ}
    {w v:ℝ→Cell} (D:DirichletFree P z)
    (W:WeylPacket P z 1 β₁ w) (V:WeylPacket P z 1 β₂ v):
    β₁=β₂ ∧ ∀r>P.R,w r=v r:=by
  let y:=waveCombine 1 (-1) w v
  have Z:WeylPacket P z 0 (β₁-β₂) y:=by
    simpa [y,sub_eq_add_neg] using W.linear V 1 (-1)
  have z:=D Z
  exact ⟨sub_eq_zero.mp (zero_wave_zero_dirichlet_response Z z),
    fun r hr=>wave_combine_zero_sub w v r (z r hr)⟩

theorem unit_packet_nonzero {P:PhysicalWeylProblem} {z β:ℂ} {w:ℝ→Cell}
    (mp:0<P.mu) (W:WeylPacket P z 1 β w):∃r>P.R,w r≠0:=by
  by_contra! Z
  have A:=BF_weighted_value_over_log mp W.BF.response
  have B:Tendsto (fun r=>dynBFWeight r*w r 3/(Real.log (r/P.mu):ℂ)) atTop (𝓝 (0:ℂ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop P.R] with r hr
    simp [Z r hr]
  have C:Tendsto (fun r=>dynBFWeight r*w r 3/(Real.log (r/P.mu):ℂ)) atTop (𝓝 (1:ℂ)):=A
  exact one_ne_zero (tendsto_nhds_unique C B)

theorem real_robin_mode_iff_weyl {P:PhysicalWeylProblem} {κ:ℝ} {z β:ℂ}
    (mp:0<P.mu) (D:DirichletFree P z) (U:UnitWeylSolved P z β):
    RealRobinMode P κ z↔β=(κ:ℂ):=by
  obtain ⟨v,V⟩:=U
  constructor
  · rintro ⟨α,w,W,N⟩
    have an:α≠0:=by
      intro a
      rw [a,mul_zero] at W
      obtain ⟨r,hr,h⟩:=N
      exact h (D W r hr)
    have h:=W.scale α⁻¹
    have e:α⁻¹*((κ:ℂ)*α)=(κ:ℂ):=by field_simp [an] <;> ring
    rw [inv_mul_cancel₀ an,e] at h
    exact (dirichlet_free_weyl_unique D h V).1.symm
  · intro e
    rw [e] at V
    refine ⟨1,v,?_ ,unit_packet_nonzero mp V⟩
    simpa only [mul_one] using V

theorem unit_solved_response_sign {P:PhysicalWeylProblem} {z β:ℂ}
    (B:WeylBackground P) (zr:0<z.re) (W:UnitWeylSolved P z β):
    (z.im=0→β.im=0)∧(z.im≠0→z.im*β.im<0):=by
  obtain ⟨w,M⟩:=W
  obtain ⟨h,j,MT⟩:=M.metric
  exact actual_unit_BF_weyl_sign B.jets B.geom B.smooth B.gpos B.lampos B.exterior
    B.lapse B.ell B.metricInfinity B.gradientRate B.mupos zr M.onShell M.incoming MT M.BF

#print axioms WeylPacket.linear
#print axioms real_robin_mode_iff_weyl
#print axioms unit_solved_response_sign
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

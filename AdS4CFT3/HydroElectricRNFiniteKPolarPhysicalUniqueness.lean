import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureUniqueness
import AdS4CFT3.HydroElectricRNFiniteKPolarActualGlobalComponents
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantUniqueness
/-!
# Uniqueness of the complete physical six-component polar response

The two regular ingoing invariant fields are uniquely fixed by the
physical metric/electric Robin data. Their actual first derivatives
agree throughout the exterior, and continuity fixes the boundary
values. The explicit quadrature reconstruction depends only on the
common background and these invariant functions on the physical
slab. Combining these facts with the fixed-invariant quadrature
uniqueness proves uniqueness of all six original radial-gauge
components for identical physical sources and causal frequency.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma primitive_eqOn_slab {P Q:ℝ→ℂ} (E:EqOn P Q (Ico 0 1)):
    EqOn (primitive P) (primitive Q) (Ico 0 1):=by
  intro u U
  unfold primitive
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le U.1]
  intro x X
  exact E ⟨X.1,X.2.trans_lt U.2⟩

/-- Only the four invariant functions vary; the physical
background, charge, frequency and momentum are identical. -/
def sameForcing (A B:Input):Prop:=
  A.a=B.a ∧ A.q=B.q ∧ A.w=B.w ∧ A.f=B.f ∧ A.H=B.H ∧ A.Hd=B.Hd ∧
  EqOn A.Φ B.Φ (Ico 0 1) ∧ EqOn A.Φd B.Φd (Ico 0 1) ∧
  EqOn A.V B.V (Ico 0 1) ∧ EqOn A.Vd B.Vd (Ico 0 1)

theorem quadratures_same_forcing {A B:Input} (E:sameForcing A B) (z:FreeData):
    EqOn (quadS A z) (quadS B z) (Ico 0 1) ∧
    EqOn (quadY A z) (quadY B z) (Ico 0 1) ∧
    EqOn (quadMetric A z) (quadMetric B z) (Ico 0 1) ∧
    EqOn (quadX A z) (quadX B z) (Ico 0 1) ∧
    EqOn (quadTimeGauge A z) (quadTimeGauge B z) (Ico 0 1) ∧
    EqOn (quadL A z) (quadL B z) (Ico 0 1):=by
  rcases E with ⟨ea,eq,ew,ef,eH,eHd,eφ,eφd,eV,eVd⟩
  have eK:A.K=B.K:=by unfold Input.K;rw [ea,eq]
  have eb:∀u:ℝ,A.b u=B.b u:=by intro u;unfold Input.b;rw [ea,eq,ew,ef,eH]
  have er:rootF A=rootF B:=by funext u;unfold rootF;rw [ef]
  have eSource:EqOn (uSource A) (uSource B) (Ico 0 1):=by
    intro u U
    unfold uSource
    rw [eK,ea,eH,eφ U,eV U]
  have Uq:EqOn (quadU A z) (quadU B z) (Ico 0 1):=by
    have E:EqOn (fun x=>uSource A x/rootF A x) (fun x=>uSource B x/rootF B x) (Ico 0 1):=by
      intro x X
      change uSource A x/rootF A x=uSource B x/rootF B x
      rw [eSource X,er]
    intro u U
    unfold quadU
    rw [primitive_eqOn_slab E U,er]
  have Yq:EqOn (quadY A z) (quadY B z) (Ico 0 1):=by
    intro u U
    unfold quadY
    rw [Uq U,eφ U]
  have Sdq:EqOn (quadSd A z) (quadSd B z) (Ico 0 1):=by
    intro u U
    unfold quadSd
    rw [eH,ef,Uq U]
  have Sq:EqOn (quadS A z) (quadS B z) (Ico 0 1):=by
    intro u U
    unfold quadS
    rw [primitive_eqOn_slab Sdq U]
  have Xid:EqOn (quadΞd A z) (quadΞd B z) (Ico 0 1):=by
    intro u U
    unfold quadΞd
    rw [ew,eq,ef,Sdq U]
  have Xiq:EqOn (quadΞ A z) (quadΞ B z) (Ico 0 1):=by
    intro u U
    unfold quadΞ
    rw [primitive_eqOn_slab Xid U,ew,eq,ef]
  have Xq:EqOn (quadX A z) (quadX B z) (Ico 0 1):=by
    intro u U
    unfold quadX
    rw [ef,Xiq U,ew,eq,Sq U]
  have Ld:EqOn (quadLd A z) (quadLd B z) (Ico 0 1):=by
    intro u U
    unfold quadLd
    rw [ew,eV U,ea,Sq U,Yq U,eq,Xq U,ef]
  have Lq:EqOn (quadL A z) (quadL B z) (Ico 0 1):=by
    intro u U
    unfold quadL
    rw [primitive_eqOn_slab Ld U]
  have Wq:EqOn (quadW A z) (quadW B z) (Ico 0 1):=by
    intro u U
    unfold quadW
    rw [ef,eH,eq,eHd,eφ U,eφd U,eK,Sdq U,eVd U,ea,eV U]
  have Tq:EqOn (quadMetric A z) (quadMetric B z) (Ico 0 1):=by
    intro u U
    unfold quadMetric quadSumTerm quadInvTerm
    rw [eb u,ew,ef,eH,eHd,eq,eK,Sq U,Xq U,eφ U,eφd U,eV U,eVd U,Uq U]
  refine ⟨Sq,Yq,Tq,Xq,?_,Lq⟩
  intro u U
  unfold quadTimeGauge
  rw [Wq U,ew,eq,Lq U]

lemma derivative_eqOn_from_invariants {a K:ℝ} {s:ℂ}
    {ψ ψd v vd Ψ Ψd V Vd:ℝ→ℂ}
    (A:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd)
    (B:InvariantPair a K (rootP a K) (rootM a K) s Ψ Ψd V Vd)
    (E:EqOn ψ Ψ (Icc 0 1)) (H:EqOn v V (Icc 0 1)):
    EqOn ψd Ψd (Ico 0 1) ∧ EqOn vd Vd (Ico 0 1):=by
  constructor
  · apply eqOn_with_boundary (A.psiSlopeC.mono Ico_subset_Icc_self)
      (B.psiSlopeC.mono Ico_subset_Icc_self)
    intro u U
    obtain ⟨_,_,P,_,_,_,_,_⟩:=A.pairEquation u U
    obtain ⟨_,_,Q,_,_,_,_,_⟩:=B.pairEquation u U
    have F:ψ=ᶠ[𝓝 u] Ψ:=by
      filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
      exact E ⟨X.1.le,X.2.le⟩
    exact (P.congr_of_eventuallyEq F.symm).deriv.symm.trans Q.deriv
  · apply eqOn_with_boundary (A.vSlopeC.mono Ico_subset_Icc_self)
      (B.vSlopeC.mono Ico_subset_Icc_self)
    intro u U
    obtain ⟨_,_,_,_,P,_,_,_⟩:=A.pairEquation u U
    obtain ⟨_,_,_,_,Q,_,_,_⟩:=B.pairEquation u U
    have F:v=ᶠ[𝓝 u] V:=by
      filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
      exact H ⟨X.1.le,X.2.le⟩
    exact (P.congr_of_eventuallyEq F.symm).deriv.symm.trans Q.deriv

theorem physical_quad_same_forcing (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd Ψ Ψd V Vd:ℝ→ℂ}
    (A:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (B:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s Ψ Ψd V Vd)
    (M:MetricSources) (G:ElectricSources) (P Q:NormalCoefficients)
    (U:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M P ψ ψd v vd)
    (W:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M Q Ψ Ψd V Vd):
    sameForcing (physicalQuadInput F s ψ ψd v vd) (physicalQuadInput F s Ψ Ψd V Vd):=by
  obtain ⟨E,H⟩:=coupled_fields_unique F.apos F.hot F.Kpos S A B U.metricSource U.electricSource W.metricSource W.electricSource
  obtain ⟨Ed,Hd⟩:=derivative_eqOn_from_invariants A B E H
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · intro u h
    change fieldSch F.a s ψ u/(F.K:ℂ)=fieldSch F.a s Ψ u/(F.K:ℂ)
    unfold fieldSch
    rw [E ⟨h.1,h.2.le⟩]
  · intro u h
    change slopeSch F.a s ψ ψd u/(F.K:ℂ)=slopeSch F.a s Ψ Ψd u/(F.K:ℂ)
    unfold slopeSch
    rw [E ⟨h.1,h.2.le⟩,Ed h]
  · intro u h
    change fieldSch F.a s v u/(F.K:ℂ)=fieldSch F.a s V u/(F.K:ℂ)
    unfold fieldSch
    rw [H ⟨h.1,h.2.le⟩]
  · intro u h
    change slopeSch F.a s v vd u/(F.K:ℂ)=slopeSch F.a s V Vd u/(F.K:ℂ)
    unfold slopeSch
    rw [H ⟨h.1,h.2.le⟩,Hd h]

/-- Two arbitrary strong original-component solutions with the
same physical sources and genuinely ingoing invariant pairs
are identical on the entire exterior, including their UV traces. -/
theorem PhysicalFamily.original_components_unique (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd Ψ Ψd V Vd:ℝ→ℂ}
    (A:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (B:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s Ψ Ψd V Vd)
    (M:MetricSources) (G:ElectricSources) (P Q:NormalCoefficients)
    (U:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M P ψ ψd v vd)
    (W:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M Q Ψ Ψd V Vd)
    {c d:Components}
    (C:CandidateOK (physicalQuadInput F s ψ ψd v vd)
      (boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)) c)
    (D:CandidateOK (physicalQuadInput F s Ψ Ψd V Vd)
      (boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)) d):
    EqOn c.S d.S (Ico 0 1) ∧ EqOn c.Y d.Y (Ico 0 1) ∧
    EqOn c.T d.T (Ico 0 1) ∧ EqOn c.X d.X (Ico 0 1) ∧
    EqOn c.t d.t (Ico 0 1) ∧ EqOn c.l d.l (Ico 0 1):=by
  obtain ⟨s₁,y₁,t₁,x₁,a₁,l₁⟩:=candidate_unique (actual_quad_input_ok F A) C
  obtain ⟨s₂,y₂,t₂,x₂,a₂,l₂⟩:=candidate_unique (actual_quad_input_ok F B) D
  obtain ⟨s₃,y₃,t₃,x₃,a₃,l₃⟩:=quadratures_same_forcing
    (physical_quad_same_forcing F S A B M G P Q U W) _
  exact ⟨(s₁.trans s₃).trans s₂.symm,(y₁.trans y₃).trans y₂.symm,(t₁.trans t₃).trans t₂.symm,
    (x₁.trans x₃).trans x₂.symm,(a₁.trans a₃).trans a₂.symm,(l₁.trans l₃).trans l₂.symm⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

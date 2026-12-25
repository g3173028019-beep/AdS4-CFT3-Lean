import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureSlopes
/-!
# The exact six original Dirichlet source values from quadratures

At x=0 the genuine master source conditions reduce to two
simple scalar rows for Φ,V. The four independent integrated
component values match their prescribed sources; these two
physical invariants fix t and T, respectively. The removable
S′/x contribution is retained, and the required temporal
values agree at every frequency, including the static point.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure BoundaryMetric where
  S : ℂ
  Y : ℂ
  T : ℂ
  X : ℂ
structure BoundaryGauge where
  t : ℂ
  l : ℂ

def boundaryFree (M:BoundaryMetric) (G:BoundaryGauge):FreeData:=⟨M.S,M.Y,M.X,G.l⟩

def boundaryInvariantMetric (A:Input) (M:BoundaryMetric):ℂ:=
  (A.a:ℂ)*(2*A.w*(A.q:ℂ)*M.X+A.w^2*M.S+
    ((A.q:ℂ)^2-2*A.w^2)*M.Y-(A.q:ℂ)^2*M.T)

structure BoundaryRows (A:Input) (M:BoundaryMetric) (G:BoundaryGauge):Prop where
  f0:A.f 0=1
  H0:A.H 0=A.K
  φRow:A.Φd 0+(A.Hd 0:ℂ)/(A.K:ℂ)*A.Φ 0+4/(A.K:ℂ)*A.V 0=
    -boundaryInvariantMetric A M/2
  vRow:A.Vd 0= -(A.a:ℂ)*(A.q:ℂ)*((A.q:ℂ)*G.t+A.w*G.l)

lemma quadU_zero {A:Input} (O:InputOK A) (z:FreeData):quadU A z 0=z.Y:=by
  have n:rootF A 0≠0:=O.rootPos (by norm_num)
  unfold quadU
  rw [primitive_zero,add_zero]
  field_simp [n]

lemma quadSd_zero (A:Input) (z:FreeData):quadSd A z 0=0:=by simp [quadSd]

lemma quadW_boundary {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G):quadW A (boundaryFree M G) 0=(A.q:ℂ)*G.t+A.w*G.l:=by
  have q0:(A.q:ℂ)≠0:=ofReal_ne_zero.mpr O.q0
  have a0:(A.a:ℂ)≠0:=ofReal_ne_zero.mpr O.aPos.ne'
  have K0:(A.K:ℂ)≠0:=ofReal_ne_zero.mpr (mul_ne_zero O.aPos.ne' (pow_ne_zero 2 O.q0))
  unfold quadW
  rw [B.f0,B.H0,quadSd_zero,B.vRow]
  push_cast
  field_simp [a0,q0,K0]
  unfold Input.K
  push_cast
  ring

lemma quadTimeGauge_boundary {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G):quadTimeGauge A (boundaryFree M G) 0=G.t:=by
  have L:quadL A (boundaryFree M G) 0=G.l:=(quadrature_free_boundary O _).2.2.2
  unfold quadTimeGauge
  rw [quadW_boundary O B,L]
  field_simp [ofReal_ne_zero.mpr O.q0]
  ring

lemma quadMetric_boundary {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G):quadMetric A (boundaryFree M G) 0=M.T:=by
  have q0:(A.q:ℂ)≠0:=ofReal_ne_zero.mpr O.q0
  have a0:(A.a:ℂ)≠0:=ofReal_ne_zero.mpr O.aPos.ne'
  have K0:(A.K:ℂ)≠0:=ofReal_ne_zero.mpr (mul_ne_zero O.aPos.ne' (pow_ne_zero 2 O.q0))
  obtain ⟨S,Y,X,L⟩:=quadrature_free_boundary O (boundaryFree M G)
  unfold quadMetric quadInvTerm quadSumTerm
  rw [S,X,quadU_zero O,B.f0,B.H0]
  dsimp [boundaryFree]
  have e:A.Φd 0= -boundaryInvariantMetric A M/2-(A.Hd 0:ℂ)/(A.K:ℂ)*A.Φ 0-
      4/(A.K:ℂ)*A.V 0:=by linear_combination B.φRow
  rw [e]
  simp only [ofReal_zero,ofReal_one,zero_mul,mul_zero,zero_div,add_zero,sub_zero,
    zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true]
  unfold boundaryInvariantMetric Input.K
  push_cast
  field_simp [q0,a0]
  ring

/-- These are actual function values at the conformal boundary. -/
theorem full_component_boundary {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G):
    let p:=quadProfile A (boundaryFree M G)
    p.S 0=M.S ∧ p.Y 0=M.Y ∧ p.T 0=M.T ∧ p.X 0=M.X ∧ p.t 0=G.t ∧ p.l 0=G.l:=by
  obtain ⟨S,Y,X,L⟩:=quadrature_free_boundary O (boundaryFree M G)
  exact ⟨S,Y,quadMetric_boundary O B,X,quadTimeGauge_boundary O B,L⟩

theorem quad_profile_continuous {A:Input} (O:InputOK A) (z:FreeData):
    let p:=quadProfile A z
    ContinuousOn p.S (Ico 0 1) ∧ ContinuousOn p.Y (Ico 0 1) ∧
    ContinuousOn p.T (Ico 0 1) ∧ ContinuousOn p.X (Ico 0 1) ∧
    ContinuousOn p.t (Ico 0 1) ∧ ContinuousOn p.l (Ico 0 1):=
  ⟨quadSC O z,quadYC O z,quadMetricC O z,quadXC O z,quadTimeGaugeC O z,quadLC O z⟩

/-- Actual six-component global solution of the reconstructed
Einstein system with compatible UV data. Every physical
interior point satisfies all five independent residuals;
the exact Dirichlet data and boundary continuity are interior
limits as well. -/
theorem quad_all_einstein {A:Input} (O:InputOK A) (z:FreeData):
    ∀u∈Ioo (0:ℝ) 1,
      ActualJet (quadProfile A z) u ∧
      eqTT (A.b u) ((quadProfile A z).p u)=0 ∧
      eqXX (A.b u) ((quadProfile A z).p u)=0 ∧
      eqYY (A.b u) ((quadProfile A z).p u)=0 ∧
      eqTX (A.b u) ((quadProfile A z).p u)=0 ∧
      eqRR (A.b u) ((quadProfile A z).p u)=0:=by
  intro u U
  exact ⟨quadrature_actual_jet O z U,
    (remaining_einstein_iff _ (O.nonzero U) _).mpr (quad_compatible O z U)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

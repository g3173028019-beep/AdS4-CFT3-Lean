import AdS4CFT3.ThermalHairPolarDynamicFullNormalizedTraceGlue

/-!
# Actual coupled scalar–metric driven response for arbitrary two boundary sources

The full incoming basis retains the true subleading shear and
current readouts, not just the scalar ratio. At a nonsingular
Dirichlet source matrix, solve the two-source system by exact
Cramer numerators. The physical original field is the resulting
linear combination of the normalized incoming columns, with its
true metric and BF traces. Each output is a meromorphic function
of the Laplace frequency, holomorphic at every nonsingular source
and in the open nonreal growing half-plane. These are the genuine
bulk boundary data used by the renormalized stress and scalar
dictionary, not an assumed independent response matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace FullAnalyticIncomingSource
variable {P:PhysicalWeylProblem} (A:FullAnalyticIncomingSource P)

def firstNumerator (m α z:ℂ):ℂ:=m*A.α 1 z-A.m 1 z*α
def secondNumerator (m α z:ℂ):ℂ:=A.m 0 z*α-A.α 0 z*m

def physicalDrivenReadout (v:Fin 2→ℂ→ℂ) (m α z:ℂ):ℂ:=
  (A.firstNumerator m α z*v 0 z+A.secondNumerator m α z*v 1 z)/
    A.toAnalyticIncomingSource.dirichletDet z

def drivenScalar (m α:ℂ):ℂ→ℂ:=A.physicalDrivenReadout A.β m α
def drivenShear (m α:ℂ):ℂ→ℂ:=A.physicalDrivenReadout A.h m α
def drivenCurrent (m α:ℂ):ℂ→ℂ:=A.physicalDrivenReadout A.j m α

theorem first_numerator_analytic (m α:ℂ):
    AnalyticOnNhd ℂ (A.firstNumerator m α) growthHalfplane:=
  (analyticOnNhd_const.mul (A.αAnalytic 1)).sub ((A.mAnalytic 1).mul analyticOnNhd_const)

theorem second_numerator_analytic (m α:ℂ):
    AnalyticOnNhd ℂ (A.secondNumerator m α) growthHalfplane:=
  ((A.mAnalytic 0).mul analyticOnNhd_const).sub ((A.αAnalytic 0).mul analyticOnNhd_const)

theorem driven_readout_analytic {v:Fin 2→ℂ→ℂ}
    (V:∀i,AnalyticOnNhd ℂ (v i) growthHalfplane) (m α:ℂ) {z:ℂ}
    (zp:0<z.re) (D:A.toAnalyticIncomingSource.dirichletDet z≠0):
    AnalyticAt ℂ (A.physicalDrivenReadout v m α) z:=
  (((A.first_numerator_analytic m α z zp).mul (V 0 z zp)).add
    ((A.second_numerator_analytic m α z zp).mul (V 1 z zp))).div
      (A.toAnalyticIncomingSource.dirichlet_analytic z zp) D

theorem driven_readout_meromorphic {v:Fin 2→ℂ→ℂ}
    (V:∀i,AnalyticOnNhd ℂ (v i) growthHalfplane) (m α:ℂ):
    MeromorphicOn (A.physicalDrivenReadout v m α) growthHalfplane:=by
  intro z zp
  exact ((((A.first_numerator_analytic m α z zp).mul (V 0 z zp)).add
    ((A.second_numerator_analytic m α z zp).mul (V 1 z zp))).meromorphicAt).div
      (A.toAnalyticIncomingSource.dirichlet_analytic z zp).meromorphicAt

theorem full_driven_readouts_meromorphic (m α:ℂ):
    MeromorphicOn (A.drivenScalar m α) growthHalfplane∧
    MeromorphicOn (A.drivenShear m α) growthHalfplane∧
    MeromorphicOn (A.drivenCurrent m α) growthHalfplane:=
  ⟨A.driven_readout_meromorphic A.βAnalytic m α,
    A.driven_readout_meromorphic A.hAnalytic m α,
    A.driven_readout_meromorphic A.jAnalytic m α⟩

theorem full_driven_readouts_offaxis_analytic (B:WeylBackground P) (m α:ℂ)
    {z:ℂ} (zp:0<z.re) (zi:z.im≠0):
    AnalyticAt ℂ (A.drivenScalar m α) z∧
    AnalyticAt ℂ (A.drivenShear m α) z∧
    AnalyticAt ℂ (A.drivenCurrent m α) z:=by
  have D:=A.toAnalyticIncomingSource.dirichlet_nonzero_offaxis B zp zi
  exact ⟨A.driven_readout_analytic A.βAnalytic m α zp D,
    A.driven_readout_analytic A.hAnalytic m α zp D,
    A.driven_readout_analytic A.jAnalytic m α zp D⟩

theorem actual_driven_full_trace (m α:ℂ) {z:ℂ}
    (zp:0<z.re) (D:A.toAnalyticIncomingSource.dirichletDet z≠0):
    ∃w:ℝ→Cell,IncomingPacket P z m α (A.drivenScalar m α z) w ∧
      MetricTrace z w m (A.drivenShear m α z) (A.drivenCurrent m α z):=by
  let C:=A.toAnalyticIncomingSource
  let S:=C.basis z zp
  let a:=A.firstNumerator m α z/C.dirichletDet z
  let b:=A.secondNumerator m α z/C.dirichletDet z
  let w:=waveCombine a b (S.w 0) (S.w 1)
  have M:a*S.m 0+b*S.m 1=m:=by
    rw [C.mRead,C.mRead]
    dsimp [a,b,firstNumerator,secondNumerator,C]
    field_simp [D]
    unfold AnalyticIncomingSource.dirichletDet
    ring
  have Src:a*S.α 0+b*S.α 1=α:=by
    rw [C.αRead,C.αRead]
    dsimp [a,b,firstNumerator,secondNumerator,C]
    field_simp [D]
    unfold AnalyticIncomingSource.dirichletDet
    ring
  have R(v:Fin 2→ℂ→ℂ):a*v 0 z+b*v 1 z=A.physicalDrivenReadout v m α z:=by
    unfold a b physicalDrivenReadout
    ring
  have B:a*S.β 0+b*S.β 1=A.drivenScalar m α z:=by
    rw [C.βRead,C.βRead]
    exact R A.β
  have h:=R A.h
  have j:=R A.j
  have q:IncomingPacket P z m α (A.drivenScalar m α z) w:=by
    simpa only [M,Src,B,w] using (S.packet 0).linear (S.packet 1) a b
  have u:=metric_trace_linear (A.metricTrace z zp 0) (A.metricTrace z zp 1) a b
  have mEq:a*A.m 0 z+b*A.m 1 z=m:=by simpa only [S,C.mRead] using M
  rw [mEq,h,j] at u
  exact ⟨w,q,u⟩

theorem actual_driven_full_trace_unique (B:WeylBackground P) {z m α:ℂ}
    (zp:0<z.re) (D:A.toAnalyticIncomingSource.dirichletDet z≠0)
    {β h j β' h' j':ℂ} {w v:ℝ→Cell}
    (W:IncomingPacket P z m α β w) (WM:MetricTrace z w m h j)
    (V:IncomingPacket P z m α β' v) (VM:MetricTrace z v m h' j'):
    (∀r>P.R,w r=v r)∧β=β'∧h=h'∧j=j':=by
  let q:=waveCombine 1 (-1) w v
  have E:IncomingPacket P z 0 0 (β-β') q:=by
    simpa [q,sub_eq_add_neg] using W.linear V 1 (-1)
  have F:DirichletFree P z:=(A.toAnalyticIncomingSource.dirichlet_free_iff B zp).mpr D
  have eq(r:ℝ)(hr:P.R<r):w r=v r:=
    wave_combine_zero_sub w v r (F E.toWeyl r hr)
  have βeq:=(incoming_packets_same_trace B.mupos W V eq).2.2
  have M:=metric_trace_readouts_unique (P:=P) WM VM eq
  exact ⟨eq,βeq,M.2.1,M.2.2⟩

theorem actual_driven_scalar_unit_source_eq_response (z:ℂ):
    A.drivenScalar 0 1 z=A.toAnalyticIncomingSource.response z:=by
  unfold drivenScalar physicalDrivenReadout firstNumerator secondNumerator
    AnalyticIncomingSource.response AnalyticIncomingSource.scalarNumerator
  ring

#print axioms actual_driven_full_trace
#print axioms actual_driven_full_trace_unique
#print axioms full_driven_readouts_meromorphic
end FullAnalyticIncomingSource
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

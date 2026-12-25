import AdS4CFT3.ThermalHairPolarDynamicFullPhysicalDrivenReadouts

/-!
# True mixed scalar/metric Robin driven response

The double-trace source is the physical κ α−β, where β is
already in the common BF scale μ. Invert the actual two
incoming source rows (m,κ α−β), not the Dirichlet source
matrix. This gives all meromorphic scalar, metric shear
and current traces for arbitrary driven metric and double
trace sources. Their possible poles are exactly confined to
the genuine homogeneous Robin spectrum, in particular no
pole in the nonreal growing half-plane and no pole at all
in the stable sufficiently high compact harmonic sector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem cramer_two_rows {m₀ m₁ s₀ s₁ m j:ℂ}
    (D:m₀*s₁-m₁*s₀≠0):
    let a:=(m*s₁-m₁*j)/(m₀*s₁-m₁*s₀)
    let b:=(m₀*j-s₀*m)/(m₀*s₁-m₁*s₀)
    a*m₀+b*m₁=m∧a*s₀+b*s₁=j:=by
  dsimp
  constructor
  · calc
      _ = m*(m₀*s₁-m₁*s₀)/(m₀*s₁-m₁*s₀):=by ring
      _ = m:=mul_div_cancel_right₀ m D
  · calc
      _ = j*(m₀*s₁-m₁*s₀)/(m₀*s₁-m₁*s₀):=by ring
      _ = j:=mul_div_cancel_right₀ j D

namespace FullAnalyticIncomingSource
variable {P:PhysicalWeylProblem} (A:FullAnalyticIncomingSource P)

def robinSourceRow (κ:ℝ) (i:Fin 2) (z:ℂ):ℂ:=(κ:ℂ)*A.α i z-A.β i z

theorem robin_source_det (κ:ℝ) (z:ℂ):
    A.m 0 z*A.robinSourceRow κ 1 z-A.m 1 z*A.robinSourceRow κ 0 z=
      A.toAnalyticIncomingSource.robinDet κ z:=by
  unfold robinSourceRow AnalyticIncomingSource.robinDet
    AnalyticIncomingSource.dirichletDet AnalyticIncomingSource.scalarNumerator
  ring

def robinFirstNumerator (κ:ℝ) (m j z:ℂ):ℂ:=m*A.robinSourceRow κ 1 z-A.m 1 z*j
def robinSecondNumerator (κ:ℝ) (m j z:ℂ):ℂ:=A.m 0 z*j-A.robinSourceRow κ 0 z*m

def physicalRobinReadout (κ:ℝ) (v:Fin 2→ℂ→ℂ) (m j z:ℂ):ℂ:=
  (A.robinFirstNumerator κ m j z*v 0 z+A.robinSecondNumerator κ m j z*v 1 z)/
    A.toAnalyticIncomingSource.robinDet κ z

def robinScalar (κ:ℝ) (m j:ℂ):ℂ→ℂ:=A.physicalRobinReadout κ A.α m j
def robinValue (κ:ℝ) (m j:ℂ):ℂ→ℂ:=A.physicalRobinReadout κ A.β m j
def robinShear (κ:ℝ) (m j:ℂ):ℂ→ℂ:=A.physicalRobinReadout κ A.h m j
def robinCurrent (κ:ℝ) (m j:ℂ):ℂ→ℂ:=A.physicalRobinReadout κ A.j m j

theorem robin_row_analytic (κ:ℝ) (i:Fin 2):
    AnalyticOnNhd ℂ (A.robinSourceRow κ i) growthHalfplane:=
  (analyticOnNhd_const.mul (A.αAnalytic i)).sub (A.βAnalytic i)

theorem robin_first_numerator_analytic (κ:ℝ) (m j:ℂ):
    AnalyticOnNhd ℂ (A.robinFirstNumerator κ m j) growthHalfplane:=
  (analyticOnNhd_const.mul (A.robin_row_analytic κ 1)).sub ((A.mAnalytic 1).mul analyticOnNhd_const)

theorem robin_second_numerator_analytic (κ:ℝ) (m j:ℂ):
    AnalyticOnNhd ℂ (A.robinSecondNumerator κ m j) growthHalfplane:=
  ((A.mAnalytic 0).mul analyticOnNhd_const).sub ((A.robin_row_analytic κ 0).mul analyticOnNhd_const)

theorem robin_readout_analytic {v:Fin 2→ℂ→ℂ}
    (V:∀i,AnalyticOnNhd ℂ (v i) growthHalfplane) (κ:ℝ) (m j:ℂ)
    {z:ℂ} (zp:0<z.re) (D:A.toAnalyticIncomingSource.robinDet κ z≠0):
    AnalyticAt ℂ (A.physicalRobinReadout κ v m j) z:=
  (((A.robin_first_numerator_analytic κ m j z zp).mul (V 0 z zp)).add
    ((A.robin_second_numerator_analytic κ m j z zp).mul (V 1 z zp))).div
      (A.toAnalyticIncomingSource.robin_analytic κ z zp) D

theorem robin_readout_meromorphic {v:Fin 2→ℂ→ℂ}
    (V:∀i,AnalyticOnNhd ℂ (v i) growthHalfplane) (κ:ℝ) (m j:ℂ):
    MeromorphicOn (A.physicalRobinReadout κ v m j) growthHalfplane:=by
  intro z zp
  exact ((((A.robin_first_numerator_analytic κ m j z zp).mul (V 0 z zp)).add
    ((A.robin_second_numerator_analytic κ m j z zp).mul (V 1 z zp))).meromorphicAt).div
      (A.toAnalyticIncomingSource.robin_analytic κ z zp).meromorphicAt

theorem robin_full_readouts_meromorphic (κ:ℝ) (m j:ℂ):
    MeromorphicOn (A.robinScalar κ m j) growthHalfplane∧
    MeromorphicOn (A.robinValue κ m j) growthHalfplane∧
    MeromorphicOn (A.robinShear κ m j) growthHalfplane∧
    MeromorphicOn (A.robinCurrent κ m j) growthHalfplane:=
  ⟨A.robin_readout_meromorphic A.αAnalytic κ m j,
    A.robin_readout_meromorphic A.βAnalytic κ m j,
    A.robin_readout_meromorphic A.hAnalytic κ m j,
    A.robin_readout_meromorphic A.jAnalytic κ m j⟩

theorem robin_full_readouts_analytic_of_stable (B:WeylBackground P)
    (κ:ℝ) (m j:ℂ) {z:ℂ} (zp:0<z.re) (stable:¬RealRobinMode P κ z):
    AnalyticAt ℂ (A.robinScalar κ m j) z∧
    AnalyticAt ℂ (A.robinValue κ m j) z∧
    AnalyticAt ℂ (A.robinShear κ m j) z∧
    AnalyticAt ℂ (A.robinCurrent κ m j) z:=by
  have D:A.toAnalyticIncomingSource.robinDet κ z≠0:=fun d=>
    stable ((A.toAnalyticIncomingSource.robin_mode_iff B zp κ).mpr d)
  exact ⟨A.robin_readout_analytic A.αAnalytic κ m j zp D,
    A.robin_readout_analytic A.βAnalytic κ m j zp D,
    A.robin_readout_analytic A.hAnalytic κ m j zp D,
    A.robin_readout_analytic A.jAnalytic κ m j zp D⟩

theorem actual_Robin_driven_full_trace (κ:ℝ) (m j:ℂ) {z:ℂ} (zp:0<z.re)
    (D:A.toAnalyticIncomingSource.robinDet κ z≠0):
    ∃w:ℝ→Cell,
      IncomingPacket P z m (A.robinScalar κ m j z) (A.robinValue κ m j z) w∧
      MetricTrace z w m (A.robinShear κ m j z) (A.robinCurrent κ m j z)∧
      (κ:ℂ)*A.robinScalar κ m j z-A.robinValue κ m j z=j:=by
  let C:=A.toAnalyticIncomingSource
  let S:=C.basis z zp
  let a:=A.robinFirstNumerator κ m j z/C.robinDet κ z
  let b:=A.robinSecondNumerator κ m j z/C.robinDet κ z
  let w:=waveCombine a b (S.w 0) (S.w 1)
  have d0:A.m 0 z*A.robinSourceRow κ 1 z-A.m 1 z*A.robinSourceRow κ 0 z≠0:=by
    rwa [A.robin_source_det]
  have row:=cramer_two_rows (m:=m) (j:=j) d0
  dsimp only at row
  rw [A.robin_source_det] at row
  have M:a*A.m 0 z+b*A.m 1 z=m:=row.1
  have J:a*A.robinSourceRow κ 0 z+b*A.robinSourceRow κ 1 z=j:=row.2
  have Ms:a*S.m 0+b*S.m 1=m:=by rwa [C.mRead,C.mRead]
  have eval(v:Fin 2→ℂ→ℂ):a*v 0 z+b*v 1 z=A.physicalRobinReadout κ v m j z:=by
    unfold a b physicalRobinReadout
    ring
  have αs:a*S.α 0+b*S.α 1=A.robinScalar κ m j z:=by
    rw [C.αRead,C.αRead]
    exact eval A.α
  have βs:a*S.β 0+b*S.β 1=A.robinValue κ m j z:=by
    rw [C.βRead,C.βRead]
    exact eval A.β
  have W:IncomingPacket P z m (A.robinScalar κ m j z) (A.robinValue κ m j z) w:=by
    simpa only [Ms,αs,βs,w] using (S.packet 0).linear (S.packet 1) a b
  have MT:=metric_trace_linear (A.metricTrace z zp 0) (A.metricTrace z zp 1) a b
  rw [M,eval A.h,eval A.j] at MT
  have jEq:(κ:ℂ)*A.robinScalar κ m j z-A.robinValue κ m j z=j:=by
    unfold robinScalar robinValue
    rw [←eval A.α,←eval A.β]
    unfold robinSourceRow at J
    linear_combination J
  exact ⟨w,W,MT,jEq⟩

theorem actual_Robin_full_trace_unique (B:WeylBackground P) {z:ℂ} (zp:0<z.re)
    {κ:ℝ} (stable:¬RealRobinMode P κ z)
    {m j α β α' β' h k h' k':ℂ} {w v:ℝ→Cell}
    (W:IncomingPacket P z m α β w) (WM:MetricTrace z w m h k)
    (V:IncomingPacket P z m α' β' v) (VM:MetricTrace z v m h' k')
    (J:(κ:ℂ)*α-β=j) (J':(κ:ℂ)*α'-β'=j):
    (∀r>P.R,w r=v r)∧α=α'∧β=β'∧h=h'∧k=k':=by
  let q:=waveCombine 1 (-1) w v
  have E:IncomingPacket P z 0 (α-α') (β-β') q:=by
    simpa [q,sub_eq_add_neg] using W.linear V 1 (-1)
  have be:β-β'=(κ:ℂ)*(α-α'):=by linear_combination J'-J
  rw [be] at E
  have zero:∀r>P.R,q r=0:=by
    intro r hr
    by_contra ne
    exact stable ⟨α-α',q,E.toWeyl,⟨r,hr,ne⟩⟩
  have eq(r:ℝ)(hr:P.R<r):w r=v r:=wave_combine_zero_sub w v r (zero r hr)
  have s:=incoming_packets_same_trace B.mupos W V eq
  have M:=metric_trace_readouts_unique (P:=P) WM VM eq
  exact ⟨eq,s.2.1,s.2.2,M.2.1,M.2.2⟩

end FullAnalyticIncomingSource
#print axioms FullAnalyticIncomingSource.actual_Robin_driven_full_trace
#print axioms FullAnalyticIncomingSource.actual_Robin_full_trace_unique
#print axioms FullAnalyticIncomingSource.robin_full_readouts_meromorphic
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

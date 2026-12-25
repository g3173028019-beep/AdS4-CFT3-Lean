import AdS4CFT3.ThermalHairPositiveRealEnds

/-!
# A positive-real inequality throughout the open Laplace half-plane

Horizon absorption on the real-frequency axis alone is insufficient
to bound a driven response inside the half-plane. Multiply the
real self-energy by s and the symplectic Wronskian by ω, where
z=s+iω. After subtracting the ground-state primitive, the derivative
is a positive bulk sum for every s>0: its optical mass is |z|²,
not Re(z²), which has no fixed sign. This yields a sharp Robin-gap
correction to Re(zχ). No assumed family of analytic Green functions.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R μ κ s ω a b : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}

def qResolvedPower (s ω : ℝ) (D F f u v : ℝ→ℝ) (r : ℝ) :=
  s*(qOptGroundExcess D F f u r+qOptGroundExcess D F f v r)+ω*qBFPhysicalPairFlux D F u v r

def qResolvedDissipation (s ω : ℝ) (D F f u v : ℝ→ℝ) (r : ℝ) :=
  qBFGroundSquare D F f u r+qBFGroundSquare D F f v r+
    (s^2+ω^2)*qArealTimeWeight D F r*((u r)^2+(v r)^2)

def qResolvedDrivePower (κ s ω : ℝ) (x y : QBFTrace) :=
  s*(x.source*qMixedDrive κ x+y.source*qMixedDrive κ y)+ω*x.pair y

lemma qOpt_ground_excess_jet {L : ℝ→ℝ} (A : QBFStabilityReference R μ D F U f z)
    (Q : QBFLoadedMode R D F L u) {r : ℝ} (p : R<r) :
    HasDerivAt (qOptGroundExcess D F f u) (qBFGroundSquare D F f u r+u r*(L r-U r*u r)) r := by
  have G:=bf_picone_jet p A.mode (A.nodeless r p) (Q.scalar r p)
  apply (((Q.scalar r p).hasDerivAt.fun_mul (Q.equation r p)).fun_sub G).congr_deriv
  unfold qBFQuadraticDensity qBFJacobiPrincipal qBFRadialMomentum; ring

theorem qResolved_power_jet (A : QBFStabilityReference R μ D F U f z) (Q : QArealWavePair R s ω D F U u v)
    {r : ℝ} (p : R<r) :
    HasDerivAt (qResolvedPower s ω D F f u v) (s*qResolvedDissipation s ω D F f u v r) r := by
  have k:=((qOpt_ground_excess_jet A Q.x p).fun_add (qOpt_ground_excess_jet A Q.y p)).const_mul s
  apply (k.fun_add ((qAreal_current_jet Q p).const_mul ω)).congr_deriv
  unfold qResolvedDissipation qArealLoadX qArealLoadY qKGSecondX qKGSecondY; ring

lemma qResolved_dissipation_lower (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    {r : ℝ} (p : R<r) :
    (s^2+ω^2)*qArealTimeWeight D F r*((u r)^2+(v r)^2)≤qResolvedDissipation s ω D F f u v r := by
  unfold qResolvedDissipation
  have X:=bf_ground_square_nonnegative (f:=f) (u:=u) (A.principal r p)
  have Y:=bf_ground_square_nonnegative (f:=f) (u:=v) (A.principal r p)
  linarith only [X,Y]

lemma qResolved_power_mono (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z) (S : 0<s)
    (Q : QArealWavePair R s ω D F U u v) : MonotoneOn (qResolvedPower s ω D F f u v) (Ioi R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
  · exact fun r p=>(qResolved_power_jet A Q p).continuousAt.continuousWithinAt
  · exact fun r p=>(qResolved_power_jet A Q (interior_subset p)).differentiableAt.differentiableWithinAt
  · intro r h; have p:R<r:=interior_subset h
    rw [(qResolved_power_jet A Q p).deriv]
    apply mul_nonneg S.le
    apply le_trans _ (qResolved_dissipation_lower N A p)
    exact mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg s) (sq_nonneg ω)) (qArealTimeWeight_pos N p).le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma qResolved_power_limits (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (S : 0<s) (I : QArealIngoingPair R s ω D F u v a b) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    Tendsto (qResolvedPower s ω D F f u v) (𝓝[>]R) (𝓝 0) ∧
      Tendsto (qResolvedPower s ω D F f u v) atTop (𝓝 (qResolvedDrivePower κ s ω x y-
        s*(κ-z.response/z.source)*qBFSourceSquare x y)) := by
  constructor
  · have L:=((qOpt_ground_excess_ir N A S I).const_mul s).add ((qOpt_growing_current N S I).const_mul ω)
    simp only [mul_zero,add_zero] at L
    exact L.congr' (Eventually.of_forall (fun _=>rfl))
  · have B:=(((qOpt_ground_excess_uv A X).add (qOpt_ground_excess_uv A Y)).const_mul s).add
      ((qAreal_current_adS A X Y).const_mul ω)
    convert B using 2
    · rfl
    · unfold qResolvedDrivePower qMixedDrive qBFSourceSquare; ring

theorem qResolved_sharp_passivity (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (S : 0<s) (Q : QArealWavePair R s ω D F U u v) (I : QArealIngoingPair R s ω D F u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    s*(κ-z.response/z.source)*qBFSourceSquare x y≤qResolvedDrivePower κ s ω x y ∧
    (qResolvedDrivePower κ s ω x y=s*(κ-z.response/z.source)*qBFSourceSquare x y →
      ∀ r,R<r → u r=0 ∧ v r=0) := by
  obtain ⟨ir,uv⟩:=qResolved_power_limits (κ:=κ) N A S I X Y
  have bound (r : ℝ) (p : R<r):=qAreal_monotone_between_ends (qResolved_power_mono N A S Q) ir uv p
  have J:=bound (R+1) (by linarith)
  refine ⟨by linarith only [J.1,J.2],?_⟩
  intro eq r p
  have zero (n : ℝ) (h : R<n) : qResolvedPower s ω D F f u v n=0:=by
    obtain ⟨l,k⟩:=bound n h
    rw [eq,sub_self] at k; exact le_antisymm k l
  have V:HasDerivAt (qResolvedPower s ω D F f u v) 0 r:=
    (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq (qSchwExterior_germ p zero)
  have H:=(mul_eq_zero.mp ((qResolved_power_jet A Q p).unique V)).resolve_left S.ne'
  have d:=qResolved_dissipation_lower (s:=s) (ω:=ω) (u:=u) (v:=v) N A p
  rw [H] at d
  have w:=mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos S) (sq_nonneg ω)) (qArealTimeWeight_pos N p)
  have norm := nonpos_of_mul_nonpos_right d w
  constructor <;> nlinarith [sq_nonneg (u r),sq_nonneg (v r)]

#print axioms qResolved_power_jet
#print axioms qResolved_sharp_passivity
end
end AdS4CFT3.Scalar.Thermal

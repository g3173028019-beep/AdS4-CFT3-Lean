import AdS4CFT3.ThermalHairSusceptibilityDisk

/-!
# Linearity of the ingoing solution space including its endpoint traces

The static-coordinate fields need not be regular at the horizon.
Linear combinations must act on the *regular advanced-time profiles*,
not on their formal horizon values in the singular gauge. The strong
logarithmic BF derivative trace is transported using the actual
exterior derivatives of the linear combination.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qWaveLin (c d : ℝ) (u v : ℝ→ℝ) (r : ℝ) := c*u r+d*v r
def QBFTrace.lin (c d : ℝ) (x y : QBFTrace) : QBFTrace := ⟨c*x.source+d*y.source,c*x.response+d*y.response⟩

variable {R μ s ω : ℝ} {D F U L M u v h k : ℝ→ℝ} {x y p q : QBFTrace}

lemma qWaveLin_deriv {r : ℝ} (c d : ℝ) (X : DifferentiableAt ℝ u r) (Y : DifferentiableAt ℝ v r) :
    deriv (qWaveLin c d u v) r=c*deriv u r+d*deriv v r :=
  ((X.hasDerivAt.const_mul c).fun_add (Y.hasDerivAt.const_mul d)).deriv

lemma qWaveLin_momentum {r : ℝ} (c d : ℝ) (X : DifferentiableAt ℝ u r) (Y : DifferentiableAt ℝ v r) :
    qBFRadialMomentum D F (qWaveLin c d u v) r=qWaveLin c d (qBFRadialMomentum D F u) (qBFRadialMomentum D F v) r := by
  unfold qBFRadialMomentum; rw [qWaveLin_deriv c d X Y]; unfold qWaveLin; ring

lemma QBFLoadedMode.linear2 (X : QBFLoadedMode R D F L u) (Y : QBFLoadedMode R D F M v) (c d : ℝ) :
    QBFLoadedMode R D F (qWaveLin c d L M) (qWaveLin c d u v) := by
  constructor
  · intro r p; exact ((X.scalar r p).const_mul c).fun_add ((Y.scalar r p).const_mul d)
  · intro r p
    exact (((X.equation r p).const_mul c).fun_add ((Y.equation r p).const_mul d)).congr_of_eventuallyEq
      (qSchwExterior_germ p (fun _ a=>qWaveLin_momentum c d (X.scalar _ a) (Y.scalar _ a)))

lemma qWaveLin_trace (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (U : ∀ r,R<r → DifferentiableAt ℝ u r) (V : ∀ r,R<r → DifferentiableAt ℝ v r) (c d : ℝ) :
    QBFScalarTraceAt μ (qWaveLin c d u v) (x.lin c d y) := by
  constructor
  · apply ((X.response.const_mul c).add (Y.response.const_mul d)).congr'; filter_upwards with r
    unfold QBFTrace.lin qBFScaledX qWaveLin; dsimp; ring
  · have B:=(X.slope.const_mul c).add (Y.slope.const_mul d)
    simp only [mul_zero,add_zero] at B
    apply B.congr'
    filter_upwards [eventually_gt_atTop R] with r p
    unfold QBFTrace.lin qBFScaledY; rw [qWaveLin_deriv c d (U r p) (V r p)]
    unfold qBFScaledX qWaveLin; dsimp; ring

lemma QSchwRegularRadial.linear2 (X : QSchwRegularRadial R u) (Y : QSchwRegularRadial R v) (c d : ℝ) :
    QSchwRegularRadial R (qWaveLin c d u v) := by
  obtain ⟨a,b,A,B⟩:=X.tip; obtain ⟨k,l,C,G⟩:=Y.tip
  refine ⟨fun r p=>((X.diff r p).const_mul c).fun_add ((Y.diff r p).const_mul d),c*a+d*k,c*b+d*l,(A.const_mul c).add (C.const_mul d),?_⟩
  apply ((B.const_mul c).add (G.const_mul d)).congr'
  filter_upwards [self_mem_nhdsWithin] with r p using (qWaveLin_deriv c d (X.diff r p) (Y.diff r p)).symm

lemma QArealWavePair.linear2 (X : QArealWavePair R s ω D F U u v) (Y : QArealWavePair R s ω D F U h k) (c d : ℝ) :
    QArealWavePair R s ω D F U (qWaveLin c d u h) (qWaveLin c d v k) := by
  have eqx:qArealLoadX D F U s ω (qWaveLin c d u h) (qWaveLin c d v k)=qWaveLin c d (qArealLoadX D F U s ω u v) (qArealLoadX D F U s ω h k) := by
    funext r; unfold qArealLoadX qWaveLin qKGSecondX; ring
  have eqy:qArealLoadY D F U s ω (qWaveLin c d u h) (qWaveLin c d v k)=qWaveLin c d (qArealLoadY D F U s ω u v) (qArealLoadY D F U s ω h k) := by
    funext r; unfold qArealLoadY qWaveLin qKGSecondY; ring
  constructor
  · rw [eqx]; exact X.x.linear2 Y.x c d
  · rw [eqy]; exact X.y.linear2 Y.y c d

lemma QArealWavePair.complex_scale (X : QArealWavePair R s ω D F U u v) (c d : ℝ) :
    QArealWavePair R s ω D F U (qWaveLin c (-d) u v) (qWaveLin d c u v) := by
  have eqx:qArealLoadX D F U s ω (qWaveLin c (-d) u v) (qWaveLin d c u v)=qWaveLin c (-d) (qArealLoadX D F U s ω u v) (qArealLoadY D F U s ω u v) := by
    funext r; unfold qArealLoadX qArealLoadY qWaveLin qKGSecondX qKGSecondY; ring
  have eqy:qArealLoadY D F U s ω (qWaveLin c (-d) u v) (qWaveLin d c u v)=qWaveLin d c (qArealLoadX D F U s ω u v) (qArealLoadY D F U s ω u v) := by
    funext r; unfold qArealLoadX qArealLoadY qWaveLin qKGSecondX qKGSecondY; ring
  constructor
  · rw [eqx]; exact X.x.linear2 X.y c (-d)
  · rw [eqy]; exact X.x.linear2 X.y d c

lemma QArealIngoingPair.linear2 {a b e f : ℝ} (X : QArealIngoingPair R s ω D F u v a b)
    (Y : QArealIngoingPair R s ω D F h k e f) (c d : ℝ) :
    QArealIngoingPair R s ω D F (qWaveLin c d u h) (qWaveLin c d v k) (c*a+d*e) (c*b+d*f) := by
  obtain ⟨h₁,k₁,A,B,C,G,I⟩:=X; obtain ⟨h₂,k₂,L,M,N,P,J⟩:=Y
  refine ⟨qWaveLin c d h₁ h₂,qWaveLin c d k₁ k₂,A.linear2 L c d,B.linear2 M c d,
    (C.const_mul c).add (N.const_mul d),(G.const_mul c).add (P.const_mul d),?_⟩
  intro r p
  obtain ⟨ur,vr⟩:=I r p; obtain ⟨hr,kr⟩:=J r p
  unfold qWaveLin qOptX qOptY qEFRotX qEFRotY at *
  rw [ur,vr,hr,kr]; constructor <;> ring

lemma QArealIngoingPair.complex_scale {a b : ℝ} (X : QArealIngoingPair R s ω D F u v a b) (c d : ℝ) :
    QArealIngoingPair R s ω D F (qWaveLin c (-d) u v) (qWaveLin d c u v) (c*a-d*b) (d*a+c*b) := by
  obtain ⟨h,k,A,B,C,G,I⟩:=X
  have H:= (C.const_mul c).sub (G.const_mul d)
  refine ⟨qWaveLin c (-d) h k,qWaveLin d c h k,A.linear2 B c (-d),A.linear2 B d c,?_,(C.const_mul d).add (G.const_mul c),?_⟩
  · apply H.congr'; filter_upwards with r; unfold qWaveLin; ring
  · intro r p; obtain ⟨ur,vr⟩:=I r p
    unfold qWaveLin qOptX qOptY qEFRotX qEFRotY at *
    rw [ur,vr]; constructor <;> ring

#print axioms QArealWavePair.complex_scale
#print axioms QArealIngoingPair.linear2
end
end AdS4CFT3.Scalar.Thermal

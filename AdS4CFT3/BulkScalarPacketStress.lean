import AdS4CFT3.BulkBallScalarHardyFalloff
import AdS4CFT3.BulkDiskScalarStress

/-!
# Three-dimensional coherent scalar Cauchy data on the disk modular wedge

In Poincaré AdS₄ write Φ=z^Δ u on t=0, with arbitrary smooth spatial
profile u and independently prescribed normalized time derivative.
The three spatial jets below are actual Fréchet derivatives. Contract
the canonical Klein–Gordon stress with the future unit normal and
the disk Killing boost, using Cartesian proper volume L³/z³.
No radial homogeneity, vanishing momentum or sign restriction on
the pointwise Klein–Gordon stress is imposed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket
open BulkBallGravity
open BulkDiskModular

abbrev Plane := ℝ×ℝ
abbrev Point := Plane×ℝ
def eX : Point := ((1,0),0)
def eY : Point := ((0,1),0)
def eZ : Point := ((0,0),1)

structure CauchyData where
  amp : Point→ℝ
  vel : Point→ℝ
  ampC : ContDiff ℝ 1 amp
  velC : Continuous vel

def CauchyData.direction (U : CauchyData) (v p : Point) := fderiv ℝ U.amp p v

theorem direction_cont (U : CauchyData) (v : Point) : Continuous (U.direction v) :=
  (U.ampC.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem vertical_jet (U : CauchyData) (q : Plane) (z : ℝ) :
    HasDerivAt (fun s=>U.amp (q,s)) (U.direction eZ (q,z)) z := by
  exact (U.ampC.differentiable one_ne_zero (q,z)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z q).prodMk (hasDerivAt_id' z))

theorem horizontal_x_jet (U : CauchyData) (q : Plane) (z : ℝ) :
    HasDerivAt (fun s=>U.amp ((s,q.2),z)) (U.direction eX (q,z)) q.1 := by
  exact (U.ampC.differentiable one_ne_zero (q,z)).hasFDerivAt.comp_hasDerivAt q.1
    (((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)).prodMk (hasDerivAt_const q.1 z))

theorem horizontal_y_jet (U : CauchyData) (q : Plane) (z : ℝ) :
    HasDerivAt (fun s=>U.amp ((q.1,s),z)) (U.direction eY (q,z)) q.2 := by
  exact (U.ampC.differentiable one_ne_zero (q,z)).hasFDerivAt.comp_hasDerivAt q.2
    (((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)).prodMk (hasDerivAt_const q.2 z))

def field (U : CauchyData) (d : ℝ) (q : Plane) (z : ℝ) := z^d*U.amp (q,z)
def depthSlope (U : CauchyData) (d : ℝ) (q : Plane) (z : ℝ) :=
  z^d*(d*U.amp (q,z)/z+U.direction eZ (q,z))
def fieldJet (U : CauchyData) (d : ℝ) (q : Plane) (z : ℝ) :=
  v4 (z^d*U.vel (q,z)) (z^d*U.direction eX (q,z)) (z^d*U.direction eY (q,z)) (depthSlope U d q z)

theorem actual_depth (U : CauchyData) (d : ℝ) (q : Plane) {z : ℝ} (Z : 0<z) :
    HasDerivAt (field U d q) (depthSlope U d q z) z := by
  apply ((Real.hasDerivAt_rpow_const (p:=d) (Or.inl Z.ne')).fun_mul (vertical_jet U q z)).congr_deriv
  rw [rpow_sub Z d 1,rpow_one]; unfold depthSlope; ring

theorem actual_transverse (U : CauchyData) (d : ℝ) (q : Plane) (z : ℝ) :
    HasDerivAt (fun s=>field U d (s,q.2) z) (fieldJet U d q z 1) q.1 ∧
    HasDerivAt (fun s=>field U d (q.1,s) z) (fieldJet U d q z 2) q.2 :=
  ⟨(horizontal_x_jet U q z).const_mul _,(horizontal_y_jet U q z).const_mul _⟩

def baseGap (a b R : ℝ) (q : Plane) := R^2-(q.1-a)^2-(q.2-b)^2
def capHeight (a b R : ℝ) (q : Plane) := sqrt (baseGap a b R q)
def horizontalTerms (U : CauchyData) (p : Point) :=
  (U.vel p)^2+(U.direction eX p)^2+(U.direction eY p)^2
def rawDensity (U : CauchyData) (d H : ℝ) (q : Plane) (z : ℝ) :=
  massEnergy d H z (field U d q z) (depthSlope U d q z)+
    (H^2-z^2)/z^2*(z^d)^2*horizontalTerms U (q,z)
def squareDensity (U : CauchyData) (d H : ℝ) (q : Plane) (z : ℝ) :=
  z^(2*d-2)*((H^2-z^2)*(horizontalTerms U (q,z)+(U.direction eZ (q,z))^2)+2*d*(U.amp (q,z))^2)

def actualCurrent (U : CauchyData) (L R d a b : ℝ) (q : Plane) (z : ℝ) :=
  let X:=v4 0 (q.1-a) (q.2-b) z
  L^3/z^3*scalarStress L (massSquared L d) (field U d q z) X (fieldJet U d q z)
    (futureNormal L z) (boost R X)

theorem true_stress (U : CauchyData) {L R z : ℝ} (lp : 0<L) (rp : 0<R) (Z : 0<z)
    (d a b : ℝ) (q : Plane) (inside : 0≤baseGap a b R q) :
    actualCurrent U L R d a b q z=π*L^2/(2*R)*rawDensity U d (capHeight a b R q) q z := by
  have gap : (capHeight a b R q)^2=baseGap a b R q := sq_sqrt inside
  simp [actualCurrent,scalarStress,pairing,dualNorm,metric,mink,massSquared,boost,radiusSq,futureNormal,
    v4,fieldJet,rawDensity,massEnergy,horizontalTerms,gap,baseGap]
  field_simp [lp.ne',rp.ne',Z.ne'] <;> ring

theorem power_weight {z : ℝ} (Z : 0<z) (d : ℝ) :
    z^(2*d-2)=(z^d)^2/z^2 := by
  rw [rpow_sub Z,show 2*d=d*2 by ring,rpow_mul Z.le,rpow_two,rpow_two]

theorem actual_square (U : CauchyData) (d H : ℝ) (q : Plane) {z : ℝ} (Z : 0<z) :
    positiveEnergy d H z (field U d q z) (depthSlope U d q z)+
      (H^2-z^2)/z^2*(z^d)^2*horizontalTerms U (q,z)=squareDensity U d H q z := by
  unfold positiveEnergy squareDensity field depthSlope
  rw [power_weight Z]; field_simp [Z.ne'] <;> ring

theorem compact_flux_deriv (U : CauchyData) (d H : ℝ) (q : Plane) {z : ℝ} (Z : 0<z) :
    HasDerivAt (hardyFlux d H (field U d q)) (rawDensity U d H q z-squareDensity U d H q z) z := by
  apply (actual_hardy_derivative Z (actual_depth U d q Z) d H).congr_deriv
  rw [←actual_square U d H q Z]; unfold rawDensity; ring

theorem positive_head (U : CauchyData) (d H : ℝ) (q : Plane) {z : ℝ} (Z : 0≤z) (cap : z≤H) :
    z^(2*d-2)*(2*d*(U.amp (q,z))^2)≤squareDensity U d H q z := by
  have B : 0≤H^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ Z cap 2)
  unfold squareDensity
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg Z _)
  have J : 0≤horizontalTerms U (q,z)+(U.direction eZ (q,z))^2 := by unfold horizontalTerms; positivity
  linarith only [mul_nonneg B J]

#print axioms true_stress
#print axioms compact_flux_deriv
end AdS4CFT3.ScalarPacket

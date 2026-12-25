import AdS4CFT3.BulkScalarPacketCoercivity
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Bilinear disk canonical energy of arbitrary scalar packets

The cross term is polarized only after verifying the actual spatial
Fréchet derivative of a superposition. Polarization commutes with both
Cartesian transverse integration and the moving radial integral.
The resulting Cauchy–Schwarz inequality includes the critical, no-log
branch with its boundary improvement. All equalities are local to the
chosen disk; unrelated exterior excitations do not create positive norm.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket

def CauchyData.mix (U V : CauchyData) (x y : ℝ) : CauchyData where
  amp:=x • U.amp+y • V.amp
  vel:=x • U.vel+y • V.vel
  ampC:=(U.ampC.const_smul x).add (V.ampC.const_smul y)
  velC:=(U.velC.const_smul x).add (V.velC.const_smul y)

theorem mix_amp (U V : CauchyData) (x y : ℝ) (p : Point) :
    (U.mix V x y).amp p=x*U.amp p+y*V.amp p := rfl

theorem mix_vel (U V : CauchyData) (x y : ℝ) (p : Point) :
    (U.mix V x y).vel p=x*U.vel p+y*V.vel p := rfl

theorem mix_direction (U V : CauchyData) (x y : ℝ) (p v : Point) :
    (U.mix V x y).direction v p=x*U.direction v p+y*V.direction v p := by
  change (fderiv ℝ (x • U.amp+y • V.amp) p) v=_
  have A:=(U.ampC.differentiable one_ne_zero p).const_smul x
  have B:=(V.ampC.differentiable one_ne_zero p).const_smul y
  rw [fderiv_add A B,fderiv_const_smul_field,fderiv_const_smul_field]; rfl

def crossDensity (U V : CauchyData) (d H : ℝ) (q : Plane) (z : ℝ) :=
  z^(2*d-2)*((H^2-z^2)*(U.vel (q,z)*V.vel (q,z)+
    U.direction eX (q,z)*V.direction eX (q,z)+U.direction eY (q,z)*V.direction eY (q,z)+
    U.direction eZ (q,z)*V.direction eZ (q,z))+2*d*(U.amp (q,z)*V.amp (q,z)))

def crossRay (U V : CauchyData) (d H : ℝ) (q : Plane) := ∫z in (0:ℝ)..H,crossDensity U V d H q z
def crossEnergy (U V : CauchyData) (L R d a b : ℝ) :=
  normalization L R*∫q in span a b R,crossRay U V d (capHeight a b R q) q

theorem density_polarized (U V : CauchyData) (d H x y : ℝ) (q : Plane) (z : ℝ) :
    squareDensity (U.mix V x y) d H q z=
      x^2*squareDensity U d H q z+(2*x*y)*crossDensity U V d H q z+y^2*squareDensity V d H q z := by
  simp only [squareDensity,horizontalTerms,crossDensity,mix_amp,mix_vel,mix_direction]; ring

theorem density_cross_as_squares (U V : CauchyData) (d H : ℝ) (q : Plane) (z : ℝ) :
    crossDensity U V d H q z=
      (squareDensity (U.mix V 1 1) d H q z-squareDensity U d H q z-squareDensity V d H q z)/2 := by
  rw [density_polarized]; ring

theorem cross_cont_comp {X : Type*} [TopologicalSpace X] (U V : CauchyData) {d : ℝ} (D : 1≤d)
    {h z : X→ℝ} {q : X→Plane} (H : Continuous h) (Q : Continuous q) (Z : Continuous z) :
    Continuous (fun p=>crossDensity U V d (h p) (q p) (z p)) := by
  simp_rw [density_cross_as_squares]
  exact (((square_cont_comp (U.mix V 1 1) D H Q Z).sub (square_cont_comp U D H Q Z)).sub
    (square_cont_comp V D H Q Z)).div_const _

theorem cross_ray_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (U V : CauchyData) {d : ℝ} (D : 1≤d) {h : X→ℝ} {q : X→Plane} (H : Continuous h) (Q : Continuous q) :
    Continuous (fun p=>crossRay U V d (h p) (q p)) := by
  let g:=fun (p:X) (z:ℝ)=>crossDensity U V d (h p) (q p) z
  have J : Continuous g.uncurry := cross_cont_comp U V D (H.comp continuous_fst) (Q.comp continuous_fst) continuous_snd
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) J H

theorem ray_polarized (U V : CauchyData) {d H : ℝ} (D : 1≤d) (Hp : 0≤H) (x y : ℝ) (q : Plane) :
    squareRay (U.mix V x y) d H 0 q=
      x^2*squareRay U d H 0 q+(2*x*y)*crossRay U V d H q+y^2*squareRay V d H 0 q := by
  have A : Continuous (squareDensity U d H q) := square_cont_comp U D continuous_const continuous_const continuous_id
  have B : Continuous (squareDensity V d H q) := square_cont_comp V D continuous_const continuous_const continuous_id
  have C : Continuous (crossDensity U V d H q) := cross_cont_comp U V D continuous_const continuous_const continuous_id
  unfold squareRay crossRay; rw [zero_bottom Hp]
  simp_rw [density_polarized]
  have AA : IntervalIntegrable (fun z=>x^2*squareDensity U d H q z) volume 0 H := (A.const_mul _).intervalIntegrable .. 
  have BB : IntervalIntegrable (fun z=>y^2*squareDensity V d H q z) volume 0 H := (B.const_mul _).intervalIntegrable .. 
  have CC : IntervalIntegrable (fun z=>2*x*y*crossDensity U V d H q z) volume 0 H := (C.const_mul _).intervalIntegrable ..
  have J:=intervalIntegral.integral_add (AA.add CC) BB
  have K:=intervalIntegral.integral_add AA CC
  try simp only [Pi.add_apply] at J
  rw [J,K]
  simp only [intervalIntegral.integral_const_mul]

theorem energy_polarized (U V : CauchyData) {d : ℝ} (D : 1≤d) (L R a b x y : ℝ) :
    squareEnergy (U.mix V x y) L R d a b=
      x^2*squareEnergy U L R d a b+(2*x*y)*crossEnergy U V L R d a b+y^2*squareEnergy V L R d a b := by
  let reg:=span a b R
  have h : IsCompact reg := isCompact_Icc
  have A:=ray_square_joint U D (height_cont a b R) (continuous_const (y:=(0:ℝ))) continuous_id
  have B:=ray_square_joint V D (height_cont a b R) (continuous_const (y:=(0:ℝ))) continuous_id
  have C:=cross_ray_cont U V D (height_cont a b R) continuous_id
  unfold squareEnergy crossEnergy
  simp_rw [fun q=>ray_polarized U V D (height_nonnegative a b R q) x y q]
  have AA : IntegrableOn (fun q=>x^2*squareRay U d (capHeight a b R q) 0 q) (span a b R) := (A.const_mul _).continuousOn.integrableOn_compact h
  have BB : IntegrableOn (fun q=>y^2*squareRay V d (capHeight a b R q) 0 q) (span a b R) := (B.const_mul _).continuousOn.integrableOn_compact h
  have CC : IntegrableOn (fun q=>2*x*y*crossRay U V d (capHeight a b R q) q) (span a b R) := (C.const_mul _).continuousOn.integrableOn_compact h
  have J:=integral_add (AA.add CC) BB
  have K:=integral_add AA CC
  try simp only [Pi.add_apply] at J
  rw [J,K]
  simp only [integral_const_mul]; ring

theorem cauchy_schwarz (U V : CauchyData) {d L R : ℝ} (D : 3/2≤d) (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    (crossEnergy U V L R d a b)^2≤squareEnergy U L R d a b*squareEnergy V L R d a b := by
  have H (t:ℝ) : 0≤squareEnergy V L R d a b*(t*t)+(2*crossEnergy U V L R d a b)*t+squareEnergy U L R d a b := by
    have J:=squareEnergy_nonnegative (U.mix V 1 t) lp rp D a b
    rw [energy_polarized U V (by linarith only [D])] at J
    linarith only [J]
  have T:=discrim_le_zero H
  unfold discrim at T; nlinarith only [T]

theorem symmetric_cross (U V : CauchyData) (d L R a b : ℝ) :
    crossEnergy U V L R d a b=crossEnergy V U L R d a b := by
  have H (H : ℝ) (q : Plane) (z : ℝ) : crossDensity U V d H q z=crossDensity V U d H q z := by
    unfold crossDensity; ring
  unfold crossEnergy crossRay; simp_rw [H]

theorem scale_energy (U : CauchyData) {d : ℝ} (D : 1≤d) (L R a b x : ℝ) :
    squareEnergy (U.mix U x 0) L R d a b=x^2*squareEnergy U L R d a b := by
  rw [energy_polarized U U D]; ring

theorem null_is_orthogonal (U V : CauchyData) {d L R : ℝ} (D : 3/2≤d) (lp : 0<L) (rp : 0<R) (a b : ℝ)
    (N : squareEnergy U L R d a b=0) : crossEnergy U V L R d a b=0 := by
  have H:=cauchy_schwarz U V D lp rp a b; rw [N,zero_mul] at H
  exact sq_eq_zero_iff.mp (le_antisymm H (sq_nonneg _))

#print axioms energy_polarized
#print axioms cauchy_schwarz
end AdS4CFT3.ScalarPacket

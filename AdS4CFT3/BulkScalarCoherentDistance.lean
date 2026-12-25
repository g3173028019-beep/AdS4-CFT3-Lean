import AdS4CFT3.BulkScalarCoherentFisher
import AdS4CFT3.BulkScalarCoherentUnitaryPair

/-!
# Relative entropy between two coherent bulk excitations

The fixed Gaussian covariance is implemented by a single faithful
reference spectrum at each cutoff. The projective Weyl composition law
is the only extra quantum input beyond the reference modular-generator
matching. Finite-dimensional Umegaki entropy then converges to the
canonical energy of the *difference* of Cauchy data. Symmetry and metric
triangle inequality hold on this coherent family, not for general
density matrices, and equality is precisely local wedge agreement.
-/
noncomputable section
open Real Set Filter Matrix
open scoped Topology
namespace AdS4CFT3.ScalarPacket
open WeylRelative

def delta (U V : CauchyData) := U.mix V 1 (-1)
def gap (U V : CauchyData) (L R d a b : ℝ) := squareEnergy (delta U V) L R d a b
def coherentDistance (U V : CauchyData) (L R d a b : ℝ) := sqrt (gap U V L R d a b)

structure PairCuts (U V : CauchyData) (L R d a b : ℝ) extends WeylCuts (delta U V) L R d a b where
  target : (ε:ℝ)→Matrix (Fin (dim ε)) (Fin (dim ε)) ℂ
  reference : (ε:ℝ)→Matrix (Fin (dim ε)) (Fin (dim ε)) ℂ
  left : ∀ε,(reference ε).conjTranspose*reference ε=1
  right : ∀ε,reference ε*(reference ε).conjTranspose=1
  phase : ℝ→ℂ
  phaseUnit : ∀ε,phase ε*star (phase ε)=1
  projective : ∀ε,(reference ε).conjTranspose*target ε=phase ε • displacement ε

def PairCuts.relative {U V : CauchyData} {L R d a b : ℝ} (F : PairCuts U V L R d a b) (ε:ℝ) :=
  compare (F.values ε) (F.target ε) (F.reference ε)

theorem pair_limit {U V : CauchyData} {d L R a b : ℝ} (F : PairCuts U V L R d a b)
    (lp : 0<L) (rp : 0<R) (D : 3/2≤d) :
    Tendsto F.relative (𝓝[>] 0) (𝓝 (gap U V L R d a b)) := by
  apply (true_relative_limit F.toWeylCuts lp rp D).congr; intro ε
  exact (phase_cancelled (F.values ε) (F.target ε) (F.reference ε) (F.displacement ε)
    (F.phase ε) (F.phaseUnit ε) (F.left ε) (F.right ε) (F.projective ε)).symm

theorem gap_vanishes_iff (U V : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) :
    gap U V L R d a b=0 ↔ ∀p∈openWedge a b R,U.amp p=V.amp p ∧ U.vel p=V.vel p := by
  rw [gap,faithful_iff _ lp rp D]
  constructor <;> intro h p hp <;> obtain ⟨A,B⟩:=h p hp
  · simp only [delta,mix_amp,mix_vel,one_mul,neg_one_mul] at A B
    exact ⟨by linarith only [A],by linarith only [B]⟩
  · simp [delta,mix_amp,mix_vel,A,B]

theorem gap_symmetric (U V : CauchyData) {d : ℝ} (D : 1≤d) (L R a b : ℝ) :
    gap U V L R d a b=gap V U L R d a b := by
  unfold gap delta
  rw [energy_polarized U V D,energy_polarized V U D,symmetric_cross U V]; ring

theorem data_ext {U V : CauchyData} (A : U.amp=V.amp) (B : U.vel=V.vel) : U=V := by
  cases U; cases V; cases A; cases B; rfl

theorem displacement_composition (U V W : CauchyData) :
    (delta U V).mix (delta V W) 1 1=delta U W := by
  apply data_ext <;> funext p
  · simp only [delta,mix_amp]; ring
  · simp only [delta,mix_vel]; ring

theorem distance_triangle (U V W : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2≤d) (a b : ℝ) :
    coherentDistance U W L R d a b≤coherentDistance U V L R d a b+coherentDistance V W L R d a b := by
  let A:=squareEnergy (delta U V) L R d a b
  let B:=squareEnergy (delta V W) L R d a b
  let X:=crossEnergy (delta U V) (delta V W) L R d a b
  have a0 : 0≤A := squareEnergy_nonnegative _ lp rp D a b
  have b0 : 0≤B := squareEnergy_nonnegative _ lp rp D a b
  have xx : X^2≤A*B := cauchy_schwarz _ _ D lp rp a b
  have xy : X≤sqrt A*sqrt B := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg A) (sqrt_nonneg B))
    rwa [mul_pow,sq_sqrt a0,sq_sqrt b0]
  have eq : gap U W L R d a b=A+2*X+B := by
    change squareEnergy (delta U W) L R d a b=_
    rw [←displacement_composition U V W,energy_polarized _ _ (by linarith only [D])]
    change 1^2*A+(2*1*1)*X+1^2*B=A+2*X+B
    ring
  change sqrt (gap U W L R d a b)≤sqrt A+sqrt B
  apply sqrt_le_iff.mpr ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _),?_⟩
  rw [eq,add_sq,sq_sqrt a0,sq_sqrt b0]; linarith only [xy]

#print axioms pair_limit
#print axioms distance_triangle
end AdS4CFT3.ScalarPacket

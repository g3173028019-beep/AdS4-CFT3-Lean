import AdS4CFT3.RPolarization
import AdS4CFT3.FreeFermion

/-! # Independent free-meson benchmark for the protected N=8 coefficients

We reuse MesonGaussian's explicit Gaussian integrals and trace tensors. A free
benchmark at c_T=16 and the large-N gravity output have equal coefficients per
unit stress charge; they are not claimed to be the same finite-N theory. -/
namespace AdS4CFT3.ProtectedMesonMatch
open ProtectedThreePoint RPolarization MesonGaussian Real MeasureTheory
noncomputable section

def free₂ (p : Pair) (A B : Neutral) : ℂ :=
  4*∫ z,meson u₀ A.val z*meson (pairData p) B.val z ∂samples (Fin 3×Fin 4)
def free₃ (p : Triangle) (A B C : Neutral) : ℂ :=
  8*∫ z,meson u₀ A.val z*meson (pairData p.toPair) B.val z*meson (triData p) C.val z
    ∂samples (Fin 3×Fin 4)

/-- A complex Hermitian matrix polarization yields a real trace pairing,
including when two different matrices do not commute. -/
theorem real₂ (A B : Neutral) : ((A.val*B.val).trace.re:ℂ)=(A.val*B.val).trace := by
  have hh := Matrix.trace_conjTranspose (A.val*B.val)
  rw [Matrix.conjTranspose_mul,A.herm.eq,B.herm.eq,Matrix.trace_mul_comm] at hh
  apply Complex.ext <;> simp
  have hi:=congrArg Complex.im hh
  simp [Complex.star_def] at hi
  linarith

theorem real₃ (A B C : Neutral) :
    (((A.val*B.val*C.val).trace+(A.val*C.val*B.val).trace).re:ℂ)=
      (A.val*B.val*C.val).trace+(A.val*C.val*B.val).trace := by
  have hh := Matrix.trace_conjTranspose (A.val*B.val*C.val)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,A.herm.eq,B.herm.eq,C.herm.eq,
    ←Matrix.mul_assoc,Matrix.trace_mul_cycle C.val B.val A.val] at hh
  have hi:=congrArg Complex.im hh
  simp [Complex.star_def] at hi
  apply Complex.ext <;>simp <;>linarith

/-- Identical CFT and gravity two-point tensors after dividing out the
appropriate charge, as a direct equality to a Gaussian expectation.
The free scalar meson has been multiplied by 2 per insertion (canonical source). -/
theorem matched₂ {L G : ℝ} (hG : G≠0) (p : Pair) (A B : Neutral) :
    (two L G canonicalC p.x p.y (neutral A) (neutral B):ℂ)=
    (STUContact.bootstrapCT L G/16:ℝ)*free₂ p A B := by
  rw [two_kernel hG canonicalC_ne p.apart,(canonical hG).1,free₂,separated_two p _ _ A.traceless]
  change (((STUContact.bootstrapCT L G/(128*π^2))*((embed A.val*embed B.val).trace)/dist p.x p.y^2:ℝ):ℂ)=_
  rw [pair]
  unfold green
  rw [←dist_eq_norm]
  push_cast
  rw [real₂]
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne',show (dist p.x p.y:ℂ)≠0 by exact_mod_cast (dist_pos.mpr p.apart).ne'] <;>ring

/-- On the full SU(4)-neutral 15, the normalized SO(8) supergravity cubic
equals the CFT three-meson expectation times c_T/16 at *every* separated
triangle, even for noncommuting polarizations. -/
theorem matched₃ {L G : ℝ} (hG : G≠0) (p : Triangle) (A B C : Neutral) :
    (three L G canonicalC p.x p.y p.z (neutral A) (neutral B) (neutral C):ℂ)=
    (STUContact.bootstrapCT L G/16:ℝ)*free₃ p A B C := by
  rw [three_kernel hG canonicalC_ne p.apart p.yz p.zx,(canonical hG).2,free₃,
    separated_three p _ _ _ A.traceless B.traceless C.traceless]
  change (((STUContact.bootstrapCT L G/(256*π^3))*orient (embed A.val) (embed B.val) (embed C.val)/StarTriangle.edges p.x p.y p.z:ℝ):ℂ)=_
  rw [cubic]
  unfold green StarTriangle.edges
  simp only [←dist_eq_norm]
  push_cast
  rw [real₃]
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne',show (dist p.x p.y:ℂ)≠0 by exact_mod_cast (dist_pos.mpr p.apart).ne',
    show (dist p.y p.z:ℂ)≠0 by exact_mod_cast (dist_pos.mpr p.yz).ne',
    show (dist p.z p.x:ℂ)≠0 by exact_mod_cast (dist_pos.mpr p.zx).ne'] <;>ring

/-- The denominator 16 in the comparison agrees with the independently
computed stress tensor of the eight real scalars and four Dirac fields. -/
theorem free_charge :
    8*FreeStress.scalarShear+4*FreeStress.diracShear =
      (3*(16:ℝ)/(32*π^2))*CFT.Spin.tensorTwo 3 FreeStress.point 0 1 0 1 := by
  rw [FreeStress.free_multiplet_shear];ring

#print axioms matched₃
end
end AdS4CFT3.ProtectedMesonMatch

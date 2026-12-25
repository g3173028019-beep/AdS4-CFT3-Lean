import AdS4CFT3.TwistedABJMContinuumSignedWallOrientation
import AdS4CFT3.TwistedABJMExactMagneticLattice
/-! # The original Ramond response has the negative split-source sign
In the conventional radial saddle variable v the localized
Ramond holonomy is −v. Thus the physical a,b and c,d flux
differences take the negative of the corresponding ordered
split chord moments. This fixes the sign of the continuum
coefficients before using the all-genus magnetic lattice. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.ContinuumSplits
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open Real Complex
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice

theorem chord_periodic_reverse (θ:ℝ):chord (2*π-θ)=chord θ:=by
  unfold chord
  rw [show Complex.I*((2*π-θ:ℝ):ℂ)=2*(π:ℂ)*Complex.I+(-(Complex.I*(θ:ℂ))) by push_cast;ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]
  have E:conj (Complex.I*(θ:ℂ))= -(Complex.I*(θ:ℂ)):=by simp [map_mul,neg_mul]
  rw [←E,Complex.exp_conj]
  calc
    _=‖conj (1-cexp (Complex.I*(θ:ℂ)))‖:=by simp [map_sub]
    _=_:=Complex.norm_conj _
  
theorem concrete_chiral_arguments {D:Charges}(S:D.sum=2*π)(v:ℝ):
    let q:=(D.a+D.b-D.c-D.d)/4-v
    lowLeft (αSplit D) q=2*π-(D.b-v) ∧
    lowRight (αSplit D) q=2*π-(D.a-v) ∧
    highLeft (βSplit D) q=D.c+v ∧ highRight (βSplit D) q=D.d+v:=by
  dsimp
  unfold lowLeft lowRight highLeft highRight αSplit βSplit sum at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem actual_split_log_orientation {D:Charges}(S:D.sum=2*π)(v:ℝ):
    let q:=(D.a+D.b-D.c-D.d)/4-v
    Real.log (chord (D.a-v))-Real.log (chord (D.b-v))= -(diagonalFirstSplit (αSplit D) q) ∧
    Real.log (chord (D.c+v))-Real.log (chord (D.d+v))= -(diagonalSecondSplit (βSplit D) q):=by
  dsimp
  have ⟨A,B,C,E⟩:=concrete_chiral_arguments S v
  unfold diagonalFirstSplit diagonalSecondSplit
  rw [A,B,chord_periodic_reverse,chord_periodic_reverse,C,E]
  constructor <;>ring

theorem physical_ramond_real_norm (θ:ℝ):
    ‖ramondWeight (θ:ℂ)‖=(chord θ)⁻¹:=by
  unfold ramondWeight chord
  rw [norm_div,Complex.norm_exp]
  have E:(Complex.I*(θ:ℂ)/2).re=0:=by simp [Complex.div_re,Complex.mul_re]
  rw [E,Real.exp_zero,one_div]

#print axioms actual_split_log_orientation
#print axioms physical_ramond_real_norm
end AdS4CFT3.Twisted.CyclicSector.ContinuumSplits


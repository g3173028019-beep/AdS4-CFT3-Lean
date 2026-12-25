import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! # Separating the two independent diagonal flavor-wall responses
For the actual four radial chiral phases of the physical branch,
the outgoing regular chord and incoming regular chord bound the
difference between each intradoublet diagonal logarithm and one
signed part of the exact diagonal force. This is the controlled
diagonal-wall input for the two separate magnetic split moments,
unlike the already proven total diagonal handle cancellation.
The off-diagonal annulus integral is a further, separate input. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open Real Finset Filter Complex

def chord (θ:ℝ):ℝ:=‖1-Complex.exp (Complex.I*(θ:ℂ))‖
theorem chord_formula {θ:ℝ}(h₀:0≤θ)(h₁:θ≤2*π):chord θ=2*Real.sin (θ/2):=by
  unfold chord
  rw [norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_of_nonneg]
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
theorem chord_positive {θ:ℝ}(h₀:0<θ)(h₁:θ<2*π):0<chord θ:=by
  rw [chord_formula h₀.le h₁.le];exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
theorem chord_continuous:Continuous chord:=by unfold chord;fun_prop

def lowLeft (α q:ℝ):ℝ:=3*π/2-q-α
def lowRight (α q:ℝ):ℝ:=3*π/2-q+α
def highLeft (β q:ℝ):ℝ:=π/2-q-β
def highRight (β q:ℝ):ℝ:=π/2-q+β
def lowClear (α q:ℝ):ℝ:=Real.cos α+Real.sin q
def highClear (β q:ℝ):ℝ:=Real.cos β-Real.sin q
def diagonalForce (α β q:ℝ):ℝ:=Real.log (lowClear α q/highClear β q)
def diagonalFirstSplit (α q:ℝ):ℝ:=Real.log (chord (lowLeft α q))-Real.log (chord (lowRight α q))
def diagonalSecondSplit (β q:ℝ):ℝ:=Real.log (chord (highRight β q))-Real.log (chord (highLeft β q))
def closedChamber (α β:ℝ):Set ℝ:=Set.Icc (α-π/2) (π/2-β)
def openChamber (α β:ℝ):Set ℝ:=Set.Ioo (α-π/2) (π/2-β)

theorem physical_four_chord_angles {α β q:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)
    (h:q∈openChamber α β):
    lowLeft α q∈Set.Ioo 0 (2*π) ∧ lowRight α q∈Set.Ioo 0 (2*π) ∧
      highLeft β q∈Set.Ioo 0 (2*π) ∧ highRight β q∈Set.Ioo 0 (2*π):=by
  have lo:=h.1;have hi:=h.2;unfold openChamber at h
  change α-π/2<q at lo;change q<π/2-β at hi
  unfold lowLeft lowRight highLeft highRight
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem nonsingular_two_chords_closed {α β q:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)
    (h:q∈closedChamber α β):
    lowLeft α q∈Set.Ioo 0 (2*π) ∧ highRight β q∈Set.Ioo 0 (2*π):=by
  have lo:=h.1;have hi:=h.2
  change α-π/2≤q at lo;change q≤π/2-β at hi
  unfold lowLeft highRight;exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem low_chord_pair_product {α β q:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)
    (h:q∈openChamber α β):
    chord (lowLeft α q)*chord (lowRight α q)=2*lowClear α q:=by
  obtain ⟨L,U,_,_⟩:=physical_four_chord_angles αp βp sum h
  rw [chord_formula L.1.le L.2.le,chord_formula U.1.le U.2.le]
  have e:=Real.cos_sub ((lowLeft α q)/2) ((lowRight α q)/2)
  have f:=Real.cos_add ((lowLeft α q)/2) ((lowRight α q)/2)
  rw [show lowLeft α q/2-lowRight α q/2= -α by unfold lowLeft lowRight;ring,
    Real.cos_neg] at e
  rw [show lowLeft α q/2+lowRight α q/2=3*π/2-q by unfold lowLeft lowRight;ring] at f
  rw [show 3*π/2-q=(π/2-q)+π by ring,Real.cos_add_pi,Real.cos_pi_div_two_sub] at f
  unfold lowClear;linear_combination -2*e+2*f

theorem high_chord_pair_product {α β q:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)
    (h:q∈openChamber α β):
    chord (highLeft β q)*chord (highRight β q)=2*highClear β q:=by
  obtain ⟨_,_,L,U⟩:=physical_four_chord_angles αp βp sum h
  rw [chord_formula L.1.le L.2.le,chord_formula U.1.le U.2.le]
  have e:=Real.cos_sub ((highLeft β q)/2) ((highRight β q)/2)
  have f:=Real.cos_add ((highLeft β q)/2) ((highRight β q)/2)
  rw [show highLeft β q/2-highRight β q/2= -β by unfold highLeft highRight;ring,
    Real.cos_neg] at e
  rw [show highLeft β q/2+highRight β q/2=π/2-q by unfold highLeft highRight;ring,Real.cos_pi_div_two_sub] at f
  unfold highClear;linear_combination -2*e+2*f

theorem positive_two_clearances {α β q:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)
    (h:q∈openChamber α β):0<lowClear α q ∧ 0<highClear β q:=by
  obtain ⟨A,B,C,D⟩:=physical_four_chord_angles αp βp sum h
  have L:=mul_pos (chord_positive A.1 A.2) (chord_positive B.1 B.2)
  have U:=mul_pos (chord_positive C.1 C.2) (chord_positive D.1 D.2)
  rw [low_chord_pair_product αp βp sum h] at L
  rw [high_chord_pair_product αp βp sum h] at U
  exact ⟨by linarith,by linarith⟩

theorem complement_log_signed_parts {a b:ℝ}(A:0<a)(B:0<b):
    -Real.log a-max (-Real.log (a/b)) 0= -Real.log (max a b) ∧
    -Real.log b-max (Real.log (a/b)) 0= -Real.log (max a b):=by
  rw [Real.log_div A.ne' B.ne']
  rcases le_total a b with h|h
  · have L:=Real.log_le_log A h
    rw [max_eq_right h,max_eq_left (by linarith : 0≤ -(Real.log a-Real.log b)),
      max_eq_right (by linarith : Real.log a-Real.log b≤0)]
    constructor <;>ring
  · have L:=Real.log_le_log B h
    rw [max_eq_left h,max_eq_right (by linarith : -(Real.log a-Real.log b)≤0),
      max_eq_left (by linarith : 0≤Real.log a-Real.log b)]
    constructor <;>ring

def firstBoundedResidual (α β q:ℝ):ℝ:=
  2*Real.log (chord (lowLeft α q))-Real.log (2*max (lowClear α q) (highClear β q))
def secondBoundedResidual (α β q:ℝ):ℝ:=
  2*Real.log (chord (highRight β q))-Real.log (2*max (lowClear α q) (highClear β q))

theorem exact_independent_wall_split {α β q:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)
    (h:q∈openChamber α β):
    diagonalFirstSplit α q-max (-(diagonalForce α β q)) 0=firstBoundedResidual α β q ∧
    diagonalSecondSplit β q-max (diagonalForce α β q) 0=secondBoundedResidual α β q:=by
  obtain ⟨A,B⟩:=positive_two_clearances αp βp sum h
  obtain ⟨L,U,C,D⟩:=physical_four_chord_angles αp βp sum h
  have eq₁:=congrArg Real.log (low_chord_pair_product αp βp sum h)
  have eq₂:=congrArg Real.log (high_chord_pair_product αp βp sum h)
  rw [Real.log_mul (chord_positive L.1 L.2).ne' (chord_positive U.1 U.2).ne',Real.log_mul (by norm_num) A.ne'] at eq₁
  rw [Real.log_mul (chord_positive C.1 C.2).ne' (chord_positive D.1 D.2).ne',Real.log_mul (by norm_num) B.ne'] at eq₂
  obtain ⟨lo,hi⟩:=complement_log_signed_parts A B
  unfold diagonalFirstSplit diagonalSecondSplit diagonalForce firstBoundedResidual secondBoundedResidual
  rw [Real.log_mul (by norm_num) (A.trans_le (le_max_left _ _)).ne']
  constructor
  · linarith only [eq₁,lo]
  · linarith only [eq₂,hi]

theorem total_clearance_positive {α β:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π):
    0<Real.cos α+Real.cos β:=by
  let q:ℝ:=((α-π/2)+(π/2-β))/2
  have h:q∈openChamber α β:=⟨by dsimp [q];linarith,by dsimp [q];linarith⟩
  obtain ⟨A,B⟩:=positive_two_clearances αp βp sum h
  unfold lowClear at A;unfold highClear at B;linarith

theorem max_clearance_positive {α β:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)(q:ℝ):
    0<max (lowClear α q) (highClear β q):=by
  have P:=total_clearance_positive αp βp sum
  have L:=le_max_left (lowClear α q) (highClear β q)
  have U:=le_max_right (lowClear α q) (highClear β q)
  unfold lowClear highClear at L U ⊢
  linarith

theorem two_residuals_continuous_on_closed_mass_window {α β:ℝ}
    (αp:0<α)(βp:0<β)(sum:α+β<π):
    ContinuousOn (firstBoundedResidual α β) (closedChamber α β) ∧
    ContinuousOn (secondBoundedResidual α β) (closedChamber α β):=by
  have L:Continuous (fun q=>chord (lowLeft α q)):=chord_continuous.comp (by unfold lowLeft;fun_prop)
  have U:Continuous (fun q=>chord (highRight β q)):=chord_continuous.comp (by unfold highRight;fun_prop)
  have B:Continuous (fun q=>2*max (lowClear α q) (highClear β q)):=by unfold lowClear highClear;fun_prop
  have NL(q:ℝ)(hq:q∈closedChamber α β):chord (lowLeft α q)≠0:=
    (chord_positive (nonsingular_two_chords_closed αp βp sum hq).1.1
      (nonsingular_two_chords_closed αp βp sum hq).1.2).ne'
  have NU(q:ℝ)(hq:q∈closedChamber α β):chord (highRight β q)≠0:=
    (chord_positive (nonsingular_two_chords_closed αp βp sum hq).2.1
      (nonsingular_two_chords_closed αp βp sum hq).2.2).ne'
  have NB(q:ℝ):2*max (lowClear α q) (highClear β q)≠0:=
    (mul_pos (by norm_num) (max_clearance_positive αp βp sum q)).ne'
  exact ⟨(continuousOn_const.mul (L.continuousOn.log NL)).sub (B.continuousOn.log (fun q _=>NB q)),
    (continuousOn_const.mul (U.continuousOn.log NU)).sub (B.continuousOn.log (fun q _=>NB q))⟩

theorem uniformly_bounded_independent_diagonal_walls {α β:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π):
    ∃K:ℝ,0≤K ∧ ∀q∈openChamber α β,
      |diagonalFirstSplit α q-max (-(diagonalForce α β q)) 0|≤K ∧
      |diagonalSecondSplit β q-max (diagonalForce α β q) 0|≤K:=by
  obtain ⟨L,U⟩:=two_residuals_continuous_on_closed_mass_window αp βp sum
  obtain ⟨K₁,H₁⟩:=isCompact_Icc.bddAbove_image L.abs
  obtain ⟨K₂,H₂⟩:=isCompact_Icc.bddAbove_image U.abs
  refine ⟨max 0 (max K₁ K₂),le_max_left _ _,?_⟩
  intro q h
  have hq:q∈closedChamber α β:=⟨h.1.le,h.2.le⟩
  obtain ⟨a,b⟩:=exact_independent_wall_split αp βp sum h
  rw [a,b]
  exact ⟨(H₁ (Set.mem_image_of_mem _ hq)).trans (le_max_left K₁ K₂ |>.trans (le_max_right 0 _)),
    (H₂ (Set.mem_image_of_mem _ hq)).trans (le_max_right K₁ K₂ |>.trans (le_max_right 0 _))⟩

#print axioms exact_independent_wall_split
#print axioms uniformly_bounded_independent_diagonal_walls
end AdS4CFT3.Twisted.CyclicSector.SplitDiagonal


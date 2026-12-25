import AdS4CFT3.D4FluxFourColorFlavorOrbit
import AdS4CFT3.D4FluxMonopoleOrbitOscillators

/-! # Where the known four-flux classical ansatz matches, and misses, the index

For ordered positive fluxes (s+2d+h,s) and (s+d+h,s+d), evaluate
the dynamical R-current, spin, and collective symplectic scale on the
same axial configurations. The fourth tile occupation z costs h z
in spin; in the minimal branch z=0 the classical SU(2) orbit gives
the highest-spin summand of the true index, not every state. We
compute the missing irreducible characters and the exact unrefined
deficit k²s(s+h). This identifies a real limitation of the diagonal
gauge saddle noted in arXiv:1007.4560, not a counterexample to ABJM. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorDictionary
open MeasureTheory Set Complex
open D4FluxFourColorAxialCurrents (C Tile)
open D4FluxFourColorGaussOccupations (Profile MatrixProfile System flux occ noether current)
open D4FluxFourColorAngularBoundary (J North curl general_spin)
open D4FluxFourColorFlavorOrbit (scale flux_difference)
open D4FluxRankTwoGroundTransport (ground2)
open D4FluxRankTwoGroundCharacter (chi ground dimension denominator numerator)
open D4FluxCoincidentFlavorWeights (ordered)
structure Chamber (L R:Profile) (s d h:ℝ):Prop where
  leftHigh:flux L 0=s+2*d+h
  leftLow:flux L 1=s
  rightHigh:flux R 0=s+d+h
  rightLow:flux R 1=s+d
theorem axes {L R:Profile} {T:MatrixProfile} (S:System L R T) (m:Tile ℝ) (N:North L R m)
    (k:ℝ) {s d h:ℝ} (B:Chamber L R s d h) (wind:curl m=h):
    let z:=occ k T 1 0
    noether k T=k*(2*s+2*d+h)/2 ∧ J k L R m T=k*d*(s+d+h)+h*z ∧
    scale k T=k*(2*s+h)-4*z := by
  dsimp only
  rw [D4FluxFourColorGaussOccupations.charge S,general_spin S m N,flux_difference S,B.leftHigh,
    B.leftLow,B.rightHigh,B.rightLow,wind];constructor
  · ring
  · constructor <;>ring
theorem grading {L R:Profile} {T:MatrixProfile} (S:System L R T) (m:Tile ℝ) (N:North L R m)
    (k s d h:ℕ) (B:Chamber L R s d h) (wind:curl m=h):
    4*d+2*(noether k T+2*J k L R m T)=(ground2 k s d h:ℝ)+4*h*occ k T 1 0 := by
  obtain ⟨a,b,_⟩:=axes S m N k B wind
  rw [a,b];unfold ground2;push_cast;ring
theorem zero_iff_lowest {L R:Profile} {T:MatrixProfile} (S:System L R T) (m:Tile ℝ) (N:North L R m)
    (k:ℝ) {s d h:ℝ} (B:Chamber L R s d h) (wind:curl m=h) (nonnegative:0≤occ k T 1 0)
    (split:0<h):
    k*d*(s+d+h)≤J k L R m T ∧ (J k L R m T=k*d*(s+d+h) ↔ occ k T 1 0=0) := by
  obtain ⟨_,b,_⟩:=axes S m N k B wind
  rw [b];constructor
  · linarith [mul_nonneg split.le nonnegative]
  · constructor
    · intro e;exact (mul_eq_zero.mp (show h*occ k T 1 0=0 by linarith)).resolve_left split.ne'
    · rintro e;rw [e,mul_zero,add_zero]
theorem noFourth {L R:Profile} {T:MatrixProfile} (S:System L R T) {k:ℝ} (K:0<k)
    (negative:∀x∈D4FluxNonuniformMonopoleCharges.interval,T 1 0 x≤0):
    occ k T 1 0=0 ↔ ∀x∈D4FluxNonuniformMonopoleCharges.interval,T 1 0 x=0 := by
  constructor
  · intro e x px;by_contra ne
    have gt:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g:=fun _:ℝ=>0) (show (-1:ℝ)<1 by norm_num) (S.cT 1 0) continuousOn_const
      (fun u hu=>negative u ⟨hu.1.le,hu.2⟩) ⟨x,px,lt_of_le_of_ne (negative x px) ne⟩
    simp only [intervalIntegral.integral_zero] at gt
    exfalso;exact (mul_ne_zero (neg_ne_zero.mpr K.ne') gt.ne) e
  · intro z;unfold occ
    have c:(∫x in (-1:ℝ)..1,T 1 0 x)=0:=by
      rw [←intervalIntegral.integral_zero (a:=(-1:ℝ)) (b:=1) (μ:=volume) (E:=ℝ)]
      apply intervalIntegral.integral_congr;intro x hx;apply z x
      simpa [D4FluxNonuniformMonopoleCharges.interval,Set.uIcc_of_le (show (-1:ℝ)≤1 by norm_num)] using hx
    rw [c,mul_zero]
theorem other_spins {k s d h:ℕ} (K:0<k) (D:0<d) {r:ℂ} (nz:r≠0):
    denominator k s d h r-numerator k s d h r=chi (k*(2*s+h)) r+
      ∑j∈Finset.range (k*s),chi (k*(2*s+h)-2*(j+1)) r := by
  have le:k*s≤k*(s+h):=Nat.mul_le_mul_left k (by omega)
  rw [ground K D nz,mul_comm,ordered _ _ le nz,Finset.sum_range_succ']
  rw [show k*(s+h)+k*s=k*(2*s+h) by ring];simp;ring
theorem deficit {k s d h:ℕ} (K:0<k) (D:0<d):
    denominator k s d h 1-numerator k s d h 1-chi (k*(2*s+h)) 1=(k^2*s*(s+h):ℕ) := by
  rw [ground K D one_ne_zero];simp only [dimension];push_cast;ring
theorem proper {k s d h:ℕ} (K:0<k) (S:0<s) (D:0<d):
    denominator k s d h 1-numerator k s d h 1≠chi (k*(2*s+h)) 1 := by
  intro eq
  have E:=deficit (s:=s) (h:=h) K D;rw [eq,sub_self] at E
  have n:0<k^2*s*(s+h):=by positivity
  exact (Nat.cast_ne_zero.mpr n.ne' : ((k^2*s*(s+h):ℕ):ℂ)≠0) E.symm
end AdS4CFT3.D4FluxFourColorDictionary
#print axioms AdS4CFT3.D4FluxFourColorDictionary.grading
#print axioms AdS4CFT3.D4FluxFourColorDictionary.deficit

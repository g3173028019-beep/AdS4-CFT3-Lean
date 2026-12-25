import AdS4CFT3.M2AllRankExtremalSourceWard
import AdS4CFT3.ProtectedWard
/-! # All-rank k=1 stress-multiplet OPE in genuine grouped matrix traces
The supersymmetric topological Ward/crossing convention is exactly the
one already named Protected.Bridge, not an extra axiom. Given this
standard QFT input the three squared OPE coefficients are recovered
from two independently colored, unintegrated-localization operators
G=⟨Tr X² Tr Y²⟩ and A=⟨(Tr X²)^2(Tr Y²)^2⟩. The bulk formula applies at
undeformed FI and positive rank, unlike the raw mass/FI identities. -/
noncomputable section
open scoped Classical ContDiff
namespace AdS4CFT3.M2AllRankOrdered
open MassGas Oscillatory Protected Real

theorem normalized_mass_operator_jet (N:ℕ):
    iteratedDeriv 2 (normPartition 1 N) 0= -(π^2/2)*microscopicTwo N ∧
    iteratedDeriv 4 (normPartition 1 N) 0= (π^4/8)*(3*microscopicFour N-4*microscopicTwo N):=by
  have smooth:ContDiff ℝ ∞ (partition 1 N):=by
    rw [physical_mass_pullback];exact (original_partition_is_smooth (N:=N) 0).comp (contDiff_const.mul contDiff_id)
  have proj (d:ℕ):iteratedDeriv d (normPartition 1 N) 0=
      (iteratedDeriv d (partition 1 N) 0).re/(partition 1 N 0).re:=by
    rw [show normPartition 1 N=(fun m=>(partition 1 N m).re/(partition 1 N 0).re) from rfl,
      iteratedDeriv_div_const,MassGas.it_re d (smooth.of_le (by exact_mod_cast (le_top:(d:WithTop ℕ)≤⊤)))]
  constructor
  · rw [proj,physical_mass_susceptibility,measured_two_real,Complex.real_smul,Complex.ofReal_mul_re]
    ring
  · rw [proj,calibrated_physical_quartic,measured_two_real,measured_four_real,
      show (π:ℂ)^4/8=((π^4/8:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_mul_re]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofNat_re,Complex.ofNat_im,zero_mul,sub_zero]
    ring

theorem microscopic_susceptibility_pos {N:ℕ}(hn:0<N):0<microscopicTwo N:=by
  have e:=(normalized_mass_operator_jet N).1
  rw [second_moment (by decide:0<1)] at e
  have hp:=second_positive (k:=1) (by decide) hn
  by_contra bad
  have nonpos:microscopicTwo N≤0:=le_of_not_gt bad
  have ne:0≤ -(π^2/2)*microscopicTwo N:=mul_nonneg_of_nonpos_of_nonpos (by positivity) nonpos
  linarith

theorem complete_grouped_OPE {N:ℕ}(hn:0<N)(s b c:ℝ):
    Bridge (normPartition 1 N) s b c ↔
      s=8/microscopicTwo N ∧ b=(8/3)*microscopicFour N/(microscopicTwo N)^2 ∧
      c=(40/3)*microscopicFour N/(microscopicTwo N)^2-32/microscopicTwo N-16:=by
  have g:microscopicTwo N≠0:=(microscopic_susceptibility_pos hn).ne'
  obtain ⟨h2,h4⟩:=normalized_mass_operator_jet N
  have nz: -(π^2/2)*microscopicTwo N≠0:=mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ pi_pos.ne') (by norm_num))) g
  rw [reconstruct h2 h4 nz]
  have es: -4*(π^2/(-(π^2/2)*microscopicTwo N))=8/microscopicTwo N:=by field_simp [g,pi_pos.ne'];ring
  have eb:(16/9)*(-(π^2/(-(π^2/2)*microscopicTwo N))+(π^4/8)*(3*microscopicFour N-4*microscopicTwo N)/(-(π^2/2)*microscopicTwo N)^2)=
      (8/3)*microscopicFour N/(microscopicTwo N)^2:=by field_simp [g,pi_pos.ne'];ring
  have ec:16*(-1+4/9*(π^2/(-(π^2/2)*microscopicTwo N))+5/9*((π^4/8)*(3*microscopicFour N-4*microscopicTwo N)/(-(π^2/2)*microscopicTwo N)^2))=
      (40/3)*microscopicFour N/(microscopicTwo N)^2-32/microscopicTwo N-16:=by field_simp [g,pi_pos.ne'];ring
  rw [es,eb,ec]

#print axioms normalized_mass_operator_jet
#print axioms complete_grouped_OPE
end AdS4CFT3.M2AllRankOrdered

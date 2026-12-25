import AdS4CFT3.M2AllRankTwoMassMirrorFourier
import AdS4CFT3.M2AllRankMassHessianWard
/-! # Finite-N mirror symmetry of the exact mass/FI Cauchy determinant
x=(2π)q in the Fourier transform. The character is d=−2πζ and the
angular displacement is t=2b, so the genuine N-body determinant obeys
Ẑ_N(ζ,b)=Ẑ_N(−b/π,−πζ). This fixes the mass conversion without
matching a susceptibility by hand. In particular b=−π m/2 at ζ=0
gives the original one-mass ABJM partition with its archived absolute
normalization. This statement holds for real sources and all ranks. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open Finset Matrix Oscillatory QuantumGas MassGas MassGas.Mirror MassGas.TwoSource Real MeasureTheory
variable {N:ℕ}

theorem matrix_legs_squared (x:Vec N):
    (legs x).det^2=∏i:Fin N,weight 1 (x i):=by
  rw [legs,Matrix.det_diagonal,←Finset.prod_pow]
  exact prod_congr rfl (fun i _=>Real.sq_sqrt (weight_pos (by decide:0<1) _).le)

theorem actual_fourier_legs (q:Vec N):
    dualSingle q=(((4*π)^N*(legs ((2*π) • q)).det^2:ℝ):ℂ):=by
  rw [matrix_legs_squared]
  have h(i:Fin N):fourierWeight (q i)=(4*π)*weight 1 (((2*π) • q) i):=by
    simp only [fourierWeight,weight,Pi.smul_apply,smul_eq_mul,Nat.cast_one,mul_one];field_simp
  simp only [dualSingle,h,←Complex.ofReal_prod,Finset.prod_mul_distrib,Finset.prod_const,
    card_univ,Fintype.card_fin,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]

theorem shifted_original_fourier_density (b:ℝ)(q:Vec N):
    dualSingle q*(hyperRatio (move (2*b) (nodes (csLevel 1) q)).1 (nodes (csLevel 1) q).2:ℂ)=
      (2*(π:ℂ))^N*(shiftedMinor b ((2*π) • q):ℂ):=by
  let x:Vec N:=(2*π) • q
  have e:(nodes (csLevel 1) q).1=x:=by
    funext i;unfold nodes csLevel x;simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_one];field_simp [Real.pi_pos.ne'];ring
  have ee:(nodes (csLevel 1) q).2=x:=e
  rw [actual_fourier_legs,shifted_det_factor]
  change (((4*π)^N*(legs x).det^2:ℝ):ℂ)*(hyperRatio (fun i=>(nodes (csLevel 1) q).1 i+2*b) (nodes (csLevel 1) q).2:ℂ)=_
  rw [e,ee];change _=(2*(π:ℂ))^N*((2^N*(legs x).det*hyperRatio (fun i=>x i+2*b) x*(legs x).det:ℝ):ℂ)
  push_cast
  have powc:(4*(π:ℂ))^N=(2*(π:ℂ))^N*2^N:=by rw [←mul_pow];congr 1;ring
  rw [powc];ring

theorem absolutely_normalized_alt (ζ b:ℝ):
    shiftedPartition N ζ b=(N.factorial:ℂ)⁻¹*alt N (csLevel 1) (-2*π*ζ) (2*b):=by
  let F(x:Vec N):ℂ:=twist (-ζ) x*(shiftedMinor b x:ℂ)
  have phase(q:Vec N):twist (-2*π*ζ) q=twist (-ζ) ((2*π) • q):=by
    have h:=twist_rescale (-2*π*ζ) q
    rw [show -2*π*ζ/(2*π)= -ζ by field_simp [Real.pi_pos.ne'] <;>ring] at h
    exact h.symm
  have eq(q:Vec N):twist (-2*π*ζ) q*(dualSingle q*(hyperRatio (move (2*b) (nodes (csLevel 1) q)).1 (nodes (csLevel 1) q).2:ℂ))=
      (2*(π:ℂ))^N*F ((2*π) • q):=by rw [phase,shifted_original_fourier_density];unfold F;ring
  rw [actual_displaced_density];simp_rw [eq];rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume F _ (hR:=by positivity),Module.finrank_pi,Fintype.card_fin,Complex.real_smul]
  unfold shiftedPartition;change (N.factorial:ℂ)⁻¹*(∫x:Vec N,F x)=_
  push_cast;field_simp [Real.pi_pos.ne']

theorem actual_two_source_mirror (N:ℕ)(ζ b:ℝ):
    shiftedPartition N ζ b=shiftedPartition N (-b/π) (-π*ζ):=by
  rw [absolutely_normalized_alt,absolutely_normalized_alt,full_signed_exchange,
    show -2*π*(-b/π)=2*b by field_simp [Real.pi_pos.ne'] <;>ring,
    show 2*(-π*ζ)= -2*π*ζ by ring]

theorem original_mass_calibration (N:ℕ)(m:ℝ):
    shiftedPartition N 0 (-π*m/2)=partition 1 N m:=by
  rw [actual_two_source_mirror]
  rw [show -(-π*m/2)/π=m/2 by field_simp [Real.pi_pos.ne'] <;>ring,mul_zero,recover_FI_partition]
  congr 1;ring

theorem original_Abel_mass_limit (N:ℕ)(m:ℝ):Filter.Tendsto (abel 1 N (-π*m))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (shiftedPartition N 0 (-π*m/2))):=by
  rw [original_mass_calibration];exact original_characteristic (by decide:0<1) N m

#print axioms actual_two_source_mirror
#print axioms original_Abel_mass_limit
end AdS4CFT3.M2AllRankOrdered

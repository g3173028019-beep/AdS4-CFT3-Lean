import Mathlib.Tactic
/-!
# Telescoping certificate for the physical finite KK supermultiplet sum

The spin sum left after the radial Gauss integral is sign-indefinite.
We give its adjacent-pole ratio and an explicit antidifference.
Here a=s+1 is positive, N≤M are the physical upper vertex degrees.
The Kronecker cutoff at z=N matters: a factorial of a negative
integer must not be interpreted by truncated subtraction there.
-/
namespace AdS4CFT3.MellinBPSFlatSpinTelescoper
open Finset
noncomputable section

def F (j:ℕ):ℚ:=j.factorial
theorem Fpos (j):0<F j:=by unfold F;positivity
theorem up (j:ℕ):F (j+1)=((j:ℚ)+1)*F j:=by unfold F;rw [Nat.factorial_succ];push_cast;ring
theorem down {N z:ℕ} (hz:z<N):F (N-z)=((N:ℚ)-z)*F (N-(z+1)):=by
  have X:N-z=(N-(z+1))+1:=by omega
  conv_lhs=>rw [X,up]
  rw [Nat.cast_sub (by omega)];push_cast;ring

/-- Remove the linear spectral multiplicity from the signed factorial weight. -/
def q (s N M z:ℕ):ℚ:=(-1:ℚ)^z*F (s+z)/
  (F z*F (N-z)*F (M-z)*F (s+1+N+z)*F (s+1+M+z))
def W (s N M z:ℕ):ℚ:=((s:ℚ)+1+2*z)*q s N M z

theorem adjacent (s N M z:ℕ) (nz:z<N) (mz:z<M):
    (((z:ℚ)+1)*((s:ℚ)+1+N+z+1)*((s:ℚ)+1+M+z+1))*q s N M (z+1)=
      -(((s:ℚ)+1+z)*((N:ℚ)-z)*((M:ℚ)-z))*q s N M z:=by
  unfold q
  rw [down nz,down mz,pow_succ,show s+(z+1)=s+z+1 by omega,up (s+z),up z,
    show s+1+N+(z+1)=s+1+N+z+1 by omega,show s+1+M+(z+1)=s+1+M+z+1 by omega,
    up (s+1+N+z),up (s+1+M+z)]
  simp only [Nat.cast_add,Nat.cast_one]
  have HN:(N:ℚ)-z≠0:=sub_ne_zero.mpr (by exact_mod_cast nz.ne')
  have HM:(M:ℚ)-z≠0:=sub_ne_zero.mpr (by exact_mod_cast mz.ne')
  have A:0<(s:ℚ)+1+N+z+1:=by positivity
  have B:0<(s:ℚ)+1+M+z+1:=by positivity
  have Z:0<(z:ℚ)+1:=by positivity
  field_simp [HN,HM,A.ne',B.ne',Z.ne',(Fpos _).ne'] <;> ring

def flux (s N M z:ℕ):ℚ:=
  if z≤N then ((z:ℚ)*(s+1+N+z)*(s+1+M+z))*q s N M z else 0

/-- The equality is valid even at the last contributing multiplet. -/
theorem certificate (s N M z:ℕ) (nm:N≤M) (zn:z≤N):
    ((N:ℚ)*M+z*((s:ℚ)+1+z))*W s N M z=flux s N M z-flux s N M (z+1):=by
  unfold W flux
  rw [if_pos zn]
  by_cases H:z=N
  · subst N;rw [if_neg (by omega),sub_zero];ring
  · rw [if_pos (by omega)];simp only [Nat.cast_add,Nat.cast_one]
    linear_combination (norm:=ring) adjacent s N M z (by omega) (by omega)

theorem cancellation (s N M:ℕ) (nm:N≤M):
    ∑z∈range (N+1),((N:ℚ)*M+z*((s:ℚ)+1+z))*W s N M z=0:=by
  rw [sum_congr rfl (fun z hz=>certificate s N M z nm (by have:=mem_range.mp hz;omega)),
    Finset.sum_range_sub']
  simp [flux]

def mass (s N M:ℕ):ℚ:=∑z∈range (N+1),W s N M z

theorem casimir (s N M:ℕ) (nm:N≤M):
    ∑z∈range (N+1),((z:ℚ)*(s+1+z))*W s N M z= -((N:ℚ)*M)*mass s N M:=by
  have H:=cancellation s N M nm
  simp only [add_mul,sum_add_distrib,←mul_sum] at H
  unfold mass
  linear_combination H

#print axioms certificate
#print axioms casimir
end
end AdS4CFT3.MellinBPSFlatSpinTelescoper

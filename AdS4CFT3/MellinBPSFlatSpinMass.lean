import AdS4CFT3.MellinBPSFlatSpinTelescoper
/-!
# Evaluate both spectral moments entering the actual tree kinematics

Lowering the degree of one vertex inserts (N−z)(a+N+z).
The proved vanishing of the signed Casimir combination closes
a nonsingular recurrence in N, including the diagonal case N=M.
Only the two moments that occur in the quadratic numerator are
asserted. A signed spectral sum is not a probability distribution.
-/
namespace AdS4CFT3.MellinBPSFlatSpinMass
open Finset
open MellinBPSFlatSpinTelescoper (F Fpos up down q W mass cancellation casimir)
noncomputable section

theorem lower (s N M z:ℕ) (zn:z≤N):
    (((N:ℚ)+1-z)*((s:ℚ)+1+(N+1)+z))*W s (N+1) M z=W s N M z:=by
  unfold W q
  rw [down (by omega:z<N+1),show N+1-(z+1)=N-z by omega,
    show s+1+(N+1)+z=(s+1+N+z)+1 by omega,up]
  simp only [Nat.cast_add,Nat.cast_one]
  have H:0<(N:ℚ)+1-z:=by
    have h:(z:ℚ)≤N:=by exact_mod_cast zn
    linarith
  have K:0<(s:ℚ)+1+N+z+1:=by positivity
  rw [show (s:ℚ)+1+(N+1)+z=s+1+N+z+1 by ring]
  field_simp [H.ne',K.ne',(Fpos _).ne'] <;> ring

theorem lower_sum (s N M:ℕ):
    ∑z∈range (N+1+1),(((N:ℚ)+1-z)*((s:ℚ)+1+(N+1)+z))*W s (N+1) M z=mass s N M:=by
  rw [sum_range_succ]
  simp only [Nat.cast_add,Nat.cast_one,sub_self,zero_mul,add_zero]
  unfold mass;apply sum_congr rfl;intro z hz;exact lower _ _ _ _ (by have:=mem_range.mp hz;omega)

theorem recurrence (s N M:ℕ) (nm:N+1≤M):
    ((N:ℚ)+1)*((s:ℚ)+1+(N+1)+M)*mass s (N+1) M=mass s N M:=by
  have H:=lower_sum s N M
  have Z:=cancellation s (N+1) M nm
  rw [←H];unfold mass;rw [mul_sum]
  calc
    _=(∑z∈range (N+1+1),(((N:ℚ)+1-z)*((s:ℚ)+1+(N+1)+z))*W s (N+1) M z)+
      ∑z∈range (N+1+1),(((N+1:ℕ):ℚ)*M+z*((s:ℚ)+1+z))*W s (N+1) M z:=by
        rw [←sum_add_distrib];apply sum_congr rfl;intro z hz;push_cast;ring
    _=_:=by rw [Z,add_zero]

theorem closed (s N M:ℕ) (nm:N≤M):
    mass s N M=1/(F N*F M*F (s+1+N+M)):=by
  induction N with
  | zero=>
    simp only [mass,zero_add,range_one,sum_singleton,W,q,Nat.sub_zero,Nat.add_zero,Nat.cast_zero,
      mul_zero,add_zero,pow_zero,one_mul,show F 0=1 by rfl]
    rw [up s]
    have S:0<(s:ℚ)+1:=by positivity
    field_simp [S.ne',(Fpos _).ne'] <;> ring
  | succ n ih=>
    have H:=recurrence s n M nm;rw [ih (by omega)] at H
    have K:((n:ℚ)+1)*((s:ℚ)+1+(n+1)+M)≠0:=by positivity
    apply mul_left_cancel₀ K
    rw [H,up n,show s+1+(n+1)+M=(s+1+n+M)+1 by omega,up]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show (s:ℚ)+1+(n+1)+M=s+1+n+M+1 by ring]
    field_simp [(Fpos _).ne',show (n:ℚ)+1≠0 by positivity,
      show (s:ℚ)+1+n+M+1≠0 by positivity] <;> ring

theorem first (s N M:ℕ) (nm:N≤M):
    (∑z∈range (N+1),(z:ℚ)*(s+1+z)*W s N M z)= -((N:ℚ)*M)/(F N*F M*F (s+1+N+M)):=by
  rw [casimir s N M nm,closed s N M nm];ring

#print axioms closed
#print axioms first
end
end AdS4CFT3.MellinBPSFlatSpinMass

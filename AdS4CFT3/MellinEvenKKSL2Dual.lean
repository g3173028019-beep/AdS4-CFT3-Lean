import AdS4CFT3.MellinEvenKKOrthogonal
/-! # Exact collinear diagonalization before superdescendant subtraction

For twist τ=2b+2 and spin L, the normalized leading block has Taylor
series x^L ₂F₁(b+L+1,b+L+1;2b+2L+2;−x) in x=V−1 (even L).
The actual finite anti-shadow functional is its exact Kronecker dual.
No diagonality or spin cutoff is assumed in the OPE comparison. -/
namespace AdS4CFT3.MellinEvenKKSL2Dual
open Finset Polynomial MellinProjection MellinEvenKKOrthogonal
noncomputable section
def lead (a i:ℕ):ℚ:=(-1:ℚ)^i*F (a+i)^2*F (2*a+1)/(F a^2*F (2*a+1+i)*F i)
def jet (b L i:ℕ):ℚ:=if L ≤ i then lead (b+L) (i-L) else 0
def dual (b m L:ℕ):ℚ:=∑i∈range (m+1),anti (b+m) (m-i)*jet b L i
def fac (a N:ℕ):ℚ:=F (a+N)^2*F (2*a+1)/(F (2*(a+N))*F a^2*F N)
theorem term (a N i:ℕ)(hN:0<N)(hi:i≤N):
    anti (a+N) (N-i)*lead a i=fac a N*((-1:ℚ)^i*(N.choose i:ℚ)*(RP (2*a+1) (N-1)).eval (i:ℚ)):=by
  rw [anti,chooseQ (show N-i≤a+N by omega),chooseQ (show N-i≤2*(a+N) by omega),chooseQ hi,eval_RP,
    show a+N-(N-i)=a+i by omega,show 2*(a+N)-(N-i)=2*a+N+i by omega,
    show 2*a+1+i+(N-1)=2*a+N+i by omega]
  unfold lead fac;field_simp [nz] <;>ring
theorem shifted (b L N:ℕ):dual b (L+N) L=∑i∈range (N+1),anti (b+L+N) (N-i)*lead (b+L) i:=by
  unfold dual;rw [show L+N+1=L+(N+1) by omega,sum_range_add]
  have low:∑i∈range L,anti (b+(L+N)) (L+N-i)*jet b L i=0:=by
    apply sum_eq_zero;intro i hi;simp [jet,show ¬ L ≤ i by have :=mem_range.mp hi;omega]
  rw [low,zero_add];apply sum_congr rfl;intro i hi
  simp only [jet,if_pos (show L≤L+i by omega),show L+i-L=i by omega,show L+N-(L+i)=N-i by omega,Nat.add_assoc]
theorem later (b L N:ℕ)(hN:0<N):dual b (L+N) L=0:=by
  rw [shifted]
  have e: (∑i∈range (N+1),anti (b+L+N) (N-i)*lead (b+L) i)=fac (b+L) N*
      ∑i∈range (N+1),(-1:ℚ)^i*(N.choose i:ℚ)*(RP (2*(b+L)+1) (N-1)).eval (i:ℚ):=by
    rw [mul_sum];apply sum_congr rfl;intro i hi;exact term _ _ _ hN (by have :=mem_range.mp hi;omega)
  rw [e,difference _ _ (lt_of_le_of_lt (degree ..) (by omega)),mul_zero]
theorem diagonal (b m L:ℕ):dual b m L=if m=L then 1 else 0:=by
  rcases lt_trichotomy m L with h|h|h
  · rw [if_neg h.ne,dual];apply sum_eq_zero;intro i hi
    simp [jet,show ¬ L ≤ i by have :=mem_range.mp hi;omega]
  · subst L
    rw [if_pos rfl,show dual b m m=dual b (m+0) m by simp,shifted]
    simp [lead,anti,F,nz,Nat.factorial_ne_zero]
  · rw [if_neg h.ne'];obtain ⟨N,e⟩:∃N,m=L+N:=⟨m-L,by omega⟩
    rw [e];apply later;omega
#print axioms diagonal
end
end AdS4CFT3.MellinEvenKKSL2Dual

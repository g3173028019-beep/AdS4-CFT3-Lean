import AdS4CFT3.D4FluxActualFermionGroundLensArithmetic

/-! # Alternate spin structure ground fermions on even round lens levels

Keep the same physical output Weyl chirality fixed
(the supersymmetric Freund–Rubin orientation) and change
the lift of the deck generator, not the bosonic quotient.
For k=2j the alternate spin structure is the character
m=j. At ground ordinary degrees zero and one all
actual charges have absolute value at most two. Hence
there is no alternate-lift ground fermion for j≥3,
nor for j=1 since both allowed shells have even charge.

For j=2 (k=4), the alternate spin lift selects charges
±2. The actual two Fock shells then have dimensions
2 and 32; subtracting the lower even shell from the
degree-one odd shell gives the true ordinary monogenic
rank 30. Thus the four-dimensional massless gravitino
sector has four propagating helicity states, trace spinor
has sixty, and the total is 64. The count of Killing
spinor coefficients is two. This is the standard N=2
exceptional alternate-spin-structure spectrum, not a
change of Freund–Rubin orientation. The actual monogenic
physical-image bridge remains the separate rank theorem.
-/
namespace AdS4CFT3.D4FluxActualFermionAlternateLiftGround
open D4FluxActualFermionBidegreeShellCount (Label explicitShell)
open D4FluxActualFermionGroundLensArithmetic (bottom_even_charge first_odd_charge)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxEightCliffordChiralRealization (Ket)

theorem no_large_alt_charge {j:ℕ} (hj:3≤j) {q:ℤ} (hq:|q|≤2):
    ¬((2*j:ℕ):ℤ)∣q-(j:ℤ):=by
  intro H
  have E:|q-(j:ℤ)|<((2*j:ℕ):ℤ):=by
    apply abs_lt.mpr
    have Q:=abs_le.mp hq
    push_cast
    omega
  have E':((q-(j:ℤ)).natAbs:ℤ)<(((2*j:ℕ):ℤ).natAbs:ℤ):=by
    simp only [Int.natCast_natAbs,abs_of_nonneg (by positivity:(0:ℤ)≤(2*j:ℕ))]
    exact E
  have Z:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs H (by exact_mod_cast E')
  have Q:=abs_le.mp hq
  omega

theorem shell_alt_empty {b:Bool} {n j:ℕ} (hj:3≤j)
    (B:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2):
    explicitShell b n (2*j) j=0:=by
  have I:IsEmpty (Label b n (2*j) j):=⟨fun x=>no_large_alt_charge hj (B x.1.1 x.1.2) x.2⟩
  letI:=I
  simp [explicitShell]

theorem alt_shells_large {j:ℕ} (hj:3≤j):
    explicitShell false 0 (2*j) j=0∧explicitShell true 1 (2*j) j=0:=
  ⟨shell_alt_empty hj bottom_even_charge,shell_alt_empty hj first_odd_charge⟩
theorem alt_shells_one:
    explicitShell false 0 2 1=0∧explicitShell true 1 2 1=0:=by decide
theorem alt_shells_two:
    explicitShell false 0 4 2=2∧explicitShell true 1 4 2=32:=by decide

def altGravitino (j:ℕ):ℕ:=2*explicitShell false 0 (2*j) j
def altTrace (j:ℕ):ℕ:=2*(explicitShell true 1 (2*j) j-explicitShell false 0 (2*j) j)
def altTotal (j:ℕ):ℕ:=altGravitino j+altTrace j
theorem alt_ground_large {j:ℕ} (hj:3≤j):
    altGravitino j=0∧altTrace j=0∧altTotal j=0:=by
  obtain ⟨a,b⟩:=alt_shells_large hj
  simp [altGravitino,altTrace,altTotal,a,b]
theorem alt_ground_one:altGravitino 1=0∧altTrace 1=0∧altTotal 1=0:=by
  obtain ⟨a,b⟩:=alt_shells_one
  norm_num [altGravitino,altTrace,altTotal,a,b]
theorem alt_ground_two:altGravitino 2=4∧altTrace 2=60∧altTotal 2=64:=by
  obtain ⟨a,b⟩:=alt_shells_two
  norm_num [altGravitino,altTrace,altTotal,a,b]
theorem alt_killing_count {j:ℕ} (hj:0<j):
    explicitShell false 0 (2*j) j=if j=2 then 2 else 0:=by
  rcases j with _|j
  · omega
  rcases j with _|j
  · simpa using alt_shells_one.1
  rcases j with _|j
  · simpa using alt_shells_two.1
  · have E:=alt_shells_large (j:=j+3) (by omega)
    change explicitShell false 0 (2*(j+3)) ((j+3:ℕ):ℤ)=if j+3=2 then 2 else 0
    rw [E.1,if_neg (by omega:j+3≠2)]

end D4FluxActualFermionAlternateLiftGround
#print axioms AdS4CFT3.D4FluxActualFermionAlternateLiftGround.alt_ground_two

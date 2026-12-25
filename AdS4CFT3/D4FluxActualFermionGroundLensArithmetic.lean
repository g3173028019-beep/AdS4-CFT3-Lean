import AdS4CFT3.D4FluxActualFermionBidegreeShellCount

/-! # Exact lowest untwisted supersymmetric lens fermion rank regression

At common OSp level N=0 the only two fermion fields
are the negative-branch ordinary degree-zero gravitino
and the positive-branch degree-one trace spinor. Use the
even output Weyl lift, so the first has actual even
spin occupation and the second source odd occupation.

For k>2, the degree-zero even shell and degree-one odd
shell have all charges in [−2,2]. The only selected
untwisted residue is then charge zero. Evaluate the
actual binomial shell labels: H_0^even=6, H_1^odd=32.
By the true onto monogenic primitive, the corresponding
M_0^even=6 and M_1^odd=32−6=26. The standard external
two polarizations for each give 12 gravitino and 52
spinor states, total 64; for k=1,2 all 128 survive.
The actual source/physical rank bridge is separate from
this explicit shell arithmetic.
-/
namespace AdS4CFT3.D4FluxActualFermionGroundLensArithmetic
open D4FluxActualFermionBidegreeShellCount (Label explicitShell)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxEightCliffordChiralRealization (Ket)

theorem even_bound:∀s:Ket,|fockWeight false s|≤2:=by decide
theorem odd_bound:∀s:Ket,|fockWeight true s|≤1:=by decide

theorem bottom_even_charge (s:Ket) (a:Fin 1):
    |(a.val:ℤ)-((0-a.val:ℕ):ℤ)+fockWeight false s|≤2:=by
  have A:a.val=0:=by omega
  simpa [A] using even_bound s

theorem first_odd_charge (s:Ket) (a:Fin 2):
    |(a.val:ℤ)-((1-a.val:ℕ):ℤ)+fockWeight true s|≤2:=by
  apply abs_le.mpr
  have Q:=abs_le.mp (odd_bound s)
  have A:a.val≤1:=by omega
  rw [Nat.cast_sub A,Nat.cast_one]
  omega

theorem large_div {k:ℕ} (hk:2<k) {q:ℤ} (hq:|q|≤2):
    ((k:ℤ)∣q)↔q=0:=by
  constructor
  · intro E
    have H:(q.natAbs:ℤ)<((k:ℤ).natAbs:ℤ):=by
      simp only [Int.natCast_natAbs,abs_of_nonneg (by positivity:(0:ℤ)≤k)]
      omega
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs E (by exact_mod_cast H)
  · rintro rfl
    exact dvd_zero _

theorem allowed_large {b:Bool} {n k:ℕ} (hk:2<k)
    (B:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2):
    ∀x:Ket×Fin (n+1),
      ((k:ℤ)∣(x.2.val:ℤ)-((n-x.2.val:ℕ):ℤ)+fockWeight b x.1-0)↔
      ((3:ℤ)∣(x.2.val:ℤ)-((n-x.2.val:ℕ):ℤ)+fockWeight b x.1-0):=by
  intro x
  simp only [sub_zero]
  have E:=large_div (by decide:2<3) (B x.1 x.2)
  change ((3:ℤ)∣(x.2.val:ℤ)-((n-x.2.val:ℕ):ℤ)+fockWeight b x.1)↔_ at E
  exact (large_div hk (B x.1 x.2)).trans E.symm

def largeLabelEquiv {b:Bool} {n k:ℕ} (hk:2<k)
    (B:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2):
    Label b n k 0≃Label b n 3 0 where
  toFun x:=⟨x.1,(allowed_large hk B x.1).mp x.2⟩
  invFun x:=⟨x.1,(allowed_large hk B x.1).mpr x.2⟩
  left_inv x:=rfl
  right_inv x:=rfl

theorem shell_large {b:Bool} {n k:ℕ} (hk:2<k)
    (B:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2):
    explicitShell b n k 0=explicitShell b n 3 0:=by
  unfold explicitShell
  rw [←Equiv.sum_comp (largeLabelEquiv hk B)]
  rfl

theorem lowest_shells_large {k:ℕ} (hk:2<k):
    explicitShell false 0 k 0=6∧explicitShell true 1 k 0=32:=by
  rw [shell_large hk bottom_even_charge,shell_large hk first_odd_charge]
  decide
theorem lowest_shells_round:
    explicitShell false 0 1 0=8∧explicitShell true 1 1 0=64:=by decide
theorem lowest_shells_central:
    explicitShell false 0 2 0=8∧explicitShell true 1 2 0=64:=by decide

def groundGravitino (k:ℕ):ℕ:=2*explicitShell false 0 k 0
def groundTrace (k:ℕ):ℕ:=2*(explicitShell true 1 k 0-explicitShell false 0 k 0)
def groundTotal (k:ℕ):ℕ:=groundGravitino k+groundTrace k

theorem large_ground {k:ℕ} (hk:2<k):
    groundGravitino k=12∧groundTrace k=52∧groundTotal k=64:=by
  obtain ⟨a,b⟩:=lowest_shells_large hk
  norm_num [groundGravitino,groundTrace,groundTotal,a,b]
theorem round_ground:groundTotal 1=128:=by
  obtain ⟨a,b⟩:=lowest_shells_round
  norm_num [groundTotal,groundGravitino,groundTrace,a,b]
theorem central_ground:groundTotal 2=128:=by
  obtain ⟨a,b⟩:=lowest_shells_central
  norm_num [groundTotal,groundGravitino,groundTrace,a,b]

end D4FluxActualFermionGroundLensArithmetic
#print axioms AdS4CFT3.D4FluxActualFermionGroundLensArithmetic.large_ground

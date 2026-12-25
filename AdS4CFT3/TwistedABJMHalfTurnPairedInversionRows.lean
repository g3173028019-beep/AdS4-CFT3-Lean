import AdS4CFT3.TwistedABJMRankOneEvenLevelPairedFluxCancellation
import AdS4CFT3.TwistedABJMActualAllGenusCenterAction
/-! # Paired-flavor inversion-exchange of the actual Bethe rows at any rank

At positive even level and nonzero τ, take c^k=τ^-1.
For paired flavors Y=(a,b,-a^-1,-b^-1), the original
matter factor satisfies M(-r)=M(r)^-1. Define the actual
node configuration transform

       x'_i=c/y_i,      y'_j=-c/x_j.

Its cross-node ratios are exactly -r_{ji}; both original
Bethe row systems are preserved (including τ and the
(-1)^k sign), and matter regularity and within-node
Weyl distinctness are retained. The transform squares
to the actual common center phase -1. This is the
microscopic beginning of the paired-flavor signed-index
cancellation mechanism at arbitrary N, not an assumption
about a large-N selected saddle. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c a b:ℂ}

def halfTurnPairedInversionPoint(c:ℂ)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples (fun i=>c/upperTuple z i) (fun j=>-c/lowerTuple z j)

theorem half_turn_paired_inversion_lower(c:ℂ)(z:CoeffPoint N)(i:Fin N):
    lowerTuple (halfTurnPairedInversionPoint c z) i=c/upperTuple z i:=rfl

theorem half_turn_paired_inversion_upper(c:ℂ)(z:CoeffPoint N)(j:Fin N):
    upperTuple (halfTurnPairedInversionPoint c z) j= -c/lowerTuple z j:=rfl

theorem half_turn_paired_inversion_ratio(nc:c≠0)(z:CoeffPoint N)(i j:Fin N)
    (nx:lowerTuple z j≠0)(ny:upperTuple z i≠0):
    upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i=
      -(upperTuple z i/lowerTuple z j):=by
  rw [half_turn_paired_inversion_lower,half_turn_paired_inversion_upper]
  field_simp [nc,nx,ny] <;>ring

theorem half_turn_paired_inversion_regular(ha:a≠0)(hb:b≠0)(nc:c≠0)(z:CoeffPoint N)
    (R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    configurationRegular (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z)):=by
  refine ⟨fun i=>div_ne_zero nc (R.2.1 i),fun j=>div_ne_zero (neg_ne_zero.mpr nc) (R.1 j),?_⟩
  intro i j
  rw [half_turn_paired_inversion_ratio nc z i j (R.1 j) (R.2.1 i)]
  exact half_turn_flavor_regular_neg ha hb (R.2.2 j i)

theorem half_turn_paired_inversion_solution (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    solutions k τ (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z)):=by
  let Y:=halfTurnFlavor a b
  let x:=lowerTuple z
  let y:=upperTuple z
  have M(i j:Fin N):matter Y (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i)=
      (matter Y (y i/x j))⁻¹:=by
    rw [half_turn_paired_inversion_ratio nc z i j (R.1 j) (R.2.1 i)]
    exact half_turn_flavor_matter_neg ha hb _
  constructor
  · intro i
    unfold lowRow
    change (lowerTuple (halfTurnPairedInversionPoint c z) i)^k*
      (∏j:Fin N,matter Y (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i))=1
    simp_rw [M]
    simp only [half_turn_paired_inversion_lower,div_pow,prod_inv_distrib,C]
    change τ⁻¹/(y i)^k*(∏j:Fin N,matter Y (y i/x j))⁻¹=1
    have E:=congrArg (fun t:ℂ=>t⁻¹) (S.2 i)
    simp only [highRow,mul_inv_rev,inv_one] at E
    change (∏j:Fin N,matter Y (y i/x j))⁻¹*((y i)^k)⁻¹*τ⁻¹=1 at E
    calc
      _=(∏j:Fin N,matter Y (y i/x j))⁻¹*((y i)^k)⁻¹*τ⁻¹:=by rw [div_eq_mul_inv];ring
      _=1:=E
  · intro j
    unfold highRow
    change τ*((upperTuple (halfTurnPairedInversionPoint c z) j)^k*
      (∏i:Fin N,matter Y (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i)))=1
    simp_rw [M]
    simp only [half_turn_paired_inversion_upper,div_pow,Ek.neg_pow,C,prod_inv_distrib]
    change τ*(τ⁻¹/(x j)^k*(∏i:Fin N,matter Y (y i/x j))⁻¹)=1
    have E:=congrArg (fun t:ℂ=>t⁻¹) (S.1 j)
    simp only [lowRow,mul_inv_rev,inv_one] at E
    change (∏i:Fin N,matter Y (y i/x j))⁻¹*((x j)^k)⁻¹=1 at E
    calc
      _=(τ*τ⁻¹)*((∏i:Fin N,matter Y (y i/x j))⁻¹*((x j)^k)⁻¹):=by rw [div_eq_mul_inv];ring
      _=1:=by rw [mul_inv_cancel₀ nt,E,mul_one]

theorem half_turn_reciprocal_scale_injective(nc:c≠0)(x:Fin N→ℂ)(R:∀i,x i≠0)(X:Function.Injective x):
    Function.Injective (fun i=>c/x i):=by
  intro i j E
  have H: c*x j=c*x i:=(div_eq_div_iff (R i) (R j)).mp E
  exact X (mul_left_cancel₀ nc H).symm

theorem half_turn_paired_inversion_regular_vacuum (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    {z:CoeffPoint N}(V:OriginalRegularVacuum k τ (halfTurnFlavor a b) z):
    OriginalRegularVacuum k τ (halfTurnFlavor a b) (halfTurnPairedInversionPoint c z):=by
  refine ⟨half_turn_reciprocal_scale_injective nc _ V.2.2.1.2.1 V.2.1,
    half_turn_reciprocal_scale_injective (neg_ne_zero.mpr nc) _ V.2.2.1.1 V.1,
    half_turn_paired_inversion_regular ha hb nc z V.2.2.1,
    half_turn_paired_inversion_solution ha hb nc nt C Ek z V.2.2.1 V.2.2.2⟩

theorem half_turn_paired_inversion_square (nc:c≠0)(z:CoeffPoint N)(nx:∀i,lowerTuple z i≠0)(ny:∀j,upperTuple z j≠0):
    halfTurnPairedInversionPoint c (halfTurnPairedInversionPoint c z)=actualCenterPoint (-1) z:=by
  funext u
  cases u with
  | inl i =>
    change c/(-c/lowerTuple z i)=(-1)*lowerTuple z i
    field_simp [nc,nx i] <;>ring
  | inr j =>
    change -c/(c/upperTuple z j)=(-1)*upperTuple z j
    field_simp [nc,ny j] <;>ring

theorem half_turn_paired_compensation_exists(hk:0<k){τ:ℂ}(nt:τ≠0):∃c:ℂ,c≠0∧c^k=τ⁻¹:=by
  obtain ⟨c,C⟩:=IsAlgClosed.exists_pow_nat_eq τ⁻¹ hk
  have nc:c≠0:=by intro E;rw [E,zero_pow hk.ne'] at C;exact (inv_ne_zero nt) C.symm
  exact ⟨c,nc,C⟩

#print axioms half_turn_paired_inversion_solution
#print axioms half_turn_paired_inversion_regular_vacuum
#print axioms half_turn_paired_inversion_square
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

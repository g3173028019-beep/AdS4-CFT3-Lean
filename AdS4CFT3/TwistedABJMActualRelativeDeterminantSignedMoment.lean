import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorIndex
/-! # Signed determinant winding of the original physical localization sum

The ratio of two nonzero holonomy determinants defines both positive
and negative powers, i.e. genuine oppositely oriented determinant
Wilson insertions. The full physical moment is periodic with level k
for arbitrary integer winding, not only nonnegative powers, since
the exact original ABJM Cartan equations fix D^k=1. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

def actualSignedDeterminantMoment(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ)(m:ℤ):ℂ:=
  actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
    (fun o=>actualNormalizedRelativeDet a o^m)

theorem actual_normalized_det_signed_residue(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y))(m:ℤ):
    actualNormalizedRelativeDet a o^m=
      actualNormalizedRelativeDet a o^((m%(k:ℤ)).toNat):=by
  let D:=actualNormalizedRelativeDet a o
  have R:D^k=1:=actual_normalized_relative_det_root A o
  have U:D≠0:=by intro E;rw [E,zero_pow hk.ne'] at R;exact zero_ne_one R
  have K:(0:ℤ)<k:=by exact_mod_cast hk
  have V:(0:ℤ)≤m%(k:ℤ):=Int.emod_nonneg _ K.ne'
  have E:m=(k:ℤ)*(m/(k:ℤ))+m%(k:ℤ):=(Int.mul_ediv_add_emod m k).symm
  change D^m=D^((m%(k:ℤ)).toNat)
  conv_lhs=>rw [E,zpow_add₀ U,zpow_mul,zpow_natCast,R,one_zpow,one_mul]
  rw [←zpow_natCast D ((m%(k:ℤ)).toNat),Int.toNat_of_nonneg V]

theorem actual_signed_determinant_moment_residue(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(m:ℤ):
    actualSignedDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m=
      actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a (m%(k:ℤ)).toNat:=by
  unfold actualSignedDeterminantMoment actualDeterminantMoment actualAllGenusInsertedIndex
  apply sum_congr rfl
  intro o _
  dsimp only
  rw [actual_normalized_det_signed_residue hk A]

theorem actual_signed_determinant_moment_period(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(m l:ℤ):
    actualSignedDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a (m+l*k)=
      actualSignedDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m:=by
  rw [actual_signed_determinant_moment_residue hk A,actual_signed_determinant_moment_residue hk A]
  rw [Int.add_mul_emod_self_right]

#print axioms actual_normalized_det_signed_residue
#print axioms actual_signed_determinant_moment_residue
#print axioms actual_signed_determinant_moment_period
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

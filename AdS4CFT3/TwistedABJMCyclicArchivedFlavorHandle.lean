import AdS4CFT3.TwistedABJMCyclicOnShellHandle
import AdS4CFT3.TwistedFlavorPhysical
/-! # Named original physical genus-three ABJM handle, not a new row convention
This cross-period join identifies the independent cyclic interface with
the original four-flavor equations, log derivatives, ordinary off-shell
Jacobian and mixed Weyl measure. No old build closure is required when
working only on the new cyclic cores. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Matrix Complex AlgebraicBethe AlgebraicBethe.Flavor AlgebraicBethe.Flavor.Abelian
variable {N:ℕ}

theorem original_four_flavor_matter (Y:Flavors)(r:ℂ):matter Y r=Abelian.scattering Y r:=rfl
theorem archived_regular (Y:Flavors)(r:ℂ):regular Y r↔Abelian.reg Y r:=Iff.rfl

theorem archived_edge_score (Y:Flavors)(r:ℂ)(nz:∀a,Y a≠0)(R:Abelian.reg Y r):
    tangentEdge Y r=Physical.score Y r:=by
  have n:Abelian.scattering Y r≠0:=torus_matter_nz Y r R nz
  change r*logDeriv (Abelian.scattering Y) r=r*Physical.logPrime Y r
  rw [logDeriv_apply,(Physical.scattering_deriv R).deriv]
  field_simp [n]

def lowerList (z:Point N):Fin N→ℂ:=fun i=>z (low i)
def upperList (z:Point N):Fin N→ℂ:=fun j=>z (high j)

theorem archived_multiplicative_rows (k:ℕ)(τ:ℂ)(Y:Flavors)(z:Point N):
    diagonalRows k τ Y (lowerList z) (upperList z)=Physical.fourRows k τ Y z:=by
  funext s;cases s <;>rfl

theorem archived_log_jacobian (k:ℕ)(Y:Flavors)(z:Point N)(nz:∀a,Y a≠0)(R:Physical.regularFour Y z):
    originalLogJacobian k Y (lowerList z) (upperList z)=jMatrix k (Physical.pairScore Y z):=by
  have g(i j:Fin N):tangentEdge Y ((upperList z j)/(lowerList z i))=Physical.pairScore Y z i j:=
    archived_edge_score Y _ nz (R i j)
  ext a b;cases a <;>cases b <;>simp only [originalLogJacobian,edgeJacobian,Matrix.of_apply,jMatrix,g]

theorem archived_ordinary_jacobian (k:ℕ)(τ:ℂ)(Y:Flavors)(z:Point N)(nz:∀a,Y a≠0)(R:Physical.regularFour Y z):
    originalJacobian k τ Y (lowerList z) (upperList z)=Physical.ordinaryFour k τ Y z:=by
  rw [originalJacobian,archived_multiplicative_rows,archived_log_jacobian _ _ _ nz R];rfl

theorem archived_Weyl_denominator (z:Point N):fullDenominator (lowerList z) (upperList z)=
    Physical.denominator z:=by
  have e(i j:Fin N):vectorEntry (lowerList z) i j*vectorEntry (upperList z) i j=vectorAt z i j:=by
    by_cases h:i=j
    · subst j;simp [vectorEntry,vectorAt]
    · simp [vectorEntry,vectorAt,h,Ne.symm h,lowerList,upperList]
  simp only [fullDenominator,Physical.denominator,vectorWeyl,cartanWeight,cartanAt,Fintype.card_fin]
  congr 1
  · rfl
  · rw [←prod_mul_distrib];apply prod_congr rfl;intro i _
    rw [←prod_mul_distrib];exact prod_congr rfl (fun j _=>e i j)

theorem genuine_archived_handle (k:ℕ)(τ:ℂ)(Y:Flavors)(z:Point N)(nz:∀a,Y a≠0)(R:Physical.regularFour Y z):
    handleElement k τ Y (lowerList z) (upperList z)=Physical.fourHandle k τ Y z:=by
  rw [handleElement,archived_ordinary_jacobian _ _ _ _ nz R,archived_Weyl_denominator,Fintype.card_fin]
  rfl

#print axioms archived_ordinary_jacobian
#print axioms genuine_archived_handle
end AdS4CFT3.Twisted.CyclicSector

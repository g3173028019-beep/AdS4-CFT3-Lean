import AdS4CFT3.D4FluxActualPureFockDiracSelection

/-! # Support characterization of a pure-Fock angular Dirac kernel

The exact four independent active derivatives of a complex scalar
times a single constant Weyl polarization vanish exactly when all
nonzero scalar coefficients have zero occupation in those directions.
Derivative injectivity on positive monomial exponents prevents
cancellations even in arbitrary scalar superpositions. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualPureFockSupportSelection
open D4FluxActualPureFockDiracSelection
open D4FluxRaritaHopfPolynomialDirac (liftSubst)
open D4FluxRaritaActualPolynomialOps (P actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000
def annihilationSupported (b:Bool) (s:Ket) (f:P):Prop:=
  ∀e:Axis→₀ℕ,f.coeff e≠0→∀i:Axis,enabled b s i=true→e i=0

theorem derivative_zero_iff (i:Axis) (f:P):
    pderiv i f=0↔∀e:Axis→₀ℕ,f.coeff e≠0→e i=0:=by
  constructor
  · intro H e he
    by_contra hn
    let d:Axis→₀ℕ:=e-Finsupp.single i 1
    have E:d+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel hn
    have W:=congrArg (fun p:P=>p.coeff d) H
    rw [coeff_pderiv,E] at W
    change f.coeff e*((d i:ℂ)+1)=0 at W
    have N:((d i+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d i))
    rw [Nat.cast_add,Nat.cast_one] at N
    exact (mul_eq_zero.mp W).elim he N
  · intro H
    apply MvPolynomial.ext
    intro d
    rw [coeff_pderiv]
    change f.coeff (d+Finsupp.single i 1)*((d i:ℂ)+1)=0
    by_cases E:f.coeff (d+Finsupp.single i 1)=0
    · rw [E,zero_mul]
    · have W:=H (d+Finsupp.single i 1) E
      rw [Finsupp.add_apply,Finsupp.single_eq_same] at W
      omega

theorem actual_support_selection (b:Bool) (s:Ket) (f:P):
    D actual (liftSubst (ketField b s f))=0↔annihilationSupported b s f:=by
  rw [actual_cartesian_selection]
  constructor
  · intro H e he i hi
    exact (derivative_zero_iff i f).mp (H i hi) e he
  · intro H i hi
    exact (derivative_zero_iff i f).mpr (fun e he=>H e he i hi)

end AdS4CFT3.D4FluxActualPureFockSupportSelection
#print axioms AdS4CFT3.D4FluxActualPureFockSupportSelection.actual_support_selection

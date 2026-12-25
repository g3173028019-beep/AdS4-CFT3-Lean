import AdS4CFT3.D4FluxActualHighestSpinLensEdge
import AdS4CFT3.D4FluxActualOrdinarySphereModes

/-! # Genuine maximally charged round Dirac eigenvalue
The actual lens coefficient is a real ordinary monogenic mode.
Its true ordinary spherical Dirac eigenvalue is the negative
branch eigenvalue, by the previously proved real sphere operator.
This short bridge is separated from the rank target to avoid
rebuilding an old differential dependency closure.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestSpinLensEigen
open D4FluxActualHighestSpinLensEdge (highestLens)
open D4FluxActualOrdinaryRankFromScalarFischer (MS_mem)
open D4FluxActualOrdinarySphereModes (angularD value ordinary_negative)
open D4FluxAmbientSphereCliffordSplit (X unit)
theorem actual_highest_angular_eigen (n k:ℕ) (m:ℤ) (u:highestLens n k m)
    (x:X) (hx:unit x):
    angularD x u.val=(-((n:ℂ)+7/2)) • value x u.val:=
  ordinary_negative n x hx u.val ((MS_mem false n u.val).mp u.2.1.1).1

end D4FluxActualHighestSpinLensEigen
#print axioms AdS4CFT3.D4FluxActualHighestSpinLensEigen.actual_highest_angular_eigen

import AdS4CFT3.D4FluxActualBosonLensAngularRankJoin
import AdS4CFT3.D4FluxActualBosonLevelCount

/-! # Actual bosonic propagating level count on arbitrary cyclic lens sectors

The same nine genuine local KK branches and their verified
level shifts are now equipped with their exact true cyclic
angular-layer ranks. The polarization weights remain the
standard external physical input. This gives the complete
finite count per common level and twist as explicit true
scalar binomial, vector joint kernel and signed-three-form
kernel residue ranks with the proved tensor expression.
For k>2 the projection can split supermultiplets; we do not
assume the round 128 h_N count survives the quotient.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AdS4CFT3.D4FluxActualBosonLensLevelCount
open D4FluxActualBosonLensAngularRankJoin
open D4FluxActualBosonLevelCount (polarSpinTwo polarLightVector)

def lensGraviton (N k:ℕ) (m:ℤ):ℚ:=polarSpinTwo N*scalarRank N k m
def lensVectorLight (N k:ℕ) (m:ℤ):ℚ:=polarLightVector N*oneRank N k m
def lensVectorC3 (N k:ℕ) (m:ℤ):ℚ:=if 1≤N then 3*(twoRank (N-1) k m:ℚ) else 0
def lensVectorHeavy (N k:ℕ) (m:ℤ):ℚ:=if 2≤N then 3*(oneRank (N-2) k m:ℚ) else 0
def lensScalarLight (N k:ℕ) (m:ℤ):ℚ:=scalarRank (N+2) k m
def lensPseudoLight (N k:ℕ) (m:ℤ):ℚ:=threeRank N k false m
def lensTensorScalar (N k:ℕ) (m:ℤ):ℚ:=tensorRank N k m
def lensPseudoHeavy (N k:ℕ) (m:ℤ):ℚ:=if 2≤N then threeRank (N-2) k true m else 0
def lensScalarHeavy (N k:ℕ) (m:ℤ):ℚ:=if 2≤N then scalarRank (N-2) k m else 0

def actualLensBoson (N k:ℕ) (m:ℤ):ℚ:=
  lensGraviton N k m+lensVectorLight N k m+lensVectorC3 N k m+lensVectorHeavy N k m+
    lensScalarLight N k m+lensPseudoLight N k m+lensTensorScalar N k m+
    lensPseudoHeavy N k m+lensScalarHeavy N k m

def residueBoson (N k:ℕ) (m:ℤ):ℚ:=
  polarSpinTwo N*scalarResidue N k m+polarLightVector N*oneResidue N k m+
    (if 1≤N then 3*(twoResidue (N-1) k m:ℚ) else 0)+
    (if 2≤N then 3*(oneResidue (N-2) k m:ℚ) else 0)+
    scalarResidue (N+2) k m+threeResidue N k false m+tensorResidue N k m+
    (if 2≤N then (threeResidue (N-2) k true m:ℚ) else 0)+
    (if 2≤N then (scalarResidue (N-2) k m:ℚ) else 0)

theorem exact_lens_boson_count (N:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    actualLensBoson N k m=residueBoson N k m:=by
  unfold actualLensBoson residueBoson lensGraviton lensVectorLight lensVectorC3 lensVectorHeavy
    lensScalarLight lensPseudoLight lensTensorScalar lensPseudoHeavy lensScalarHeavy
  simp only [scalar_exact _ hk,one_exact _ hk,two_exact _ hk,three_exact _ hk,tensor_exact _ hk]
end D4FluxActualBosonLensLevelCount
#print axioms AdS4CFT3.D4FluxActualBosonLensLevelCount.exact_lens_boson_count

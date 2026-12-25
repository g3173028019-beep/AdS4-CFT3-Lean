import AdS4CFT3.D4FluxOrdinarySpinorGreen
import AdS4CFT3.D4FluxOrdinaryRotationalDirac
import AdS4CFT3.D4FluxActualOrdinarySphereModes

/-! # Actual uniform rotation jets for every ordinary polynomial test

The ordinary sphere eigenfunctions previously obtained from
evaluated pderivs are now certified test fields for Green identity.
Each polynomial component has the genuine Banach-valued derivative
under the actual rotation. Its orbital jet is n_i J_j−n_j J_i,
where J is the true projected ambient derivative (the radial
terms cancel). Thus the orbital angular operator of Green symmetry
equals the genuine local spherical Dirac operator on every test
polynomial. In particular both monogenic branches provide actual
weak spectral test functions. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinaryPolynomialOrbit
open D4FluxOrdinarySpinorGreen
open D4FluxOrdinarySphereContinuousCore (Fun evF evF_apply N N_eval)
open D4FluxOrdinaryRotationalDirac (orbital spinD projected_angular)
open D4FluxRaritaActualPolynomialOps (F actual dp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxRaritaPolynomialFieldJets (G G_full Spin evaluate)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxEightCliffordChiralRealization (Ket roots phase flip)
open D4FluxRealSphereRotationalGreen (generator poly_deriv)
open D4FluxActualOrdinarySphereModes
open D4FluxAmbientSphereCliffordSplit (intrinsic unit)

def orbit (f:F):Orbit:=fun i j=>evF (fun c b=>generator i j (f c b))
theorem poly_hasOrbit (f:F):HasOrbit (evF f) (orbit f):=by
  constructor
  · intro i j c b
    exact poly_deriv i j (f c b)
  · intro i
    change evF (fun c b=>generator i i (f c b))=0
    have H:(fun c b=>generator i i (f c b))=0:=by funext c b;simp [generator]
    rw [H,map_zero]
def atPoint (f:Fun) (n:Sphere):Spin:=fun c b=>f c b n
theorem at_evF (f:F) (n:Sphere):atPoint (evF f) n=value (complexify n.1) f:=by
  funext c b;exact evF_apply f n c b
theorem at_gamma (i:Axis) (f:Fun) (n:Sphere):atPoint (gammaC i f) n=G i (atPoint f n):=rfl
theorem at_add (f g:Fun) (n:Sphere):atPoint (f+g) n=atPoint f n+atPoint g n:=rfl
theorem at_sub (f g:Fun) (n:Sphere):atPoint (f-g) n=atPoint f n-atPoint g n:=rfl
theorem at_smul (r:ℂ) (f:Fun) (n:Sphere):atPoint (r • f) n=r • atPoint f n:=rfl
theorem at_sum {I:Type*} [Fintype I] (f:I→Fun) (n:Sphere):
    atPoint (∑i,f i) n=∑i,atPoint (f i) n:=by funext c b;simp [atPoint,Finset.sum_apply,ContinuousMap.sum_apply]
theorem angular_at (f:Fun) (R:Orbit) (n:Sphere):
    atPoint (angular f R) n=(1/2:ℂ) • (∑i:Axis,∑j:Axis,G i (G j (atPoint (R i j) n)))-
      (7/2:ℂ) • atPoint f n:=by
  simp only [angular,at_sub,at_smul,at_sum,at_gamma]
theorem orbit_at (f:F) (n:Sphere) (i j:Axis):
    atPoint (orbit f i j) n=complexify n.1 i • projectedJet (complexify n.1) f j-
      complexify n.1 j • projectedJet (complexify n.1) f i:=by
  rw [orbit,at_evF]
  funext c b
  change MvPolynomial.eval (complexify n.1) (generator i j (f c b))=_
  simp only [generator,map_sub,map_mul,MvPolynomial.eval_X,projectedJet,jet,evaluate,
    D4FluxRaritaActualPolynomialOps.value,actual,dp_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply]
  simp only [LinearMap.coe_mk,AddHom.coe_mk,D4FluxRaritaActualPolynomialOps.value,dp_apply]
  ring
theorem angular_match (f:F) (n:Sphere):
    atPoint (angular (evF f) (orbit f)) n=angularD (complexify n.1) f:=by
  rw [angular_at,at_evF]
  simp only [orbit_at]
  change orbital G _ _-(7/2:ℂ) • value (complexify n.1) f=_
  rw [←projected_angular G G_full _ (complex_unit n) _ _
    (projected_radial_zero _ (complex_unit n) f)]
  rfl
theorem poly_negative (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):
    angular (evF f) (orbit f)=(-((p:ℂ)+7/2)) • evF f:=by
  funext c b;ext n
  have E:=angular_match f n
  rw [ordinary_negative p _ (complex_unit n) f h] at E
  rw [←at_evF] at E
  exact congrFun (congrFun E c) b
theorem poly_positive (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):
    angular (N (evF f)) (orbit (slash actual f))=((p:ℂ)+7/2) • N (evF f):=by
  rw [N_eval]
  funext c b;ext n
  have E:=angular_match (slash actual f) n
  rw [ordinary_positive p _ (complex_unit n) f h] at E
  rw [←at_evF] at E
  exact congrFun (congrFun E c) b
end D4FluxOrdinaryPolynomialOrbit
#print axioms AdS4CFT3.D4FluxOrdinaryPolynomialOrbit.poly_negative
#print axioms AdS4CFT3.D4FluxOrdinaryPolynomialOrbit.poly_positive

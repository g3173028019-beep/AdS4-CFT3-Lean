import AdS4CFT3.D4FluxRaritaLowestPhysicalPolynomial
import AdS4CFT3.D4FluxRaritaLowestLensMultiplicities

/-! # A charge-restricted coefficient mode gives an actual transverse field

Join the injective Cartesian transform of any actual Hopf-restricted
Clifford kernel to the lowest-degree polynomial plane-wave basis.
The source retains its actual restricted linear kernel, therefore a
nonzero charged coefficient cannot become zero on the real sphere.
The kernel weights and lens multiplicities have their independent
direct dimension calculation in LowestLensMultiplicities. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaLowestChargedPhysicalDictionary
open D4FluxRaritaHopfSectorKernel
open D4FluxRaritaHopfCartesianKernel
open D4FluxRaritaLowestPhysicalPolynomial
open D4FluxRaritaActualPolynomialOps (actual)
open D4FluxRaritaPolynomialFieldJets (evaluate actual_negative actual_positive)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxAmbientSphereCliffordSplit (Axis unit)
open D4FluxRaritaWeylCliffordAlgebra (tangency)

variable (P:ℤ→Prop) [DecidablePred P]
abbrev Sector (c:Bool):=LinearMap.ker (reduced P c)
def polynomial (c:Bool) (u:Sector P c):Axis→D4FluxRaritaActualPolynomialOps.F:=
  field (!c) (pack (extendT P c u.1))
theorem true_constraints (c:Bool) (u:Sector P c):
    (∀a,mono actual 1 (polynomial P c u a)) ∧tangency actual (polynomial P c u)=0:=by
  have H:=restricted_to_actual P c u
  have E:D4FluxChiralRaritaTwoFormRank.contraction
      (D4FluxEightCliffordChiralRealization.gamma (!(!c))) (pack (extendT P c u.1))=0:=by
    simpa only [Bool.not_not] using H
  exact actual_kernel_mode (!c) _ E
theorem real_field_inj (c:Bool):
    Function.Injective (fun u:Sector P c=>fun n:{n:Axis→ℂ // unit n ∧∀i,(n i).im=0}=>fun a=>
      evaluate n.1 (polynomial P c u a)):=by
  intro u v H
  apply restricted_injective P c
  apply restriction_injective (!c)
  exact H
theorem negative_equation (c:Bool) (u:Sector P c) (n:Axis→ℂ) (hn:unit n):
    let W:=polynomial P c u
    let d:=D4FluxRaritaPolynomialFieldJets.data 1 W (true_constraints P c u).1 (true_constraints P c u).2 n
    (∑i,D4FluxAmbientSphereCliffordSplit.intrinsic D4FluxRaritaPolynomialFieldJets.G n i (d.w i))=0 ∧
    D4FluxRaritaHomogeneousSphereJets.sphereDiv d=0 ∧
    ∀a,D4FluxRaritaHomogeneousSphereJets.sphereD d a=(-9/2:ℂ) • d.w a:=by
  have E:=actual_negative 1 (polynomial P c u) (true_constraints P c u).1 (true_constraints P c u).2 n hn
  dsimp only at E ⊢
  convert E using 3 <;>norm_num
end AdS4CFT3.D4FluxRaritaLowestChargedPhysicalDictionary
#print axioms AdS4CFT3.D4FluxRaritaLowestChargedPhysicalDictionary.real_field_inj

import AdS4CFT3.D4FluxRaritaActualTowerRank
import AdS4CFT3.D4FluxRaritaLowestPhysicalPolynomial

/-! # The degree-zero transverse spinor-vector does not exist

A degree-zero homogeneous ambient spinor-vector is constant.
Its tangency contraction vanishes at every coordinate unit normal,
so each constant vector component must be zero. This proves the
absence of the p=0 TT mode directly from the actual polynomial
constraint instead of discarding a formal dimension or a nonphysical
negative Dynkin label. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaNoConstantTransverse
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaPolynomialFieldJets (evaluate evaluate_X)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaLowestPhysicalPolynomial (axisPoint)
open D4FluxRaritaPolynomialGrades (hom)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open D4FluxRaritaActualTowerRank (Kernel)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM_mem CC chiralTangent)
open MvPolynomial

theorem no_constant (w:Axis→F) (h:∀a,hom actual 0 (w a)) (ht:tangency actual w=0):w=0:=by
  funext a c b
  have H:(w a c b).IsHomogeneous 0:=(actual_hom_iff _ 0).mp (h a) c b
  have C0:w a c b=C ((w a c b).coeff 0):=
    totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous Axis).mpr H)
  have E:=congrArg (evaluate (axisPoint a)) ht
  simp only [tangency,map_sum,evaluate_X,map_zero,axisPoint,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at E
  have Z:(evaluate (axisPoint a) (w a)) c b=0:=congrFun (congrFun E c) b
  change eval (axisPoint a) (w a c b)=0 at Z
  rw [C0,eval_C] at Z
  change w a c b=0
  rw [C0,Z,map_zero]
theorem bottom (b:Bool) (w:Kernel 0 b):w=0:=by
  apply Subtype.ext
  funext a
  apply Subtype.ext
  have ht0:chiralTangent grading b (0:ℂ) w.1=0:=w.2
  have ht:=congrArg (fun x:CC grading b ((0:ℂ)+1)=>x.1) ht0
  have E:=no_constant (fun i=>(w.1 i).1)
    (fun i=>((CM_mem grading b 0 _).mp (w.1 i).2).1.1) ht
  exact congrFun E a
end AdS4CFT3.D4FluxRaritaNoConstantTransverse
#print axioms AdS4CFT3.D4FluxRaritaNoConstantTransverse.bottom

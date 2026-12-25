import AdS4CFT3.D4FluxFiniteRowAngularGram

/-! # Inverse Fourier transform for a genuine finite-rank vacuum polynomial

The bulk angular restriction of an arbitrary compact-Weyl-invariant
ABJM vacuum polynomial is a finite sum over its actual nonzero
matrix-coordinate exponents. Independent residual phase rotations
forbid rows with the wrong GNO charge. Testing this function
against one product of allowed single-brane waves and integrating
recovers the precise polynomial coefficient times its known product
of angular norms. The symmetric function is evaluated on unordered
positions, with no assumption of distinct particles or fixed degree. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteVacuumAngularExtraction
open MeasureTheory ABJM Gravity
open scoped ComplexConjugate
open ABJM.Hilbert (Exp Slot Polys chiralCoords physicalChiralCoords chiralCoords_phase chiralCoords_involutive chiralPhase chiral_phase_selection)
open D4FluxFiniteRankVacuumLensAlgebra (invariant value compact_weyl realize on_spheres)
open D4FluxTorusLensRestriction (values unordered)
open D4FluxFiniteRowAngularGram (Rows admissible unpack exponent exponent_injective recover monomial normSq measure orthogonal kernel_integrable on_points)
theorem support {n k:ℕ} [NeZero k] (P:invariant n k) (e:Exp n) (h:e∈P.val.support):admissible k e := by
  apply (chiral_phase_selection n k P.val).mp _ e (MvPolynomial.mem_support_iff.mp h)
  intro g x
  let z:Fin n→C4:=fun i=>chiralCoords (fun j=>x (i,j))
  have B:physicalChiralCoords z=x:=by funext u;exact congrFun (chiralCoords_involutive _) u.2
  have A:physicalChiralCoords (fun i=>g i • z i)=fun u=>chiralPhase (g u.1) u.2*x u:=by
    funext u;change chiralCoords ((g u.1:Circle) • z u.1) u.2=_
    rw [chiralCoords_phase];change _*physicalChiralCoords z u=_;rw [B]
  have E:=(compact_weyl n k P.val).mp P.property (Equiv.refl _) g z
  change MvPolynomial.eval (physicalChiralCoords (fun i=>g i • z i)) P.val=MvPolynomial.eval (physicalChiralCoords z) P.val at E
  rwa [A,B] at E
open Classical in
def term {n k:ℕ} [NeZero k] (e:Exp n) (x:Fin n→Lens k):ℂ:=if h:admissible k e then monomial (unpack e h) x else 0
theorem boundary_expansion {n k:ℕ} [NeZero k] (P:invariant n k) (s:Fin n→SevenSphere):
    realize n k P (unordered k s)=∑e∈P.val.support,P.val.coeff e*term (k:=k) e (fun i=>Quotient.mk'' (s i)) := by
  classical
  rw [on_spheres,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl;intro e h
  rw [term,dif_pos (support P e h),on_points,recover]
theorem expansion {n k:ℕ} [NeZero k] (P:invariant n k) (x:Fin n→Lens k):
    realize n k P (forgetOrdering x)=∑e∈P.val.support,P.val.coeff e*term e x := by
  let s:Fin n→SevenSphere:=fun i=>Quotient.out (x i)
  have E:(fun i=>(Quotient.mk'' (s i):Lens k))=x:=by funext i;exact Quotient.out_eq _
  have B:=boundary_expansion P s;change realize n k P (forgetOrdering (fun i=>Quotient.mk'' (s i)))=_ at B
  rwa [E] at B
theorem inner {n k:ℕ} [NeZero k] (e:Exp n) (H:admissible k e) (v:Rows n k):
    (∫x,term e x*conj (monomial v x) ∂measure k n)=if e=exponent v then normSq v else 0 := by
  classical
  simp only [term,dif_pos H];rw [orthogonal]
  by_cases z:e=exponent v
  · have eq:unpack e H=v:=exponent_injective ((recover e H).trans z)
    simp [z,eq]
  · have ne:unpack e H≠v:=fun E=>z ((recover e H).symm.trans (congrArg exponent E))
    simp [z,ne]
theorem coefficient {n k:ℕ} [NeZero k] (P:invariant n k) (v:Rows n k):
    (∫x,realize n k P (forgetOrdering x)*conj (monomial v x) ∂measure k n)=P.val.coeff (exponent v)*normSq v := by
  classical
  simp_rw [expansion,Finset.sum_mul,mul_assoc]
  have I (e:Exp n) (h:e∈P.val.support):
      Integrable (fun x=>P.val.coeff e*(term e x*conj (monomial v x))) (measure k n):=by
    simp only [term,dif_pos (support P e h)];exact (kernel_integrable (unpack e (support P e h)) v).const_mul _
  rw [integral_finsetSum _ I]
  calc
    _=∑e∈P.val.support,if e=exponent v then P.val.coeff e*normSq v else 0:=by
      apply Finset.sum_congr rfl;intro e h;rw [integral_const_mul,inner e (support P e h)];split_ifs <;>simp
    _=_:=by
      by_cases h:exponent v∈P.val.support
      · simp [h]
      · have z:=MvPolynomial.notMem_support_iff.mp h;simp [h,z]
end AdS4CFT3.D4FluxFiniteVacuumAngularExtraction
#print axioms AdS4CFT3.D4FluxFiniteVacuumAngularExtraction.coefficient

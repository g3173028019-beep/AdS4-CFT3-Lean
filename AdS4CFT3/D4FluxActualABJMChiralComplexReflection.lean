import AdS4CFT3.D4FluxActualABJMChiralMixedComplexStructure
import AdS4CFT3.D4FluxActualFormHopfPullback

/-! # Genuine sphere reflection to the N=2 chiral complex structure

Conjugate exactly the two B complex planes by flipping their
imaginary Cartesian axes. This is a true real unit-sphere
involution, and the polynomial algebra reflection evaluates
at precisely that geometric point. It sends literal same-Y
holomorphic coordinates and monomials to the mixed chiral
ones. The chiral R circle is the conjugated genuine Hopf
rotation, not the physical baryonic Hopf circle for the
A,B complex structure. Its maximal weight is the total
matter degree; physical U(1)_R has half this weight. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralComplexReflection
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (coordinate mode sign)
open D4FluxActualABJMChiralMixedComplexStructure (handed mixedCoord mixedMode)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane positive positive_even positive_odd plane_even plane_odd)
open D4FluxActualFormHopfPullback (polyRotate polyRotate_eval hopf)
def flip (i:Axis):ℝ:=if positive i||handed (plane i) then 1 else -1
theorem flip_sq (i:Axis):flip i^2=1:=by unfold flip;split <;>norm_num
theorem complex_flip_sq (i:Axis):(flip i:ℂ)^2=1:=by exact_mod_cast flip_sq i
theorem flip_even (a:Fin 4):flip (evenAxis a)=1:=by simp [flip,positive_even]
theorem flip_odd (a:Fin 4):flip (oddAxis a)=if handed a then 1 else -1:=by simp [flip,positive_odd,plane_odd]
def sphereReflect (n:Sphere):Sphere:=⟨fun i=>flip i*n.val i,by
  change (∑i:Axis,(flip i*n.val i)^2)=1
  simp_rw [mul_pow,flip_sq,one_mul]
  exact n.property⟩
theorem reflect_point_involutive (n:Sphere):sphereReflect (sphereReflect n)=n:=by
  apply Subtype.ext
  funext i
  change flip i*(flip i*n.val i)=n.val i
  rw [←mul_assoc,←pow_two,flip_sq,one_mul]
def reflectX (i:Axis):P:=C (flip i:ℂ)*X i
def polyReflect:P→ₐ[ℂ]P:=aeval reflectX
theorem reflect_X (i:Axis):polyReflect (X i)=reflectX i:=by simp [polyReflect]
theorem reflect_C (a:ℂ):polyReflect (C a)=C a:=by simp [polyReflect]
theorem reflect_twice_X (i:Axis):polyReflect (polyReflect (X i))=X i:=by
  rw [reflect_X,reflectX,map_mul,reflect_C,reflect_X,reflectX,←mul_assoc,←map_mul,←pow_two,complex_flip_sq,map_one,one_mul]
theorem poly_reflect_involutive (f:P):polyReflect (polyReflect f)=f:=by
  have E:polyReflect.comp polyReflect=AlgHom.id ℂ P:=by
    apply MvPolynomial.algHom_ext
    exact reflect_twice_X
  exact DFunLike.congr_fun E f
theorem reflect_eval (n:Sphere) (f:P):
    eval (complexify n.val) (polyReflect f)=eval (complexify (sphereReflect n).val) f:=by
  induction f using MvPolynomial.induction_on with
  | C a=>simp [reflect_C]
  | add f g hf hg=>simp [map_add,hf,hg]
  | mul_X f i hf=>
    rw [map_mul,map_mul,reflect_X,hf,map_mul]
    simp [reflectX,complexify,sphereReflect,map_mul]
theorem reflect_coordinate (a:Fin 4):polyReflect (coordinate true a)=mixedCoord a:=by
  rw [coordinate,map_add,map_mul,reflect_C,reflect_X,reflect_X,reflectX,reflectX,flip_even,flip_odd]
  unfold mixedCoord coordinate
  cases H:handed a <;>simp [sign,H,map_neg] <;>ring
theorem reflect_mode (e:Ex):polyReflect (mode true e)=mixedMode e:=by
  rw [mode,mixedMode,map_prod]
  exact Finset.prod_congr rfl (fun a _=>by rw [map_pow,reflect_coordinate])
theorem reflect_hom {f:P} {n:ℕ} (h:f.IsHomogeneous n):(polyReflect f).IsHomogeneous n:=by
  have E(i:Axis):(reflectX i).IsHomogeneous 1:=(isHomogeneous_X _ _).C_mul _
  simpa only [polyReflect,one_mul] using h.aeval reflectX E
def chiralRotate (t:ℝ):P→ₐ[ℂ]P:=polyReflect.comp ((polyRotate t).comp polyReflect)
theorem chiral_circle_eval (t:ℝ) (n:Sphere) (f:P):
    eval (complexify n.val) (chiralRotate t f)=
      eval (complexify (sphereReflect (hopf t (sphereReflect n))).val) f:=by
  simp only [chiralRotate,AlgHom.comp_apply]
  rw [reflect_eval,polyRotate_eval,reflect_eval]
theorem chiral_reflect_comm (t:ℝ) (f:P):
    polyReflect (chiralRotate t f)=polyRotate t (polyReflect f):=by
  simp only [chiralRotate,AlgHom.comp_apply,poly_reflect_involutive]
end AdS4CFT3.D4FluxActualABJMChiralComplexReflection
#print axioms AdS4CFT3.D4FluxActualABJMChiralComplexReflection.chiral_circle_eval
#print axioms AdS4CFT3.D4FluxActualABJMChiralComplexReflection.reflect_mode

import AdS4CFT3.D4FluxRealSphereAngularMeasure
import AdS4CFT3.EuclideanRotations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-! # Genuine angular Green identity for scalar rotation derivatives

Use the checked Euclidean plane isometries and the transported
actual angular measure, so every rotation preserves the Hilbert
pairing. Differentiation of the continuous-map orbit in its Banach
norm is transported to L² by the continuous embedding (not an
unjustified pointwise limit under the integral). This gives the
skew-adjoint derivative of every smooth rotation orbit for which
that actual uniform derivative is supplied. Polynomial tests
have the derivative by the polynomial chain rule in that same
Banach space, proven below on the real-ambient sphere model. -/
noncomputable section
namespace AdS4CFT3.D4FluxRealSphereRotationalGreen
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxRealSphereAngularMeasure
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MeasureTheory MvPolynomial SphereInvariance EuclideanRotations
open scoped InnerProductSpace

def rotate (i j:Axis) (t:ℝ):Sphere≃ₜ Sphere:=
  coordinateHomeo.symm.trans ((onSphere (plane i j t)).trans coordinateHomeo)
theorem rotate_preserving (i j:Axis) (t:ℝ):MeasurePreserving (rotate i j t) angular angular:=by
  have A:MeasurePreserving coordinateHomeo.toMeasurableEquiv (volume:Measure Euclidean).toSphere angular:=
    coordinateHomeo.toMeasurableEquiv.measurable.measurePreserving _
  have B:=A.symm
  exact A.comp ((angular_preserving (plane i j t)).comp B)
theorem rotate_zero (i j:Axis) (x:Sphere):rotate i j 0 x=x:=by
  unfold rotate
  simp only [Homeomorph.trans_apply]
  change coordinateHomeo ⟨plane i j 0 (coordinateHomeo.symm x).1,_⟩=x
  have H: (onSphere (plane i j 0)) (coordinateHomeo.symm x)=coordinateHomeo.symm x:=by
    apply Subtype.ext;exact plane_zero i j _
  change coordinateHomeo ((onSphere (plane i j 0)) (coordinateHomeo.symm x))=x
  rw [H,coordinateHomeo.apply_symm_apply]
def pull (i j:Axis) (t:ℝ) (f:C(Sphere,ℂ)):C(Sphere,ℂ):=
  f.comp (rotate i j t).toContinuousMap
theorem pull_zero (i j:Axis) (f:C(Sphere,ℂ)):pull i j 0 f=f:=by
  ext x;exact congrArg f (rotate_zero i j x)
def pair (f g:C(Sphere,ℂ)):ℂ:=inner ℂ (embed f) (embed g)
theorem integral_pair (f g:C(Sphere,ℂ)):pair f g=∫n,inner ℂ (f n) (g n) ∂angular:=by
  rw [pair,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular f,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular g] with n hf hg
  change inner ℂ ((ContinuousMap.toLp 2 angular ℂ f : HilbScalar) n)
    ((ContinuousMap.toLp 2 angular ℂ g : HilbScalar) n)=inner ℂ (f n) (g n)
  rw [hf,hg]
theorem rotation_pair (i j:Axis) (f g:C(Sphere,ℂ)) (t:ℝ):
    pair (pull i j t f) (pull i j t g)=pair f g:=by
  rw [integral_pair,integral_pair]
  exact (rotate_preserving i j t).integral_comp (rotate i j t).measurableEmbedding
    (fun x=>inner ℂ (f x) (g x))
theorem green_rotation (i j:Axis) (f g df dg:C(Sphere,ℂ))
    (hf:HasDerivAt (fun t=>pull i j t f) df 0)
    (hg:HasDerivAt (fun t=>pull i j t g) dg 0):
    pair df g+pair f dg=0:=by
  let T:=embed.restrictScalars ℝ
  have Hf:HasDerivAt (fun t=>T (pull i j t f)) (embed df) 0:=T.hasFDerivAt.comp_hasDerivAt 0 hf
  have Hg:HasDerivAt (fun t=>T (pull i j t g)) (embed dg) 0:=T.hasFDerivAt.comp_hasDerivAt 0 hg
  have E:=Hf.inner ℂ Hg
  have Eq:(fun t=>inner ℂ (T (pull i j t f)) (T (pull i j t g)))=fun _=>pair f g:=funext (rotation_pair i j f g)
  rw [Eq] at E
  have H (f:C(Sphere,ℂ)):T f=embed f:=rfl
  simpa only [pull_zero,H,pair,add_comm] using E.unique (hasDerivAt_const (0:ℝ) (pair f g))

def moved (i j:Axis) (t:ℝ) (a:Axis):C(Sphere,ℂ):=
  if i=j then coord a else
    if a=i then Real.cos t • coord i-Real.sin t • coord j else
    if a=j then Real.sin t • coord i+Real.cos t • coord j else coord a
def velocity (i j a:Axis):C(Sphere,ℂ):=
  (if a=j then coord i else 0)-(if a=i then coord j else 0)
theorem moved_zero (i j a:Axis):moved i j 0 a=coord a:=by
  by_cases hi:a=i <;>by_cases hj:a=j <;>by_cases he:i=j <;>simp_all [moved]
set_option backward.isDefEq.respectTransparency false in
theorem moved_deriv (i j a:Axis):HasDerivAt (fun t=>moved i j t a) (velocity i j a) 0:=by
  by_cases he:i=j
  · subst j;simp only [moved,eq_self,ite_true,velocity,sub_self];exact hasDerivAt_const _ _
  · by_cases hi:a=i
    · subst a
      simpa [moved,velocity,he] using ((Real.hasDerivAt_cos 0).smul_const (coord i)).fun_sub
        ((Real.hasDerivAt_sin 0).smul_const (coord j))
    · by_cases hj:a=j
      · subst a
        simpa [moved,velocity,he,Ne.symm he] using ((Real.hasDerivAt_sin 0).smul_const (coord i)).fun_add
          ((Real.hasDerivAt_cos 0).smul_const (coord j))
      · simp [moved,velocity,he,hi,hj];exact hasDerivAt_const _ _
theorem moved_value (i j a:Axis) (t:ℝ) (n:Sphere):moved i j t a n=coord a (rotate i j t n):=by
  change moved i j t a n=((plane i j t (coordinateHomeo.symm n).1 a:ℝ):ℂ)
  rw [plane_apply]
  have E (k:Axis):(coordinateHomeo.symm n).1 k=n.1 k:=rfl
  unfold moved row
  split_ifs <;> simp [coord,E,Complex.real_smul,D4FluxRaritaHomogeneousSphereRestriction.complexify]

def orbitPoly (i j:Axis) (f:P) (t:ℝ):C(Sphere,ℂ):=aeval (moved i j t) f
def generator (i j:Axis) (f:P):P:=X i*pderiv j f-X j*pderiv i f
theorem orbit_agrees (i j:Axis) (f:P) (t:ℝ):orbitPoly i j f t=pull i j t (evalPoly f):=by
  ext n
  let E:=ContinuousMap.evalAlgHom ℂ ℂ n
  let K:=ContinuousMap.evalAlgHom ℂ ℂ (rotate i j t n)
  change E (aeval (moved i j t) f)=K (aeval coord f)
  rw [comp_aeval_apply,comp_aeval_apply]
  apply congrArg (fun g:Axis→ℂ=>aeval g f)
  funext a;exact moved_value i j a t n

theorem derivative_of_poly (i j:Axis) (f:P):
    HasDerivAt (orbitPoly i j f) (∑a,velocity i j a*evalPoly (pderiv a f)) 0:=by
  classical
  induction f using MvPolynomial.induction_on with
  | C r=>
    simp only [pderiv_C,map_zero,mul_zero,Finset.sum_const_zero]
    have E:orbitPoly i j (C r)=fun _=>algebraMap ℂ C(Sphere,ℂ) r:=by funext t;simp [orbitPoly]
    rw [E]
    exact hasDerivAt_const _ _
  | add f g hf hg=>
    have E:orbitPoly i j (f+g)=(fun t=>orbitPoly i j f t+orbitPoly i j g t):=by
      funext t;simp [orbitPoly]
    rw [E]
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    exact hf.fun_add hg
  | mul_X f a hf=>
    have H:=hf.mul (moved_deriv i j a)
    have E:orbitPoly i j f 0=evalPoly f:=by
      unfold orbitPoly evalPoly;rw [show moved i j 0=coord from funext (moved_zero i j)]
    rw [E,moved_zero] at H
    have Eq:orbitPoly i j (f*X a)=(fun t=>orbitPoly i j f t*moved i j t a):=by
      funext t;simp [orbitPoly]
    rw [Eq]
    have Der:(∑k:Axis,velocity i j k*evalPoly (pderiv k (f*X a)))=
        (∑k:Axis,velocity i j k*evalPoly (pderiv k f))*coord a+
          evalPoly f*velocity i j a:=by
      simp only [pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib,evalPoly,aeval_X]
      rw [Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl;intro k _;ring
      · rw [Finset.sum_eq_single a]
        · simp [pderiv_X_self];ring
        · intro k _ hk;simp [pderiv_X_of_ne (Ne.symm hk)]
        · simp
    rw [Der]
    exact H
theorem poly_deriv (i j:Axis) (f:P):
    HasDerivAt (fun t=>pull i j t (evalPoly f)) (evalPoly (generator i j f)) 0:=by
  have H:=derivative_of_poly i j f
  rw [show orbitPoly i j f=(fun t=>pull i j t (evalPoly f)) from funext (orbit_agrees i j f)] at H
  have E:(∑a,velocity i j a*evalPoly (pderiv a f))=evalPoly (generator i j f):=by
    simp only [velocity,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,generator,map_sub,map_mul,evalPoly,aeval_X]
  rwa [E] at H
end D4FluxRealSphereRotationalGreen
#print axioms AdS4CFT3.D4FluxRealSphereRotationalGreen.green_rotation
#print axioms AdS4CFT3.D4FluxRealSphereRotationalGreen.poly_deriv

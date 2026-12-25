import AdS4CFT3.RenyiCurvature
/-! # First variations of the actual coordinate Ricci contraction for diagonal metrics
No master wave equation, symmetry of the perturbation, background equation, or coordinate
specialization enters the calculus here. The fourth jet index is the *coordinate* direction;
the one-parameter deformation is differentiated separately. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Tensor
open Graviton
/-- Independent zeroth, first and ordered second coordinate jets of each diagonal entry. -/
structure J where
  x:ℝ
  d:I→ℝ
  dd:I→I→ℝ
def affine (g h:I→J)(e:ℝ)(i:I):J:=
  ⟨(g i).x+e*(h i).x,fun a=>(g i).d a+e*(h i).d a,fun a b=>(g i).dd a b+e*(h i).dd a b⟩
def lo(g:I→J)(i j k:I):ℝ:=
  (if i=k then (g i).d j else 0)+(if i=j then (g i).d k else 0)-(if j=k then (g j).d i else 0)
def dlo(g:I→J)(a i j k:I):ℝ:=
  (if i=k then (g i).dd a j else 0)+(if i=j then (g i).dd a k else 0)-(if j=k then (g j).dd a i else 0)
def inv(g:I→J)(i:I):ℝ:=1/(g i).x
def di(g:I→J)(a i:I):ℝ:= -(g i).d a/((g i).x)^2
def dg0(g h:I→J)(i:I):ℝ:= -(h i).x/((g i).x)^2
def dg1(g h:I→J)(a i:I):ℝ:= -(h i).d a/((g i).x)^2+2*(g i).d a*(h i).x/((g i).x)^3
def Γ(g:I→J)(i j k:I):=inv g i*lo g i j k/2
def DΓ(g:I→J)(a i j k:I):=(di g a i*lo g i j k+inv g i*dlo g a i j k)/2
def δΓ(g h:I→J)(i j k:I):=(dg0 g h i*lo g i j k+inv g i*lo h i j k)/2
def δDΓ(g h:I→J)(a i j k:I):=(dg1 g h a i*lo g i j k+di g a i*lo h i j k+
  dg0 g h i*dlo g a i j k+inv g i*dlo h a i j k)/2
def Ric(g:I→J)(j k:I):=(∑i,(DΓ g i i j k-DΓ g k i j i))+
  ∑i,∑m,(Γ g i i m*Γ g m j k-Γ g i k m*Γ g m j i)
def δRic(g h:I→J)(j k:I):=(∑i,(δDΓ g h i i j k-δDΓ g h k i j i))+
  ∑i,∑m,((δΓ g h i i m*Γ g m j k+Γ g i i m*δΓ g h m j k)-
    (δΓ g h i k m*Γ g m j i+Γ g i k m*δΓ g h m j i))
lemma at0(g h:I→J):affine g h 0=g:=by funext i; simp [affine]
lemma lin(a b:ℝ):HasDerivAt (fun e:ℝ=>a+e*b) b 0:=by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
lemma loD(g h:I→J)(i j k:I):HasDerivAt (fun e=>lo (affine g h e) i j k) (lo h i j k) 0:=by
  apply (lin (lo g i j k) (lo h i j k)).congr_of_eventuallyEq;filter_upwards with t
  unfold lo;split_ifs <;> simp [affine] <;> ring
lemma dloD(g h:I→J)(a i j k:I):HasDerivAt (fun e=>dlo (affine g h e) a i j k) (dlo h a i j k) 0:=by
  apply (lin (dlo g a i j k) (dlo h a i j k)).congr_of_eventuallyEq;filter_upwards with t
  unfold dlo;split_ifs <;> simp [affine] <;> ring
lemma invD(g h:I→J){i:I}(nz:(g i).x≠0):HasDerivAt (fun e=>inv (affine g h e) i) (dg0 g h i) 0:=by
  have n:(g i).x+0*(h i).x≠0:=by simpa
  simpa [inv,affine,dg0] using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div (lin (g i).x (h i).x) n
lemma diD(g h:I→J)(a:I){i:I}(nz:(g i).x≠0):HasDerivAt (fun e=>di (affine g h e) a i) (dg1 g h a i) 0:=by
  have n:(g i).x+0*(h i).x≠0:=by simpa
  apply (((lin ((g i).d a) ((h i).d a)).neg).fun_div ((lin (g i).x (h i).x).fun_pow 2) (pow_ne_zero 2 n)).congr_deriv
  simp [dg1];field_simp [nz] <;> ring
lemma ΓD(g h:I→J){i:I}(nz:(g i).x≠0)(j k:I):HasDerivAt (fun e=>Γ (affine g h e) i j k) (δΓ g h i j k) 0:=by
  simpa only [Γ,δΓ,at0] using ((invD g h nz).fun_mul (loD g h i j k)).div_const 2
lemma DΓD(g h:I→J)(a:I){i:I}(nz:(g i).x≠0)(j k:I):HasDerivAt (fun e=>DΓ (affine g h e) a i j k) (δDΓ g h a i j k) 0:=by
  apply ((((diD g h a nz).fun_mul (loD g h i j k)).fun_add ((invD g h nz).fun_mul (dloD g h a i j k))).div_const 2).congr_deriv
  simp only [at0,δDΓ];ring
/-- Algebraic first variation equals the true derivative of the nonlinear Ricci contraction. -/
theorem actual(g h:I→J)(nz:∀i,(g i).x≠0)(j k:I):
    HasDerivAt (fun e=>Ric (affine g h e) j k) (δRic g h j k) 0:=by
  unfold Ric δRic
  apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum;intro i _;exact (DΓD g h i (nz i) j k).fun_sub (DΓD g h k (nz i) j i)
  · apply HasDerivAt.fun_sum;intro i _;apply HasDerivAt.fun_sum;intro m _
    simpa only [at0] using (((ΓD g h (nz i) i m).fun_mul (ΓD g h (nz m) j k)).fun_sub ((ΓD g h (nz i) k m).fun_mul (ΓD g h (nz m) j i)))
end AdS4CFT3.Renyi.Shape.Tensor

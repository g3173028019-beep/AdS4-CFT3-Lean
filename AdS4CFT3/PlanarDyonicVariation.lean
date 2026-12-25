import AdS4CFT3.PlanarDyonicKubo
/-! # First variation of the two actual Maxwell forms, not the nonlinear wave ansatz
A perturbed raised time--radial density contains the quadratic term H A′; it
cannot be used as a new exact solution. We isolate its true Fréchet coefficient
along the amplitude ray. The exact stress invariance then differentiates. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex
def pulse(A B C D:ℂ):Two:=⟨0,A,B,0,C,D⟩
def tangent (μ f H U E x y:ℂ):Pair:=
  ⟨pulse (-x*E) (-y*E) (-y*U) (x*U),
   pulse (-x*U) (-y*U) (-y*(f*U+E-μ*H)) (x*(f*U+E-μ*H))⟩
def base(μ:ℂ):Pair:=⟨⟨μ,0,0,0,0,0⟩,⟨-μ,0,0,0,0,0⟩⟩
def extra(H U x y:ℂ):Pair:=⟨⟨0,0,0,0,0,0⟩,⟨-(x^2+y^2)*H*U,0,0,0,0,0⟩⟩
def plus(c s:ℂ)(a b:Pair):Pair:=⟨lin c s a.F b.F,lin c s a.J b.J⟩
def elRay(μ f H U E x y e:ℂ):=el μ f (e*H) (e*U) (e*E) x y
theorem ray(μ f H U E x y e:ℂ):
    elRay μ f H U E x y e=plus 1 e (base μ) (plus 1 e (tangent μ f H U E x y) (extra H U x y)):=by
  unfold elRay el metricPair;rw [Hodge_coeffs]
  simp only [plus,base,extra,tangent,pulse,lin];congr 1 <;> congr 1 <;> ring
def pairEntry (z:Bool)(p:Pair)(i j:I4):=if z then entry p.J i j else entry p.F i j
lemma component (z:Bool)(a b:Pair)(c s:ℂ)(i j:I4):
    pairEntry z (plus c s a b) i j=c*pairEntry z a i j+s*pairEntry z b i j:=by cases z <;> exact entry_lin _ _ _ _ _ _
lemma first_variation(μ f H U E x y:ℂ)(z:Bool)(i j:I4):
    HasDerivAt (fun e:ℝ=>pairEntry z (elRay μ f H U E x y e) i j) (pairEntry z (tangent μ f H U E x y) i j) 0:=by
  have w:HasDerivAt (fun e:ℝ=>(e:ℂ)) 1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  simp_rw [ray,component,one_mul]
  simpa using (hasDerivAt_const (0:ℝ) (pairEntry z (base μ) i j)).fun_add (w.fun_mul
    ((hasDerivAt_const (0:ℝ) (pairEntry z (tangent μ f H U E x y) i j)).fun_add (w.mul_const (pairEntry z (extra H U x y) i j))))
lemma exact_boundary(μ f H U E x y c s:ℂ):
    let p:=rotate c s (tangent μ f H U E x y)
    let q:=rotate c s (el μ f H U E x y)
    (Ex p=Ex q ∧ Ey p=Ey q ∧ Jx p=Jx q ∧ Jy p=Jy q) ∧
    rho (rotate c s (base μ))=c*μ ∧ magnetic (rotate c s (base μ))=s*μ:=by
  obtain ⟨ex,ey,jx,jy⟩:=rotate_electric μ f H U E c s x y
  dsimp only
  rw [ex,ey,jx,jy];simp only [rho,magnetic,Ex,Ey,Jx,Jy,rotate,lin,swap,tangent,base,pulse]
  exact ⟨⟨by ring,by ring,by ring,by ring⟩,by ring,by ring⟩
def harmonic(w v:ℝ):=Complex.exp ((-I*(w:ℂ))*(v:ℂ))
lemma harmonicD(w v:ℝ):HasDerivAt (harmonic w) ((-I*w)*harmonic w v) v:=by
  have h:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 v:=by simpa using (hasDerivAt_id' v).ofReal_comp
  apply ((h.const_mul (-I*(w:ℂ))).cexp).congr_deriv;unfold harmonic;ring
abbrev blk(χ V W Y U:ℝ→ℂ)(p:X):Two:=pulse (χ (p 0)*V (p 1)) (χ (p 0)*W (p 1)) (χ (p 0)*Y (p 1)) (χ (p 0)*U (p 1))
def divT(T:X→Two)(p:X)(i:I4):=∑j:I4,part j (fun v=>entry (T v) j i) p
def DiffT(T:X→Two)(p:X):Prop:=∀j i,DifferentiableAt ℝ (fun t=>entry (T (Function.update p j t)) j i) (p j)
lemma blockDiff(χ V W Y U:ℝ→ℂ){p:X}(dχ:DifferentiableAt ℝ χ (p 0))(dY:DifferentiableAt ℝ Y (p 1))(dU:DifferentiableAt ℝ U (p 1)):
    DiffT (blk χ V W Y U) p:=by
  intro j i;fin_cases j <;> fin_cases i <;> norm_num [blk,pulse,entry,Function.update] <;> fun_prop
lemma blockDiv(χ V W Y U:ℝ→ℂ){p:X}{χ' Y' U':ℂ}(dχ:HasDerivAt χ χ' (p 0))(dY:HasDerivAt Y Y' (p 1))(dU:HasDerivAt U U' (p 1))(i:I4):
    divT (blk χ V W Y U) p i=if i=2 then χ'*V (p 1)+χ (p 0)*U' else if i=3 then χ'*W (p 1)-χ (p 0)*Y' else 0:=by
  fin_cases i <;> norm_num [divT,Fin.sum_univ_four,part,blk,pulse,entry,Function.update]
    <;> try simp [deriv_const_mul_field,deriv_mul_const_field,dχ.deriv,dU.deriv,dY.deriv]
  all_goals try ring
end AdS4CFT3.Planar.Dyon

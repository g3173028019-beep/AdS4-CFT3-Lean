import AdS4CFT3.RenyiShapeTensorJet
/-! # From coordinate partial derivatives to the Ricci jet used in the shape calculation
The two independent rotated spatial coordinates u,w enter only through ρ=u+w.
Translating either coordinate translates ρ; this does not identify or discard
their distinct tensor indices. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Tensor
open Graviton Filter
open scoped Topology
structure Point where
  r:ℝ
  τ:ℝ
  ρ:ℝ
def step(x:Point)(i:I)(t:ℝ):Point:=
  ⟨x.r+(if i=0 then t else 0),x.τ+(if i=1 then t else 0),x.ρ+(if i=2 ∨ i=3 then t else 0)⟩
@[simp] lemma atOrigin(x:Point)(i:I):step x i 0=x:=by simp [step]
/-- All actual first and ordered second derivatives of this component at this point. -/
structure Coords(A:Point→J)(x:Point):Prop where
  first:∀i,HasDerivAt (fun t=>(A (step x i t)).x) ((A x).d i) 0
  second:∀i j,HasDerivAt (fun t=>(A (step x i t)).d j) ((A x).dd i j) 0
def rows(G:I→Point→J)(x:Point)(i:I):=G i x
lemma lower_coord{G:I→Point→J}{x:Point}(hc:∀i,Coords (G i) x)(a i j k:I):
    HasDerivAt (fun t=>lo (rows G (step x a t)) i j k) (dlo (rows G x) a i j k) 0:=by
  have z(p:Prop)[Decidable p](m n:I):HasDerivAt (fun t=>if p then (G m (step x a t)).d n else 0)
      (if p then (G m x).dd a n else 0) 0:=by split_ifs <;> first | exact (hc m).second a n | exact hasDerivAt_const 0 0
  exact ((z (i=k) i j).fun_add (z (i=j) i k)).fun_sub (z (j=k) j i)
lemma christoffel_coord{G:I→Point→J}{x:Point}(hc:∀i,Coords (G i) x)(a i j k:I)(nz:(G i x).x≠0):
    HasDerivAt (fun t=>Γ (rows G (step x a t)) i j k) (DΓ (rows G x) a i j k) 0:=by
  have h:HasDerivAt (fun t=>inv (rows G (step x a t)) i) (di (rows G x) a i) 0:=by
    have n:(G i (step x a 0)).x≠0:=by simpa
    simpa [inv,di,rows] using (hasDerivAt_const 0 (1:ℝ)).fun_div ((hc i).first a) n
  simpa only [Γ,DΓ,atOrigin] using (h.fun_mul (lower_coord hc a i j k)).div_const 2
def coordinateRic(G:I→Point→J)(x:Point)(j k:I):ℝ:=
  (∑i,(deriv (fun t=>Γ (rows G (step x i t)) i j k) 0-deriv (fun t=>Γ (rows G (step x k t)) i j i) 0))+
    ∑i,∑m,(Γ (rows G x) i i m*Γ (rows G x) m j k-Γ (rows G x) i k m*Γ (rows G x) m j i)
theorem realization{G:I→Point→J}{x:Point}(hc:∀i,Coords (G i) x)(nz:∀i,(G i x).x≠0)(j k:I):
    coordinateRic G x j k=Ric (rows G x) j k:=by
  unfold coordinateRic Ric;simp_rw [(christoffel_coord hc _ _ _ _ (nz _)).deriv]
def deform(A B:I→Point→J)(e:ℝ)(i:I)(x:Point):=affine (rows A x) (rows B x) e i
lemma coords_deform{A B:I→Point→J}{x:Point}(ca:∀i,Coords (A i) x)(cb:∀i,Coords (B i) x)(e:ℝ)(i:I):
    Coords (deform A B e i) x:=by
  constructor
  · intro j;exact ((ca i).first j).fun_add (((cb i).first j).const_mul e)
  · intro j k;exact ((ca i).second j k).fun_add (((cb i).second j k).const_mul e)
theorem exact_variation{A B:I→Point→J}{x:Point}(ca:∀i,Coords (A i) x)(cb:∀i,Coords (B i) x)
    (nz:∀i,(A i x).x≠0)(j k:I):
    HasDerivAt (fun e=>coordinateRic (deform A B e) x j k) (δRic (rows A x) (rows B x) j k) 0:=by
  apply (actual _ _ nz j k).congr_of_eventuallyEq
  have h:∀ᶠ e:ℝ in 𝓝 0,∀i,(deform A B e i x).x≠0:=by
    apply eventually_all.mpr;intro i
    have p:=((lin (A i x).x (B i x).x).continuousAt.eventually_ne (show (A i x).x+(0:ℝ)*(B i x).x≠0 by simpa using nz i))
    exact p
  filter_upwards [h] with e he using realization (coords_deform ca cb e) he j k
end AdS4CFT3.Renyi.Shape.Tensor

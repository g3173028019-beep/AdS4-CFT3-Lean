import AdS4CFT3.CP2FormBand
import Mathlib.MeasureTheory.Function.Holder
/-! L² horizontal equivariant one-forms are defined in the ambient Hopf
model using actual bounded multiplication on L²(S⁵). The horizontal
polynomial filtration is dense in this full space; no smooth
completeness assumption or spectrum of a one-form is used. -/
noncomputable section
namespace AdS4CFT3.CP2FormL2
open CP2OneForm CP2FormBand ProjectiveSphere ProjectiveSectionL2 ProjectiveBiform MeasureTheory MvPolynomial
open scoped ENNReal
abbrev U:=ProjectiveSectionL2.H 2
abbrev VecL:=Fin 3→U
abbrev μ:=angularMeasure 2
def M (p:P):U→L[ℂ]U:=(ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2
  (ContinuousMap.toLp ⊤ μ ℂ (spherePoly 2 p))
theorem mul_poly (p q:P):M p (poly 2 q)=poly 2 (p*q):=by
 apply Lp.ext
 let f:=ContinuousMap.toLp ⊤ μ ℂ (spherePoly 2 p)
 let g:=poly 2 q
 have e:((M p g):Sphere 2→ℂ)=ᵐ[μ] fun x=>f x*g x:=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder f g
 have F:=ContinuousMap.coeFn_toLp (p:=⊤) (𝕜:=ℂ) μ (spherePoly 2 p)
 have G:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (spherePoly 2 q)
 have K:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (spherePoly 2 (p*q))
 change (M p g:Sphere 2→ℂ)=ᵐ[μ] _
 filter_upwards [e,F,G,K] with x m a b c
 change f x=_ at a;change g x=_ at b;change poly 2 (p*q) x=_ at c
 rw [m,a,b,c,map_mul];rfl
theorem radius_one (p:P):poly 2 (rho*p)=poly 2 p:=by
 change embed 2 (spherePoly 2 (rho*p))=_;rw [map_mul,sphere_radius_one,one_mul];rfl
/-- ∑zᵢvᵢ=0 in actual L², with each vᵢ of Hopf weight −1. -/
def Horizontal (v:VecL):Prop:=(∑i,M (z i) (v i))=0
def Equivariant (v:VecL):Prop:=∀i,v i∈sector 2 (-1)
def realize {m:ℕ} (v:Level m):VecL:=fun i=>poly 2 (val v i)
theorem geometric {m:ℕ} (v:Level m):Horizontal (realize v) ∧ Equivariant (realize v):=by
 constructor
 · simp only [Horizontal,realize,mul_poly,←map_sum]
   change poly 2 (radial (val v))=0;rw [horizontal,map_zero]
 · intro i;have h:=charged 2 (v.val i).property
   rw [show (m:ℤ)-(m+1:ℕ)= -1 by omega] at h;exact h
def projP (i:Fin 3) (f:P):V:=fun j=>rho*(if i=j then f else 0)-w j*(z i*f)
def projOne (i:Fin 3):U→L[ℂ]VecL:=ContinuousLinearMap.pi fun j=>
 (if i=j then ContinuousLinearMap.id ℂ U else 0)-(M (w j)).comp (M (z i))
theorem proj_apply (i j:Fin 3) (u:U):projOne i u j=(if i=j then u else 0)-M (w j) (M (z i) u):=by
 by_cases H:i=j <;> simp [projOne,H]
theorem proj_horizontal (i:Fin 3) (f:P):radial (projP i f)=0:=by
 fin_cases i <;> simp [projP,radial,rho,mixedRadius,Fin.sum_univ_three] <;> ring
def test {m:ℕ} (i:Fin 3) (f:Bi m (m+1)):Level (m+1):=
 ⟨fun j=>⟨projP i f.val j,(Bi (m+1) (m+2)).sub_mem (mixed_raise_mem 2 (by split_ifs <;> simp [f.property]))
   (mulW (mulZ f.property i) j)⟩,Subtype.ext (proj_horizontal i f.val)⟩
theorem projected_test {m:ℕ} (i:Fin 3) (f:Bi m (m+1)):projOne i (poly 2 f.val)=realize (test i f):=by
 funext j;change _=poly 2 (projP i f.val j)
 rw [proj_apply,mul_poly,mul_poly,projP,map_sub,radius_one];split_ifs <;> simp
theorem sum_projection (u:VecL) (h:Horizontal u):(∑i,projOne i (u i))=u:=by
 funext j;simp only [Finset.sum_apply,proj_apply,Finset.sum_sub_distrib,←map_sum]
 change (∑i,if i=j then u i else 0)-M (w j) (∑i,M (z i) (u i))=u j
 rw [h,map_zero,sub_zero];simp
theorem dense (W:Submodule ℂ VecL) (hc:IsClosed (W:Set VecL))
 (hw:∀m (v:Level m),realize v∈W) (u:VecL) (he:Equivariant u) (hh:Horizontal u):u∈W:=by
 have all (i:Fin 3) (x:sector 2 (-1)):projOne i x.val∈W:=by
  let L:sector 2 (-1)→L[ℂ]VecL:=(projOne i).comp (sector 2 (-1)).subtypeL
  let N:=W.comap L.toLinearMap
  have nc:IsClosed (N:Set (sector 2 (-1))):=hc.preimage L.continuous
  letI:CompleteSpace N:=nc.completeSpace_coe
  have full:N=⊤:=by
   apply Submodule.orthogonal_eq_bot_iff.mp
   apply eq_bot_iff.mpr;intro q hq;change q=0;apply Subtype.ext
   apply all_tests 2 q.val
   intro a b v;by_cases H:(-1:ℤ)=(a:ℤ)-b
   · have B:b=a+1:=by omega
     subst b
     have ch:=charged 2 v.val.property;rw [←H] at ch
     let v':sector 2 (-1):=⟨poly 2 v.val.val,ch⟩
     have inN:v'∈N:=by change projOne i (poly 2 v.val.val)∈W;rw [projected_test];apply hw
     exact (Submodule.mem_orthogonal' _ _).mp hq v' inN
   · exact charge_orthogonal 2 H q.property (charged 2 v.val.property)
  have t:x∈N:=by rw [full];trivial
  exact t
 rw [←sum_projection u hh];exact W.sum_mem fun i _=>all i ⟨u i,he i⟩
end AdS4CFT3.CP2FormL2
#print axioms AdS4CFT3.CP2FormL2.dense

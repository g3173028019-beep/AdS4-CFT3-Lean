import AdS4CFT3.TwistedFlavorJacobi
import Mathlib.Algebra.DualNumber
/-! # First jets for finite flavor-response formulae
Mathlib's standard complex dual-number algebra is used. Division is
implemented as multiplication by the inverse and *requires* the actual
base denominator to be nonzero. The determinant jet is the genuine
adjugate trace, including at singular matrices. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Matrix
abbrev Jt:=DualNumber ℂ
def Tracks (f:ℂ→ℂ)(x:Jt):Prop:=f 0=x.fst ∧ HasDerivAt f x.snd 0
namespace Tracks
theorem constant (a:ℂ):Tracks (fun _=>a) (algebraMap ℂ Jt a):=⟨rfl,hasDerivAt_const ..⟩
theorem zero:Tracks (fun _=>0) 0:=constant 0
theorem one:Tracks (fun _=>1) 1:=constant 1
theorem add {f g:ℂ→ℂ}{a b:Jt}(hf:Tracks f a)(hg:Tracks g b):Tracks (fun t=>f t+g t) (a+b):=⟨congrArg₂ (·+·) hf.1 hg.1,hf.2.add hg.2⟩
theorem sub {f g:ℂ→ℂ}{a b:Jt}(hf:Tracks f a)(hg:Tracks g b):Tracks (fun t=>f t-g t) (a-b):=⟨congrArg₂ (·-·) hf.1 hg.1,hf.2.sub hg.2⟩
theorem neg {f:ℂ→ℂ}{a:Jt}(hf:Tracks f a):Tracks (fun t=> -f t) (-a):=⟨congrArg Neg.neg hf.1,hf.2.neg⟩
theorem mul {f g:ℂ→ℂ}{a b:Jt}(hf:Tracks f a)(hg:Tracks g b):Tracks (fun t=>f t*g t) (a*b):=by
  refine ⟨congrArg₂ (·*·) hf.1 hg.1,(hf.2.mul hg.2).congr_deriv ?_⟩
  rw [DualNumber.snd_mul,hf.1,hg.1];ring
theorem inv {f:ℂ→ℂ}{a:Jt}(hf:Tracks f a)(nz:f 0≠0):Tracks (fun t=>(f t)⁻¹) a⁻¹:=by
  refine ⟨congrArg Inv.inv hf.1,(hf.2.inv nz).congr_deriv ?_⟩
  change (-a.snd)/(f 0)^2= -(a.fst⁻¹*a.snd*a.fst⁻¹)
  rw [hf.1];ring
theorem pow {f:ℂ→ℂ}{a:Jt}(hf:Tracks f a)(n:ℕ):Tracks (fun t=>f t^n) (a^n):=by
  induction n with
  | zero=>simpa using one
  | succ n ih=>simpa only [pow_succ] using ih.mul hf
theorem sum {ι:Type*}(S:Finset ι)(f:ι→ℂ→ℂ)(a:ι→Jt)(h:∀i∈S,Tracks (f i) (a i)):
    Tracks (fun t=>∑i∈S,f i t) (∑i∈S,a i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using zero
  | insert i S ne ih=>
    simpa only [sum_insert ne] using (h i (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem prod {ι:Type*}(S:Finset ι)(f:ι→ℂ→ℂ)(a:ι→Jt)(h:∀i∈S,Tracks (f i) (a i)):
    Tracks (fun t=>∏i∈S,f i t) (∏i∈S,a i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using one
  | insert i S ne ih=>
    simpa only [prod_insert ne] using (h i (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem det {ι:Type*}[Fintype ι][DecidableEq ι](M:ℂ→Matrix ι ι ℂ)(a:Matrix ι ι Jt)(h:∀i j,Tracks (fun t=>M t i j) (a i j)):
    Tracks (fun t=>(M t).det) a.det:=by
  simp only [Matrix.det_apply']
  apply sum;intro σ _
  have k:Tracks (fun _:ℂ=>(Int.cast (R:=ℂ) (Equiv.Perm.sign σ:ℤ))) (↑(Equiv.Perm.sign σ:ℤ):Jt):=by simpa only [map_intCast] using constant (↑(Equiv.Perm.sign σ:ℤ):ℂ)
  apply k.mul;apply prod;intro i _;exact h (σ i) i
theorem det_vel {ι:Type*}[Fintype ι][DecidableEq ι](a:Matrix ι ι Jt):
    a.det.snd=Matrix.trace (Matrix.of (fun i j=>(a i j).snd)*(Matrix.of (fun i j=>(a i j).fst)).adjugate):=by
  let M:ℂ→Matrix ι ι ℂ:=fun t i j=>(a i j).fst+t*(a i j).snd
  have h(i j:ι):Tracks (fun t=>M t i j) (a i j):=by
    refine ⟨by simp [M],?_⟩;simpa [M] using ((hasDerivAt_id' (0:ℂ)).mul_const (a i j).snd).const_add (a i j).fst
  have d:=jacobi_path (M:=fun t i j=>M t i j) (fun i j=>(h i j).2)
  have fe:(fun s:ℂ=>(Matrix.of (fun i j=>M s i j)).det)=(fun s=>(M s).det):=by
    funext s;congr 1
  have ze:Matrix.of (fun i j=>M 0 i j)=Matrix.of (fun i j=>(a i j).fst):=by ext i j;exact (h i j).1
  change HasDerivAt (fun s:ℂ=>(Matrix.of (fun i j=>M s i j)).det) (Matrix.trace (Matrix.of (fun i j=>(a i j).snd)*(Matrix.of (fun i j=>M 0 i j)).adjugate)) 0 at d
  rw [fe,ze] at d;exact (det M a h).2.unique d
end Tracks
#print axioms Tracks.det_vel
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical

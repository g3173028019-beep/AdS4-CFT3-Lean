import AdS4CFT3.D4FluxQuarticAngularWaves
import AdS4CFT3.D4FluxCompleteIndexWeightOne

/-! The normalized two-node Haar projector, its degree-by-degree center
selection on the actual quartic oscillator expansion, and the finite Pauli
contribution. A continuous compact-angle polynomial permits passing through
each finite sum; no asymptotic matrix or large-N factorization is used. -/
noncomputable section
namespace AdS4CFT3.D4FluxQuarticColorProjection
open MeasureTheory
open D4FluxQuarticColorDeterminant (B F scalars spin Osc w grade_charge spin_charge orientation)
open D4FluxQuarticAngularWaves (first zero linear edgeTrace fundamentalWeight)
open D4FluxGaugeCenterSelection (Covariant)
open D4FluxIndexHaarProjection (Holonomy probability cont)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxUnitChargeScalarPair (boson degree)
abbrev Angle (n:ℕ):=Holonomy (Color n)
def I {n:ℕ} (f:Angle n→ℂ):ℂ:=((n.factorial:ℂ)^2)⁻¹*(∫x,density x*f x ∂probability (Color n))
theorem density_cont (n:ℕ):Continuous (@density n):=continuous_finsetProd _ (fun j _=>continuous_const.sub (cont _))
theorem integrable {n:ℕ} {f:Angle n→ℂ} (h:Continuous f):Integrable (fun x=>density x*f x) (probability (Color n)):=
  ((density_cont n).mul h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem smul {n:ℕ} (c:ℂ) (f:Angle n→ℂ):I (fun x=>c*f x)=c*I f:=by
  simp only [I,show ∀x:Angle n,density x*(c*f x)=c*(density x*f x) by intro x;ring,integral_const_mul];ring
theorem sum {n:ℕ} {A:Type*} (s:Finset A) (f:A→Angle n→ℂ) (H:∀a∈s,Continuous (f a)):
    I (fun x=>∑a∈s,f a x)=∑a∈s,I (f a) := by
  simp only [I,Finset.mul_sum,integral_finsetSum _ (fun a h=>integrable (H a h))]
theorem add {n:ℕ} (f g:Angle n→ℂ) (H:Continuous f) (K:Continuous g):I (fun x=>f x+g x)=I f+I g := by
  simp only [I,mul_add,integral_add (integrable H) (integrable K)]
theorem sub {n:ℕ} (f g:Angle n→ℂ) (H:Continuous f) (K:Continuous g):I (fun x=>f x-g x)=I f-I g := by
  simp only [I,mul_sub,integral_sub (integrable H) (integrable K)]
theorem kill {n:ℕ} {q:ℤ} {f:Angle n→ℂ} (H:q≠0) (K:Covariant q f):I f=0:=by rw [I,D4FluxGaugeCenterSelection.with_density H K,mul_zero]
theorem weight_cont {n:ℕ} (o:Bool) (u:ℂ) (a:Osc n):Continuous (w o u a):=continuous_const.mul (cont _)
theorem spin_cont {n:ℕ} (o:Bool) (u:ℂ):Continuous (spin (n:=n) o u):=continuous_finsetSum _ (fun a _=>weight_cont o u a)
theorem coeff_product {X A:Type*} [TopologicalSpace X] (S:Finset A) (p:A→X→Polynomial ℂ)
    (h:∀a j,Continuous (fun x=>(p a x).coeff j)) (j:ℕ):Continuous (fun x=>(∏a∈S,p a x).coeff j) := by
  classical
  induction S using Finset.induction generalizing j with
  | empty=>simp;exact continuous_const
  | insert a s N ih=>
    simp only [Finset.prod_insert N,Polynomial.coeff_mul]
    exact continuous_finsetSum _ (fun u _=>(h a u.1).mul (ih u.2))
theorem coeff_cont {n:ℕ} (o:Bool) (u:ℂ) (j:ℕ):Continuous (fun x:Angle n=>(scalars o u x).coeff j):=by
  apply coeff_product (p:=fun a x=>boson 4 (w o u a x))
  intro a t;simp only [degree];split_ifs;exact (weight_cont o u a).pow t;exact continuous_const
theorem bosonic {n:ℕ} (r s:ℂ):
    I (fun x:Angle n=>(B r s x).coeff 4)=I (fun x:Angle n=>(scalars true r x).coeff 2*(scalars false s x).coeff 2) := by
  let G (i:ℕ) (x:Angle n):=(scalars true r x).coeff i*(scalars false s x).coeff (4-i)
  have C (i:ℕ):Continuous (G i):=(coeff_cont _ _ _).mul (coeff_cont _ _ _)
  have e (x:Angle n):(B r s x).coeff 4=∑i∈Finset.range 5,G i x:=by
    rw [B,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(scalars true r x).coeff i*(scalars false s x).coeff j)]
  simp_rw [e];rw [sum _ G (fun a _=>C a),Finset.sum_eq_single 2]
  · intro i H K;have j: i<5:=Finset.mem_range.mp H
    apply kill (q:=(i:ℤ)*1+((4-i:ℕ):ℤ)*(-1))
    · omega
    · exact D4FluxGaugeCenterSelection.product (grade_charge true i r) (grade_charge false (4-i) s)
  · simp
theorem diagonal {n:ℕ} (o:Bool) (r s:ℂ):I (fun x:Angle n=>spin o r x*spin o s x)=0 := by
  apply kill (q:=orientation o+orientation o)
  · cases o <;>decide
  · exact D4FluxGaugeCenterSelection.product (spin_charge o r) (spin_charge o s)
theorem meson (n:ℕ) (u v:ℂ):I (fun x:Angle (n+1)=>spin true u x*spin false v x)=fundamentalWeight u*fundamentalWeight v := by
  have e (x:Angle (n+1)):spin true u x*spin false v x=(fundamentalWeight u*fundamentalWeight v)*(edgeTrace 1 x*edgeTrace (-1) x):=by
    rw [linear,linear];simp [orientation];ring
  simp_rw [e];rw [smul,I,D4FluxQuarticAngularWaves.mixed]
  have H:((n+1).factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
theorem pauli (n:ℕ) (r s:ℂ):I (fun x:Angle (n+1)=>F r s x*(B r s x).coeff 1)=(fundamentalWeight r)^2+(fundamentalWeight s)^2 := by
  let a:=@spin (n+1) true s;let b:=@spin (n+1) false r
  let c:=@spin (n+1) true r;let d:=@spin (n+1) false s
  have E (x:Angle (n+1)):F r s x*(B r s x).coeff 1=(a x*c x+b x*d x)+(a x*d x+c x*b x):=by
    rw [B,D4FluxPerturbativeFirstLetters.linear_product,first,first,zero,zero]
    unfold F;dsimp only [a,b,c,d];ring
  have A:Continuous a:=spin_cont _ _
  have B':Continuous b:=spin_cont _ _
  have C:Continuous c:=spin_cont _ _
  have D:Continuous d:=spin_cont _ _
  simp_rw [E];rw [add (fun x=>a x*c x+b x*d x) (fun x=>a x*d x+c x*b x) ((A.mul C).add (B'.mul D)) ((A.mul D).add (C.mul B')),
    add (fun x=>a x*c x) (fun x=>b x*d x) (A.mul C) (B'.mul D),add (fun x=>a x*d x) (fun x=>c x*b x) (A.mul D) (C.mul B')]
  simp only [a,b,c,d,diagonal,meson];ring
end AdS4CFT3.D4FluxQuarticColorProjection
#print axioms AdS4CFT3.D4FluxQuarticColorProjection.pauli

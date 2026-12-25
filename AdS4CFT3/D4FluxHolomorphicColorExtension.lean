import AdS4CFT3.D4FluxHolomorphicDressingSpace

/-! # Extending holomorphic color laws from the physical unitary group

Over compact unitary color, arbitrary functions have many invariants
that are not chiral polynomials. Conversely it is not legitimate to
assume complex gauge symmetry of the action. For polynomial matrix
entries only, unitary equality extends to all complex matrices. This
is the precise tool needed to classify the two-flavor covariants; it
does not analytically continue the Hilbert norm or the Hamiltonian. -/
noncomputable section
namespace AdS4CFT3.D4FluxHolomorphicColorExtension
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental phaseUnitary)
open D4FluxHolomorphicSingleLetter (Entry biunitary phase_ext)
def regular {ι:Type*} (f:(ι→ℂ)→ℂ):Prop:=∃p:MvPolynomial ι ℂ,∀v,MvPolynomial.eval v p=f v
theorem const {ι:Type*} (c:ℂ):regular (fun _:ι→ℂ=>c):=⟨MvPolynomial.C c,by simp⟩
theorem coord {ι:Type*} (i:ι):regular (fun v:ι→ℂ=>v i):=⟨MvPolynomial.X i,by simp⟩
theorem add {ι:Type*} {f g:(ι→ℂ)→ℂ} (u:regular f) (v:regular g):
    regular (fun x=>f x+g x):=by obtain ⟨P,h⟩:=u;obtain ⟨Q,k⟩:=v;exact ⟨P+Q,by simp [h,k]⟩
theorem mul {ι:Type*} {f g:(ι→ℂ)→ℂ} (u:regular f) (v:regular g):
    regular (fun x=>f x*g x):=by obtain ⟨P,h⟩:=u;obtain ⟨Q,k⟩:=v;exact ⟨P*Q,by simp [h,k]⟩
theorem sub {ι:Type*} {f g:(ι→ℂ)→ℂ} (u:regular f) (v:regular g):
    regular (fun x=>f x-g x):=by obtain ⟨P,h⟩:=u;obtain ⟨Q,k⟩:=v;exact ⟨P-Q,by simp [h,k]⟩
theorem pw {ι:Type*} {f:(ι→ℂ)→ℂ} (u:regular f) (p:ℕ):regular (fun x=>f x^p):=by
  obtain ⟨P,h⟩:=u;exact ⟨P^p,by simp [h]⟩
theorem sum {ι κ:Type*} [Fintype κ] {f:κ→(ι→ℂ)→ℂ} (u:∀t,regular (f t)):
    regular (fun x=>∑t,f t x):=by choose p h using u;exact ⟨∑t,p t,by simp [h]⟩
theorem substitution {ι κ:Type*} {f:(κ→ℂ)→ℂ} {g:(ι→ℂ)→κ→ℂ}
    (u:regular f) (v:∀t,regular (fun x=>g x t)):regular (fun x=>f (g x)):=by
  obtain ⟨F,h⟩:=u;choose G e using v
  refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C G F,fun x=>?_⟩
  change MvPolynomial.eval x (MvPolynomial.eval₂Hom MvPolynomial.C G F)=f (g x)
  rw [MvPolynomial.map_eval₂Hom,←h (g x)]
  congr 2
  · ext c;simp
  · funext t;exact e t x
def point {n:ℕ} (A:ColorMatrix n):Entry n→ℂ:=fun t=>A t.1 t.2
def mat {n:ℕ} (x:Entry n→ℂ):ColorMatrix n:=fun i j=>x (i,j)
theorem reg_det (n:ℕ):regular (fun x:Entry n→ℂ=>(mat x).det):=
  ⟨D4FluxHolomorphicDressingSpace.detP n,fun x=>D4FluxHolomorphicDressingSpace.realize (mat x)⟩
theorem frames {n:ℕ} (g:UN n×UN n) (t:Entry n):
    regular (fun x:Fin n→ℂ=>point (bifundamental g (Matrix.diagonal x)) t):=by
  have eq (x:Fin n→ℂ):point (bifundamental g (Matrix.diagonal x)) t=
      ∑j:Fin n,g.1.val t.1 j*x j*(star g.2.val) j t.2:=by
    change ((g.1.val*Matrix.diagonal x)*star g.2.val) t.1 t.2=_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  simp_rw [eq];exact sum fun j=>mul (mul (const _) (coord j)) (const _)
theorem compact_dense {n:ℕ} {f g:(Entry n→ℂ)→ℂ} (F:regular f) (G:regular g)
    (unit:∀u:UN n,f (point u.val)=g (point u.val)) (A:ColorMatrix n):
    f (point A)=g (point A) := by
  obtain ⟨v,d,eq⟩:=biunitary A
  let φ (x:Fin n→ℂ):Entry n→ℂ:=point (bifundamental v (Matrix.diagonal x))
  obtain ⟨pf,hf⟩:=substitution (g:=φ) F (frames v)
  obtain ⟨pg,hg⟩:=substitution (g:=φ) G (frames v)
  have pq:pf=pg:=by
    apply phase_ext;intro z
    rw [hf,hg]
    exact unit (v.1*phaseUnitary z*star v.2)
  rw [eq];change f (φ d)=g (φ d)
  exact (hf d).symm.trans ((congrArg (MvPolynomial.eval d) pq).trans (hg d))
/-- Equality between regular functions on a nonempty principal open set
    extends across its entire zero locus, including singular matrices. -/
theorem principal {ι:Type*} {f g d:(ι→ℂ)→ℂ} (F:regular f) (G:regular g) (D:regular d)
    (w:∃v,d v≠0) (h:∀v,d v≠0→f v=g v) (v:ι→ℂ):f v=g v := by
  obtain ⟨p,hp⟩:=F;obtain ⟨q,hq⟩:=G;obtain ⟨s,hs⟩:=D
  have ne:s≠0:=by rintro rfl;obtain ⟨x,a⟩:=w;apply a;rw [←hs,map_zero]
  have z:s*(p-q)=0:=by
    apply MvPolynomial.funext;intro x
    rw [map_zero,map_mul,map_sub,hp,hq,hs]
    by_cases e:d x=0
    · simp [e]
    · rw [h x e,sub_self,mul_zero]
  have eq:=sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ne)
  rw [←hp,←hq,eq]
end AdS4CFT3.D4FluxHolomorphicColorExtension
#print axioms AdS4CFT3.D4FluxHolomorphicColorExtension.compact_dense

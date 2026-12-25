import AdS4CFT3.D4FluxHolomorphicDressingSpace

/-! # Joint one-species polynomials on all equal-flux blocks

An invariant polynomial may initially mix every entry of every
block. There is no tensor-factorization assumption on that polynomial.
For the independent residual color groups, simultaneous diagonal-torus
separation and separate biunitary normal forms *force* it to be one
product of determinant powers. The result concerns one holomorphic
bifundamental on the equal-flux tiles; it is not a classification of
the full four-flavor chiral ring or of monopole bubbling. -/
noncomputable section
namespace AdS4CFT3.D4FluxHolomorphicGNOStacks
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental phaseUnitary)
open D4MixedBlockLayout (Layout Slots)
open D4FluxGNOStackStabilizer (Groups)
open D4FluxGNOStackBifundamental (character)
open D4FluxHolomorphicSingleLetter (Entry phase_ext biunitary det_cov)
open D4FluxStackDeterminantDressing (charProd)
abbrev Labels {N:ℕ} (P:Layout N):=Σc:Fin P.count,Entry (P.rank c)
abbrev Diags {N:ℕ} (P:Layout N):=Σc:Fin P.count,Fin (P.rank c)
abbrev Poly {N:ℕ} (P:Layout N):=MvPolynomial (Labels P) ℂ
def value {N:ℕ} (P:Layout N) (F:Poly P) (A:Slots P):ℂ:=
  MvPolynomial.eval (fun t:Labels P=>A t.1 t.2.1 t.2.2) F
def act {N:ℕ} (P:Layout N) (U V:Groups P) (A:Slots P):Slots P:=
  fun c=>bifundamental (U c,V c) (A c)
def rel {N:ℕ} (P:Layout N) (q:Fin P.count→ℤ) (F:Poly P):Prop:=
  ∀(U V:Groups P) (A:Slots P),value P F (act P U V A)=charProd P q U V*value P F A
def D {N:ℕ} (P:Layout N) (x:Diags P→ℂ):Slots P:=fun c=>diagonal (fun i=>x ⟨c,i⟩)
def idSlots {N:ℕ} (P:Layout N):Slots P:=fun _=>1
def diagonalize {N:ℕ} (P:Layout N) (F:Poly P):MvPolynomial (Diags P) ℂ:=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun t:Labels P=>if t.2.1=t.2.2 then MvPolynomial.X (⟨t.1,t.2.1⟩:Diags P) else 0) F
theorem evaluate_diagonal {N:ℕ} (P:Layout N) (F:Poly P) (x:Diags P→ℂ):
    MvPolynomial.eval x (diagonalize P F)=value P F (D P x) := by
  unfold diagonalize value;rw [MvPolynomial.map_eval₂Hom]
  congr 2
  · ext z;simp
  · funext t;by_cases ne:t.2.1=t.2.2 <;>simp [D,Matrix.diagonal_apply,ne]
def characterMonomial {N:ℕ} (P:Layout N) (p:Fin P.count→ℕ):MvPolynomial (Diags P) ℂ:=
  ∏c,(∏i:Fin (P.rank c),MvPolynomial.X (⟨c,i⟩:Diags P))^(p c)
theorem phases {N:ℕ} (P:Layout N) {p:Fin P.count→ℕ} (F:Poly P)
    (h:rel P (fun c=>(p c:ℤ)) F) (z:Diags P→Circle):
    value P F (D P (fun t=>(z t:ℂ)))=(∏c,(∏i:Fin (P.rank c),(z ⟨c,i⟩:ℂ))^(p c))*
    value P F (idSlots P) := by
  let U:Groups P:=fun c=>phaseUnitary (fun i=>z ⟨c,i⟩)
  let V:Groups P:=fun _=>1
  have e:=h U V (idSlots P)
  have b:act P U V (idSlots P)=D P (fun t=>(z t:ℂ)):=by
    funext c;simp [act,U,V,idSlots,D,bifundamental,phaseUnitary]
  rw [b] at e
  simpa [charProd,character,U,V,phaseUnitary,Matrix.det_diagonal] using e
theorem restriction {N:ℕ} (P:Layout N) {p:Fin P.count→ℕ} (F:Poly P)
    (h:rel P (fun c=>(p c:ℤ)) F):
    diagonalize P F=characterMonomial P p*MvPolynomial.C (value P F (idSlots P)) := by
  apply phase_ext;intro z
  rw [evaluate_diagonal,phases P F h];simp [characterMonomial]
def weights {N:ℕ} (P:Layout N) (p:Fin P.count→ℕ) (A:Slots P):ℂ:=∏c,(A c).det^(p c)
theorem orbit {N:ℕ} (P:Layout N) (A:Slots P):
    ∃(U V:Groups P) (v:Diags P→ℂ),A=act P U V (D P v) := by
  choose g v e using fun c=>biunitary (A c)
  exact ⟨fun c=>(g c).1,fun c=>(g c).2,fun t=>v t.1 t.2,funext e⟩
theorem weights_transform {N:ℕ} (P:Layout N) (p:Fin P.count→ℕ) (U V:Groups P) (A:Slots P):
    weights P p (act P U V A)=charProd P (fun c=>(p c:ℤ)) U V*weights P p A:=by
  simp only [weights,act,det_cov,mul_pow,Finset.prod_mul_distrib,charProd,zpow_natCast]
theorem joint_classify {N:ℕ} (P:Layout N) (p:Fin P.count→ℕ) (F:Poly P):
    rel P (fun c=>(p c:ℤ)) F ↔ ∀A:Slots P,value P F A=weights P p A*value P F (idSlots P) := by
  constructor
  · intro h A
    obtain ⟨U,V,v,e⟩:=orbit P A
    have dt:=congrArg (MvPolynomial.eval v) (restriction P F h)
    rw [evaluate_diagonal] at dt
    have d:value P F (D P v)=weights P p (D P v)*value P F (idSlots P):=by
      simpa [D,weights,characterMonomial,det_diagonal] using dt
    rw [e,h,d,weights_transform,mul_assoc]
  · intro h U V A;rw [h,weights_transform,h A,mul_assoc]
end AdS4CFT3.D4FluxHolomorphicGNOStacks
#print axioms AdS4CFT3.D4FluxHolomorphicGNOStacks.joint_classify

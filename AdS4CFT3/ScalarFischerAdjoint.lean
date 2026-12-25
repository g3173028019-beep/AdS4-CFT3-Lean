import AdS4CFT3.HarmonicFischer
import AdS4CFT3.SingletonHighestNorm
/-! The adjoint of the scalar symbol is built from actual scalar
oscillator kets and polynomial derivatives; the pairing on its domain is
the ambient positive Hilbert pairing, rather than a pulled-back one. -/
noncomputable section
namespace AdS4CFT3.ScalarFischerAdjoint
open SingletonKets SingletonScalarSymbol SingletonTensorStates KetTensor HarmonicFischer
open ABJM MvPolynomial HarmonicNorm
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem factorial_add (e:MixedExp) (i:MixedIndex):factorial (e+Finsupp.single i 1)=((e i:ℂ)+1)*factorial e:=by
  classical
  let a:MixedExp:=e+Finsupp.single i 1
  have ai:a i=e i+1:=by simp [a]
  have a0:0<a i:=by omega
  have ze:(fun j=>if j=i then a j-1 else a j)=e:=by
    funext j;by_cases eq:j=i
    · subst j;simp [ai]
    · simp [a,eq,Ne.symm eq,Finsupp.single_apply]
  have h:=AngularPizzetti.fact_lower (fun j=>a j) i a0
  change (∏ j,(a j).factorial:ℝ)=(a i:ℝ)*∏ j,(((fun j=>if j=i then a j-1 else a j) j).factorial:ℝ) at h
  rw [ze,ai] at h;unfold factorial;exact_mod_cast h

theorem creation (i:MixedIndex) (p q:MixedPolynomial):form q (X i*p)=form (pderiv i q) p:=by
  classical
  have h (e:MixedExp) (c:ℂ) : form q (X i*monomial e c)=form (pderiv i q) (monomial e c):=by
    rw [X,monomial_mul,one_mul,add_comm,monomial_form,monomial_form,coeff_pderiv,factorial_add,map_mul]
    simp only [map_add,map_natCast,map_one];ring
  conv_lhs => rw [p.as_sum,Finset.mul_sum,map_sum]
  conv_rhs => rw [p.as_sum,map_sum]
  exact Finset.sum_congr rfl fun e _=>h e (p.coeff e)

def raw : (w:List Bool)→MixedPolynomial→Ket (Labels w)
  | [],p=>p.coeff 0 • ket ()
  | b::w,p=>∑ j:Fin 4,pure (scalarKet b 0 0 j) (raw w (pderiv (slot b j) p))

theorem pair_sum_l {I J:Type*} [DecidableEq I] (s:Finset J) (v:J→Ket I) (y:Ket I):
    pair (∑ j∈s,v j) y=∑ j∈s,pair (v j) y:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hn ih=>simp [hn,ih]

theorem pure_pair {I J:Type*} [DecidableEq I] [DecidableEq J] (x z:Ket I) (y t:Ket J):
    pair (pure x y) (pure z t)=pair x z*pair y t:=by
  have base (i:I) (j:J) : pair (pure x y) (pure (ket i) (ket j))=pair x (ket i)*pair y (ket j):=by
    simp only [pure_ket,pair,embed_ket,lp.inner_single_right,embed_coordinate,coordinate,RCLike.inner_apply,map_mul,mul_one,one_mul]
  have half (i:I) (v:Ket J):pair (pure x y) (pure (ket i) v)=pair x (ket i)*pair y v:=by
    induction v using Finsupp.induction_linear with
    | zero=>simp
    | add f g hf hg=>simp [hf,hg,mul_add]
    | single j c=>rw [single_as,pure_smul_r,pair_smul_right,pair_smul_right,base];ring
  induction z using Finsupp.induction_linear with
  | zero=>simp
  | add f g hf hg=>simp [hf,hg,add_mul]
  | single i c=>rw [single_as];simp [half,mul_assoc]

private theorem distinct : ∀ b c:Bool,∀ i j:Fin 4,lab b i=lab c j ↔ b=c ∧ i=j:=by decide

theorem vacuum_pair (b c:Bool) (n m:ℕ) (i j:Fin 4):
    pair (scalarKet b 0 0 i) (scalarKet c n m j)=if n=0∧m=0∧b=c∧i=j then 1 else 0:=by
  simp only [scalarKet,pair_smul_left,pair_smul_right,pair_ket,Prod.mk.injEq,distinct,map_intCast]
  by_cases hn:n=0 <;> by_cases hm:m=0 <;> by_cases hb:b=c <;> by_cases hi:i=j <;> simp_all [←mul_assoc,←Int.cast_mul,eps_sq,eq_comm]

theorem adjoint (w:List Bool) (q:MixedPolynomial) (v:Ket (Labels w)):
    pair (raw w q) v=form q (symbol w v):=by
  induction w generalizing q with
  | nil=>
    induction v using Finsupp.induction_linear with
    | zero=>simp
    | add f g hf hg=>simp [hf,hg]
    | single i c=>
      rw [single_as,pair_smul_right,map_smul,map_smul];congr 1
      cases i;rw [symbol,fromKet_apply];change pair (q.coeff 0 • ket ()) (ket ())=form q 1
      rw [one_def,monomial_form];simp [factorial]
  | cons b w ih=>
    have test (c:Bool) (n m:ℕ) (j:Fin 4) (t:Ket (Labels w)):
        pair (raw (b::w) q) (pure (scalarKet c n m j) t)=form q (symbol (b::w) (pure (scalarKet c n m j) t)):=by
      change pair (∑ i:Fin 4,pure (scalarKet b 0 0 i) (raw w (pderiv (slot b i) q))) (pure (scalarKet c n m j) t)=_
      rw [pair_sum_l,on_pure,letter_on];simp_rw [pure_pair,vacuum_pair,ih]
      by_cases hn:n=0 <;> by_cases hm:m=0 <;> by_cases hc:b=c <;> simp [hn,hm,hc,creation]
    have basis (u:SingletonBosons.L SingletonFermions.S) (t:Labels w):
        pair (raw (b::w) q) (ket (u,t))=form q (symbol (b::w) (ket (u,t))):=by
      obtain ⟨n,m,s⟩:=u;obtain ⟨c,j,rfl⟩:=all s;rw [←pure_ket]
      have h:=test c n m j (ket t);simp only [scalarKet,pure_smul_l,pair_smul_right,map_smul,smul_eq_mul] at h
      have hn:(eps c j:ℂ)≠0:=by
        intro hz;have z:(eps c j:ℂ)*(eps c j:ℂ)=1:=by exact_mod_cast eps_sq c j
        rw [hz,zero_mul] at z;exact zero_ne_one z
      exact mul_left_cancel₀ hn h
    induction v using Finsupp.induction_linear with
    | zero=>simp
    | add f g hf hg=>simp [hf,hg]
    | single i c=>rw [single_as,pair_smul_right,map_smul,map_smul];exact congrArg (c*·) (basis i.1 i.2)

end AdS4CFT3.ScalarFischerAdjoint
#print axioms AdS4CFT3.ScalarFischerAdjoint.adjoint


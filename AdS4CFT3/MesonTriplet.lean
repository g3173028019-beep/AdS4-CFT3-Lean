import AdS4CFT3.MesonShiftTrace
import AdS4CFT3.ProtectedOPE
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Polarized triplet traces, including ordered noncommuting directions.
The compact Pauli triplet is complexified from an explicitly realized real shift algebra.
The microscopic ABJM identification is separate from these algebraic and matrix-integral equalities. -/
namespace AdS4CFT3.MesonTriplet
noncomputable section
open MesonShiftTrace MesonTraceAlgebra Polynomial
open scoped Polynomial BigOperators ComplexConjugate
def cas (l : ℝ) := l^2-1
def m2 (l : ℝ) := cas l/3
def m4 (l : ℝ) := cas l*(3*cas l-4)/15
def adj (l : ℝ) := cas l*(cas l+2)/15
def alt (l : ℝ) := cas l*(cas l-8)/15

theorem canonical_C (l a : ℝ) : canonical l (C a)=a := by
  simpa only [mul_one,(canonical_ward l).unit] using (lin_C_mul (canonical l) a 1)

theorem low_moments (l : ℝ) :
    canonical l 1=1 ∧ canonical l X=0 ∧ canonical l (X^2)=m2 l ∧
    canonical l (X^3)=0 ∧ canonical l (X^4)=m4 l := by
  let T := model l
  let c := cas l
  have ht : ∀p, canonical l p=cartan T p := LinearMap.congr_fun (cyclic_matches_canonical l T).symm
  have h0 := (canonical_ward l).unit
  have h1 : canonical l X=0 := by rw [ht];simpa [cartan] using cartan_linear T
  have h2 : canonical l (X^2) = c/3 := by
    rw [ht];simp only [cartan,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_pow,aeval_X]
    have h := casimir_from_quadratic T
    change c=3*T.tr (T.H^2) at h;linarith
  have h3 := (canonical_ward l).ward (X^2)
  change canonical l (wardPoly c (X^2))=0 at h3
  have w2 : wardPoly c (X^2)=C (8:ℝ)*X^3+C (12:ℝ)*X^2+C (8-4*c)*X-C (4*c)*1 := by
    simp only [wardPoly,plus,minus,pow_comp,X_comp,map_sub,map_mul,map_ofNat];ring
  rw [w2] at h3
  simp only [map_sub (canonical l),map_add (canonical l),lin_C_mul,canonical_C,h0,h1,h2,mul_zero,mul_one,add_zero] at h3
  have h3' : canonical l (X^3)=0 := by linarith
  have h4 := (canonical_ward l).ward (X^3)
  change canonical l (wardPoly c (X^3))=0 at h4
  have w3 : wardPoly c (X^3)=C (10:ℝ)*X^4+C (24:ℝ)*X^3+C (32-6*c)*X^2+
      C (16-12*c)*X-C (8*c)*1 := by
    simp only [wardPoly,plus,minus,pow_comp,X_comp,map_sub,map_mul,map_ofNat];ring
  rw [w3] at h4
  simp only [map_sub (canonical l),map_add (canonical l),lin_C_mul,canonical_C,h0,h1,h2,h3',mul_zero,mul_one,add_zero] at h4
  refine ⟨h0,h1,h2,h3',?_⟩
  change canonical l (X^4)= c*(3*c-4)/15
  linear_combination h4/10

def traceWord (l : ℝ) (w : List Letter) := (model l).tr ((w.map (physicalGen l)).prod)

theorem traceWord_alg (l : ℝ) (w : List Letter) :
    traceWord l w = if (word l w).1=0 then canonical l (word l w).2 else 0 := mixed_word _ _

theorem traceWord_rot (l : ℝ) (a : Letter) (w : List Letter) :
    traceWord l (a::w) = traceWord l (w++[a]) := by
  simp only [traceWord,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
    List.map_nil,List.prod_nil,mul_one]
  apply (model l).cyclic

theorem traceWord_unbalanced (l : ℝ) (w : List Letter) (h : (word l w).1≠0) :
    traceWord l w=0 := by rw [traceWord_alg,ite_eq_right h]

def nf (b₀ b₁ b₂ b₃ b₄ : ℝ) : ℝ[X] :=
  C b₀ * 1 + C b₁ * X + C b₂ * X^2 + C b₃ * X^3 + C b₄ * X^4

lemma nf_trace (l b₀ b₁ b₂ b₃ b₄ : ℝ) :
    canonical l (nf b₀ b₁ b₂ b₃ b₄)=b₀+b₂*m2 l+b₄*m4 l := by
  obtain ⟨h0,h1,h2,h3,h4⟩:=low_moments l
  simp only [nf,map_add (canonical l),lin_C_mul,canonical_C,h0,h1,h2,h3,h4,mul_one,mul_zero,add_zero]

lemma balanced_compare (l : ℝ) (w : List Letter) (h : (word l w).1=0)
    (b₀ b₁ b₂ b₃ b₄ : ℝ) (hp : ∀ x:ℝ, (word l w).2.eval x=(nf b₀ b₁ b₂ b₃ b₄).eval x) :
    traceWord l w=b₀+b₂*m2 l+b₄*m4 l := by
  rw [traceWord_alg,ite_eq_left h,Polynomial.funext hp,nf_trace]

open Letter in
theorem cw_hhhh (l : ℝ) : traceWord l [h,h,h,h]=m4 l := by
  rw [balanced_compare l _ rfl 0 0 0 0 1 (by intro x;simp [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp] <;> ring)]
  ring

open Letter in
theorem cw_hhef (l : ℝ) : traceWord l [h,h,e,f]=adj l/2 := by
  rw [balanced_compare l _ rfl 0 0 (cas l/4) (1/2) (-1/4) (by
    intro x;norm_num [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp,quad,minus,cas] <;> ring)]
  unfold m2 m4 adj;ring

open Letter in
theorem cw_hhfe (l : ℝ) : traceWord l [h,h,f,e]=adj l/2 := by
  rw [balanced_compare l _ rfl 0 0 (cas l/4) (-1/2) (-1/4) (by
    intro x;norm_num [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp,quad,minus,cas] <;> ring)]
  unfold m2 m4 adj;ring

open Letter in
theorem cw_hehf (l : ℝ) : traceWord l [h,e,h,f]=adj l/2-cas l/3 := by
  rw [balanced_compare l _ rfl 0 (-cas l/2) ((cas l-4)/4) 1 (-1/4) (by
    intro x;norm_num [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp,quad,minus,cas] <;> ring)]
  unfold m2 m4 adj;ring

open Letter in
theorem cw_efef (l : ℝ) : traceWord l [e,f,e,f]=adj l/2 := by
  rw [balanced_compare l _ rfl (cas l^2/16) (cas l/4) ((4-2*cas l)/16) (-1/4) (1/16) (by
    intro x;norm_num [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp,quad,minus,cas] <;> ring)]
  unfold m2 m4 adj;ring

open Letter in
theorem cw_eeff (l : ℝ) : traceWord l [e,e,f,f]=adj l/2-cas l/6 := by
  rw [balanced_compare l _ rfl (cas l*(cas l-8)/16) ((8*cas l-16)/16)
    ((20-2*cas l)/16) (-1/2) (1/16) (by
    intro x;norm_num [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp,quad,minus,cas] <;> ring)]
  unfold m2 m4 adj;ring

def metric : Letter → Letter → ℝ
  | .h,.h => 1 | .e,.f => 1/2 | .f,.e => 1/2 | _,_ => 0

theorem rot4 (l : ℝ) (a b c d : Letter) :
    traceWord l [a,b,c,d]=traceWord l [b,c,d,a] := traceWord_rot l a [b,c,d]



open Letter

local macro "knownTrace4" : tactic => `(tactic| first
  | rw [cw_hhhh] | rw [cw_hhef] | rw [cw_hhfe]
  | rw [cw_hehf] | rw [cw_efef] | rw [cw_eeff])

set_option maxHeartbeats 2000000 in
/-- Full ordered four-generator tensor in the real Cartan/root basis. -/
theorem basis_four (l : ℝ) (i j k t : Letter) : traceWord l [i,j,k,t] =
    adj l * (metric i j * metric k t + metric i t * metric j k) +
    alt l * metric i k * metric j t := by
  cases i <;> cases j <;> cases k <;> cases t
  all_goals first
    | (first
        | knownTrace4
        | (rw [rot4];knownTrace4)
        | (rw [rot4,rot4];knownTrace4)
        | (rw [rot4,rot4,rot4];knownTrace4)
       norm_num [metric,adj,alt,m4] <;> ring)
    | (rw [traceWord_unbalanced _ _ (by norm_num [word,compose,MesonShiftTrace.factor])];norm_num [metric])

theorem basis_two (l : ℝ) (i j : Letter) : traceWord l [i,j]=m2 l * metric i j := by
  have trHH : traceWord l [h,h]=m2 l := by
    rw [balanced_compare l _ rfl 0 0 1 0 0 (by
      intro x;norm_num [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp] <;> ring)]
    ring
  have trEF : traceWord l [e,f]=m2 l/2 := by
    rw [balanced_compare l _ rfl (cas l/4) (1/2) (-1/4) 0 0 (by
      intro x;norm_num [word,compose,MesonShiftTrace.factor,translate,nf,eval_comp,quad,minus,cas] <;> ring)]
    unfold m2;ring
  have trFE : traceWord l [f,e]=m2 l/2 := (traceWord_rot l f [e]).trans trEF
  cases i <;> cases j
  all_goals first
    | (first | rw [trHH] | rw [trEF] | rw [trFE]
       norm_num [metric] <;> ring)
    | (rw [traceWord_unbalanced _ _ (by norm_num [word,compose,MesonShiftTrace.factor])];norm_num [metric])

theorem basis_one (l : ℝ) (i : Letter) : traceWord l [i]=0 := by
  cases i
  · rw [traceWord_alg,ite_eq_left (by rfl)]
    simpa [word,compose,MesonShiftTrace.factor,translate] using (low_moments l).2.1
  all_goals exact traceWord_unbalanced _ _ (by norm_num [word,compose,MesonShiftTrace.factor])


/-- Real combination of actual Cartan, raising, and lowering operators. -/
def polar (l : ℝ) (a : Letter → ℝ) : physical l :=
  a h • physicalGen l h + a e • physicalGen l e + a f • physicalGen l f

def bil (a b : Letter → ℝ) : ℝ := a h*b h+(a e*b f+a f*b e)/2

theorem polar_one (l : ℝ) (a : Letter → ℝ) : (model l).tr (polar l a)=0 := by
  have prim (i : Letter) : (model l).tr (physicalGen l i)=0 := by
    simpa only [traceWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      using basis_one l i
  simp [polar,prim]

theorem polar_two (l : ℝ) (a b : Letter → ℝ) :
    (model l).tr (polar l a*polar l b)=m2 l * bil a b := by
  have prim (i j : Letter) : (model l).tr (physicalGen l i*physicalGen l j)=m2 l * metric i j := by
    simpa only [traceWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      using basis_two l i j
  simp only [polar,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,prim,metric,bil]
  ring

set_option maxHeartbeats 1600000 in
/-- Ordered polarization, not obtained by polarizing a commuting diagonal fourth moment. -/
theorem polar_four (l : ℝ) (a b c d : Letter → ℝ) :
    (model l).tr (polar l a*polar l b*polar l c*polar l d)=
      adj l*(bil a b*bil c d+bil a d*bil b c)+alt l*bil a c*bil b d := by
  have prim (i j k t : Letter) : (model l).tr (physicalGen l i*physicalGen l j*
      physicalGen l k*physicalGen l t)=
      adj l*(metric i j*metric k t+metric i t*metric j k)+alt l*metric i k*metric j t := by
    simpa only [traceWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
      using basis_four l i j k t
  simp only [polar,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,prim,metric,bil]
  ring


open MassGas.Protected

/-- The split-real preimages of the Pauli directions H, E+F, i(E−F).
The missing i is kept as a genuine complex scalar in each evaluation. -/
def axis : Fin 3 → Letter → ℝ
  | 0, .h => 1 | 1, .e => 1 | 1, .f => 1 | 2, .e => 1 | 2, .f => -1 | _, _ => 0

def phase (i : Fin 3) : ℂ := if i=2 then Complex.I else 1

theorem axis_metric (i j : Fin 3) : phase i * phase j * (bil (axis i) (axis j) : ℂ)
    = (δ i j : ℂ) := by
  fin_cases i <;> fin_cases j <;> norm_num [phase,axis,δ,bil,Complex.I_mul_I]

def dress4 (i j k t : Fin 3) (x : ℝ) : ℂ := phase i * phase j * phase k * phase t * x

theorem dress4_tensor (u v : ℝ) (i j k t : Fin 3) :
    dress4 i j k t (u*(bil (axis i) (axis j)*bil (axis k) (axis t)+
      bil (axis i) (axis t)*bil (axis j) (axis k))+
      v*bil (axis i) (axis k)*bil (axis j) (axis t)) =
    (↑(u*(δ i j*δ k t+δ i t*δ j k)+v*δ i k*δ j t) : ℂ) := by
  unfold dress4
  push_cast
  rw [← axis_metric i j,← axis_metric k t,← axis_metric i t,← axis_metric j k,
    ← axis_metric i k,← axis_metric j t]
  ring

def compactFour (l : ℝ) (i j k t : Fin 3) : ℂ := dress4 i j k t
  ((model l).tr (polar l (axis i)*polar l (axis j)*polar l (axis k)*polar l (axis t)))

def compactTwo (l : ℝ) (i j : Fin 3) : ℂ := phase i*phase j*
  ((model l).tr (polar l (axis i)*polar l (axis j)) : ℂ)

theorem compact_two (l : ℝ) (i j : Fin 3) : compactTwo l i j=(↑(m2 l * δ i j) : ℂ) := by
  rw [compactTwo,polar_two,Complex.ofReal_mul,Complex.ofReal_mul,← axis_metric i j];ring

theorem compact_four (l : ℝ) (i j k t : Fin 3) : compactFour l i j k t =
    (↑(adj l*(δ i j*δ k t+δ i t*δ j k)+alt l*δ i k*δ j t) : ℂ) := by
  rw [compactFour,polar_four,dress4_tensor]

/-- Normalize by the square of the actual triplet two-point function. -/
def unitFour (l : ℝ) (i j k t : Fin 3) : ℂ :=
  compactFour l i j k t / (compactTwo l 0 0)^2

theorem stripped_polarized (i j k t : Fin 3) : unitFour 0 i j k t =
    (tensor 12 (64/5) 0 i j k t : ℂ) := by
  unfold unitFour
  rw [compact_four 0 i j k t,compact_two]
  norm_num [adj,alt,m2,cas,tensor,show δ 0 0=1 by rfl] <;> push_cast <;> ring

theorem free_polarized (i j k t : Fin 3) : unitFour (1/2) i j k t =
    (tensor 16 16 0 i j k t : ℂ) := by
  unfold unitFour
  rw [compact_four (1/2) i j k t,compact_two]
  norm_num [adj,alt,m2,cas,tensor,show δ 0 0=1 by rfl] <;> push_cast <;> ring


open scoped TensorProduct

def tensorTrace (l r : ℝ) : physical l ⊗[ℝ] physical r →ₗ[ℝ] ℝ :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.comp (TensorProduct.map (model l).tr (model r).tr)

theorem tensorTrace_pure (l r : ℝ) (x : physical l) (y : physical r) :
    tensorTrace l r (x ⊗ₜ[ℝ] y)=(model l).tr x * (model r).tr y := by
  simp [tensorTrace,TensorProduct.lid_tmul,smul_eq_mul]

/-- Diagonal flavor generator in the tensor product of the two actual noncommutative algebras. -/
def diagonalPolar (l r : ℝ) (a : Letter → ℝ) : physical l ⊗[ℝ] physical r :=
  polar l a ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] polar r a

def sumAdj (l r : ℝ) := adj l+adj r+2*m2 l*m2 r
def sumAlt (l r : ℝ) := alt l+alt r+2*m2 l*m2 r

theorem diagonal_two (l r : ℝ) (a b : Letter → ℝ) :
    tensorTrace l r (diagonalPolar l r a*diagonalPolar l r b)=(m2 l+m2 r)*bil a b := by
  simp only [diagonalPolar,add_mul,mul_add,map_add,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,mul_one,tensorTrace_pure,polar_one,polar_two,(model l).unit,(model r).unit,
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one] <;> ring

theorem diagonal_four (l r : ℝ) (a b c d : Letter → ℝ) :
    tensorTrace l r (diagonalPolar l r a*diagonalPolar l r b*
        diagonalPolar l r c*diagonalPolar l r d) =
      sumAdj l r*(bil a b*bil c d+bil a d*bil b c)+
      sumAlt l r*bil a c*bil b d := by
  simp only [diagonalPolar,add_mul,mul_add,map_add,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,mul_one,tensorTrace_pure,polar_one,polar_two,polar_four,(model l).unit,(model r).unit,
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one,sumAdj,sumAlt]
  ring

def sumCompactTwo (l r : ℝ) (i j : Fin 3) : ℂ := phase i*phase j*
  (tensorTrace l r (diagonalPolar l r (axis i)*diagonalPolar l r (axis j)) : ℂ)

def sumCompactFour (l r : ℝ) (i j k t : Fin 3) : ℂ := dress4 i j k t
  (tensorTrace l r (diagonalPolar l r (axis i)*diagonalPolar l r (axis j)*
    diagonalPolar l r (axis k)*diagonalPolar l r (axis t)))

theorem sum_compact_two (l r : ℝ) (i j : Fin 3) :
    sumCompactTwo l r i j=(↑((m2 l+m2 r) * δ i j) : ℂ) := by
  rw [sumCompactTwo,diagonal_two,Complex.ofReal_mul,Complex.ofReal_mul,← axis_metric i j];ring

theorem sum_compact_four (l r : ℝ) (i j k t : Fin 3) : sumCompactFour l r i j k t=
    (↑(sumAdj l r*(δ i j*δ k t+δ i t*δ j k)+sumAlt l r*δ i k*δ j t) : ℂ) := by
  rw [sumCompactFour,diagonal_four,dress4_tensor]

def sumUnitFour (l r : ℝ) (i j k t : Fin 3) : ℂ :=
  sumCompactFour l r i j k t/(sumCompactTwo l r 0 0)^2

theorem full_k1_polarized (i j k t : Fin 3) : sumUnitFour 0 (1/2) i j k t=
    (tensor (48/7) (2384/245) (256/49) i j k t : ℂ) := by
  rw [sumUnitFour,sum_compact_four,sum_compact_two]
  norm_num [sumAdj,sumAlt,adj,alt,m2,cas,tensor,show δ 0 0=1 by rfl] <;> push_cast <;> ring

theorem full_k2_polarized (i j k t : Fin 3) : sumUnitFour 0 0 i j k t=
    (tensor 6 (136/15) (16/3) i j k t : ℂ) := by
  rw [sumUnitFour,sum_compact_four,sum_compact_two]
  norm_num [sumAdj,sumAlt,adj,alt,m2,cas,tensor,show δ 0 0=1 by rfl] <;> push_cast <;> ring


/-- Equality to the actual normalized shift-model four-point function in all 81 directions. -/
def Represents (Q : Fin 3→Fin 3→Fin 3→Fin 3→ℂ) (s b c : ℝ) : Prop :=
  ∀ i j k t, Q i j k t = (tensor s b c i j k t : ℂ)

theorem uniquely {Q : Fin 3→Fin 3→Fin 3→Fin 3→ℂ} {s₀ b₀ c₀ : ℝ}
    (h₀ : Represents Q s₀ b₀ c₀) (s b c : ℝ) :
    Represents Q s b c ↔ s=s₀ ∧ b=b₀ ∧ c=c₀ := by
  constructor
  · intro h
    have hh (i j k t : Fin 3) : tensor s b c i j k t=tensor s₀ b₀ c₀ i j k t :=
      Complex.ofReal_injective ((h i j k t).symm.trans (h₀ i j k t))
    have h₁:=hh 0 0 1 1;have h₂:=hh 0 1 0 1;have h₃:=hh 0 1 1 0
    norm_num [tensor,δ] at h₁ h₂ h₃
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩;exact h₀

/-- The conditions on integrated localized data and the actual independent ordered tensor
pick exactly the same triples; no microscopic Ward identity is assumed here. -/
theorem protected_tensor_iff (s b c : ℝ) :
    (Bridge (MassGas.normPartition 1 2) s b c ↔ Represents (sumUnitFour 0 (1/2)) s b c) ∧
    (Bridge (MassGas.normPartition 2 2) s b c ↔ Represents (sumUnitFour 0 0) s b c) ∧
    (Bridge MassGas.Two.stripped s b c ↔ Represents (unitFour 0) s b c) ∧
    (Bridge MassGas.Two.freeFactor s b c ↔ Represents (unitFour (1/2)) s b c) :=
  ⟨(full_k1_ope s b c).trans (uniquely full_k1_polarized s b c).symm,
   (full_k2_ope s b c).trans (uniquely full_k2_polarized s b c).symm,
   (stripped_k1_ope s b c).trans (uniquely stripped_polarized s b c).symm,
   (free_ope s b c).trans (uniquely free_polarized s b c).symm⟩

end
end AdS4CFT3.MesonTriplet
#print axioms AdS4CFT3.MesonTriplet.protected_tensor_iff
#print axioms AdS4CFT3.MesonTriplet.diagonal_four


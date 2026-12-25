import AdS4CFT3.D4FluxEightCliffordChiralRealization
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Actual Clifford matrices are Hermitian, and their bivectors skew

The Euclidean Fock Clifford generators, including the imaginary
phase on the second real axis of each plane, act on a finite
array valued in ANY complex inner product space (in particular
actual scalar L² of the sphere). Their flip reverses chirality and
is an involution. The phase of the inverse flip is the complex
conjugate of the original phase. Reindexing the exact finite inner
product sum proves Hermiticity; pairwise anticommutation then
proves the skewness of every off-diagonal bivector, as required
by the round-sphere Green identity. -/
noncomputable section
namespace AdS4CFT3.D4FluxFockHermitianClifford
open D4FluxEightCliffordChiralRealization (Ket roots phase flip total perm finite_square finite_anti)
open D4FluxChiralRaritaTwoFormRank (Axis)
open scoped InnerProductSpace
abbrev State:=Bool×Ket

def toggle (i:Axis):State≃State where
  toFun s:=(!s.1,flip i s.2)
  invFun s:=(!s.1,flip i s.2)
  left_inv s:=by
    apply Prod.ext
    · simp
    · exact (finite_square s.1 i s.2).2
  right_inv s:=by
    apply Prod.ext
    · simp
    · exact (finite_square s.1 i s.2).2
def alpha (i:Axis) (s:State):ℂ:=roots (phase s.1 i s.2)
theorem phase_reverse:∀i:Axis,∀s:State,phase (!s.1) i (flip i s.2)= -phase s.1 i s.2:=by decide
theorem roots_conjugate (j:Fin 4):star (roots j)=roots (-j):=by
  fin_cases j <;>norm_num [roots,Complex.conj_I]
theorem alpha_inverse (i:Axis) (s:State):star (alpha i s)=alpha i (toggle i s):=by
  rw [alpha,roots_conjugate,alpha];congr 1
  exact (phase_reverse i s).symm

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev Spin (E:Type*):=State→E
def pair (x y:Spin E):ℂ:=∑s,inner ℂ (x s) (y s)
def gamma (i:Axis) (x:Spin E):Spin E:=fun s=>alpha i s • x (toggle i s)
theorem gamma_hermitian (i:Axis) (x y:Spin E):
    pair (gamma i x) y=pair x (gamma i y):=by
  unfold pair
  simp only [gamma,inner_smul_left,inner_smul_right,alpha_inverse]
  have E (s:State):toggle i (toggle i s)=s:=(toggle i).left_inv s
  exact Fintype.sum_equiv (toggle i) _ _ (fun s=>by
    rw [E]
    change star (alpha i s)*inner ℂ (x (toggle i s)) (y s)=
      alpha i (toggle i s)*inner ℂ (x (toggle i s)) (y s)
    rw [alpha_inverse])
theorem gamma_anti (i j:Axis) (h:i≠j) (x:Spin E):gamma i (gamma j x)= -gamma j (gamma i x):=by
  funext s
  rcases s with ⟨c,b⟩
  change roots (phase c i b) • (roots (phase (!c) j (flip i b)) • x (!(!c),perm i j b))=
    -(roots (phase c j b) • (roots (phase (!c) i (flip j b)) • x (!(!c),perm j i b)))
  rw [smul_smul,smul_smul,←D4FluxEightCliffordChiralRealization.root_add,
    ←D4FluxEightCliffordChiralRealization.root_add]
  change roots (total c i j b) • _= -(roots (total c j i b) • _)
  rw [(finite_anti c i j b h).1,(finite_anti c i j b h).2,
    D4FluxEightCliffordChiralRealization.root_add]
  change (-1*roots (total c j i b)) • _=_
  rw [←smul_smul,neg_one_smul]
theorem bivector_skew (i j:Axis) (h:i≠j) (x y:Spin E):
    pair (gamma i (gamma j x)) y= -pair x (gamma i (gamma j y)):=by
  rw [gamma_hermitian,gamma_hermitian,gamma_anti j i (Ne.symm h)]
  simp [pair,inner_neg_right,Finset.sum_neg_distrib]
end AdS4CFT3.D4FluxFockHermitianClifford
#print axioms AdS4CFT3.D4FluxFockHermitianClifford.bivector_skew

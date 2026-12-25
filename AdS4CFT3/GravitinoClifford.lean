import AdS4CFT3.FreundRubin
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Explicit four-real-dimensional Cl(3,1) Majorana matrices for the
external slice, indexing axes (z,t,x,y). Compute the antisymmetrized triple,
four- and five-gamma contractions of the actual oriented electric four-form
in the conventional 11d supercovariant derivative. -/
noncomputable section
namespace AdS4CFT3.GravitinoClifford
open FreundRubin
abbrev Fiber := Fin 4
abbrev ZMat := Matrix Fiber Fiber ℤ
abbrev RMat := Matrix Fiber Fiber ℝ

/-- Pauli tensor construction X⊗1, Z⊗(ZX), Z⊗X, Z⊗Z, represented as
sparse signed permutation matrices. The second axis is timelike. -/
def flip (a : I4) : Fiber → Fiber :=
  ![![2,3,0,1], ![1,0,3,2], ![1,0,3,2], ![0,1,2,3]] a
def sign (a : I4) : Fiber → ℤ :=
  ![![1,1,1,1], ![1,-1,-1,1], ![1,1,-1,-1], ![1,-1,-1,1]] a
def target : List I4 → Fiber → Fiber
  | [], s => s
  | a::w, s => target w (flip a s)
def coefficient : List I4 → Fiber → ℤ
  | [], _ => 1
  | a::w, s => sign a s * coefficient w (flip a s)
def word (w : List I4) : ZMat := fun s t => if target w s=t then coefficient w s else 0
def gamma (a : I4) : ZMat := word [a]
def J : ZMat := word [0,1,2,3]
def lower (a : I4) : ZMat := sign4 a • gamma a

theorem word_nil : word []=1 := by ext s t;by_cases h:s=t <;> simp [word,target,coefficient,Matrix.one_apply,h]
theorem word_cons (a : I4) (w : List I4) : word (a::w)=gamma a*word w := by
  ext s t
  simp only [gamma,word,target,coefficient,mul_one,Matrix.mul_apply,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq]
  by_cases h : target w (flip a s)=t <;> simp [h]

theorem external_clifford (a b : I4) : gamma a*gamma b+gamma b*gamma a =
    ((2:ℤ)*diag4 a b) • (1:ZMat) := by
  revert a b;decide

theorem J_square : J*J=-(1:ZMat) := by decide
theorem J_anticommutes : ∀ a, J*gamma a = -(gamma a*J) := by decide

/-- For distinct coordinate axes, an antisymmetrized product equals the
ordered Clifford word; repeated labels give zero. This is the component
model of γ^[a₁...aₚ] in an orthonormal frame. -/
def alt (w : List I4) : ZMat := if w.Nodup then word w else 0

def contraction4 : ZMat := ∑ a,∑ b,∑ c,∑ d, eps a b c d • alt [a,b,c,d]
def contraction3 (a : I4) : ZMat := ∑ b,∑ c,∑ d, eps a b c d • alt [b,c,d]
def contraction5Ext (m : I4) : ZMat :=
  sign4 m • ∑ a,∑ b,∑ c,∑ d, eps a b c d • alt [m,a,b,c,d]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem four_contract : contraction4=24 • J := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem three_contract : ∀ m, contraction3 m=6 • (lower m*J) := by decide

private theorem five_zero : ∀ m a b c d, alt [m,a,b,c,d]=0 := by decide
theorem five_contract (m : I4) : contraction5Ext m=0 := by simp [contraction5Ext,five_zero]

/-- For a general tensor-valued contraction, all 11d indices outside the
four-dimensional support vanish. This reduces the genuine Freund-Rubin
component sum to the 4d antisymmetrized Clifford calculation. -/
theorem electric_support {W : Type*} [AddCommMonoid W] [Module ℝ W] (f : ℝ)
    (K : I11 → I11 → I11 → I11 → W) :
    (∑ a,∑ b,∑ c,∑ d, fourForm f a b c d • K a b c d)=
    ∑ a:I4,∑ b:I4,∑ c:I4,∑ d:I4, (f*(eps a b c d:ℝ)) • K (.inl a) (.inl b) (.inl c) (.inl d) := by
  simp only [Fintype.sum_sum_type,fourForm,eps11,Int.cast_zero,mul_zero,zero_smul,Finset.sum_const_zero,add_zero]

def realMat (A : ZMat) : RMat := A.map (Int.castRingHom ℝ)

theorem real_entries (A : ZMat) (i j : Fiber) : realMat A i j=(A i j:ℝ) := rfl

/-- External five-gamma contraction minus eight delta/triple contractions;
the sign is for Dsuper=∇+(Γ₅−8δΓ₃)F/288. -/
def externalFlux (f : ℝ) (m : I4) : RMat :=
  (f/288) • (realMat (contraction5Ext m) - 8 • realMat (contraction3 m))

theorem external_flux (f : ℝ) (m : I4) : externalFlux f m=(-f/6) • realMat (lower m*J) := by
  ext i j;rw [externalFlux,five_contract,three_contract]
  change (f/288)*(0-(8:ℕ) • (((6:ℕ) • ((lower m*J) i j):ℤ):ℝ)) =
    (-f/6)*(((lower m*J) i j:ℤ):ℝ)
  simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat];ring

/-- Internal gamma=J⊗c₇. The 4d factor of ΓₘΓ^{abcd}Fₐᵦ𝒸𝒹/288
is J times the contracted electric volume; the delta term vanishes. -/
def internalFluxFactor (f : ℝ) : RMat := (f/288) • realMat (J*contraction4)

theorem internal_flux (f : ℝ) : internalFluxFactor f=(-f/12) • (1:RMat) := by
  rw [internalFluxFactor,four_contract,mul_smul_comm,J_square]
  ext i j
  change (f/288)*(((24:ℕ) • (-((1:ZMat) i j)):ℤ):ℝ)=(-f/12)*((1:RMat) i j)
  by_cases h:i=j <;> simp [Matrix.one_apply,h] <;> ring

theorem freund_rubin_killing_coefficients (L : ℝ) (hL : L≠0) :
    (∀ m, -externalFlux (3/L) m=(1/(2*L)) • realMat (lower m*J)) ∧
      -internalFluxFactor (3/L)=(1/(2*(2*L))) • (1:RMat) := by
  constructor
  · intro m;rw [external_flux,←neg_smul];congr 1;field_simp;ring
  · rw [internal_flux,←neg_smul];congr 1;field_simp;ring

end AdS4CFT3.GravitinoClifford
#print axioms AdS4CFT3.GravitinoClifford.freund_rubin_killing_coefficients

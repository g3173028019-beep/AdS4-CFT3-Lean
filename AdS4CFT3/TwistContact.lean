import AdS4CFT3.TwistBasis
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Full leading-twist highest-weight tensor primaries and spin selection
Actual two-particle polynomials are annihilated by all three conformal K's.
Their symmetrized spacetime wave has a pointwise node at coincidence for
positive spin, hence a zero local no-derivative contact matrix element.
This statement is about contact vertices, not graviton exchange. -/
namespace AdS4CFT3.TwistContact
open CartesianHarmonics TwistBasis FullGram PhysicalGram RadialNormDictionary
open BallGenerators BallPBW MvPolynomial
open scoped BigOperators TensorProduct
noncomputable section

def c (l k : ℕ) : ℂ := (-1)^k*l.choose k
abbrev Pair := CPoly ⊗[ℂ] CPoly
def basisPair (Δ : ℝ) (k m : ℕ) : Pair := Q Δ k ⊗ₜ[ℂ] Q Δ m
def ket (Δ : ℝ) (l : ℕ) : Pair :=
  ∑ k∈Finset.range (l+1),c l k • basisPair Δ k (l-k)
def diagonal (T : Module.End ℂ CPoly) : Module.End ℂ Pair :=
  TensorProduct.map T LinearMap.id+TensorProduct.map LinearMap.id T

theorem step (l k : ℕ) (hk : k≤l) : c l (k+1)*(k+1)+c l k*(l-k)=0 := by
  have h : (l.choose (k+1):ℂ)*(k+1)=(l.choose k:ℂ)*(l-k) := by
    exact_mod_cast Nat.choose_succ_right_eq l k
  unfold c;rw [pow_succ];linear_combination -((-1:ℂ)^k)*h

/-- Cancellation of each two-slot coefficient; valid for any linear
evaluation, including the actual algebraic tensor product. -/
theorem cancel {M : Type*} [AddCommGroup M] [Module ℂ M] (l : ℕ) (a : ℂ) (F : ℕ→ℕ→M) :
    (∑ k∈Finset.range (l+1),c l k • (((k:ℂ)*a) • F (k-1) (l-k)+(((l-k:ℕ):ℂ)*a) • F k (l-k-1)))=0 := by
  cases l with
  | zero => simp [c]
  | succ l =>
    simp_rw [smul_add,smul_smul,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f:=fun k=>(c (l+1) k*((k:ℂ)*a)) • F (k-1) (l+1-k)),
      Finset.sum_range_succ (f:=fun k=>(c (l+1) k*(((l+1-k:ℕ):ℂ)*a)) • F k (l+1-k-1))]
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_smul,zero_add,add_zero,Nat.sub_self,Nat.add_sub_cancel,Nat.add_sub_add_right]
    rw [←Finset.sum_add_distrib];apply Finset.sum_eq_zero;intro k hk
    have hk0 : k≤l := by simpa using hk
    have h1 : l+1-k-1=l-k := by omega
    rw [h1,←add_smul,show c (l+1) (k+1)*((↑(k+1):ℂ)*a)+c (l+1) k*((↑(l+1-k):ℂ)*a)=
      (c (l+1) (k+1)*((k+1:ℕ):ℂ)+c (l+1) k*((↑(l+1-k):ℂ)))*a by ring]
    have h:=step (l+1) k (by omega)
    push_cast [Nat.cast_sub (show k≤l+1 by omega)] at *;rw [h,zero_mul,zero_smul]

theorem is_primary {Δ : ℝ} (hΔ : 0<Δ) (i : Fin 3) (l : ℕ) :
    diagonal (SingletonAction.KE (Δ:ℂ) i) (ket Δ l)=0 := by
  unfold ket;simp only [map_sum,map_smul,diagonal,LinearMap.add_apply,basisPair,TensorProduct.map_tmul,
    LinearMap.id_apply,lower_all hΔ,←TensorProduct.smul_tmul',TensorProduct.tmul_smul]
  exact cancel l (ξ i) (basisPair Δ)

def wavePair (Δ : ℝ) (l : ℕ) (p q : Point) : ℂ :=
  ∑ k∈Finset.range (l+1),c l k*atom Δ k p*atom Δ (l-k) q

/-- The explicit tensor wave is the relative-coordinate spin harmonic. -/
theorem relative {Δ : ℝ} (hΔ : 0<Δ) (l : ℕ) (p q : Point) :
    wavePair Δ l p q=base Δ p*base Δ q*(Z q-Z p)^l := by
  unfold wavePair;simp_rw [atom_value hΔ]
  rw [show Z q-Z p=(-Z p)+Z q by ring,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  rw [c,show -Z p=(-1)*Z p by ring,mul_pow];ring

theorem even_exchange {Δ : ℝ} (hΔ : 0<Δ) {l : ℕ} (hl : Even l) (p q : Point) :
    wavePair Δ l p q=wavePair Δ l q p := by
  rw [relative hΔ,relative hΔ,show Z q-Z p= -(Z p-Z q) by ring,hl.neg_pow];ring

theorem node {Δ : ℝ} (hΔ : 0<Δ) {l : ℕ} (hl : 0<l) (p : Point) : wavePair Δ l p p=0 := by
  rw [relative hΔ,sub_self,zero_pow hl.ne',mul_zero]

/-- In arbitrary units/coordinates, every diagonal scalar contact
functional supported on coincidence vanishes for these primary waves.
Their normalization need not be divided out to establish the zero. -/
theorem contact_vanishes {Δ : ℝ} (hΔ : 0<Δ) {l : ℕ} (hl : 0<l)
    {M : Type*} [MeasurableSpace M] (μ : MeasureTheory.Measure M) (X : M→Point) (w : M→ℝ) :
    ∫ x,w x*‖wavePair Δ l (X x) (X x)‖^2 ∂μ=0 := by simp [node hΔ hl]

#print axioms is_primary
#print axioms contact_vanishes
end
end AdS4CFT3.TwistContact

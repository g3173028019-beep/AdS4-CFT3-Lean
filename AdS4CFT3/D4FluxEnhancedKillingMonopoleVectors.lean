import AdS4CFT3.D4FluxFlavorKillingCurrentMetric

/-! # The twelve actual enhanced Killing fields and their monopole charges

A real rotation of ℂ⁴ splits into a complex-linear U(4) part and an
antilinear part B·conj(z). Skewness Bᵀ=−B makes the latter tangent.
Pulling it around a common unit phase detects weight −2. Thus a
nonzero enhanced vector field on the lens exists precisely for k=1,2,
and the two complex charge directions have integer monopole units ±2/k.
Unlike counting an adjoint representation label, we prove the descent
criterion on the actual coordinate vector fields. -/
noncomputable section
namespace AdS4CFT3.D4FluxEnhancedKillingMonopoleVectors
open Matrix Gravity ABJM
open scoped ComplexConjugate
open D4FluxFlavorKillingCurrentMetric (M Vec herm)
def anti (B:M) (z:Vec) (i:Fin 4):ℂ:=∑j,B i j*conj (z j)
def skew (B:M):Prop:=∀i j,B i j= -B j i
theorem character (B:M) (c:ℂ) (z:Vec) (i:Fin 4):
    anti B (fun j=>c*z j) i=conj c*anti B z i:=by
  simp only [anti,map_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
def basis (j:Fin 4):Vec:=fun i=>if i=j then 1 else 0
theorem restrict_basis (B:M) (i j:Fin 4):anti B (basis j) i=B i j:=by
  simp [anti,basis,apply_ite,mul_ite]
theorem detects (B:M):(∀z:Vec,∀i,anti B z i=0) ↔ B=0:=by
  constructor
  · intro h;ext i j;simpa [restrict_basis] using h (basis j) i
  · rintro rfl;intro z i;simp [anti]
/-- Stronger than real tangency: the full complex coordinate pairing
with the position vanishes identically for an antisymmetric B. -/
theorem tangent (B:M) (H:skew B) (z:Vec):herm z (anti B z)=0:=by
  let F:=fun i j:Fin 4=>conj (z i)*(B i j*conj (z j))
  have refl (i j:Fin 4):F i j= -F j i:=by dsimp [F];rw [H i j];ring
  have E:(∑i,∑j,F i j)= -(∑i,∑j,F i j):=by
    calc (∑i,∑j,F i j)=∑i,∑j,-F j i:=Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>refl i j))
         _= -(∑i,∑j,F i j):=by simp only [Finset.sum_neg_distrib];rw [Finset.sum_comm]
  have eq:herm z (anti B z)=∑i,∑j,F i j:=by simp only [herm,anti,Finset.mul_sum,F]
  rw [eq];linear_combination E/2
def descends (k:ℕ) (B:M):Prop:=∀g:residual k,∀z:Vec,∀i,
  anti B (fun j=>(g.val:ℂ)*z j) i=(g.val:ℂ)*anti B z i
theorem phase_real (g:Circle):conj (g:ℂ)=g ↔(g:ℂ)^2=1:=by
  have h:(g:ℂ)*conj (g:ℂ)=1:=by rw [←Circle.coe_inv_eq_conj,←Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  constructor
  · intro e;rw [pow_two];simpa only [e] using h
  · intro e;apply mul_left_cancel₀ (Circle.coe_ne_zero g);rw [h,←pow_two,e]
theorem equivariance (k:ℕ) [NeZero k] (B:M):
    descends k B ↔B=0 ∨k∣2 :=by
  constructor
  · intro h;by_cases b:B=0
    · exact Or.inl b
    · right;apply (residual_character_trivial_iff k 2).mp
      obtain ⟨i,j,n⟩:∃i j,B i j≠0:=by by_contra! h;apply b;ext i j;exact h i j
      intro g;apply (phase_real _).mp
      have e:=h g (basis j) i;rw [character,restrict_basis] at e
      exact mul_right_cancel₀ n e
  · rintro (rfl|d)
    · intro g z i;simp [anti]
    · intro g z i;rw [character,(phase_real _).mpr ((residual_character_trivial_iff k 2).mpr d g)]
abbrev Pair:={p:Fin 4×Fin 4 // p.1<p.2}
def extend (v:Pair→ℂ) (i j:Fin 4):ℂ:=
  if a : i < j then v ⟨(i,j),a⟩
  else if b : j < i then -(v ⟨(j,i),b⟩) else 0
theorem extension (v:Pair→ℂ):skew (extend v):=by
  intro i j;rcases lt_trichotomy i j with h|h|h
  · simp [extend,h,h.not_gt]
  · subst j;simp [extend]
  · simp [extend,h,h.not_gt]
theorem diagonal (B:M) (h:skew B) (i:Fin 4):B i i=0:=by linear_combination (h i i)/2
def restrict (B:M):Pair→ℂ:=fun p=>B p.val.1 p.val.2
def independent: (Pair→ℂ)≃{B:M // skew B} where
  toFun v:=⟨extend v,extension v⟩
  invFun B:=restrict B.val
  left_inv v:=by funext p;simp [restrict,extend,p.property]
  right_inv B:=by
    apply Subtype.ext;ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [extend,restrict,h]
    · subst j;simp [extend,diagonal _ B.property]
    · simp [extend,restrict,h,h.not_gt,B.property i j]
theorem enhanced_rank:Fintype.card Pair=6 ∧2*Fintype.card Pair=12:=by decide
theorem level (k:ℕ) [NeZero k] (B:M) (b:B≠0):
    descends k B ↔k=1 ∨k=2 :=by rw [equivariance,or_iff_right b];exact Nat.dvd_prime Nat.prime_two
end AdS4CFT3.D4FluxEnhancedKillingMonopoleVectors
#print axioms AdS4CFT3.D4FluxEnhancedKillingMonopoleVectors.equivariance

import AdS4CFT3.CartanTurns
/-! Poincaré supercharges from the computed compact AdS spin generator.
Use a common real core with complex structure: the self-adjoint energy
acts by -i times the geometric compact adjoint action. The raising charge
is derived by diagonalizing Ω, not assigned a half-integer grading. -/
noncomputable section
namespace AdS4CFT3.RadialSupercharge
open FlavorCartans BPSSquares UnitaryBPS Orthosymplectic AdSSymplectic
open GravitinoClifford InternalKillingBracket Matrix CartanTurns Module
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def D {k:ℕ} (π:Core (Label k 0) V) : Module.End ℝ V := π.even H

structure Radial {k:ℕ} (π:Core (Label k 0) V) where
  imag : Module.End ℝ V
  imag_sq : ∀ x,imag (imag x)= -x
  complex_energy : ∀ x,D π (imag x)=imag (D π x)
  /-- Physicists' self-adjoint radial energy acts as -i times the real
  even-odd Lie bracket. The odd part of [H,Q] is energy*Q by osp. -/
  energy_odd : ∀ Q x,D π (π.odd Q x)-π.odd Q (D π x)= -imag (π.odd (energy*Q) x)

theorem compact_square (k:ℕ) (Q:Odd (Label k 0)) : eTurn k (eTurn k Q)= -Q := by
  change Ω*(Ω*Q)= -Q;rw [←Matrix.mul_assoc,omega_square,Matrix.neg_mul,Matrix.one_mul]

private theorem compact_action (k:ℕ) (Q:Odd (Label k 0)) : energy*Q=(-1/2:ℝ) • eTurn k Q := by
  change ((-1/2:ℝ) • Ω)*Q=(-1/2:ℝ) • (Ω*Q);rw [Matrix.smul_mul]

theorem commutator {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (Q:Odd (Label k 0)) (x:V) :
    D π (π.odd Q x)=π.odd Q (D π x)+(1/2:ℝ) • S.imag (π.odd (eTurn k Q) x) := by
  have h:=S.energy_odd Q x;rw [compact_action,map_smul,LinearMap.smul_apply,map_smul] at h
  calc _=(D π (π.odd Q x)-π.odd Q (D π x))+π.odd Q (D π x) := by abel
       _=_ := by rw [h];module

/-- Positive- and negative-energy eigenparts of a real global generator. -/
def raised {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (Q:Odd (Label k 0)) : Module.End ℝ V :=
  (1/2:ℝ) • (π.odd Q+S.imag*π.odd (eTurn k Q))
def lowered {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (Q:Odd (Label k 0)) : Module.End ℝ V :=
  (1/2:ℝ) • (π.odd Q-S.imag*π.odd (eTurn k Q))

theorem split_odd {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (Q:Odd (Label k 0)) :
    raised S Q+lowered S Q=π.odd Q := by unfold raised lowered;module

theorem energy_shift {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (Q:Odd (Label k 0))
    (x:V) (Δ:ℝ) (hx:D π x=Δ • x) :
    D π (raised S Q x)=(Δ+1/2) • raised S Q x ∧ D π (lowered S Q x)=(Δ-1/2) • lowered S Q x := by
  have h₁:=commutator S Q x;rw [hx,map_smul] at h₁
  have h₂ : D π (S.imag (π.odd (eTurn k Q) x))=Δ • S.imag (π.odd (eTurn k Q) x)+(1/2:ℝ) • π.odd Q x := by
    rw [S.complex_energy,commutator S (eTurn k Q),compact_square,hx,map_neg,LinearMap.neg_apply,map_neg,map_smul,map_add,map_smul,map_smul,map_neg,S.imag_sq,neg_neg]
  constructor <;> simp only [raised,lowered,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    Module.End.mul_apply,map_smul,map_add,map_sub,h₁,h₂] <;> module

def chain {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (x:V) : List (Odd (Label k 0))→V
  | []=>x
  | Q::rest=>raised S Q (chain S x rest)

theorem chain_eigen {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (x:V) (Δ:ℝ) (hx:D π x=Δ • x)
    (qs:List (Odd (Label k 0))) : D π (chain S x qs)=(Δ+(qs.length:ℝ)/2) • chain S x qs := by
  induction qs with
  | nil=>simpa [chain] using hx
  | cons Q qs ih=>
    have e:=(energy_shift S Q (chain S x qs) _ ih).1
    convert e using 1 <;> simp [chain] <;> congr 1 <;> ring

/-- The real and imaginary linear span of all n-fold raising descendants
(including translations when realized as two odd anticommutators). -/
def level {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (x:V) (n:ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun z:(Fin n→Odd (Label k 0))×Bool=>
    if z.2 then S.imag (chain S x (List.ofFn z.1)) else chain S x (List.ofFn z.1))

theorem level_eigen {k:ℕ} {π:Core (Label k 0) V} (S:Radial π) (x:V) (Δ:ℝ) (hx:D π x=Δ • x)
    (n:ℕ) : level S x n≤(D π).eigenspace (Δ+(n:ℝ)/2) := by
  apply Submodule.span_le.mpr;rintro _ ⟨⟨qs,b⟩,rfl⟩
  have e:=chain_eigen S x Δ hx (List.ofFn qs);rw [List.length_ofFn] at e
  apply Module.End.mem_eigenspace_iff.mpr;cases b
  · exact e
  · change D π (S.imag _)=(Δ+(n:ℝ)/2) • S.imag _
    rw [S.complex_energy,e,map_smul]

end AdS4CFT3.RadialSupercharge
#print axioms AdS4CFT3.RadialSupercharge.level_eigen

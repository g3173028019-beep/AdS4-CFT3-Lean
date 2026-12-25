import AdS4CFT3.D4FluxUnitaryBlockDenominator

/-! # Factorization of the two independent gauge-node Haar traces

We integrate the product of two genuine finite characters whose
variables live on different nodes of U(N)×U(N). Splitting a weight
into its two color restrictions and projecting the product-Haar
character proves factorization even for complex Fourier coefficients.
Applied to the unsigned Vandermonde norms, the *signed residual
root numerator* has compact-torus integral exactly (N!)². -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoNodeFourierFactorization
open MeasureTheory
open scoped ComplexConjugate
open D4FluxResidualWeylAlternant (Perm Cartan Charge permute alt sgn amp staircase)
open D4FluxIndexHaarProjection (Holonomy Weight probability character finite_terms)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxUnitaryBlockDenominator (block fourier two_nodes block_integral)
def join {n:ℕ} (p q:Charge n):Weight (Color n):=fun u=>if u.1 then q u.2 else p u.2
theorem split {n:ℕ} (p q:Charge n) (x:Holonomy (Color n)):
    character (join p q) x=character p (fun i=>x (false,i))*character q (fun i=>x (true,i)) := by
  simp only [character,Fintype.prod_prod_type,Fintype.prod_bool,join,Bool.false_eq_true,ite_false,ite_true];ring
theorem zero {n:ℕ} (p q:Charge n):join p q=0 ↔ p=0 ∧ q=0 := by
  constructor
  · intro E;constructor
    · funext i;exact congrFun E (false,i)
    · funext i;exact congrFun E (true,i)
  · rintro ⟨rfl,rfl⟩;funext u;rcases u with ⟨b,i⟩;cases b <;>rfl
def packet {n:ℕ} {I:Type*} [Fintype I] (p:I→Charge n) (a:I→ℂ) (x:Cartan n):ℂ:=∑i,a i*character (p i) x
theorem word {n:ℕ} {I J:Type*} [Fintype I] [Fintype J] (p:I→Charge n) (a:I→ℂ) (q:J→Charge n) (b:J→ℂ) (x:Holonomy (Color n)):
    packet p a (fun i=>x (false,i))*packet q b (fun i=>x (true,i))=
      ∑u:I×J,(a u.1*b u.2)*character (join (p u.1) (q u.2)) x := by
  rw [packet,Finset.sum_mul];simp only [packet,Fintype.sum_prod_type,Finset.mul_sum,split]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem factor {n:ℕ} {I J:Type*} [Fintype I] [Fintype J] (p:I→Charge n) (a:I→ℂ) (q:J→Charge n) (b:J→ℂ):
    (∫x,packet p a (fun i=>x (false,i))*packet q b (fun i=>x (true,i)) ∂probability (Color n))=
      (∫x,packet p a x ∂probability (Fin n))*(∫x,packet q b x ∂probability (Fin n)) := by
  classical
  simp_rw [word];rw [finite_terms];simp only [packet,finite_terms,Fintype.sum_prod_type,zero]
  rw [Finset.sum_mul];simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;by_cases h:p i=0 <;>by_cases g:q j=0 <;>simp [h,g]
abbrev Label (n:ℕ):=Perm n×Perm n
def vacuumCharge {n:ℕ} (u:Label n):Charge n:=permute (staircase n) u.1-permute (staircase n) u.2
def vacuumAmp {n:ℕ} (u:Label n):ℂ:=sgn u.1*sgn u.2
theorem unpack {n:ℕ} (x:Cartan n):block x=packet vacuumCharge vacuumAmp x := by
  rw [D4FluxUnitaryBlockDenominator.fourier,amp];rfl
theorem integral (n:ℕ):(∫x:Holonomy (Color n),density x ∂probability (Color n))=(n.factorial:ℂ)^2 := by
  simp_rw [two_nodes,unpack];rw [factor];simp_rw [←unpack,block_integral,pow_two]
end AdS4CFT3.D4FluxTwoNodeFourierFactorization
#print axioms AdS4CFT3.D4FluxTwoNodeFourierFactorization.integral

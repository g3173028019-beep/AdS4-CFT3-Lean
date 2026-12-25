import AdS4CFT3.D4FluxAbelianIndexOneLoop
import AdS4CFT3.D4FluxAnyRankResidualWeylIntegral
import AdS4CFT3.D4FluxBareCasimirCuts

/-! # All matter and vector oscillators of a finite-rank ordinary index sector

The two node cocharacters are completely independent. Every ordered
bifundamental has its actual magnetic shift |mᵢ−m̃ⱼ| in addition
to spin and derivative grading. Every ordered pair of distinct
colors at either node contributes a binary vector numerator,
including the degree-zero residual roots of a coincident block.
All compact color characters and scalar/fermion signs are kept.
Finite products at twice-degree d produce the exact finite Fock
coefficient; the zero-point shift is kept outside this coefficient.
This file concerns the supplied localization rule, not a derivation
of localization from the quantum path integral. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonabelianOrdinaryIndexShell
open Polynomial (C X)
open scoped Polynomial
open D4FluxIndexHaarProjection (Weight Holonomy edge character char_add char_zero)
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxAbelianAllOrderFock (Atom Local includeAtom charge1 fermion flav deg)
abbrev Flux (n:ℕ):=Fin n→ℤ
abbrev Modes (n d:ℕ):=(Fin n×Fin n×Local d) ⊕Root n
instance modeEquality (n d:ℕ):DecidableEq (Modes n d):=Classical.decEq _
def gauge {n d:ℕ}:Modes n d→Weight (Color n)
  | .inl (i,j,a)=>edge (true,j) (false,i) (charge1 (includeAtom a))
  | .inr w=>root w
def maxOcc {n d:ℕ}:Modes n d→ℕ
  | .inl (_,_,a)=>D4FluxAbelianAllOrderFock.cap a
  | .inr _=>1
def cost {n d:ℕ} (m t:Flux n):Modes n d→ℕ
  | .inl (i,j,a)=>deg (includeAtom a)+2*(m i-t j).natAbs
  | .inr a=>2*((if a.val.1 then t else m) a.val.2.1-(if a.val.1 then t else m) a.val.2.2).natAbs
def letter {n d:ℕ} (r s:ℂ):Modes n d→ℂ
  | .inl (_,_,a)=>D4FluxAbelianIndexOneLoop.kind (includeAtom a)*flav (includeAtom a) r s
  | .inr _=> -1
abbrev Fock (n d:ℕ):=(a:Modes n d)→Fin (maxOcc a+1)
def singletPhase {n:ℕ} (k:ℕ) (m t:Flux n):Weight (Color n):=
  fun c=>if c.1 then -(k:ℤ)*t c.2 else k*m c.2
def totalCost {n d:ℕ} (m t:Flux n) (v:Fock n d):ℕ:=∑a,(v a).val*cost m t a
def colorCharge {n d:ℕ} (v:Fock n d):Weight (Color n):=∑a,(v a).val • gauge a
def amplitude {n d:ℕ} (r s:ℂ) (v:Fock n d):ℂ:=∏a,letter r s a^(v a).val
def entry {n d:ℕ} (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)) (a:Modes n d) (j:Fin (maxOcc a+1)):Polynomial ℂ:=
  C ((letter r s a*character (gauge a) x)^j.val)*X^(j.val*cost m t a)
def loop (d:ℕ) {n:ℕ} (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=
  ∏a:Modes n d,∑j,entry m t r s x a j
theorem pow_phase {n:ℕ} (q:Weight (Color n)) (x:Holonomy (Color n)) (j:ℕ):
    character q x^j=character (j • q) x := by
  induction j with
  | zero=>simp [char_zero]
  | succ j ih=>rw [pow_succ,ih,add_nsmul,one_nsmul,char_add]
theorem combine {n:ℕ} {I:Type*} (S:Finset I) (q:I→Weight (Color n)) (x:Holonomy (Color n)):
    (∏i∈S,character (q i) x)=character (∑i∈S,q i) x := by
  classical
  induction S using Finset.induction with
  | empty=>simp [char_zero]
  | insert i s notin ih=>simp only [Finset.sum_insert notin,Finset.prod_insert notin,ih,char_add]
theorem grouped {n d:ℕ} (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)) (v:Fock n d):
    (∏a:Modes n d,entry m t r s x a (v a))=
       C (amplitude r s v*character (colorCharge v) x)*X^(totalCost m t v) := by
  simp only [entry,Finset.prod_mul_distrib,←map_prod,mul_pow,Finset.prod_pow_eq_pow_sum,pow_phase,combine,amplitude,colorCharge,totalCost]
theorem expanded (d:ℕ) {n:ℕ} (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    loop d m t r s x=∑v:Fock n d,C (amplitude r s v*character (colorCharge v) x)*X^(totalCost m t v) := by
  unfold loop;rw [Fintype.prod_sum];simp_rw [grouped]
def shell (d:ℕ) {n:ℕ} (m t:Flux n):Finset (Fock n d):=Finset.univ.filter (fun v=>totalCost m t v=d)
theorem coefficient (d:ℕ) {n:ℕ} (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    (loop d m t r s x).coeff d=∑v∈shell d m t,amplitude r s v*character (colorCharge v) x := by
  rw [expanded,Polynomial.finsetSum_coeff,shell,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro v _;rw [Polynomial.coeff_C_mul_X_pow]
  by_cases H:d=totalCost m t v
  · rw [if_pos H,if_pos H.symm]
  · rw [if_neg H,if_neg (Ne.symm H)]
theorem derivative_cut {d n:ℕ} (m t:Flux n) (i j:Fin n) (a:Atom) (H:d/4<a.2.2.2):
    d<deg a+2*(m i-t j).natAbs := by unfold deg;omega
theorem residual {d n:ℕ} (m t:Flux n) (a:Root n):
    cost (d:=d) m t (.inr a)=0 ↔ (if a.val.1 then t else m) a.val.2.1=(if a.val.1 then t else m) a.val.2.2 := by
  simp [cost,sub_eq_zero]
def exponent2 {n:ℕ} (m t:Flux n) (d:ℕ):ℤ:=2*D4FluxBareCasimirCuts.epsilon m t+d
end AdS4CFT3.D4FluxNonabelianOrdinaryIndexShell
#print axioms AdS4CFT3.D4FluxNonabelianOrdinaryIndexShell.coefficient

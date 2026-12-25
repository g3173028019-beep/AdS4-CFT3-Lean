import AdS4CFT3.D4VacuumBiunitaryHessian

/-! # Residual torus on an actual non-diagonal color excitation

The two orientations u=δYᵢⱼ, w=conj δYⱼᵢ transform by the *same*
character e^{i(θᵢ−θⱼ)}. A single edge cannot define a constant
gauge-invariant linear local operator even though its genuine
gauge-fixed mass is known. A compact torus element of order two
already changes the sign of the complete excitation while fixing
the background. No approximation or distinct eigenvalue assumption
is needed for that selection rule. -/
noncomputable section
namespace AdS4CFT3.D4VacuumEdgeTorus
open Matrix Complex
open ABJM (UN ColorMatrix phaseUnitary)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumMatterVariation (Field)
open D4VacuumColorBlocks (diagonalField block)
open D4VacuumPairKernel (Pair)
open D4VacuumBiunitaryHessian (transform actionLinear)
def cartan {n : ℕ} (g:Fin n→Circle) : UN n × UN n := (phaseUnitary g,phaseUnitary g)
def charge {n : ℕ} (g:Fin n→Circle) (i j:Fin n) := (g i:ℂ)*star (g j:ℂ)

theorem acts {n : ℕ} (g:Fin n→Circle) (Y:Field n) (a:Fin 4) (i j:Fin n) :
    transform (cartan g) Y a i j=charge g i j*Y a i j := by
  simp only [transform,cartan,ABJM.bifundamental,phaseUnitary,Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply,charge];ring

theorem reversed {n : ℕ} (g:Fin n→Circle) (i j:Fin n) : star (charge g j i)=charge g i j := by
  simp [charge,mul_comm]

theorem charge_self {n : ℕ} (g:Fin n→Circle) (i:Fin n) : charge g i i=1 := by
  change (g i:ℂ)*star (g i:ℂ)=1
  rw [mul_comm,← D4CollectiveHiggsGram.star_norm,Circle.normSq_coe];norm_num

theorem fixes {n : ℕ} (g:Fin n→Circle) (v:Fin n→V) : transform (cartan g) (diagonalField v)=diagonalField v := by
  funext a;ext i j;rw [acts];by_cases e:i=j
  · subst j;rw [charge_self,one_mul]
  · simp [diagonalField,Matrix.diagonal_apply_ne _ e]

theorem block_covariance {n : ℕ} (g:Fin n→Circle) (Z:Field n) (i j:Fin n) :
    block (transform (cartan g) Z) i j=(charge g i j) • block Z i j := by
  apply Prod.ext <;> funext a <;> simp only [block,acts,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,star_mul,reversed] <;> ring

def insert {n : ℕ} (i j:Fin n) (x:Pair) : Field n :=fun a p q=>
  if p=i then (if q=j then x.1 a else 0) else
  if p=j then (if q=i then star (x.2 a) else 0) else 0

theorem block_insert {n : ℕ} {i j:Fin n} (ij:i≠j) (x:Pair) : block (insert i j x) i j=x := by
  apply Prod.ext <;> funext a <;> simp [block,insert,ij,Ne.symm ij]

theorem diag_insert {n : ℕ} {i j:Fin n} (ij:i≠j) (x:Pair) (a:Fin 4) (p:Fin n) :
    insert i j x a p p=0 := by
  by_cases I:p=i <;> by_cases J:p=j <;> simp_all [insert]

theorem insert_covariance {n : ℕ} (g:Fin n→Circle) {i j:Fin n} (ij:i≠j) (x:Pair) :
    transform (cartan g) (insert i j x)=insert i j (charge g i j • x) := by
  funext a;ext p q;rw [acts]
  by_cases P:p=i
  · subst p;by_cases Q:q=j <;> simp [insert,Q,smul_eq_mul]
  · by_cases J:p=j
    · subst p;by_cases Q:q=i <;> simp [insert,P,Q,smul_eq_mul,reversed]
    · simp [insert,P,J]

def flip {n : ℕ} (i:Fin n) (p:Fin n) : Circle :=if p=i then -1 else 1
theorem half_turn {n : ℕ} {i j:Fin n} (h:i≠j) : charge (flip i) i j= -1 := by
  simp [charge,flip,Ne.symm h]

theorem insert_neg {n : ℕ} (i j:Fin n) (x:Pair) : insert i j (-x)= -insert i j x := by
  funext a;ext p q;simp only [insert,Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,star_neg,Matrix.neg_apply]
  split_ifs <;> simp

theorem transform_line {n : ℕ} (p:UN n × UN n) (Y Z:Field n) (t:ℝ) :
    transform p (Y+t • Z)=transform p Y+t • transform p Z := by
  funext a
  change actionLinear p (Y a+t • Z a)=actionLinear p (Y a)+t • actionLinear p (Z a)
  simp only [map_add,map_smul]

def Invariant {n : ℕ} {A : Type*} (O:Field n→A) := ∀ p Y,O (transform p Y)=O Y

theorem even {n : ℕ} {A : Type*} {O:Field n→A} (o:Invariant O) (v:Fin n→V) {i j:Fin n} (ij:i≠j)
    (x:Pair) (t:ℝ) : O (diagonalField v+(-t) • insert i j x)=O (diagonalField v+t • insert i j x) := by
  have e:=o (cartan (flip i)) (diagonalField v+t • insert i j x)
  rw [transform_line,fixes,insert_covariance _ ij,half_turn ij,neg_one_smul,insert_neg,smul_neg,← neg_smul] at e
  exact e

theorem no_linear_response {n : ℕ} {O:Field n→ℂ} (o:Invariant O) (v:Fin n→V) {i j:Fin n} (ij:i≠j)
    (x:Pair) {d:ℂ} (h:HasDerivAt (fun t:ℝ=>O (diagonalField v+t • insert i j x)) d 0) : d=0 := by
  let f:=fun t:ℝ=>O (diagonalField v+t • insert i j x)
  have d0:HasDerivAt f d 0:=h
  have dn:HasDerivAt f d (-(0:ℝ)):=by simpa using d0
  have e:=dn.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have eq:(fun t:ℝ=>f (-t))=f:=funext (even o v ij x)
  change HasDerivAt (fun t:ℝ=>f (-t)) ((-1:ℝ) • d) 0 at e
  rw [eq,neg_one_smul] at e
  have u:=d0.unique e;linear_combination u/2

end AdS4CFT3.D4VacuumEdgeTorus
#print axioms AdS4CFT3.D4VacuumEdgeTorus.no_linear_response

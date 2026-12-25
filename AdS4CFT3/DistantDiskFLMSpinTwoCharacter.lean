import AdS4CFT3.DistantDiskFLMVectorOrientation

/-!
# Spin-two orientation character for the stress-tensor FLM channel

The CFT tensor-representation modular contraction is the character
of the product of the two time reflections after the spacelike
separation inversion (Casini–Testé–Torroba, arXiv:2103.15847 §4.5).
For a symmetric two-tensor its actual symmetrized trace is
½[(tr M)²+tr(M²)]; one invariant Lorentz-metric trace is then
removed. We derive both traces from the reflection algebra rather
than assigning a guessed spin multiplicity.
-/
noncomputable section
open Real
namespace AdS4CFT3.DistantDiskFLM.Vector

def normalM (n v : V) (i j : Fin 3) := normal n (normal v (basis j)) i
def trLinear (M : Fin 3→Fin 3→ℝ) := ∑i:Fin 3,M i i
def trSquared (M : Fin 3→Fin 3→ℝ) := ∑i:Fin 3,∑j:Fin 3,M i j*M j i
def symTrace (M : Fin 3→Fin 3→ℝ) := (∑i:Fin 3,∑j:Fin 3,(M i i*M j j+M i j*M j i)/2)
def tracelessTrace (M : Fin 3→Fin 3→ℝ) := symTrace M-1

theorem normal_symmetric (n x y : V) : pair (normal n x) y=pair x (normal n y) := by simp only [pair,normal]; ring

theorem normal_isometry {n : V} (N : pair n n= -1) (x y : V) : pair (normal n x) (normal n y)=pair x y := by
  have H : pair (normal n x) (normal n y)-pair x y=4*pair n x*pair n y*(pair n n+1) := by simp only [pair,normal]; ring
  rw [N] at H; linarith only [H]

theorem normal_inv {n : V} (N : pair n n= -1) (x : V) : normal n (normal n x)=x := by
  funext i; have H : pair n (normal n x)= -pair n x := by
    have E : pair n (normal n x)=pair n x+2*pair n x*pair n n := by simp only [pair,normal]; ring
    rw [N] at E; linarith only [E]
  change x i+2*pair n x*n i+2*pair n (normal n x)*n i=x i
  rw [H]; ring

theorem normal_conjugation {n : V} (N : pair n n= -1) (v x : V) :
    normal n (normal v (normal n x))=normal (normal n v) x := by
  funext i
  have d:=congrFun (normal_inv N x) i
  have e : pair n (normal v (normal n x))=pair n (normal n x)+2*pair v (normal n x)*pair n v := by simp only [pair,normal]; ring
  change normal v (normal n x) i+2*pair n (normal v (normal n x))*n i=x i+2*pair (normal n v) x*normal n v i
  rw [e,normal_symmetric n v x]
  change normal n x i+2*pair v (normal n x)*v i+2*(pair n (normal n x)+2*pair v (normal n x)*pair n v)*n i=_
  change normal n x i+2*pair n (normal n x)*n i=x i at d
  rw [←d]; unfold normal; ring

theorem product_action (n v x : V) (i : Fin 3) :
    normal n (normal v x) i=∑j:Fin 3,normalM n v i j*x j := by
  fin_cases i <;> simp [normalM,Fin.sum_univ_three,basis,pair,normal] <;> ring

theorem trace_square_product (n v : V) :
    trSquared (normalM n v)=∑i:Fin 3,normal n (normal v (normal n (normal v (basis i)))) i := by
  unfold trSquared
  apply Finset.sum_congr rfl; intro i _
  rw [product_action n v (normal n (normal v (basis i))) i]
  rfl

theorem twice_trace {n v : V} (N : pair n n= -1) (V1 : pair v v= -1) :
    trSquared (normalM n v)=16*pair n v^4-16*pair n v^2+3 := by
  rw [trace_square_product]
  simp_rw [normal_conjugation N]
  rw [trace_product,normal_isometry N,V1]
  have H : pair (normal n v) v= -1+2*pair n v^2 := by
    have J : pair (normal n v) v=pair v v+2*pair n v^2 := by unfold normal pair; ring
    rw [V1] at J; exact J
  rw [H]; ring

theorem sym_trace_formula (M : Fin 3→Fin 3→ℝ) :
    symTrace M=((trLinear M)^2+trSquared M)/2 := by
  unfold symTrace trLinear trSquared
  simp [Fin.sum_univ_three]; ring

theorem true_spin_two {n v : V} (N : pair n n= -1) (V1 : pair v v= -1) :
    tracelessTrace (normalM n v)=16*pair n v^4-12*pair n v^2+1 := by
  have H : trLinear (normalM n v)=4*pair n v^2-1 := by
    unfold trLinear normalM; rw [trace_product,N,V1]; ring
  unfold tracelessTrace; rw [sym_trace_formula,H,twice_trace N V1]; ring

theorem oriented_spin_two {n m l : V} (N : pair n n= -1) (M : pair m m= -1) (L : pair l l=1) :
    tracelessTrace (normalM n (inv l m))=16*orientation n m l^4-12*orientation n m l^2+1 := by
  rw [true_spin_two N (by rw [inv_isometry L,M])]
  have E : pair n (inv l m)= -(orientation n m l) := by simp only [pair,inv,orientation]; ring
  rw [E]; ring

#print axioms twice_trace
#print axioms true_spin_two
#print axioms oriented_spin_two
end AdS4CFT3.DistantDiskFLM.Vector

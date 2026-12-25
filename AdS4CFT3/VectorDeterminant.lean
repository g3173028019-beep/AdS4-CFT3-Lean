import AdS4CFT3.VectorAngular
import AdS4CFT3.OneLoopLocalization
/-! # The gauge determinant from transverse curl and Dirac shell multiplicities
The preceding matrix characteristic polynomials give transverse curl eigenvalues
ℓ+2 and −ℓ, and Dirac eigenvalues ℓ+3/2 and −ℓ−1/2. Restoring the spectator
ℓ+1 and the physical gaugino shift −1/2 gives the *net* square of one
root determinant before zeta regularization. Orbit/longitudinal gauge fixing
and zero Cartan factors are explicitly outside this finite calculation.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open AdS4CFT3.OneLoop
def dPositiveDeg (l : ℕ) := (l+2)*(l+1)
def dNegativeDeg (l : ℕ) := l*(l+1)
def vPositiveDeg (l : ℕ) := (l+3)*(l+1)
def vNegativeDeg (l : ℕ) := (l-1)*(l+1)
/-- With the spectator copy restored, the two nonzero curl signs at frequency n≥2
each have n²−1 modes. At n=1 neither sign occurs. -/
theorem vector_angular_mult {n : ℕ} (hn : 2≤n) :
    vPositiveDeg (n-2)=n^2-1 ∧ vNegativeDeg n=n^2-1 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  subst n
  unfold vPositiveDeg vNegativeDeg
  have h0 : 2+m-2=m := by omega
  have h1 : 2+m-1=m+1 := by omega
  have h2 : (2+m)^2=(m+3)*(m+1)+1 := by ring
  rw [h0,h1,h2,Nat.add_sub_cancel]
  constructor <;> ring
theorem dirac_angular_mult {n : ℕ} (hn : 0<n) :
    dPositiveDeg (n-1)=n*(n+1) ∧ dNegativeDeg n=n*(n+1) := by
  exact dirac_level_multiplicities hn

/-- Charge-conjugate shell (squared unsymmetrized root determinant). The
Dirac precursor at n−1 supplies n(n−1); the positive mode at n supplies n(n+1).
The transverse Hessian contributes the two curl signs with multiplicity n²−1. -/
def physicalRootPair (u : ℝ) (j : ℕ) : ℝ :=
  let n := j+1
  let b := (n:ℝ)^2+u^2
  b^(dPositiveDeg j + dNegativeDeg j) / b^(2*(n^2-1))
/-- The shifted opposite complex eigenvalues really pair to n²+u². -/
theorem paired_eigenfactor (u : ℝ) (n : ℕ) :
    ((n:ℂ)+(u:ℂ)*Complex.I)*((n:ℂ)-(u:ℂ)*Complex.I)=(((n:ℝ)^2+u^2:ℝ):ℂ) := by
  push_cast;ring_nf;rw [Complex.I_sq];ring
theorem physical_root_shell (u : ℝ) (j : ℕ) :
    physicalRootPair u j=vectorShellSq u j := by
  let n := j+1
  let b := (n:ℝ)^2+u^2
  have hb : b≠0 := by dsimp [b,n];positivity
  have hpow : dPositiveDeg j+dNegativeDeg j=2*(n^2-1)+2 := by
    have h : n^2 = j^2+2*j+1 := by unfold n;ring
    rw [h,Nat.add_sub_cancel];unfold dPositiveDeg dNegativeDeg;ring
  have he : physicalRootPair u j=b^2 := by
    change b^(dPositiveDeg j+dNegativeDeg j)/b^(2*(n^2-1))=b^2
    rw [hpow,pow_add,mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rw [he]
  unfold vectorShellSq
  have hcast : (n:ℝ)=(j:ℝ)+1 := by unfold n;push_cast;rfl
  unfold b;rw [hcast,pow_add]
  have h0 : (((j:ℝ)+1)^2+u^2)^j≠0 := by positivity
  field_simp
#print axioms physical_root_shell
end AdS4CFT3.OneLoop.Angular

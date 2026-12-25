import AdS4CFT3.TwistedRadialPinningBounds
/-!
# A radial gap from adjacent colors only

The dissipative radial Hessian is a weighted difference energy. A lower
bound for **all** pair weights is unrealistic when the support has width
of order sqrt(rank). This proof uses only adjacent edges after ordering
the colors. Nonadjacent edges may have arbitrarily small dissipation;
self-weights, however large, drop out identically.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Matrix Finset
open scoped Matrix

def lineEnergy (n : ℕ) (v : ℕ→ℝ) : ℝ :=
  ∑ r ∈ range n,(v (r+1)-v r)^2

theorem line_point (v : ℕ→ℝ) {i n : ℕ} (h : i≤n) :
    (v i-v 0)^2 ≤ (n:ℝ)*lineEnergy n v := by
  have e := sum_mul_sq_le_sq_mul_sq (range i) (fun _ => (1:ℝ)) (fun r => v (r+1)-v r)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sum_range_sub] at e
  have m : lineEnergy i v ≤ lineEnergy n v := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _ => sq_nonneg _)
  exact e.trans (mul_le_mul (by exact_mod_cast h) m (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))

def lineExtension {n : ℕ} (x : Fin (n+1)→ℝ) (r : ℕ) : ℝ :=
  if h:r<n+1 then x ⟨r,h⟩ else x (Fin.last n)

def neighborEnergy {n : ℕ} (x : Fin (n+1)→ℝ) : ℝ :=
  ∑ r : Fin n,(x r.succ-x r.castSucc)^2

theorem extension_energy {n : ℕ} (x : Fin (n+1)→ℝ) :
    lineEnergy n (lineExtension x) = neighborEnergy x := by
  unfold lineEnergy neighborEnergy
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have h₁ : (j:ℕ)+1<n+1 := by omega
  have h₂ : (j:ℕ)<n+1 := by omega
  have hcast : Fin.castAdd 1 j = (⟨j.val,h₂⟩ : Fin (n+1)) := Fin.ext rfl
  simp [lineExtension,h₁,h₂,Fin.succ,Fin.castSucc,hcast]

theorem one_dimensional_gap {n : ℕ} (x : Fin (n+1)→ℝ) :
    sqMass (anchored 0 x) ≤ (n+1:ℕ)*(n:ℝ)*neighborEnergy x := by
  have point (i : Fin (n+1)) : (anchored 0 x i)^2 ≤ (n:ℝ)*neighborEnergy x := by
    have e := line_point (lineExtension x) (i:=i.val) (n:=n) (by omega)
    rw [extension_energy] at e
    simpa [anchored,lineExtension,i.isLt] using e
  calc
    _ ≤ ∑ _ : Fin (n+1),(n:ℝ)*neighborEnergy x := sum_le_sum fun i _ => point i
    _ = _ := by simp;ring

def graphEnergy {N : ℕ} (Y : Fin N→Fin N→ℝ) (x : Fin N→ℝ) : ℝ :=
  (1/2:ℝ)*∑ i,∑ j,Y i j*(x i-x j)^2

theorem graphEnergy_nonneg {N : ℕ} (Y : Fin N→Fin N→ℝ) (Y0 : ∀ i j,0≤Y i j)
    (x : Fin N→ℝ) : 0≤graphEnergy Y x :=
  mul_nonneg (by norm_num) (sum_nonneg (fun i _ =>
    sum_nonneg (fun j _ => mul_nonneg (Y0 i j) (sq_nonneg _))))

theorem neighbor_dominated {n : ℕ} (Y : Fin (n+1)→Fin (n+1)→ℝ) {η : ℝ}
    (Y0 : ∀ i j,0≤Y i j) (chain : ∀ r : Fin n,η≤Y r.castSucc r.succ)
    (x : Fin (n+1)→ℝ) : η*neighborEnergy x ≤ 2*graphEnergy Y x := by
  let e (i j : Fin (n+1)) := Y i j*(x i-x j)^2
  have pos (i j : Fin (n+1)) : 0≤e i j := mul_nonneg (Y0 i j) (sq_nonneg _)
  have rows (r : Fin n) : η*(x r.succ-x r.castSucc)^2 ≤ ∑ j,e r.castSucc j := by
    have es : (x r.succ-x r.castSucc)^2=(x r.castSucc-x r.succ)^2 := by ring
    rw [es]
    exact (mul_le_mul_of_nonneg_right (chain r) (sq_nonneg _)).trans
      (single_le_sum (fun j _ => pos r.castSucc j) (mem_univ r.succ))
  calc
    _ = ∑ r : Fin n,η*(x r.succ-x r.castSucc)^2 := by rw [neighborEnergy,Finset.mul_sum]
    _ ≤ ∑ r : Fin n,∑ j,e r.castSucc j := sum_le_sum fun r _ => rows r
    _ ≤ ∑ i : Fin (n+1),∑ j,e i j := by
      rw [Fin.sum_univ_castSucc];exact le_add_of_nonneg_right (sum_nonneg (fun j _ => pos _ j))
    _ = _ := by dsimp only [graphEnergy,e];ring

theorem neighbor_pinning_gap {n : ℕ} (Y : Fin (n+1)→Fin (n+1)→ℝ) {η : ℝ} (hη : 0<η)
    (Y0 : ∀ i j,0≤Y i j) (chain : ∀ r : Fin n,η≤Y r.castSucc r.succ)
    (x : Fin (n+1)→ℝ) :
    sqMass (anchored 0 x) ≤ (2*(n+1:ℕ)*(n:ℝ)/η)*graphEnergy Y x := by
  have near : neighborEnergy x ≤ 2*graphEnergy Y x/η :=
    (le_div_iff₀ hη).2 (by simpa [mul_comm] using neighbor_dominated Y Y0 chain x)
  calc
    _ ≤ (n+1:ℕ)*(n:ℝ)*neighborEnergy x := one_dimensional_gap x
    _ ≤ (n+1:ℕ)*(n:ℝ)*(2*graphEnergy Y x/η) := by gcongr
    _ = _ := by ring

/-- An upper bound needs no control of the angular self-poles. -/
theorem graphEnergy_upper {N : ℕ} (Y : Fin N→Fin N→ℝ) {M : ℝ} (hM : 0≤M)
    (off : ∀ i j,i≠j → Y i j≤M) (x : Fin N→ℝ) :
    graphEnergy Y x ≤ (2*(N:ℝ)*M)*sqMass x := by
  have each (i j : Fin N) : Y i j*(x i-x j)^2 ≤ 2*M*(x i^2+x j^2) := by
    by_cases h : i=j
    · subst j;simp;positivity
    · calc
        _ ≤ M*(x i-x j)^2 := mul_le_mul_of_nonneg_right (off _ _ h) (sq_nonneg _)
        _ ≤ M*(2*(x i^2+x j^2)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x i+x j)]) hM
        _ = _ := by ring
  have e := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => each i j))
  have collect : (∑ i,∑ j,2*M*(x i^2+x j^2))=4*(N:ℝ)*M*sqMass x := by
    simp only [mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←Finset.mul_sum,sqMass]
    ring
  rw [collect] at e
  dsimp only [graphEnergy]
  linarith only [e]

#print axioms neighbor_pinning_gap
#print axioms graphEnergy_upper
end AdS4CFT3.Twisted.RadialPinning

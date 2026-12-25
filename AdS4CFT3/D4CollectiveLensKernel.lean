import AdS4CFT3.D4CollectiveLensMode

/-! # Quantitative, flavor-invariant resolution of the lens fiber

The sixteen chart probes separate points but are not asserted to
be a full KK multiplet. Here we take the symmetric tensor a^⊗k,
indexed redundantly by ordered words with the inherited Hermitian
metric. The kernel is exactly (a†b)^k, including the polarization
phase. Its squared separation is nonnegative and vanishes exactly
on one Z_k orbit. For the half-step pair left invisible by the
mass polynomial, its value is 4|a|^(2k), not merely nonzero.
No choice of chart or highest-weight component enters this answer. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveLensKernel
open Matrix Complex
open D4CollectiveSupercurrentColor (F Fl)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (overlap radius star_norm)
open D4CollectiveLensSeparators (table)
abbrev Word (k : ℕ) := Fin k→F
def amplitude (k : ℕ) (a : V) (w : Word k) := ∏ t,a (w t)
def kernel (k : ℕ) (a b : V) := ∑ w,star (amplitude k a w)*amplitude k b w
def distanceSq (k : ℕ) (a b : V) := ∑ w,normSq (amplitude k a w-amplitude k b w)

theorem character (k : ℕ) (a : V) (c : ℂ) (w : Word k) :
    amplitude k (fun i=>c*a i) w=c^k*amplitude k a w := by
  simp [amplitude,Finset.prod_mul_distrib]

theorem kernel_formula (k : ℕ) (a b : V) : kernel k a b=(overlap a b)^k := by
  have e:=Finset.sum_pow' (Finset.univ:Finset F) (fun i=>star (a i)*b i) k
  simpa [kernel,amplitude,overlap,star_prod,Finset.prod_mul_distrib] using e.symm

theorem total_power (k : ℕ) (a : V) : (∑ w,normSq (amplitude k a w))=(radius a)^k := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow,← D4CollectiveHopfGap.self_overlap,
    ← kernel_formula,kernel]
  simp only [star_norm]

theorem cross_conj (a b : V) : overlap b a=star (overlap a b) := by
  simp only [overlap,star_sum,star_mul,star_star]

theorem distance_formula (k : ℕ) (a b : V) :
    (distanceSq k a b:ℂ)=(radius a:ℂ)^k+(radius b:ℂ)^k-
      (overlap a b)^k-(overlap b a)^k := by
  have localDiff (x y : ℂ) : (normSq (x-y):ℂ)=star x*x+star y*y-star x*y-star y*x := by
    rw [star_norm,star_sub];ring
  rw [distanceSq,Complex.ofReal_sum]
  simp only [localDiff,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change kernel k a a+kernel k b b-kernel k a b-kernel k b a=_
  simp only [kernel_formula,D4CollectiveHopfGap.self_overlap]

theorem real_distance (k : ℕ) (a b : V) :
    distanceSq k a b=(radius a)^k+(radius b)^k-2*((overlap a b)^k).re := by
  have z:=congrArg Complex.re (distance_formula k a b)
  rw [cross_conj a b,← star_pow] at z
  simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.add_re,Complex.sub_re,
    Complex.star_def,Complex.conj_re] at z
  linarith

theorem nonnegative (k : ℕ) (a b : V) : 0≤distanceSq k a b :=
  Finset.sum_nonneg fun _ _=>normSq_nonneg _

theorem zero_iff (k : ℕ) (a b : V) :
    distanceSq k a b=0 ↔ ∀ w,amplitude k a w=amplitude k b w := by
  constructor
  · intro h w
    have le:normSq (amplitude k a w-amplitude k b w)≤distanceSq k a b:=
      Finset.single_le_sum (f:=fun p=>normSq (amplitude k a p-amplitude k b p))
        (fun _ _=>normSq_nonneg _) (Finset.mem_univ w)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm (le.trans_eq h) (normSq_nonneg _)))
  · intro h;simp [distanceSq,h]

def chartWord (d : ℕ) (i j : F) : Word (d+1) := Fin.cons i fun _=>j

theorem coordinate (d : ℕ) (a : V) (i j : F) :
    amplitude (d+1) a (chartWord d i j)=table d a i j := by
  simp [amplitude,chartWord,Fin.prod_univ_succ,D4CollectiveLensSeparators.mode_entry]

theorem exact_zero (d : ℕ) (a b : V) :
    distanceSq (d+1) a b=0 ↔ D4CollectiveHopfGap.sameOrbifold (d+1) a b := by
  rw [zero_iff];constructor
  · intro h;apply (D4CollectiveLensSeparators.separates d a b).mp
    ext i j;simpa only [coordinate] using h (chartWord d i j)
  · rintro ⟨c,n,P⟩ w;rw [show b=fun i=>c*a i from funext P,character,n,one_mul]

theorem half_step_signal (d : ℕ) (a : V) :
    distanceSq (d+1) a (fun i=>D4CollectiveHopfGap.halfStep (d+1)*a i)=4*(radius a)^(d+1) := by
  have p:=D4CollectiveHopfGap.halfStep_power (k:=d+1) (by omega)
  have e (z : ℂ):normSq (z- -z)=4*normSq z:=by
    rw [show z- -z=2*z by ring,Complex.normSq_mul];norm_num
  simp only [distanceSq,character,p,neg_one_mul,e,← Finset.mul_sum,total_power]

/-- Compact flavor rotations are isometries of the response; this
is not tied to the coordinate chart used to establish separation. -/
theorem overlap_unitary {g : Fl} (h : g.conjTranspose*g=1) (a b : V) :
    overlap (g*ᵥa) (g*ᵥb)=overlap a b := by
  have place (a b : V):overlap a b=star a ⬝ᵥ b:=rfl
  rw [place,place,Matrix.star_mulVec,Matrix.dotProduct_mulVec]
  rw [Matrix.vecMul_vecMul,h,Matrix.vecMul_one]

theorem unitary_distance {g : Fl} (h : g.conjTranspose*g=1) (k : ℕ) (a b : V) :
    distanceSq k (g*ᵥa) (g*ᵥb)=distanceSq k a b := by
  apply Complex.ofReal_injective
  simp only [distance_formula,← D4CollectiveHopfGap.self_overlap,overlap_unitary h]

end AdS4CFT3.D4CollectiveLensKernel
#print axioms AdS4CFT3.D4CollectiveLensKernel.exact_zero
#print axioms AdS4CFT3.D4CollectiveLensKernel.half_step_signal
#print axioms AdS4CFT3.D4CollectiveLensKernel.unitary_distance

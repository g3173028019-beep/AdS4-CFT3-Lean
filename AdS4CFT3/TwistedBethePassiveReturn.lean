import AdS4CFT3.TwistedBetheWallKernel
/-!
# Passivity of the signed Bethe return

The wall return need not be Hermitian. Its imaginary quadratic form,
however, is the **positive edge dissipation** of an explicit excised
response. Equality implies a true zero readout, not merely an
isotropic vector. For complete off-diagonal damping, that equality
space is exactly the global translation. The derivation also treats
sparse graphs; then equality still forces zero readout, although the
kernel may be larger.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset Complex
open scoped Matrix ComplexConjugate

def sourcePower {ι : Type*} [Fintype ι] (q r : ι→ℂ) : ℝ :=
  ∑ i,(conj (q i)*r i).im

def forcedState {N : ℕ} (J : Matrix (Cartan N) (Cartan N) ℂ) (q : Fin N → ℂ) : Point N :=
  J⁻¹ *ᵥ (pairedInput N *ᵥ q)

theorem resolves_source {N : ℕ} (J : Matrix (Cartan N) (Cartan N) ℂ) (h : J.det≠0)
    (q : Fin N→ℂ) : J *ᵥ forcedState J q = pairedInput N *ᵥ q := by
  rw [forcedState,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem state_return {N : ℕ} (J : Matrix (Cartan N) (Cartan N) ℂ) (q : Fin N→ℂ) :
    wallTransfer J *ᵥ q = pairedRead N *ᵥ forcedState J q := by
  simp only [wallTransfer,forcedState,←Matrix.mulVec_mulVec]

theorem return_power {N : ℕ} (k : ℝ) (g : Fin N→Fin N→ℂ)
    (h : (jMatrix (k:ℂ) g).det≠0) (q : Fin N→ℂ) :
    let J := jMatrix (k:ℂ) g
    let x := forcedState J q
    sourcePower q (wallTransfer J *ᵥ q) =
      ∑ i,∑ j, -(g i j).im * ‖x (high j)-x (low i)‖^2 := by
  dsimp only
  rw [signed_edge_work,resolves_source _ h,state_return,←Finset.sum_sub_distrib]
  unfold sourcePower
  apply sum_congr rfl
  intro i _
  rw [read_value,input_high,input_low]
  simp [Complex.mul_im,Complex.mul_re]
  ring

theorem nonnegative_damping {N : ℕ} {g : Fin N→Fin N→ℂ} (Y : activeDissipative g)
    (i j : Fin N) : 0 ≤ -(g i j).im := by
  rcases Y i j with h|h
  · simp [h]
  · exact h.le

theorem transfer_passive {N : ℕ} {k : ℝ} (hk : k≠0) (g : Fin N→Fin N→ℂ)
    (Y : activeDissipative g) (q : Fin N→ℂ) :
    0 ≤ sourcePower q (wallTransfer (jMatrix (k:ℂ) g) *ᵥ q) := by
  rw [return_power k g (sparse_regular hk Y)]
  exact sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
    mul_nonneg (nonnegative_damping Y i j) (sq_nonneg _)))

/-- Zero total work kills every microscopic current, including the case
of a disconnected off-diagonal graph. -/
theorem no_current_of_no_loss {N : ℕ} (g : Fin N→Fin N→ℂ) (Y : activeDissipative g)
    (x : Point N) (loss : (∑ i,∑ j, -(g i j).im * ‖x (high j)-x (low i)‖^2)=0) :
    ∀ i j,g i j*(x (high j)-x (low i))=0 := by
  let w (i j : Fin N) := -(g i j).im * ‖x (high j)-x (low i)‖^2
  have pos (i j : Fin N) : 0≤w i j := mul_nonneg (nonnegative_damping Y i j) (sq_nonneg _)
  intro i j
  rcases Y i j with z|hy
  · simp [z]
  · have l : w i j ≤ ∑ a,w i a := single_le_sum (fun a _ => pos i a) (mem_univ j)
    have u : (∑ a,w i a) ≤ ∑ b,∑ a,w b a :=
      single_le_sum (fun b _ => sum_nonneg (fun a _ => pos b a)) (mem_univ i)
    have le := nonpos_of_mul_nonpos_right ((l.trans u).trans_eq loss) hy
    have eq : x (high j)-x (low i)=0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (x (high j)-x (low i))]
    rw [eq,mul_zero]

theorem lossless_iff_zero_return {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g) (q : Fin N→ℂ) :
    let T := wallTransfer (jMatrix (k:ℂ) g)
    sourcePower q (T *ᵥ q) = 0 ↔ T *ᵥ q = 0 := by
  dsimp only
  constructor
  · intro z
    let J := jMatrix (k:ℂ) g
    let x := forcedState J q
    have nz := sparse_regular hk Y
    rw [return_power k g nz] at z
    have curr := no_current_of_no_loss g Y x z
    rw [state_return,read_zero_iff]
    intro i
    have e := resolves_source J nz q
    have l := congrFun e (low i)
    have u := congrFun e (high i)
    change (jMatrix (k:ℂ) g *ᵥ x) (low i) = _ at l
    change (jMatrix (k:ℂ) g *ᵥ x) (high i) = _ at u
    simp only [low,high] at curr
    simp only [jac_action,tangent,low,high,curr,sum_const_zero,add_zero] at l u
    have kc : (k:ℂ)≠0 := by exact_mod_cast hk
    exact mul_left_cancel₀ kc (u.trans l.symm)
  · intro z; simp [z,sourcePower]

theorem excised_active {N : ℕ} (g : Fin N→Fin N→ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im) :
    activeDissipative (removeSelf g) := by
  intro i j
  by_cases e : i=j
  · exact Or.inl (by simp [removeSelf,e])
  · exact Or.inr (by simpa [removeSelf,e] using Y i j e)

theorem strict_relative_passivity {N : ℕ} (hn : 0<N) {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im) (q : Fin N→ℂ) :
    let T := wallTransfer (jMatrix (k:ℂ) (removeSelf g))
    0 < sourcePower q (T *ᵥ q) ↔ ¬∃ c : ℂ,q=fun _ => c := by
  dsimp only
  have e := lossless_iff_zero_return hk _ (excised_active g Y) q
  dsimp only at e
  rw [←excised_transfer_kernel hn hk g Y q,←e]
  exact lt_iff_le_and_ne.trans (by simp [transfer_passive hk _ (excised_active g Y) q,eq_comm])

#print axioms strict_relative_passivity
#print axioms lossless_iff_zero_return
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer

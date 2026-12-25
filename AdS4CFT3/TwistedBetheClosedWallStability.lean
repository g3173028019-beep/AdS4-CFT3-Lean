import AdS4CFT3.TwistedBethePassiveReturn
import AdS4CFT3.TwistedBetheWallPolynomial
/-!
# Closed-half-plane nonvanishing of the diagonal wall pencil

Feedback at any site may have zero imaginary part, including a nonzero
purely real strength of either sign. Passivity alone gives a nonnegative
work inequality; its exact zero-power kernel then rules out every null
vector. Sparse damped underlying graphs are sufficient. An imaginary-ray
specialization shows that the wall polynomial has no roots anywhere in
the closed right half-plane, not only on the positive physical ray.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset Complex Polynomial
open scoped Matrix ComplexConjugate

theorem null_feedback_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (d q : ι→ℂ) (null : (1 + diagonal d*T) *ᵥ q=0) (i : ι) :
    q i = -(d i*(T *ᵥ q) i) := by
  have e := congrFun null i
  rw [Matrix.add_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec] at e
  simp only [Pi.add_apply,Matrix.mulVec_diagonal,Pi.zero_apply] at e
  exact eq_neg_of_add_eq_zero_left e

theorem feedback_scalar_power (z r : ℂ) :
    (conj (-(z*r))*r).im = z.im * ‖r‖^2 := by
  have e : conj (-(z*r))*r= -conj z * (Complex.normSq r:ℂ) := by
    simp only [map_neg,map_mul,Complex.normSq_eq_conj_mul_self]
    ring
  rw [e,Complex.mul_im,Complex.neg_im,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,neg_neg,Complex.normSq_eq_norm_sq]

theorem feedback_work {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (d q : ι→ℂ) (null : (1 + diagonal d*T) *ᵥ q=0) :
    sourcePower q (T *ᵥ q)= ∑ i,(d i).im*‖(T *ᵥ q) i‖^2 := by
  unfold sourcePower
  apply sum_congr rfl
  intro i _
  calc
    _ = (conj (-(d i*(T *ᵥ q) i))*(T *ᵥ q) i).im :=
      congrArg (fun z : ℂ=>(conj z*(T *ᵥ q) i).im) (null_feedback_coordinates T d q null i)
    _ = _ := feedback_scalar_power _ _

theorem closed_wall_pencil {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g) (d : Fin N→ℂ)
    (closed : ∀ i,(d i).im≤0) :
    (1 + diagonal d*wallTransfer (jMatrix (k:ℂ) g)).det≠0 := by
  let T := wallTransfer (jMatrix (k:ℂ) g)
  intro singular
  obtain ⟨q,nz,hq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  change (1+diagonal d*T) *ᵥ q=0 at hq
  have pos := transfer_passive hk g Y q
  have e := feedback_work T d q hq
  have neg : sourcePower q (T *ᵥ q)≤0 :=
    e.le.trans (sum_nonpos fun i _=>mul_nonpos_of_nonpos_of_nonneg (closed i) (sq_nonneg _))
  have noReturn := (lossless_iff_zero_return hk g Y q).mp (le_antisymm neg pos)
  apply nz
  funext i
  simpa [noReturn,T] using null_feedback_coordinates T d q hq i

/-- All individual self-couplings can range independently in their closed
lower half-planes. Off-diagonal damping can be sparse or disconnected. -/
theorem closed_wall_jacobian {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g) (d : Fin N→ℂ)
    (closed : ∀ i,(d i).im≤0) : (jMatrix (k:ℂ) (withSelf g d)).det≠0 := by
  rw [det_self_update _ _ _ (sparse_regular hk Y)]
  exact mul_ne_zero (sparse_regular hk Y) (closed_wall_pencil hk g Y d closed)

theorem imaginary_profile_zero_free {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g)
    (w : Fin N→ℝ) (w0 : ∀ i,0≤w i) {t : ℂ} (right : 0≤t.re) :
    (polePolynomial (wallTransfer (jMatrix (k:ℂ) g)) (fun i=> -I*(w i:ℂ))).eval t≠0 := by
  rw [eval_polePolynomial,←Matrix.smul_mul,←Matrix.diagonal_smul]
  apply closed_wall_pencil hk g Y
  intro i
  simp [Pi.smul_apply,smul_eq_mul,Complex.mul_im,Complex.mul_re]
  exact mul_nonneg right (w0 i)

#print axioms closed_wall_jacobian
#print axioms imaginary_profile_zero_free
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer

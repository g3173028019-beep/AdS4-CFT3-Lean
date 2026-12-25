import AdS4CFT3.ThermalHairPolarFluxConservation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# An actual constrained exterior trajectory obeys a quadratic spectral pencil

The mixed constraint contains 1/z if solved for C′. The diagonal
Einstein equation eliminates this artificial denominator whenever Z>0:
C′=HamiltonLoad/Z. The resulting physical evolution is a polynomial
of degree at most two in frequency. Three frequency samples suffice to
make a fixed-frequency ultraviolet bound uniform on every compact disk.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology

def polynomialVelocity (r d s Z p pot mass γ lam z : ℂ) (w : Cell) : Cell :=
  let c:=hamiltonLoad r d s p pot γ lam z w/Z
  pack (z*w 1/s+2*c+4*γ*p*w 3-Z*w 0/s) ((z*(w 0+2*w 2)-Z*w 1)/s) c (w 4/(r^2*s))
    ((z^2*r^2/s+d*(lam+r^2*mass)+4*γ*r^2*s*p^2)*w 3-r^2*(p*Z-d*pot)*w 0)

theorem on_shell_polynomial {r d s Z p pot mass γ lam z : ℂ} {w : Cell} (zn : Z≠0)
    (H : diagonal r d s Z p pot γ lam z w=0) :
    velocity r d s Z p pot mass γ lam z w=polynomialVelocity r d s Z p pot mass γ lam z w := by
  have slope:offSlope r d s Z p γ lam z w=hamiltonLoad r d s p pot γ lam z w/Z:=by
    apply (eq_div_iff zn).mpr;simpa only [diagonal,sub_eq_zero,mul_comm Z] using H
  simp only [velocity,polynomialVelocity,slope]

theorem OnShell.quadratic_ODE {R : ℝ} {d s Z p pot mass : ℝ→ℂ} {γ lam z : ℂ} {w : ℝ→Cell}
    (P : OnShell R d s Z p pot mass γ lam z w) {r : ℝ} (e : R<r) (nz : Z r≠0) :
    HasDerivAt w (polynomialVelocity r (d r) (s r) (Z r) (p r) (pot r) (mass r) γ lam z (w r)) r :=
  (hasDerivAt_pi.mpr (P.wave r e)).congr_deriv (on_shell_polynomial nz (P.hamiltonian r e))

def weights (z : ℂ) : Fin 3→ℂ := ![1-z^2,z*(z+1)/2,z*(z-1)/2]
def samplePt : Fin 3→ℂ := ![0,1,-1]

theorem weights_sum (z : ℂ) : ∑ i : Fin 3,weights z i=1 := by rw [Fin.sum_univ_three];dsimp [weights];ring

set_option maxHeartbeats 900000 in
theorem exterior_three_samples (r d s Z p pot mass γ lam z : ℂ) (w : Cell) :
    polynomialVelocity r d s Z p pot mass γ lam z w=
      ∑ i : Fin 3,weights z i • polynomialVelocity r d s Z p pot mass γ lam (samplePt i) w := by
  rw [Fin.sum_univ_three];funext i
  fin_cases i <;> dsimp [polynomialVelocity,hamiltonLoad,pack,weights,samplePt] <;> ring

theorem exterior_preserves_linear (r d s Z p pot mass γ lam z a b : ℂ) (w y : Cell) :
    polynomialVelocity r d s Z p pot mass γ lam z (a • w+b • y)=
      a • polynomialVelocity r d s Z p pot mass γ lam z w+b • polynomialVelocity r d s Z p pot mass γ lam z y := by
  funext i;fin_cases i <;> dsimp [polynomialVelocity,hamiltonLoad,pack] <;> ring

theorem weight_bound {z : ℂ} {T : ℝ} (e : ‖z‖≤T) (i : Fin 3) : ‖weights z i‖≤(1+T)^2 := by
  have t:=le_trans (norm_nonneg z) e
  have q:‖z^2‖≤T^2:=by rw [norm_pow];gcongr
  have add:‖z+1‖≤T+1:=(norm_add_le ..).trans (by simpa using add_le_add_right e 1)
  have sub:‖z-1‖≤T+1:=(norm_sub_le ..).trans (by simpa using add_le_add_right e 1)
  have M : ∀ b : ℂ,‖b‖≤T+1 → ‖z*b/2‖≤(1+T)^2:=by
    intro b eb;rw [norm_div,norm_mul];norm_num
    have j:=mul_le_mul e eb (norm_nonneg _) t
    nlinarith [sq_nonneg T]
  fin_cases i
  · change ‖1-z^2‖≤_;have ee:=norm_sub_le (1:ℂ) (z^2);simp only [norm_one] at ee;nlinarith
  · exact M _ add
  · exact M _ sub

/-- A family of radial error maps, quadratic by the genuine Hamiltonian
row. The samples may use *different* tail constants and cutoffs. -/
theorem uniform_tail_of_three {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : ℝ) (f : ℂ→ℝ→E→F) (poly : ∀ z r x,f z r x=∑i : Fin 3,weights z i • f (samplePt i) r x)
    {s : ℝ→ℝ} (sp : ∀ᶠ r in atTop,0≤s r)
    (samples : ∀i : Fin 3,∃ K : ℝ,0≤K ∧ ∀ᶠ r in atTop,∀ x,‖f (samplePt i) r x‖≤K*s r*‖x‖) :
    ∃ K : ℝ,0≤K ∧ ∀ᶠ r in atTop,∀z : ℂ,‖z‖≤T → ∀x : E,‖f z r x‖≤K*s r*‖x‖ := by
  choose k kp bound using samples
  let K:=∑ i : Fin 3,(1+T)^2*k i
  have pK:0≤K:=Finset.sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (kp i))
  refine ⟨K,pK,?_⟩
  filter_upwards [sp,Filter.eventually_all.mpr bound] with r sr row
  intro z hz x
  rw [poly]
  calc _ ≤ ∑ i : Fin 3,‖weights z i • f (samplePt i) r x‖:=norm_sum_le .. 
       _ ≤ ∑ i : Fin 3,((1+T)^2*k i)*s r*‖x‖:=by
            apply Finset.sum_le_sum;intro i _
            rw [norm_smul]
            exact (mul_le_mul (weight_bound hz i) (row i x) (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
       _ = _ :=by simp only [K,Finset.sum_mul]

#print axioms OnShell.quadratic_ODE
#print axioms exterior_three_samples
#print axioms uniform_tail_of_three
end AdS4CFT3.Scalar.Thermal.Polar.Flux

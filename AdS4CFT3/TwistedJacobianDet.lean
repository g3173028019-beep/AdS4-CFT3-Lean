import AdS4CFT3.TwistedJacobianInverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Two-sided determinant cost of the finite trial Jacobian
A polynomial bound holds entrywise for both the logarithmic Bethe Jacobian
and its inverse. The elementary Leibniz bound thus yields |log|det B|| =
O(N log N), negligible at the N^{3/2} magnetic-entropy scale. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset Filter RadialBethe
open scoped Topology Matrix
def J (N:ℕ):Matrix (Cartan N) (Cartan N) ℂ:=jMatrix 1 (G (trialPoint N))
def polyC:ℝ:=2+32*(Real.exp symSpacing)^2
def entryCap (N:ℕ):ℝ:=polyC*((N:ℝ)+1)^8
theorem J_unit (N:ℕ):IsUnit (J N).det:=isUnit_iff_ne_zero.mpr (trial_det_ne_zero N 1 one_ne_zero)
private theorem cost_cap (N:ℕ):inverseCost N≤entryCap N:=by
  let X:ℝ:=(N:ℝ)+1;let E:=Real.exp symSpacing
  have hX:1≤X:=by dsimp [X];linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hX0:0≤X:=zero_le_one.trans hX
  have nX:(N:ℝ)≤X:=by dsimp [X];linarith
  have hp:0≤lever N:=by unfold lever;positivity
  have hl:lever N≤4*X^3:=by
    calc
      _≤X*X*(4*X):=by unfold lever;gcongr;change 4*(N:ℝ)+1≤4*((N:ℝ)+1);linarith
      _=_:=by ring
  have s0:0≤strength N:=by unfold strength;exact div_nonneg (by positivity) (stiff_pos N).le
  have hs:strength N≤2*X^2*E^2:=by
    unfold strength stiff;rw [div_div_eq_mul_div,div_one];change 2*(N:ℝ)*(X*E^2)≤_
    calc _≤2*X*(X*E^2):=by gcongr
         _=_:=by ring
  change 2+(lever N)^2*strength N≤(2+32*E^2)*X^8
  calc
    _≤2*X^8+(4*X^3)^2*(2*X^2*E^2):=by
      apply add_le_add _ (mul_le_mul (pow_le_pow_left₀ hp hl 2) hs s0 (sq_nonneg _))
      nlinarith [one_le_pow₀ hX (n:=8)]
    _=_:=by ring
private theorem linear_cap (N:ℕ):((N:ℝ)+1)^2≤entryCap N:=by
  have hX:1≤(N:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hC:1≤polyC:=by unfold polyC;nlinarith [sq_nonneg (Real.exp symSpacing)]
  calc
    _≤((N:ℝ)+1)^8:=pow_le_pow_right₀ hX (by decide)
    _≤_:=by unfold entryCap;exact le_mul_of_one_le_left (by positivity) hC
private theorem entryJ (N:ℕ)(u w:Cartan N):‖J N u w‖≤entryCap N:=by
  let g:=G (trialPoint N);let X:ℝ:=(N:ℝ)+1
  have A (f:Fin N→ℂ)(F:∀j,‖f j‖≤X):‖∑j,f j‖≤N*X:=by
    calc
      _≤∑j,‖f j‖:=norm_sum_le _ _
      _≤∑_j:Fin N,X:=Finset.sum_le_sum fun j _=>F j
      _=_:=by simp
  have one:1+(N:ℝ)*X≤X^2:=by dsimp [X];nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have uX:X≤X^2:=by dsimp [X];nlinarith [Nat.cast_nonneg (α:=ℝ) N,sq_nonneg (N:ℝ)]
  apply le_trans _ (linear_cap N)
  cases u with
  | inl i=>cases w with
    | inl j=>by_cases he:i=j
             · change ‖ite (i=j) _ _‖≤_;rw [if_pos he];exact ((norm_sub_le _ _).trans
                 (add_le_add (norm_one (α:=ℂ)).le (A _ (G_bound i)))).trans one
             · simp [J,jMatrix,he];positivity
    | inr j=>exact (G_bound i j).trans uX
  | inr j=>cases w with
    | inl i=>change ‖-g i j‖≤_;rw [norm_neg];exact (G_bound i j).trans uX
    | inr l=>by_cases he:j=l
             · change ‖ite (j=l) _ _‖≤_;rw [if_pos he];exact ((norm_add_le _ _).trans
                 (add_le_add (norm_one (α:=ℂ)).le (A _ (fun i=>G_bound i j)))).trans one
             · simp [J,jMatrix,he];positivity
private theorem entryInv {N:ℕ}(hN:0<N)(u w:Cartan N):‖(J N)⁻¹ u w‖≤entryCap N:=by
  have hu:=J_unit N
  have e:(J N).mulVec ((J N)⁻¹.col w)=Pi.single w 1:=by rw [←Matrix.mulVec_single_one,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
  have h:=inverse_estimate hN ((J N)⁻¹.col w)
  change ‖(J N)⁻¹.col w‖≤ inverseCost N*‖(J N).mulVec ((J N)⁻¹.col w)‖ at h
  rw [e,Pi.norm_single,norm_one,mul_one] at h
  exact ((norm_le_pi_norm ((J N)⁻¹.col w) u).trans h).trans (cost_cap N)
private theorem det_cap {ι:Type*}[Fintype ι][DecidableEq ι](A:Matrix ι ι ℂ){U:ℝ}(hu:0≤U)(H:∀i j,‖A i j‖≤U):
    ‖A.det‖≤((Fintype.card ι:ℝ)*U)^(Fintype.card ι):=by
  classical
  have per (σ:Equiv.Perm ι):‖Equiv.Perm.sign σ • (∏i,A (σ i) i)‖≤U^(Fintype.card ι):=by
    have eq:‖Equiv.Perm.sign σ • (∏i,A (σ i) i)‖=‖∏i,A (σ i) i‖:=by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>simp [h,Units.smul_def]
    rw [eq,norm_prod];simpa using Finset.prod_le_prod₀ (s:=univ) (fun i _=>norm_nonneg (A (σ i) i)) (fun i _=>H (σ i) i)
  rw [Matrix.det_apply];apply (norm_sum_le _ _).trans
  calc
    _≤∑_σ:Equiv.Perm ι,U^(Fintype.card ι):=Finset.sum_le_sum fun σ _=>per σ
    _=(↑(Fintype.card ι).factorial:ℝ)*U^(Fintype.card ι):=by simp [Fintype.card_perm]
    _≤(Fintype.card ι:ℝ)^(Fintype.card ι)*U^(Fintype.card ι):=mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow _) (pow_nonneg hu _)
    _=_:=by rw [mul_pow]
def detEnvelope (N:ℕ):ℝ:=(2*polyC*((N:ℝ)+1)^9)^(2*N)
theorem two_sided {N:ℕ}(hN:0<N):
    ‖(J N).det‖≤detEnvelope N ∧ ‖(J N).det‖⁻¹≤detEnvelope N:=by
  have hc:0<polyC:=by unfold polyC;positivity
  have hx:0<(N:ℝ)+1:=by positivity
  have pos:0≤entryCap N:=by unfold entryCap;positivity
  have H (A:Matrix (Cartan N) (Cartan N) ℂ)(e:∀i j,‖A i j‖≤entryCap N):‖A.det‖≤detEnvelope N:=by
    have hp:=det_cap A pos e
    have hc':Fintype.card (Cartan N)=2*N:=by simp [Cartan,two_mul]
    rw [hc'] at hp
    apply hp.trans;unfold detEnvelope;apply pow_le_pow_left₀ (by positivity)
    unfold entryCap;push_cast
    nlinarith [mul_nonneg (mul_nonneg (by linarith:0≤2*polyC) (pow_nonneg hx.le 8)) (show 0≤(N:ℝ)+1-N by linarith)]
  have hi:=H _ (entryInv hN)
  have E:=congrArg norm (Matrix.det_nonsing_inv_mul_det (J N) (J_unit N))
  rw [norm_mul,norm_one] at E
  have hn:‖(J N).det‖≠0:=norm_ne_zero_iff.mpr (isUnit_iff_ne_zero.mp (J_unit N))
  have ee:‖(J N)⁻¹.det‖=‖(J N).det‖⁻¹:=(mul_eq_one_iff_eq_inv₀ hn).mp E
  exact ⟨H _ (entryJ N),ee ▸ hi⟩
#print axioms two_sided
end AdS4CFT3.Twisted.AlgebraicBethe

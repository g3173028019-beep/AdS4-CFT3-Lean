import AdS4CFT3.BulkBallCartesianFirstLaw

/-!
# Finite timelike polarizations of the boundary-tangential Einstein residual

A Poincaré boost in the CFT₃ boundary coordinates is a bulk isometry
with z held fixed. The Hamiltonian residual measured in the boosted
slice is the contraction with n=(z/L)γ(1,v₁,v₂,0). Six subluminal
polarizations determine all six tangential components. This is a
pointwise or common-measure tensor statement; it does not identify
different slices or assume a nonlinear solution.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity

abbrev Four := Fin 4→ℝ
abbrev Tensor := Fin 4→Fin 4→ℝ
def velocity (i : Fin 6) : ℝ×ℝ := ![(0,0),(1/2,0),(-1/2,0),(0,1/2),(0,-1/2),(1/2,1/2)] i
def gamma (v : ℝ×ℝ) := 1/sqrt (1-v.1^2-v.2^2)
def timelike (v : ℝ×ℝ) : Prop := v.1^2+v.2^2<1
def boostNormal (L z : ℝ) (v : ℝ×ℝ) : Four := (z/L*gamma v) • (![1,v.1,v.2,0] : Four)
def covPair (E : Tensor) (v w : Four) := ∑i:Fin 4,∑j:Fin 4,E i j*v i*w j
def spatialProbe (L z : ℝ) (E : Tensor) (i : Fin 6) := covPair E (boostNormal L z (velocity i)) (boostNormal L z (velocity i))
def symmetric (E : Tensor) : Prop := ∀i j,E i j=E j i

theorem subluminal (i:Fin 6) : timelike (velocity i) := by fin_cases i <;> norm_num [timelike,velocity]
theorem gamma_pos {v : ℝ×ℝ} (T : timelike v) : 0<gamma v := by
  unfold gamma; have H : 0<1-v.1^2-v.2^2 := by unfold timelike at T; linarith
  positivity

theorem normalized_boost {L z : ℝ} (lp : 0<L) (Z : 0<z) {v : ℝ×ℝ} (T : timelike v) :
    L^2/z^2*(-(boostNormal L z v 0)^2+(boostNormal L z v 1)^2+
      (boostNormal L z v 2)^2+(boostNormal L z v 3)^2)= -1 := by
  have H : 0<1-v.1^2-v.2^2 := by unfold timelike at T; linarith
  have W:=sq_sqrt H.le
  simp [boostNormal,gamma,Pi.smul_apply,smul_eq_mul]
  field_simp [Z.ne',lp.ne',(sqrt_pos.mpr H).ne']
  linear_combination W

def poly (E : Tensor) (s t : ℝ) :=
  E 0 0+2*s*E 0 1+2*t*E 0 2+s^2*E 1 1+2*s*t*E 1 2+t^2*E 2 2
def evaluation (E : Tensor) (i:Fin 6) := poly E (velocity i).1 (velocity i).2

theorem probe_polynomial (E : Tensor) (H : symmetric E) (L z : ℝ) (i:Fin 6) :
    spatialProbe L z E i=(z/L*gamma (velocity i))^2*evaluation E i := by
  simp [spatialProbe,covPair,boostNormal,evaluation,poly,Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul]
  rw [H 1 0,H 2 0,H 2 1]; ring

/-- Reconstruct a tangential tensor from the six unnormalized energies, even
when the energies are nonzero. The off-diagonal shear is sensitive to the
mixed boost and cannot be measured by axis boosts alone. -/
def recovered (p : Fin 6→ℝ) : Fin 3→Fin 3→ℝ :=
  let tx:=(p 1-p 2)/2; let ty:=(p 3-p 4)/2
  let xx:=2*(p 1+p 2-2*p 0); let yy:=2*(p 3+p 4-2*p 0)
  let xy:=2*(p 5-p 0-tx-ty-(xx+yy)/4)
  ![![p 0,tx,ty],![tx,xx,xy],![ty,xy,yy]]

theorem invert_boosts (E : Tensor) (H : symmetric E) (i j : Fin 3) :
    recovered (evaluation E) i j=E i.castSucc j.castSucc := by
  fin_cases i <;> fin_cases j <;> norm_num [recovered,evaluation,poly,velocity,Fin.castSucc]
  all_goals try rw [H 1 0]
  all_goals try rw [H 2 0]
  all_goals try rw [H 2 1]
  all_goals try ring_nf
  all_goals try rfl

theorem tangent_vanish {L z : ℝ} (lp : 0<L) (Z : 0<z) {E : Tensor} (H : symmetric E)
    (ham : ∀i:Fin 6,spatialProbe L z E i=0) (i j : Fin 3) : E i.castSucc j.castSucc=0 := by
  have W (k:Fin 6) : evaluation E k=0 := by
    have h:=ham k; rw [probe_polynomial E H] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (mul_pos (div_pos Z lp) (gamma_pos (subluminal k))).ne')
  rw [←invert_boosts E H i j,show evaluation E=fun _=>0 from funext W]
  fin_cases i <;> fin_cases j <;> norm_num [recovered]

theorem tangent_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) {L : ℝ} (lp : 0<L)
    (z : X→ℝ) (E : X→Tensor) (H : ∀ᵐ p ∂μ,symmetric (E p) ∧ 0<z p)
    (slices : ∀k:Fin 6,∀ᵐ p ∂μ,spatialProbe L (z p) (E p) k=0) :
    ∀ᵐ p ∂μ,∀i j : Fin 3,E p i.castSucc j.castSucc=0 := by
  filter_upwards [H,ae_all_iff.mpr slices] with p h hp
  exact tangent_vanish lp h.2 h.1 hp

#print axioms tangent_ae
end AdS4CFT3.BulkBallGravity

import AdS4CFT3.ThermalHairPolarIngoingKernelMap
import AdS4CFT3.ThermalHairPolarIngoingDrives

/-!
# A short-slab contraction for two freely given ingoing wave traces

Unknowns are the two normal slopes and regular shift. First integrate the
slopes to obtain c,v with prescribed tip values; then apply the resolved
Einstein/field equations. Every change of trial data now picks up one
factor of the slab width, either from an ordinary primitive or from the
simple zero S in the fast coefficient block.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter
open scoped Topology NNReal

abbrev Trial (R b : ℝ) := Fin 3→Jost.Path R b
abbrev Coefficients (R b : ℝ) := Fin 3→Fin 2→Jost.Path R b

def drivingPath {R b : ℝ} (rb : R≤b) (C V : ℂ) (S : Jost.Path R b) (A B : Coefficients R b)
    (q : Trial R b) (i : Fin 3) : Jost.Path R b :=
  A i 0*primitivePath rb C (q 0)+A i 1*primitivePath rb V (q 1)+S*(B i 0*q 2+B i 1*q 1)

theorem drive_difference {R b K L : ℝ} (rb : R≤b) (kp : 0≤K) (lp : 0≤L)
    (C V : ℂ) {S : Jost.Path R b} (sc : ‖S‖≤L*(b-R)) {A B : Coefficients R b}
    (ab : ∀ i j,‖A i j‖≤K) (bb : ∀ i j,‖B i j‖≤K) (f g : Trial R b) (i : Fin 3) :
    ‖drivingPath rb C V S A B f i-drivingPath rb C V S A B g i‖≤
      (2*K*(1+L)*(b-R))*‖f-g‖ := by
  let W:=‖f-g‖
  have d (i : Fin 3): ‖f i-g i‖≤W:=norm_le_pi_norm (f-g) i
  have sm (j : Fin 2) (c : ℂ) (i' : Fin 3) :
      ‖A i j*(primitivePath rb c (f i')-primitivePath rb c (g i'))‖≤K*((b-R)*W):=
    (norm_mul_le ..).trans (mul_le_mul (ab i j) ((primitive_difference rb c _ _).trans
      (mul_le_mul_of_nonneg_left (d i') (sub_nonneg.mpr rb))) (norm_nonneg _) kp)
  have fm (j : Fin 2) (i' : Fin 3) : ‖B i j*(f i'-g i')‖≤K*W :=
    (norm_mul_le ..).trans (mul_le_mul (bb i j) (d i') (norm_nonneg _) kp)
  let a:=A i 0*(primitivePath rb C (f 0)-primitivePath rb C (g 0))
  let v:=A i 1*(primitivePath rb V (f 1)-primitivePath rb V (g 1))
  let y:=B i 0*(f 2-g 2);let u:=B i 1*(f 1-g 1)
  have j:drivingPath rb C V S A B f i-drivingPath rb C V S A B g i=(a+v)+S*(y+u):=by
    dsimp [drivingPath,a,v,y,u];ring
  rw [j]
  have b0:=(norm_add_le a v).trans (add_le_add (sm 0 C 0) (sm 1 V 1))
  have b1:=(norm_add_le y u).trans (add_le_add (fm 0 2) (fm 1 1))
  have b2:=(norm_mul_le S (y+u)).trans (mul_le_mul sc b1 (norm_nonneg _) (mul_nonneg lp (sub_nonneg.mpr rb)))
  exact (norm_add_le ..).trans ((add_le_add b0 b2).trans_eq (by dsimp [W];ring))

variable {R b l₁ k₁ l₂ k₂ : ℝ} {w₁ m₁ w₂ m₂ : ℝ→ℂ} {p₁ p₂ : ℝ→ℝ} {h₁ h₂ : ℂ}

def coupledStep (U : InverseData R b l₁ k₁ w₁ p₁ m₁ h₁) (Y : InverseData R b l₂ k₂ w₂ p₂ m₂ h₂)
    (C V : ℂ) (S : Jost.Path R b) (A B : Coefficients R b) (q : Trial R b) : Trial R b :=
  let f:=drivingPath U.slab.width.le C V S A B q
  ![f 0,U.applyPath (f 1),Y.applyPath (f 2)]

def jointCap (l₁ l₂ : ℝ) (h₁ h₂ : ℂ) := max 1 (max (inverseCap l₁ h₁) (inverseCap l₂ h₂))

theorem coupled_lipschitz (U : InverseData R b l₁ k₁ w₁ p₁ m₁ h₁) (Y : InverseData R b l₂ k₂ w₂ p₂ m₂ h₂)
    {K L : ℝ} (kp : 0≤K) (lp : 0≤L) (C V : ℂ) {S : Jost.Path R b} (sc : ‖S‖≤L*(b-R)) {A B : Coefficients R b}
    (ab : ∀ i j,‖A i j‖≤K) (bb : ∀ i j,‖B i j‖≤K) (f g : Trial R b) :
    ‖coupledStep U Y C V S A B f-coupledStep U Y C V S A B g‖≤
      jointCap l₁ l₂ h₁ h₂*(2*K*(1+L)*(b-R))*‖f-g‖ := by
  let W:=(2*K*(1+L)*(b-R))*‖f-g‖
  have wp:0≤W:=by dsimp [W];have rb:=sub_nonneg.mpr U.slab.width.le;positivity
  have E:=drive_difference U.slab.width.le kp lp C V sc ab bb f g
  have cap1:1≤jointCap l₁ l₂ h₁ h₂:=le_max_left ..
  have cp:0≤jointCap l₁ l₂ h₁ h₂:=zero_le_one.trans cap1
  rw [mul_assoc]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg cp wp)).mpr
  intro i;fin_cases i
  · exact (E 0).trans (le_mul_of_one_le_left wp cap1)
  · exact (U.lipschitz_bound ..).trans (mul_le_mul
      ((le_max_left (inverseCap l₁ h₁) _).trans (le_max_right 1 _)) (E 1) (norm_nonneg _) cp)
  · exact (Y.lipschitz_bound ..).trans (mul_le_mul
      ((le_max_right _ (inverseCap l₂ h₂)).trans (le_max_right 1 _)) (E 2) (norm_nonneg _) cp)

theorem unique_ingoing_fixed (U : InverseData R b l₁ k₁ w₁ p₁ m₁ h₁) (Y : InverseData R b l₂ k₂ w₂ p₂ m₂ h₂)
    {K L : ℝ} (kp : 0≤K) (lp : 0≤L) (C V : ℂ) {S : Jost.Path R b} (sc : ‖S‖≤L*(b-R)) {A B : Coefficients R b}
    (ab : ∀ i j,‖A i j‖≤K) (bb : ∀ i j,‖B i j‖≤K)
    (small : jointCap l₁ l₂ h₁ h₂*(2*K*(1+L)*(b-R))≤1/2) :
    ∃! q : Trial R b,coupledStep U Y C V S A B q=q := by
  let T:=coupledStep U Y C V S A B
  have c:ContractingWith (1/2:ℝ≥0) T:=by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun f g=>?_)⟩
    rw [dist_eq_norm,dist_eq_norm]
    exact (coupled_lipschitz U Y kp lp C V sc ab bb f g).trans
      (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  exact ⟨c.fixedPoint T,c.fixedPoint_isFixedPt,fun q e=>c.fixedPoint_unique e⟩

#print axioms unique_ingoing_fixed
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing

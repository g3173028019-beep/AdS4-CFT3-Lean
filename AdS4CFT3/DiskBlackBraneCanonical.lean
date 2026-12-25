import AdS4CFT3.DiskBlackBraneUV

/-!
# Exact inverse Legendre chart for the black-brane disk

The canonical state is log radius and radial momentum. The Lagrangian
blows up at the conformal boundary, whereas the Hamilton velocity
extends smoothly there. In the exterior this chart maps the entire
finite-slope line bijectively onto the *open* momentum cone. No
field equation or perturbation in the black-brane mass is used.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def margin (t k P : ℝ) : ℝ := coeffA t k - (t^2*P)^2

def dualGram (t k P : ℝ) : ℝ := (ang t/(1-k))/margin t k P

def velocity (t k P : ℝ) : ℝ := (t^2*P*sqrt (dualGram t k P)-coeffB t k)/coeffA t k

theorem dualGram_pos {t k P : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1)
    (hP : 0 < margin t k P) : 0 < dualGram t k P :=
  div_pos (div_pos (ang_pos ht) (sub_pos.mpr hk)) hP

theorem velocity_numerator {t k P : ℝ} (ha : coeffA t k ≠ 0) :
    coeffA t k*velocity t k P+coeffB t k = t^2*P*sqrt (dualGram t k P) := by
  unfold velocity
  field_simp [ha] <;> ring

theorem gram_velocity {t k P : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1)
    (hP : 0 < margin t k P) :
    gram t k (velocity t k P) = dualGram t k P := by
  have A := (coeffA_pos ht hk).ne'
  have R := sq_sqrt (dualGram_pos ht hk hP).le
  have L := gram_legendre (t:=t) hk.ne (velocity t k P)
  rw [velocity_numerator A,mul_pow,R] at L
  have M : dualGram t k P * margin t k P = ang t/(1-k) := by
    unfold dualGram
    exact div_mul_cancel₀ _ hP.ne'
  unfold margin at M
  apply mul_left_cancel₀ A
  linarith [show dualGram t k P*(coeffA t k-(t^2*P)^2) =
    coeffA t k*dualGram t k P-(t^2*P)^2*dualGram t k P by ring]

theorem momentum_velocity {t k P : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1)
    (hP : 0 < margin t k P) :
    momentum t k (velocity t k P) = P := by
  unfold momentum
  rw [velocity_numerator (coeffA_pos ht hk).ne',gram_velocity ht hk hP]
  field_simp [ht.1.ne',(sqrt_pos.mpr (dualGram_pos ht hk hP)).ne']

theorem velocity_momentum {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1)
    (p : ℝ) : velocity t k (momentum t k p) = p := by
  apply (momentum_strictMono ht hk).injective
  exact momentum_velocity ht hk (sub_pos.mpr (momentum_cone ht hk p))

theorem canonical_range {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    range (momentum t k) = {P | 0 < margin t k P} := by
  ext P
  constructor
  · rintro ⟨p,rfl⟩
    exact sub_pos.mpr (momentum_cone ht hk p)
  · intro hp
    exact ⟨velocity t k P,momentum_velocity ht hk hp⟩

/-- A regular presentation of the exact radial momentum equation. -/
def pressure (m t u P : ℝ) : ℝ :=
  3*m*t*exp (3*u)*ang t*(1+t*velocity t (load m t u) P)^2/
    (2*(1-load m t u)^2*sqrt (dualGram t (load m t u) P))

theorem pressure_force {m t u P : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : load m t u < 1)
    (hP : 0 < margin t (load m t u) P) :
    pressure m t u P = force t (load m t u) (velocity t (load m t u) P) := by
  rw [force_ward ht.1.ne']
  unfold pressure massResponse
  rw [gram_velocity ht hk hP]
  ring

theorem velocity_boundary (m u P : ℝ) : velocity 0 (load m 0 u) P=0 := by
  simp [velocity,load,coeffB,ang]

theorem pressure_boundary (m u P : ℝ) : pressure m 0 u P=0 := by
  simp [pressure]

#print axioms canonical_range
#print axioms pressure_force
end AdS4CFT3.DiskThermal.BlackBrane

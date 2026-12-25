import AdS4CFT3.HydroElectricRNDyonicDCGeometry
import AdS4CFT3.HydroElectricRNDyonicRadialBudget
import AdS4CFT3.HydroElectricRNDyonicSpinTwoMatter
/-!
# Homogeneous dynamical shear of the magnetized AdS₄ plasma

At a spacetime point a constant traceless spatial frame change removes
the value, but not derivatives, of δg_ij/r². Both plus and cross
curvature variations are then computed from the actual finite
coordinate Ricci tensor. The two Maxwell polarizations do not supply
additional tensor-sector equations: their density variation is zero.
-/
noncomputable section
set_option maxHeartbeats 700000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
open Flow Ricci AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def spatial (z:ℂ) (i j:I):ℝ:=
  if i=2 ∧ j=2 then z.re else if i=3 ∧ j=3 then -z.re else
  if (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then z.im else 0
def jet (r:ℝ) (R T RR RT TT:ℂ):Off.H:=
  ⟨fun a i j=> if a=0 then r^2*spatial R i j else if a=1 then r^2*spatial T i j else 0,
   fun a c i j=>if a=0 ∧ c=0 then 4*r*spatial R i j+r^2*spatial RR i j else
     if (a=0 ∧ c=1) ∨ (a=1 ∧ c=0) then 2*r*spatial T i j+r^2*spatial RT i j else
     if a=1 ∧ c=1 then r^2*spatial TT i j else 0⟩

def operator (r U P:ℝ) (R RR TT:ℂ):ℂ:=
  (U:ℂ)*RR+((P+2*U/r:ℝ):ℂ)*R-TT/(U:ℂ)

theorem actual_tensor {r U:ℝ} (rp:0<r) (up:0<U) (P B:ℝ) (R T RR RT TT:ℂ) (i j:I)
    (hi:i=2 ∨ i=3) (hj:j=2 ∨ j=3):
    let g:=Base.metric r U P B;let k:=jet r R T RR RT TT
    inv g i*Off.linearRicci g k i j= -spatial (operator r U P R RR TT) i j/2:=by
  rcases hi with rfl|rfl <;>rcases hj with rfl|rfl <;>
    norm_num [Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
      di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,jet,spatial,operator,Fin.sum_univ_four,
      Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im] <;>
    (try simp only [←Complex.ofReal_div,←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_add,
      Complex.ofReal_re,Complex.ofReal_im]) <;>field_simp [rp.ne',up.ne'] <;>ring

theorem measured_tensor {r U:ℝ} (rp:0<r) (up:0<U) (P B:ℝ) (R T RR RT TT:ℂ) (i j:I)
    (hi:i=2 ∨ i=3) (hj:j=2 ∨ j=3):
    let g:=Base.metric r U P B;let k:=jet r R T RR RT TT
    HasDerivAt (fun e=>inv g i*Off.ricci g k e i j) (-spatial (operator r U P R RR TT) i j/2) 0:=by
  exact ((Off.actual_offdiagonal _ _ _ _).const_mul _).congr_deriv (actual_tensor rp up P B R T RR RT TT i j hi hj)

theorem all_modes {r U:ℝ} (rp:0<r) (up:0<U) (P B:ℝ) (R T RR RT TT:ℂ):
    let g:=Base.metric r U P B;let k:=jet r R T RR RT TT
    (∀i j:I,(i=2 ∨ i=3) → (j=2 ∨ j=3) → deriv (fun e=>inv g i*Off.ricci g k e i j) 0=0) ↔
      operator r U P R RR TT=0:=by
  constructor
  · intro f;have p:=f 2 2 (Or.inl rfl) (Or.inl rfl);have c:=f 2 3 (Or.inl rfl) (Or.inr rfl)
    rw [(measured_tensor rp up P B R T RR RT TT 2 2 (Or.inl rfl) (Or.inl rfl)).deriv] at p
    rw [(measured_tensor rp up P B R T RR RT TT 2 3 (Or.inl rfl) (Or.inr rfl)).deriv] at c
    apply Complex.ext
    · simpa [spatial] using p
    · simpa [spatial] using c
  · intro o i j hi hj;rw [(measured_tensor rp up P B R T RR RT TT i j hi hj).deriv,o]
    rcases hi with rfl|rfl <;>rcases hj with rfl|rfl <;>simp [spatial]

theorem frequency_equation {r U:ℝ} (rp:0<r) (up:0<U) (P ω:ℝ) (K R RR:ℂ):
    operator r U P R RR (-(ω:ℂ)^2*K)=0 ↔
      (r:ℂ)^2*U*RR+((r^2*P+2*r*U:ℝ):ℂ)*R+(r:ℂ)^2*ω^2/(U:ℂ)*K=0:=by
  have h:=Complex.ofReal_ne_zero.mpr rp.ne';have k:=Complex.ofReal_ne_zero.mpr up.ne'
  unfold operator;push_cast;constructor <;>intro M
  · linear_combination (norm:=field_simp [h,k] <;>ring) (r:ℂ)^2*M
  · linear_combination (norm:=field_simp [h,k] <;>ring) M/(r:ℂ)^2

/-- The dynamical operator (not merely the equation of state) is the
same at every electric/magnetic angle with the same charge norm. -/
theorem electric_representative (h n b r:ℝ) (R RR TT:ℂ):
    operator r (black h n b r) (U1 h n b r) R RR TT=
    operator r (black h (normCharge n b) 0 r) (U1 h (normCharge n b) 0 r) R RR TT:=by
  have e:(normCharge n b)^2=n^2+b^2:=Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp [black,U1,mass,e]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear

import AdS4CFT3.ThermalHairPolarUVUniformEnergy
import AdS4CFT3.ThermalHairPolarUVWindowCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform true finite-hair radial bounds from one finite-radius normalization

The frequency-independent constants here come solely from the actual
Euler matrix remainder on the proposed disk and the size of the solution
at one cutoff. The two matter rows do not see the undamped angular
metric source. They therefore gain one full extra inverse radius on top
of the common transient exponent 3/4.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real SpectralUV
open scoped Topology

variable {Ω : Set ℂ} {c M L : ℝ} {q : ℝ→Geo} {γ lam : ℂ} {y : ℂ→ℝ→Cell}

structure WindowFlow (Ω : Set ℂ) (c M L : ℝ) (q : ℝ→Geo) (γ lam : ℂ) (y : ℂ→ℝ→Cell) : Prop where
  cutoff : 1<c
  error_nonneg : 0≤M
  small : M/c≤1/2
  initial : ∀ z∈Ω,‖y z c‖≤L
  remainder : ∀z∈Ω,∀r,c≤r → ∀v : Cell,‖residual (q r) γ lam z v‖≤(M/r)*‖v‖
  radial : ∀z∈Ω,∀r,c≤r → HasDerivAt (y z) ((r:ℂ)⁻¹ • (damp (y z r)+residual (q r) γ lam z (y z r))) r

def transientScale (c M : ℝ):=2*Real.exp ((3/4:ℝ)*Real.log c)+16*M*Real.exp (-(1/4:ℝ)*Real.log c)

theorem WindowFlow.logarithmic (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) :
    LogFlow (Real.log c) M (fun s=>y z (Real.exp s))
      (fun s=>residual (q (Real.exp s)) γ lam z (y z (Real.exp s))) := by
  have cp:=zero_lt_one.trans F.cutoff
  have radi {s : ℝ} (h : Real.log c≤s):c≤Real.exp s:=(Real.log_le_iff_le_exp cp).mp h
  constructor
  · intro s h
    apply ((F.radial z hz _ (radi h)).scomp s (Real.hasDerivAt_exp s)).congr_deriv
    funext i
    change ((Real.exp s:ℝ):ℂ)*(((Real.exp s:ℝ):ℂ)⁻¹*((damp (y z (Real.exp s))+_) i))=_
    rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'),one_mul]
    rfl
  · intro s h
    simpa only [Real.exp_neg,div_eq_mul_inv] using F.remainder z hz _ (radi h) (y z (Real.exp s))

theorem WindowFlow.uniform_decay (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (h : z∈Ω) {r : ℝ} (cr : c≤r) :
    ‖y z r‖≤2*L ∧ ∀i : Fin 5,i≠2 → ‖y z r i‖≤(transientScale c M*L)/r^(3/4:ℝ) := by
  have cpos:=zero_lt_one.trans F.cutoff;have rp:=cpos.trans_le cr
  have frc:=F.logarithmic h
  have small:M*Real.exp (-Real.log c)≤1/2:=by simpa only [Real.exp_neg,Real.exp_log cpos,div_eq_mul_inv] using F.small
  have ord:=Real.log_le_log cpos cr
  have w:=frc.uniform_amplitude F.error_nonneg small ord
  rw [Real.exp_log rp,Real.exp_log cpos] at w
  refine ⟨w.trans (mul_le_mul_of_nonneg_left (F.initial _ h) (by norm_num)),?_⟩
  intro i n
  have v:=frc.uniform_transient F.error_nonneg small ord n
  rw [Real.exp_log rp,Real.exp_log cpos] at v
  have e:Real.exp (-(3/4:ℝ)*Real.log r)=(r^(3/4:ℝ))⁻¹:=by
    rw [Real.rpow_def_of_pos rp,←Real.exp_neg];congr 1;ring
  rw [e] at v
  change ‖y z r i‖≤_ *transientScale c M*‖y z c‖ at v
  have tn:0≤transientScale c M:=by have m:=F.error_nonneg;dsimp [transientScale];positivity
  apply v.trans
  calc _ ≤ (r^(3/4:ℝ))⁻¹*transientScale c M*L:=
         mul_le_mul_of_nonneg_left (F.initial z h) (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg rp.le _)) tn)
       _ = _:=by ring

def scalarProjection (v : Cell) : Cell:=pack (v 0) 0 0 (v 3) (v 4)

set_option maxHeartbeats 1550000 in
theorem WindowFlow.matter_bound (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (h : z∈Ω) {r : ℝ} (cr : c≤r) :
    let f:=residual (q r) γ lam z (y z r)
    ‖f 3‖≤(M*transientScale c M*L)/r^(7/4:ℝ) ∧ ‖f 4‖≤(M*transientScale c M*L)/r^(7/4:ℝ) := by
  have k:=F.error_nonneg;have cp:=zero_lt_one.trans F.cutoff;have rp:=cp.trans_le cr
  have l:=le_trans (norm_nonneg _) (F.initial z h)
  have tn:0≤transientScale c M:=by dsimp [transientScale];positivity
  let A:=(transientScale c M*L)/r^(3/4:ℝ)
  have b:‖scalarProjection (y z r)‖≤A:=by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg tn l) (Real.rpow_nonneg rp.le _))).mpr
    intro i;fin_cases i
    · exact (F.uniform_decay h cr).2 0 (by decide)
    · change ‖(0:ℂ)‖≤_;rw [norm_zero];exact div_nonneg (mul_nonneg tn l) (Real.rpow_nonneg rp.le _)
    · change ‖(0:ℂ)‖≤_;rw [norm_zero];exact div_nonneg (mul_nonneg tn l) (Real.rpow_nonneg rp.le _)
    · exact (F.uniform_decay h cr).2 3 (by decide)
    · exact (F.uniform_decay h cr).2 4 (by decide)
  have sc:=scalar_screen (q r) γ lam z (y z r)
  have w:=F.remainder z h r cr (scalarProjection (y z r))
  have both:‖residual (q r) γ lam z (scalarProjection (y z r))‖≤(M*transientScale c M*L)/r^(7/4:ℝ):=by
    apply w.trans ((mul_le_mul_of_nonneg_left b (div_nonneg k rp.le)).trans_eq ?_)
    rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add rp,Real.rpow_one];dsimp [A];ring
  dsimp only
  rw [sc.1,sc.2]
  exact ⟨(norm_le_pi_norm (residual (q r) γ lam z (scalarProjection (y z r))) 3).trans both,
    (norm_le_pi_norm (residual (q r) γ lam z (scalarProjection (y z r))) 4).trans both⟩

#print axioms WindowFlow.uniform_decay
#print axioms WindowFlow.matter_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window

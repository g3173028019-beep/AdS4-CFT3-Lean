import AdS4CFT3.ThermalHairPolarUVPhysicalRates
import AdS4CFT3.ThermalHairPolarUniformBoundaryTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Holomorphy of the genuine metric and two BF source traces

This uses compact-set uniform bounds forced by the coupled polar
equations. The BF slope is the scaled Jordan momentum, and its conjugate
finite part requires subtracting log(r) *that same momentum* before
taking the limit. The resulting powers −5/4 and −9/8 are integrable.
The theorem is local in frequency and does not claim global absence of
poles of a mixed-quantization response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real MeasureTheory UniformBoundary
open scoped Topology

variable {Ω : Set ℂ} {c M L : ℝ} {q : ℝ→Geo} {γ lam : ℂ} {y : ℂ→ℝ→Cell}

def angularTrace (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) := y z r 2
def slopeTrace (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) := ((r^(3/2:ℝ):ℝ):ℂ)*y z r 4
def valueTrace (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) :=
  ((r^(3/2:ℝ):ℝ):ℂ)*y z r 3-(Real.log r:ℂ)*slopeTrace y r z
def cutRemainder (q : ℝ→Geo) (γ lam : ℂ) (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) :=residual (q r) γ lam z (y z r)

theorem WindowFlow.subtracted_jets (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r : ℝ} (cr : c≤r) :
    let f:=cutRemainder q γ lam y r z
    HasDerivAt (fun t=>angularTrace y t z) (f 2/r) r ∧
    HasDerivAt (fun t=>slopeTrace y t z) (((r^(1/2:ℝ):ℝ):ℂ)*f 4) r ∧
    HasDerivAt (fun t=>valueTrace y t z) (((r^(1/2:ℝ):ℝ):ℂ)*(f 3-(Real.log r:ℂ)*f 4)) r := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le cr);have rn:=Complex.ofReal_ne_zero.mpr rp.ne'
  let f:=cutRemainder q γ lam y r z
  have j (i : Fin 5):=hasDerivAt_pi.mp (F.radial _ hz _ cr) i
  have p:= (Real.hasDerivAt_rpow_const (p:=3/2) (Or.inl rp.ne')).ofReal_comp
  have l:HasDerivAt (fun t=>(Real.log t:ℂ)) (r:ℂ)⁻¹ r:=by simpa using (Real.hasDerivAt_log rp.ne').ofReal_comp
  have ep:r^(3/2:ℝ)=r*r^(1/2:ℝ):=by rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one]
  have ea:(3/2:ℝ)-1=1/2:=by norm_num
  have slope : HasDerivAt (fun t=>slopeTrace y t z) (((r^(1/2:ℝ):ℝ):ℂ)*f 4) r:=by
    apply (p.fun_mul (j 4)).congr_deriv
    change ((↑((3/2)*r^((3/2:ℝ)-1)):ℂ)*y z r 4+(↑(r^(3/2:ℝ)):ℂ)*((r:ℂ)⁻¹*(-(3/2)*y z r 4+f 4)))=_
    rw [ea,ep];push_cast;field_simp [rn] <;> ring
  have value : HasDerivAt (fun t=>((t^(3/2:ℝ):ℝ):ℂ)*y z t 3)
      (((r^(1/2:ℝ):ℝ):ℂ)*(y z r 4+f 3)) r:=by
    apply (p.fun_mul (j 3)).congr_deriv
    change ((↑((3/2)*r^((3/2:ℝ)-1)):ℂ)*y z r 3+(↑(r^(3/2:ℝ)):ℂ)*((r:ℂ)⁻¹*(-(3/2)*y z r 3+y z r 4+f 3)))=_
    rw [ea,ep];push_cast;field_simp [rn] <;> ring
  refine ⟨(j 2).congr_deriv ?_,slope,(value.fun_sub (l.fun_mul slope)).congr_deriv ?_⟩
  · change (r:ℂ)⁻¹*(0+f 2)=f 2/(r:ℂ);ring
  · unfold slopeTrace;rw [ep];push_cast;field_simp [rn] <;> ring

def monitor (c M L : ℝ):=M*transientScale c M*L

theorem WindowFlow.common_momentum (F : WindowFlow Ω c M L q γ lam y) :
    CommonNormal Ω c (slopeTrace y) (fun r z=>((r^(1/2:ℝ):ℝ):ℂ)*cutRemainder q γ lam y r z 4)
      (fun r=>monitor c M L*r^(-(5/4):ℝ)) := by
  refine ⟨fun z h r e=>(F.subtracted_jets h e).2.1,?_,(integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5/4):ℝ)< -1) (zero_lt_one.trans F.cutoff)).const_mul _⟩
  intro z h r cr;have rp:=zero_lt_one.trans (F.cutoff.trans_le cr)
  have b:‖cutRemainder q γ lam y r z 4‖≤monitor c M L/r^(7/4:ℝ):=(F.matter_bound h cr).2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos rp _)]
  apply (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg rp.le _)).trans_eq
  rw [show (-(5/4):ℝ)=1/2-7/4 by norm_num,Real.rpow_sub rp];ring

theorem WindowFlow.common_value (F : WindowFlow Ω c M L q γ lam y) :
    CommonNormal Ω c (valueTrace y)
      (fun r z=>((r^(1/2:ℝ):ℝ):ℂ)*(cutRemainder q γ lam y r z 3-(Real.log r:ℂ)*cutRemainder q γ lam y r z 4))
      (fun r=>(9*monitor c M L)*r^(-(9/8):ℝ)) := by
  refine ⟨fun z h r e=>(F.subtracted_jets h e).2.2,?_,(integrableOn_Ioi_rpow_of_lt (by norm_num : (-(9/8):ℝ)< -1) (zero_lt_one.trans F.cutoff)).const_mul _⟩
  intro z h r cr;have r1:=F.cutoff.le.trans cr;have rp:=zero_lt_one.trans_le r1
  have ln:=Real.log_nonneg r1;have s:=Real.log_le_rpow_div rp.le (show (0:ℝ)<1/8 by norm_num)
  have b:=F.matter_bound h cr
  let K:=monitor c M L/r^(7/4:ℝ)
  have eb:‖cutRemainder q γ lam y r z 3‖≤K:=b.1
  have hb:‖cutRemainder q γ lam y r z 4‖≤K:=b.2
  have kn:=le_trans (norm_nonneg _) eb
  have one:=Real.one_le_rpow r1 (show (0:ℝ)≤1/8 by norm_num)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos rp _)]
  calc _ ≤ r^(1/2:ℝ)*(‖cutRemainder q γ lam y r z 3‖+‖(Real.log r:ℂ)*cutRemainder q γ lam y r z 4‖):=
         mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.rpow_nonneg rp.le _)
       _ ≤ r^(1/2:ℝ)*(9*r^(1/8:ℝ)*K):=by
         rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ln]
         apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg rp.le _)
         have z1:=mul_le_mul_of_nonneg_right (by linarith only [s] : Real.log r≤8*r^(1/8:ℝ)) kn
         have z2:=mul_le_mul_of_nonneg_right one kn
         linarith [mul_le_mul_of_nonneg_left hb ln]
       _ = _:=by
         rw [show (-(9/8):ℝ)=(1/2+1/8)-7/4 by norm_num,Real.rpow_sub rp,Real.rpow_add rp]
         dsimp [K];ring

theorem WindowFlow.common_metric (F : WindowFlow Ω c M L q γ lam y) :
    CommonNormal Ω c (angularTrace y) (fun r z=>cutRemainder q γ lam y r z 2/(r:ℂ)) (fun r=>(2*M*L)*r^(-(2:ℝ))) := by
  refine ⟨fun z h r e=>(F.subtracted_jets h e).1,?_,(integrableOn_Ioi_rpow_of_lt (by norm_num : (-(2:ℝ))< -1) (zero_lt_one.trans F.cutoff)).const_mul _⟩
  intro z h r cr;have rp:=zero_lt_one.trans (F.cutoff.trans_le cr)
  have w:‖cutRemainder q γ lam y r z 2‖≤(M/r)*(2*L):=(norm_le_pi_norm _ _).trans
    ((F.remainder z h r cr _).trans (mul_le_mul_of_nonneg_left (F.uniform_decay h cr).1 (div_nonneg F.error_nonneg rp.le)))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,Real.rpow_neg rp.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  exact (div_le_div_of_nonneg_right w rp.le).trans_eq (by ring)

theorem WindowFlow.holomorphic_sources (F : WindowFlow Ω c M L q γ lam y) (o : IsOpen Ω)
    (finite : ∀ᶠ r in atTop,DifferentiableOn ℂ (fun z=>y z r) Ω) (κ : ℂ) {z₀ : ℂ} (h : z₀∈Ω) :
    AnalyticAt ℂ (terminal (angularTrace y)) z₀ ∧ AnalyticAt ℂ (terminal (slopeTrace y)) z₀ ∧
    AnalyticAt ℂ (terminal (valueTrace y)) z₀ ∧
    AnalyticAt ℂ (fun z=>κ*terminal (slopeTrace y) z-terminal (valueTrace y) z) z₀ := by
  apply physical_source_pencil o F.common_metric F.common_momentum F.common_value _ κ h
  filter_upwards [finite] with r j
  have ds (i : Fin 5):DifferentiableOn ℂ (fun z=>y z r i) Ω:=fun z p=>(differentiableWithinAt_pi.mp (j z p)) i
  exact ⟨ds 2,(ds 4).const_mul _,((ds 3).const_mul _).sub (((ds 4).const_mul _).const_mul _)⟩

#print axioms WindowFlow.holomorphic_sources
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window

import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousTensorPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFClosedC2
/-!
# True UV three-jet of the actual extremal homogeneous tensor

The EF tensor obeys a source-dependent linear radial
term and a zero quadratic term. The actual optical
rephasing removes the linear term and restores the
Schwarzschild Ward contact at quadratic order. Its
normalizable cubic coefficient is s(s²R−D₀)/3, expressed
in the true globally selected master derivative D₀.
All these are derivatives of the actual fields, not
formal polynomials substituted into a source table.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.ComponentCompat.Homogeneous

lemma ext_tensor_H_cont {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF 3 0 (c0 3) s Y D):
    ContinuousOn (tensorH 3 s Y D) (Icc 0 1):=by
  have X:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  have F:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  exact (((F.add (X.const_mul s)).mul A.fieldC).sub ((X.mul F).mul A.slopeC)).div_const s

lemma ext_tensor_Hd_cont {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF 3 0 (c0 3) s Y D):
    ContinuousOn (tensorHd Y D) (Icc 0 1):=
  A.fieldC.sub (Complex.continuous_ofReal.continuousOn.mul A.slopeC)

lemma ext_tensor_UV_actual_jets {s:ℂ} (S:(0:ℝ)≤Complex.re s) (s0:s≠0) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) s Y D):
    HasDerivWithinAt (tensorH 3 s Y D) (Y 0) (Ici 0) 0∧
      HasDerivWithinAt (tensorHd Y D) 0 (Ici 0) 0∧
      HasDerivWithinAt (extremalTensorSecond s Y D) (-2*s*D 0) (Ici 0) 0:=by
  have h:=axial_extremal_third_regular S s0 A
  have C2:ContinuousOn (extremalTensorSecond s Y D) (Icc 0 1):=
    Complex.continuous_ofReal.continuousOn.neg.mul h.secondC
  have T0:=boundary_derivative ((ext_tensor_H_cont A).mono Ico_subset_Icc_self)
    ((ext_tensor_Hd_cont A).mono Ico_subset_Icc_self) (fun u U=>tensorH_deriv s0 A U)
  have T1:=boundary_derivative ((ext_tensor_Hd_cont A).mono Ico_subset_Icc_self)
    (C2.mono Ico_subset_Icc_self) (fun u U=>extremal_tensor_Hdd_deriv S s0 A U)
  have Q:=boundary_derivative (h.secondC.mono Ico_subset_Icc_self)
    (h.thirdC.mono Ico_subset_Icc_self) h.thirdD
  have x:HasDerivAt (fun u:ℝ=>-(u:ℂ)) (-1) 0:=
    (Complex.ofRealCLM.hasDerivAt (x:=0)).neg
  refine ⟨T0.congr_deriv (by simp [tensorHd]),T1.congr_deriv (by simp [extremalTensorSecond]),?_⟩
  apply (x.hasDerivWithinAt.fun_mul Q).congr_deriv
  unfold axialOriginalSecond axialOriginalSecondRaw
  norm_num [V,fp,f] <;>ring

def extTensorPhaseA (s:ℂ) (u:ℝ):ℂ:=-s/(f 3 u:ℂ)
def extTensorPhaseB (s:ℂ) (u:ℝ):ℂ:=s*(fp 3 u:ℂ)/(f 3 u:ℂ)^2+(extTensorPhaseA s u)^2
def extTensorPhaseD (s:ℂ) (u:ℝ):ℂ:=extTensorPhaseA s u*phase 3 s u
def extTensorPhaseDD (s:ℂ) (u:ℝ):ℂ:=extTensorPhaseB s u*phase 3 s u

lemma ext_tensor_phase_UV (s:ℂ):
    phase 3 s 0=1∧extTensorPhaseD s 0= -s∧extTensorPhaseDD s 0=s^2∧
      HasDerivAt (phase 3 s) (-s) 0∧
      HasDerivAt (extTensorPhaseD s) (s^2) 0∧
      HasDerivAt (extTensorPhaseDD s) (-s^3) 0:=by
  have F:HasDerivAt (fun u:ℝ=>(f 3 u:ℂ)) 0 0:=by
    simpa [fp] using (fp_is_deriv 3 0).ofReal_comp
  have G:HasDerivAt (fun u:ℝ=>(fp 3 u:ℂ)) 0 0:=by
    simpa [Polar.fppRN] using (Polar.fppRN_deriv 3 0).ofReal_comp
  have f0:(f 3 0:ℂ)≠0:=by norm_num [f]
  have P:HasDerivAt (phase 3 s) (-s) 0:=by
    simpa [f,phase,depth] using (Polar.Extremal.ext_phaseD (by norm_num: (0:ℝ)∈Ico 0 1) s)
  have p0:phase 3 s 0=1:=by simp [phase,depth]
  have A0:extTensorPhaseA s 0= -s:=by simp [extTensorPhaseA,f]
  have A1:HasDerivAt (extTensorPhaseA s) 0 0:=by
    apply ((hasDerivAt_const (0:ℝ) (-s)).fun_div F f0).congr_deriv
    simp [f]
  have B0:extTensorPhaseB s 0=s^2:=by simp [extTensorPhaseB,fp,A0]
  have B1:HasDerivAt (extTensorPhaseB s) 0 0:=by
    apply (((G.const_mul s).fun_div (F.fun_pow 2) (pow_ne_zero 2 f0)).fun_add (A1.fun_pow 2)).congr_deriv
    simp [fp,f]
  refine ⟨p0,by simp [extTensorPhaseD,A0,p0],by simp [extTensorPhaseDD,B0,p0],P,?_,?_⟩
  · apply (A1.fun_mul P).congr_deriv
    rw [A0,p0];ring
  · apply (B1.fun_mul P).congr_deriv
    rw [B0,p0];ring

def extTensorSch (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=phase 3 s u*tensorH 3 s Y D u
def extTensorSchD (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  extTensorPhaseD s u*tensorH 3 s Y D u+phase 3 s u*tensorHd Y D u
def extTensorSchDD (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  extTensorPhaseDD s u*tensorH 3 s Y D u+2*extTensorPhaseD s u*tensorHd Y D u+
    phase 3 s u*extremalTensorSecond s Y D u


lemma ext_tensor_phase_actual {s:ℂ} {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (phase 3 s) (extTensorPhaseD s u) u∧
      HasDerivAt (extTensorPhaseD s) (extTensorPhaseDD s u) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have F:HasDerivAt (fun v:ℝ=>(f 3 v:ℂ)) (fp 3 u:ℂ) u:=(fp_is_deriv 3 u).ofReal_comp
  have P:HasDerivAt (phase 3 s) (extTensorPhaseD s u) u:=by
    apply (Polar.Extremal.ext_phaseD ⟨U.1.le,U.2⟩ s).congr_deriv
    unfold extTensorPhaseD extTensorPhaseA
    push_cast
    ring
  have A:HasDerivAt (extTensorPhaseA s) (s*(fp 3 u:ℂ)/(f 3 u:ℂ)^2) u:=by
    apply ((hasDerivAt_const u (-s)).fun_div F f0).congr_deriv
    ring
  refine ⟨P,?_⟩
  apply (A.fun_mul P).congr_deriv
  unfold extTensorPhaseDD extTensorPhaseB extTensorPhaseD
  ring

theorem actual_ext_tensor_Schwarzschild_jets {s:ℂ} (S:(0:ℝ)≤Complex.re s) (s0:s≠0) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (extTensorSch s Y D) (extTensorSchD s Y D u) u∧
      HasDerivAt (extTensorSchD s Y D) (extTensorSchDD s Y D u) u:=by
  obtain ⟨P,Q⟩:=ext_tensor_phase_actual (s:=s) U
  have H:=tensorH_deriv s0 A U
  have D0:=extremal_tensor_Hdd_deriv S s0 A U
  refine ⟨P.fun_mul H,?_⟩
  apply ((Q.fun_mul H).fun_add (P.fun_mul D0)).congr_deriv
  unfold extTensorSchDD
  ring

theorem actual_ext_tensor_Schwarzschild_UV {s:ℂ} (S:(0:ℝ)≤Complex.re s) (s0:s≠0) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) s Y D) {R:ℂ} (Y0:Y 0=s*R):
    extTensorSch s Y D 0=R∧
    HasDerivWithinAt (extTensorSch s Y D) 0 (Ici 0) 0∧
    HasDerivWithinAt (extTensorSchD s Y D) (-s^2*R) (Ici 0) 0∧
    HasDerivWithinAt (extTensorSchDD s Y D) (2*s^3*R-2*s*D 0) (Ici 0) 0:=by
  obtain ⟨p0,p1,p2,P,Q,V⟩:=ext_tensor_phase_UV s
  obtain ⟨H1,H2,H3⟩:=ext_tensor_UV_actual_jets S s0 A
  have h0:tensorH 3 s Y D 0=R:=tensor_uv s0 R Y0
  have h1:tensorHd Y D 0=s*R:=by simp [tensorHd,Y0]
  have h2:extremalTensorSecond s Y D 0=0:=by simp [extremalTensorSecond]
  refine ⟨by simp [extTensorSch,p0,h0],?_,?_,?_⟩
  · apply (P.hasDerivWithinAt.fun_mul H1).congr_deriv
    rw [p0,h0,Y0];ring
  · apply ((Q.hasDerivWithinAt.fun_mul H1).fun_add (P.hasDerivWithinAt.fun_mul H2)).congr_deriv
    rw [p1,p0,h0,h1,Y0];ring
  · apply (((V.hasDerivWithinAt.fun_mul H1).fun_add
      (((Q.hasDerivWithinAt.const_mul 2).fun_mul H2))).fun_add
      (P.hasDerivWithinAt.fun_mul H3)).congr_deriv
    rw [p2,p1,p0,h0,h1,h2,Y0];ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

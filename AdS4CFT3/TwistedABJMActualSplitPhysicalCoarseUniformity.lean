import AdS4CFT3.TwistedABJMActualSplitPhysicalRecoveryError
import AdS4CFT3.TwistedABJMActualSplitPhysicalTriangleMass
/-! # Uniform continuum-cell errors from the original split kernel

The exact true kernel mass lies in [0,16], uniformly across
every strict physical split angle. Consequently the error
from replacing actual integer fractions by prescribed coarse
probabilities is uniformly Lipschitz even when true cell
angles approach either wall. Shrinking a trial cell by a
guard fraction gamma costs only gamma/(1-gamma) times the
density-square term. No divergent angular derivative enters.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory
open AdS4CFT3.Twisted
variable {A B d α:ℝ}

theorem actual_split_physical_kernel_mass_uniform(P:actualSplitNaturalParameters A B)
    (D:α∈actualSplitAllowedAngles A B):
    0≤bethePoly (actualSplitCenteredCharges A B) α/(2*Real.pi)∧
      bethePoly (actualSplitCenteredCharges A B) α/(2*Real.pi)≤16:=by
  have H:=actual_split_physical_kernel_mass A B α P D
  unfold actualSplitPhysicalKernel at H
  rw [integral_comp_abs] at H
  have L:0≤∫u in Ioi (0:ℝ),actualSplitPhysicalTail A B α u:=
    integral_nonneg fun u=>actual_split_physical_tail_nonneg P D u
  have U:=integral_mono_ae (actual_split_physical_tail_integrable P D)
    ((integrableOn_exp_neg_Ioi (0:ℝ)).const_mul 8)
    (show actualSplitPhysicalTail A B α≤ᵐ[volume.restrict (Ioi 0)] fun u=>8*Real.exp (-u) from by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      exact actual_split_physical_tail_exp P D hu.le)
  rw [integral_const_mul,integral_exp_neg_Ioi,neg_zero,Real.exp_zero,mul_one] at U
  exact ⟨by linarith,by linarith⟩

theorem actual_split_physical_coarse_mark_mass_error(k:ℕ)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(V:α∈actualSplitAllowedAngles A B)
    {len p q t:ℝ}(l0:0<len)(p0:0≤p)(p1:p≤1)(q0:0≤q)(q1:q≤1):
    actualSplitPhysicalCoarseCellValue k A B d len q t α≤
      actualSplitPhysicalCoarseCellValue k A B d len p t α+
        (32/len+(k:ℝ)*|t|/2)*|q-p|:=by
  let g:=bethePoly (actualSplitCenteredCharges A B) α/(2*Real.pi)
  have gB:=actual_split_physical_kernel_mass_uniform P V
  have h:=actual_split_physical_phase_abs P D V
  have Q:q^2-p^2≤2*|q-p|:=calc
    _=(q-p)*(q+p):=by ring
    _≤|q-p| *(q+p):=mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _≤|q-p| *2:=mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _=_:=by ring
  have R:(q^2-p^2)/len*g≤32/len*|q-p|:=calc
    _≤(2*|q-p|)/len*g:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right Q l0.le) gB.1
    _≤(2*|q-p|)/len*16:=mul_le_mul_of_nonneg_left gB.2 (by positivity)
    _=_:=by ring
  have X:-(t*(q-p)*(d+α))≤|t| *|q-p| *Real.pi:=calc
    _≤|t*(q-p)*(d+α)|:=neg_le_abs _
    _=|t| *|q-p| *|d+α|:=by rw [abs_mul,abs_mul]
    _≤_:=mul_le_mul_of_nonneg_left h (by positivity)
  have Y:=mul_le_mul_of_nonneg_left X (by positivity:0≤(k:ℝ)/(2*Real.pi))
  have Z:(k:ℝ)/(2*Real.pi)* -(t*(q-p)*(d+α))≤(k:ℝ)*|t|/2*|q-p|:=by
    convert Y using 1 <;>field_simp [Real.pi_ne_zero] <;>ring
  calc
    _=actualSplitPhysicalCoarseCellValue k A B d len p t α+
        ((q^2-p^2)/len*g+(k:ℝ)/(2*Real.pi)* -(t*(q-p)*(d+α))):=by
      unfold actualSplitPhysicalCoarseCellValue g;ring
    _≤actualSplitPhysicalCoarseCellValue k A B d len p t α+
      (32/len*|q-p|+(k:ℝ)*|t|/2*|q-p|):=add_le_add le_rfl (add_le_add R Z)
    _=_:=by ring

theorem actual_split_physical_guard_mass_cost(k:ℕ)(P:actualSplitNaturalParameters A B)
    (D:α∈actualSplitAllowedAngles A B){w γ p t:ℝ}(w0:0<w)(γ0:0≤γ)(γ1:γ<1):
    actualSplitPhysicalCoarseCellValue k A B d ((1-γ)*w) p t α≤
      actualSplitPhysicalCoarseCellValue k A B d w p t α+
        (γ/(1-γ))*16*(p^2/w):=by
  let g:=bethePoly (actualSplitCenteredCharges A B) α/(2*Real.pi)
  have gB:=actual_split_physical_kernel_mass_uniform P D
  have c0:0≤γ/(1-γ)*(p^2/w):=by positivity
  have M:=mul_le_mul_of_nonneg_left gB.2 c0
  have E:actualSplitPhysicalCoarseCellValue k A B d ((1-γ)*w) p t α-
      actualSplitPhysicalCoarseCellValue k A B d w p t α=γ/(1-γ)*(p^2/w)*g:=by
    unfold actualSplitPhysicalCoarseCellValue g
    field_simp [w0.ne',sub_ne_zero.mpr γ1.ne',Real.pi_ne_zero] <;>ring
  linarith [show γ/(1-γ)*(p^2/w)*g≤(γ/(1-γ))*16*(p^2/w) by convert M using 1 <;> ring]

#print axioms actual_split_physical_kernel_mass_uniform
#print axioms actual_split_physical_coarse_mark_mass_error
#print axioms actual_split_physical_guard_mass_cost
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

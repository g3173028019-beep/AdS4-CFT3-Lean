import AdS4CFT3.ProjectiveDBI
import AdS4CFT3.TypeIIAScales
/-! Wrapped-D4/dibaryon test. The induced CP² metric, RR period,
fiber and Page normalization are already proved, while the Dirac--
Born--Infeld tension, Freed--Witten quantization law and the string
identifications are physical inputs. Write q=b+f in units
∫(B+2πα'F)/(2π)²α'. A fluxless DBI saddle requires *q*=0, not f=0.
No gauge-invariant local determinant in arbitrary global forms of
ABJM and no full amplitude or gravitational WZ correction is claimed. -/
noncomputable section
namespace AdS4CFT3.WrappedD4
open Gravity TypeIIAScales ToricVolume ProjectiveDBI Complex Matrix ABJM
open scoped ComplexConjugate BigOperators
def twist (R ls q:ℝ):ℝ:=4*Real.pi*ls^2*q/R^2
def energy (R ls gs q:ℝ):ℝ:=(R/2)*(R^4*volume4 (twist R ls q))/((2*Real.pi)^4*gs*ls^5)
theorem neutral {k N:ℕ} [NeZero k] (v:Data k N):energy v.R v.ls v.gs 0=(N:ℝ)/2:=by
  have H:=curvature_units v
  have h:(v.R/v.ls)^4*(k:ℝ)=32*Real.pi^2*N:=(eq_div_iff (by exact_mod_cast NeZero.ne k)).mp H
  have r:v.R=v.gs*v.ls*k:=(div_eq_iff (by exact_mod_cast NeZero.ne k)).mp v.kk
  rw [div_pow] at h
  have hc:v.R^4*(k:ℝ)=32*Real.pi^2*N*v.ls^4:=by field_simp [v.ls_pos.ne'] at h;linear_combination h
  rw [energy,fluxed_volume,volume_two,twist];field_simp [v.ls_pos.ne',v.gs_pos.ne',Real.pi_ne_zero]
  linear_combination (v.R^4)*r+(v.gs*v.ls)*hc
theorem shifted {k N:ℕ} [NeZero k] (v:Data k N) (q:ℝ):energy v.R v.ls v.gs q=(N:ℝ)/2+k*q^2/4:=by
  have h:energy v.R v.ls v.gs q=energy v.R v.ls v.gs 0*(1+(twist v.R v.ls q)^2):=by
    simp only [energy,fluxed_volume];simp [twist];ring
  have hk:(k:ℝ)≠0:=by exact_mod_cast NeZero.ne k
  have H:=(eq_div_iff hk).mp (curvature_units v)
  rw [div_pow] at H;field_simp [v.ls_pos.ne'] at H
  rw [h,neutral,twist];field_simp [v.R_pos.ne'];linear_combination -2*(q^2)*H
/-- Dimensionless minimal half-flux allowed on non-spin CP², where
the worldvolume flux class is half-integral. This is the standard FW
input, not a derivation of the global anomaly. -/
def admissible (f:ℝ):Prop:=∃m:ℤ,f=m+1/2
theorem FW_minimal:(admissible (1/2) ∧ (-1/2:ℝ)+1/2=0) ∧ ¬admissible 0:=by
  refine ⟨⟨⟨0,by norm_num⟩,by ring⟩,?_⟩
  rintro ⟨m,h⟩;have z:(2:ℤ)*m= -1:=by exact_mod_cast (show (2:ℝ)*m= -1 by linarith)
  omega
theorem large_gauge (b f:ℝ) (n:ℤ):admissible (f-n) ↔ admissible f:=by
  constructor
  · rintro ⟨m,h⟩;refine ⟨m+n,?_⟩;push_cast;linarith
  · rintro ⟨m,h⟩;refine ⟨m-n,?_⟩;push_cast;linarith
theorem gauge_invariant (R ls gs b f:ℝ) (n:ℤ):
    energy R ls gs ((b+n)+(f-n))=energy R ls gs (b+f):=by congr 1;ring

theorem determinant_charge {N:ℕ} (p:UN N×UN N) (Y:ColorMatrix N):
    (bifundamental p Y).det=p.1.val.det*conj p.2.val.det*Y.det:=by
  rw [bifundamental,Matrix.det_mul,Matrix.det_mul,show (star p.2.val).det=conj p.2.val.det from Matrix.det_conjTranspose _];ring
theorem determinant_SU {N:ℕ} (p:UN N×UN N) (h:p.1.val.det=1) (j:p.2.val.det=1) (Y:ColorMatrix N):
    (bifundamental p Y).det=Y.det:=by rw [determinant_charge,h,j];simp
theorem protected_scaling {N:ℕ} (Y:ColorMatrix N) (σ:ℝ):
    ((Real.exp (-σ/2):ℂ) • Y).det=(Real.exp (-(N:ℝ)*σ/2):ℂ)*Y.det:=by
  rw [Matrix.det_smul,Fintype.card_fin,←Complex.ofReal_pow,←Real.exp_nat_mul];congr 2;ring
theorem matched {k N:ℕ} [NeZero k] (v:Data k N) (Y:ColorMatrix N) (σ:ℝ):
    ((Real.exp (-σ/2):ℂ) • Y).det=(Real.exp (-(energy v.R v.ls v.gs ((-1/2)+1/2))*σ):ℂ)*Y.det:=by
  rw [protected_scaling,show (-1/2:ℝ)+1/2=0 by ring,neutral];congr 2;ring
end AdS4CFT3.WrappedD4
#print axioms AdS4CFT3.WrappedD4.shifted
#print axioms AdS4CFT3.WrappedD4.matched
#print axioms AdS4CFT3.WrappedD4.determinant_charge

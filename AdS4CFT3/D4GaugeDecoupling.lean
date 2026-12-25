import AdS4CFT3.D4GaugeEuler
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! Why the single D4 photon decouples from both sets of embedding
fluctuations at second order around vanishing invariant field. DBI is
even in the field strength at every embedding. The putative mixed
C₃∧F force contracts the wholly external Freund–Rubin four-form with
three static tangent vectors, whose external projections have rank one.
No choice of global gauge for C₃ is required. -/
noncomputable section
namespace AdS4CFT3.D4GaugeDecoupling
open Matrix D4GaugeDBI D4GaugeWZ
abbrev Mat5:=Matrix (Fin 5) (Fin 5) ℝ
theorem determinant_even (g:Mat5) (h:g.transpose=g) (e:E) (b:B) (s:ℝ):
 (g+(-s) • curv e b).det=(g+s • curv e b).det:=by
 rw [←Matrix.det_transpose (g+s • curv e b),Matrix.transpose_add,Matrix.transpose_smul,h,antisymmetric,neg_smul,smul_neg]
theorem stationary_even (f:ℝ→ℝ) (hf:∀s,f (-s)=f s):deriv f 0=0:=by
 have G:(fun s:ℝ=>f (-s))=f:=funext hf
 have H:=deriv_comp_neg f (0:ℝ)
 rw [G,neg_zero] at H;linarith
theorem dbi_mixed (g:ℝ→Mat5) (hs:∀u,(g u).transpose=g u) (e:E) (b:B):
 deriv (fun u:ℝ=>deriv (fun s:ℝ=> -Real.sqrt (-(g u+s • curv e b).det)) 0) 0=0:=by
 have H (u:ℝ):(deriv (fun s:ℝ=> -Real.sqrt (-(g u+s • curv e b).det)) 0)=0:=
   stationary_even _ (fun s=>by rw [determinant_even _ (hs u)])
 simp only [H,deriv_const]
abbrev Spacetime:=Fin 4→ℝ
def external4 (v τ:Spacetime) (a:Fin 3→ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 ![v,a 0 • τ,a 1 • τ,a 2 • τ]
theorem flux4_mixed (v τ:Spacetime) (a:Fin 3→ℝ): (external4 v τ a).det=0:=by
 let N:Matrix (Fin 4) (Fin 4) ℝ:=![v,τ,τ,τ]
 have row:N 1=N 2:=rfl
 have D:N.det=0:=Matrix.det_zero_of_row_eq (show (1:Fin 4)≠2 by decide) row
 have eq:external4 v τ a=Matrix.diagonal ![1,a 0,a 1,a 2]*N:=by
  ext i j;rw [Matrix.diagonal_mul];fin_cases i <;> simp [external4,N]
 rw [eq,Matrix.det_mul,D,mul_zero]
theorem c1_even (c:ℝ→One) (F:Two):
 deriv (fun u:ℝ=>deriv (fun s:ℝ=>top (c u) (s • F) (s • F)/2) 0) 0=0:=by
 have H (u:ℝ):deriv (fun s:ℝ=>top (c u) (s • F) (s • F)/2) 0=0:=
  stationary_even _ (fun s=>by dsimp [top];ring)
 simp only [H,deriv_const]
end AdS4CFT3.D4GaugeDecoupling
#print axioms AdS4CFT3.D4GaugeDecoupling.dbi_mixed
#print axioms AdS4CFT3.D4GaugeDecoupling.flux4_mixed

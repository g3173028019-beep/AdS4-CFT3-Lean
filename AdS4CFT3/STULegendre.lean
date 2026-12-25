import AdS4CFT3.STUMomentum
import AdS4CFT3.STURenormalized
/-! # Alternate quantization and the physical STU generating functional
The sum of each pair of scalar modes is Legendre transformed; the difference
is held fixed. The finite Dirichlet functional is not the CFT free energy. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology
def Iren (u:ℝ) := (1-parm u)/(1+parm u)
def legTerm (u:ℝ) : ℂ := (∑i,(alpha u i+alphat u i)*(momentum u i+momentumT u i))/2
def Jren (u:ℝ) : ℂ := (Iren u:ℝ)-legTerm u
lemma coefficients_relation {p:ℝ} (hp:-1<p) :
    p*A p^2-B p=2*A p ∧ -A p^2-B p= -2*A p := by
  have h:0<1+p:=by linarith
  unfold A B;constructor <;> field_simp <;> ring
lemma momentum_sum {u:ℝ} (hu:|u|<1) (i:Fin 3) : momentum u i+momentumT u i=charge u i := by
  let p:=parm u
  have h:=coefficients_relation (p_range hu).1
  have h1:=congrArg Complex.ofReal h.1;have h2:=congrArg Complex.ofReal h.2
  push_cast at h1 h2
  unfold momentum momentumT charge alpha alphat beta betat
  rw [cof_scal,cof_scal,(C_rel u i).2.2,(C_rel u i).2.1];unfold scal
  linear_combination ((C u i)/16)*h1+((Ct u i)/16)*h2
lemma legendre_eval {u:ℝ} (hu:|u|<1) : legTerm u=((-2*u^2/(1-u^4):ℝ):ℂ) := by
  let p:=parm u
  have h4:0<1-u^4 := by have h:=(p_range hu).1;unfold parm at h;linarith
  have h4c:1-(u:ℂ)^4≠0:=by exact_mod_cast h4.ne'
  have hsum:(∑i:Fin 3,(C u i^2-Ct u i^2)) = -2*(u:ℂ)^2*(1-(u:ℂ)^4) := by
    rw [Fin.sum_univ_three];simp only [C,Ct,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    ring_nf <;> simp [Complex.I_sq] <;> ring
  unfold legTerm;simp_rw [momentum_sum hu]
  have he (i:Fin 3):(alpha u i+alphat u i)*charge u i=(((A p:ℝ):ℂ)^2/8)*(C u i^2-Ct u i^2) := by
    unfold charge alpha alphat scal;dsimp only [p];ring
  have h42:=pow_ne_zero 2 h4c;ring_nf at h42
  simp_rw [he,←Finset.mul_sum,hsum];unfold A p parm;push_cast;simp only [←sub_eq_add_neg];field_simp [h4c] <;> ring_nf <;> field_simp [h4c,h42] <;> ring
theorem physical_action {u:ℝ} (hu:|u|<1) : Jren u=(factor u:ℝ) := by
  have h₂:0<1-u^2 := sub_pos.mpr (by rw [←sq_abs];exact pow_lt_one₀ (abs_nonneg _) hu (by decide))
  have h₄:0<1-u^4 := by have h:=(p_range hu).1;unfold parm at h;linarith
  rw [Jren,legendre_eval hu,←Complex.ofReal_sub];apply congrArg Complex.ofReal
  unfold Iren factor parm;simp only [←sub_eq_add_neg,sub_neg_eq_add];field_simp [h₂.ne',h₄.ne'] <;> ring_nf <;> field_simp [h₂.ne',h₄.ne'] <;> ring
theorem fixed_mass_action (m:ℝ) : Jren (rapid m)=(sqrt (1+m^2):ℝ) := by
  rw [physical_action (rapid_strict m),(rapid_inverse m).2]
lemma cutoff_limit {u:ℝ} (hu:|u|<1) : Tendsto (cutoff (parm u)) (𝓝[<] 1) (𝓝 (Iren u)) := dirichlet_limit (p_range hu).1 (p_range hu).2
lemma source_match (m:ℝ) : charge (rapid m)= ![Complex.I*(m:ℂ)/4,Complex.I*(m:ℂ)/4,0] := by
  rw [physical_sources (rapid_strict m),(rapid_inverse m).1]
end AdS4CFT3.STU

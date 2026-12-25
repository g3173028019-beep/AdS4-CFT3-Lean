import AdS4CFT3.WrappedD4
import AdS4CFT3.D4SpinObstruction
/-! Classical normalized Wess--Zumino form charges on the same CP²
metric as the DBI test. F₂/(2π)=k J/π; the normalized invariant
worldvolume two-form is q J/π. Curvature-induced gravitational WZ
terms, Page redefinitions and the dynamics of required string endpoints
are intentionally not included. -/
noncomputable section
namespace AdS4CFT3.D4WZ
open ToricGram ToricKahler ToricVolume WrappedD4 TypeIIAScales Gravity
abbrev V:=Vec 2 × Vec 2
def K (v w:V):ℝ:=bracket v.1 v.2 w.1 w.2/2
def basis:Fin 4→V:=![(![1,0],0),(0,![1,0]),(![0,1],0),(0,![0,1])]
/-- All six (2,2)-shuffles in coordinate order (t₁,φ₁,t₂,φ₂). -/
def wedge (A B:V→V→ℝ) (e:Fin 4→V):ℝ:=
  A (e 0) (e 1)*B (e 2) (e 3)-A (e 0) (e 2)*B (e 1) (e 3)+A (e 0) (e 3)*B (e 1) (e 2)+
  A (e 1) (e 2)*B (e 0) (e 3)-A (e 1) (e 3)*B (e 0) (e 2)+A (e 2) (e 3)*B (e 0) (e 1)
theorem coordinate (a b:ℝ):wedge (fun v w=>a*K v w) (fun v w=>b*K v w) basis=a*b/2:=by
  norm_num [wedge,basis,K,bracket,Fin.sum_univ_two];ring
def period (a b:ℝ):ℝ:=(2*Real.pi)^2*∫x in Set.Ioo (0:ℝ) 1,∫_y in Set.Ioo (0:ℝ) (1-x),wedge (fun v w=>a*K v w) (fun v w=>b*K v w) basis
theorem square_period (a b:ℝ):period a b=a*b*Real.pi^2:=by
  unfold period;simp_rw [coordinate]
  have cut (x:ℝ) (h:x∈Set.Ioo (0:ℝ) 1): (∫_y:ℝ in Set.Ioo 0 (1-x),a*b/2)=(1-x)*(a*b/2):=flat _ (by linarith [h.2]) _
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo cut,MeasureTheory.integral_mul_const]
  have e:=slice 1 (by norm_num) 1;simp only [pow_one] at e;rw [e];norm_num;ring
def d0Source (q:ℝ):ℝ:=period (q/Real.pi) (q/Real.pi)/2
def f1Source (k:ℕ) (q:ℝ):ℝ:=period (k/Real.pi) (q/Real.pi)
theorem charges (k:ℕ) (q:ℝ):d0Source q=q^2/2 ∧ f1Source k q=k*q:=by
  simp only [d0Source,f1Source,square_period];constructor <;> field_simp [Real.pi_ne_zero] <;> ring
theorem mass_charge {k N:ℕ} [NeZero k] (v:Data k N) (q:ℝ):
    energy v.R v.ls v.gs q=(N:ℝ)/2+d0Source q*(k/2) ∧ f1Source k q=k*q:=by
  rw [shifted,(charges k q).1,(charges k q).2];constructor <;> ring
theorem no_strings {k:ℕ} [NeZero k] {q:ℝ}:f1Source k q=0 ↔ q=0:=by rw [(charges k q).2,mul_eq_zero];simp [show (k:ℝ)≠0 by exact_mod_cast NeZero.ne k]
theorem neutral_anomaly {k N:ℕ} [NeZero k] (v:Data k N):
    admissible (1/2) ∧ energy v.R v.ls v.gs ((-1/2)+1/2)=(N:ℝ)/2 ∧ f1Source k ((-1/2)+1/2)=0:=by
  rw [show (-1/2:ℝ)+1/2=0 by ring,neutral,no_strings];exact ⟨FW_minimal.1.1,rfl,rfl⟩
end AdS4CFT3.D4WZ
#print axioms AdS4CFT3.D4WZ.square_period
#print axioms AdS4CFT3.D4WZ.mass_charge

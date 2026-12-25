import AdS4CFT3.ThermalHairLevelEquilibria
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Smooth two-control charts for the physical Hawking temperature and Robin drive

Both physical observables have apparent divisions at the bifurcation.
The radius parameter is log R / s, not log R; the detuned conical
temperature is (4πT−2)/s.  These extensions are needed before taking
isothermal variations transverse to the fixed-boundary ordered branch.
In this file (s,c) are independent controls and s=a² on real solutions.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qThRadD (x : QControl) : ℝ := x.2/2*dslope Real.log 1 (1-x.1*x.2)
def qThRad (x : QControl) : ℝ := Real.exp (x.1*qThRadD x)
def qThLead (x : QControl) : ℝ := Real.exp ((3/2:ℝ)*(x.1*qThRadD x))

lemma qThRadD_slice (c : ℝ) : qThRadD (0,c)=c/2 := by
  simp [qThRadD,dslope_same,Real.deriv_log]

lemma qThRad_slice (c : ℝ) : qThRad (0,c)=1 := by simp [qThRad]

lemma qThLead_slice (c : ℝ) : qThLead (0,c)=1 := by simp [qThLead]

lemma qThRadD_C1 (b : ℝ) : ContDiffAt ℝ 1 qThRadD (0,b) := by
  have X : ContDiffAt ℝ 1 (fun x : QControl => 1-x.1*x.2) (0,b) :=
    contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd)
  have J : AnalyticAt ℝ (dslope Real.log 1) (1-(0:ℝ)*b) := analyticAt_dslope.mpr (analyticAt_log (by simp))
  exact (contDiffAt_snd.div_const 2).mul (J.contDiffAt.comp (0,b) X)

lemma qThRad_C1 (b : ℝ) : ContDiffAt ℝ 1 qThRad (0,b) := (contDiffAt_fst.mul (qThRadD_C1 b)).exp

lemma qThLead_C1 (b : ℝ) : ContDiffAt ℝ 1 qThLead (0,b) :=
  (contDiffAt_const.mul (contDiffAt_fst.mul (qThRadD_C1 b))).exp

lemma qThRad_log_identity (x : QControl) : -2*(x.1*qThRadD x)=Real.log (1-x.1*x.2) := by
  have H:=sub_smul_dslope Real.log 1 (1-x.1*x.2)
  rw [smul_eq_mul,Real.log_one,sub_zero] at H
  unfold qThRadD; linear_combination H

lemma qThRad_inverse_sq {x : QControl} (P : 0<1-x.1*x.2) : 1/qThRad x^2=1-x.1*x.2 := by
  unfold qThRad
  rw [←Real.exp_natCast_mul,one_div,←Real.exp_neg,←Real.exp_log P,←qThRad_log_identity x]
  congr 1; norm_num <;> ring

lemma qThRad_shape {x : QControl} (P : 0<1-x.1*x.2) : qShapeShift (qThRad x)=x.1*x.2 := by
  rw [qShapeShift,qThRad_inverse_sq P]; ring

lemma qThRad_unique {R : ℝ} {x : QControl} (A : 0<R) (H : qShapeShift R=x.1*x.2) :
    0<1-x.1*x.2 ∧ qThRad x=R := by
  have N : 1/R^2=1-x.1*x.2 := by unfold qShapeShift at H; linarith
  have P : 0<1-x.1*x.2 := N ▸ one_div_pos.mpr (sq_pos_of_pos A)
  have Z : qThRad x^2=R^2 := by
    have J := (qThRad_inverse_sq P).trans N.symm
    simpa only [one_div,inv_inj] using J
  have X : 0<qThRad x := Real.exp_pos _
  exact ⟨P,by nlinarith [sq_nonneg (qThRad x-R),mul_self_inj_of_nonneg X.le A.le]⟩

lemma qThLead_rpow (x : QControl) : (qThRad x)^(3/2:ℝ)=qThLead x := by
  unfold qThRad qThLead
  rw [Real.rpow_def_of_pos (Real.exp_pos _)]
  rw [Real.log_exp]; congr 1; ring

def qThL (g γ b : ℝ) (x : QControl) := qLSection γ (qLevelPair g γ b x)
def qThV (g γ b : ℝ) (x : QControl) := qVSection g γ (qLevelPair g γ b x)

def qThGeo (g γ b : ℝ) (x : QControl) :=
  2*qThRadD x*qExpR (x.1*qThRadD x)+qThRad x*(x.2-2*qThV g γ b x)

def qThK (g γ b : ℝ) (x : QControl) :=
  Real.exp (-(x.1*qThL g γ b x))*qThGeo g γ b x-2*qThL g γ b x*qExpR (-(x.1*qThL g γ b x))

def qThTau (g γ b : ℝ) (x : QControl) := 2+x.1*qThK g γ b x

lemma qThLV_C1 (g γ b : ℝ) :
    ContDiffAt ℝ 1 (qThL g γ b) (0,b) ∧ ContDiffAt ℝ 1 (qThV g γ b) (0,b) := by
  have W : ContDiffAt ℝ 1 (qLevelPair g γ b) (0,b) := contDiffAt_fst.prodMk (qFreeState_C1 g γ b)
  have S := qSection_smooth g γ (qFreeState g γ b (0,b))
  exact ⟨S.1.comp (0,b) W,S.2.1.comp (0,b) W⟩

lemma qThK_C1 (g γ b : ℝ) : ContDiffAt ℝ 1 (qThK g γ b) (0,b) := by
  have LV := qThLV_C1 g γ b
  have X := contDiffAt_fst.mul (qThRadD_C1 b)
  have H := (contDiffAt_fst.mul LV.1).neg
  have G : ContDiffAt ℝ 1 (qThGeo g γ b) (0,b) :=
    ((contDiffAt_const.mul (qThRadD_C1 b)).mul (qExpR_smooth.contDiffAt.comp (0,b) X)).add
      ((qThRad_C1 b).mul (contDiffAt_snd.sub (contDiffAt_const.mul LV.2)))
  exact (H.exp.mul G).sub ((contDiffAt_const.mul LV.1).mul (qExpR_smooth.contDiffAt.comp (0,b) H))

lemma qThK_slice (g γ b c : ℝ) : qThK g γ b (0,c)=2*c+qTemperatureCoeff γ := by
  have S := qCSection_zero g γ (qFreeState g γ b (0,c)); rw [qCSection,qShapeC_zero] at S
  change qThL g γ b (0,c)+qThV g γ b (0,c)=_ at S
  simp only [qThK,qThGeo,qThRadD_slice,qThRad_slice,zero_mul,neg_zero,Real.exp_zero,qExpR_zero,one_mul,mul_one]
  linear_combination -2*S

/-- This is the actual areal cone formula; no temperature equation is
installed as an input to the free-radius chart. -/
lemma qThTau_geometric (g γ b : ℝ) {x : QControl} (P : 0<1-x.1*x.2) :
    qThTau g γ b x=Real.exp (-(x.1*qThL g γ b x))*((3-2*x.1*qThV g γ b x)*qThRad x-1/qThRad x) := by
  let R:=qThRad x; let D:=qThRadD x; let L:=qThL g γ b x; let V:=qThV g γ b x
  have hR : 0<R := Real.exp_pos _
  have rI : 1/R=R*(1-x.1*x.2) := by
    rw [←qThRad_inverse_sq P]; change 1/R=R*(1/R^2); field_simp [hR.ne']
  have h₁ : x.1*D*qExpR (x.1*D)=R-1 := qExpR_exact _
  have h₂ := qExpR_exact (-(x.1*L)); let E:=Real.exp (-(x.1*L))
  change -(x.1*L)*qExpR (-(x.1*L))=E-1 at h₂
  change 2+x.1*(E*(2*D*qExpR (x.1*D)+R*(x.2-2*V))-2*L*qExpR (-(x.1*L)))=E*((3-2*x.1*V)*R-1/R)
  rw [rI]; linear_combination 2*E*h₁+2*h₂

/-- Robin coefficient read from the two independent boundary data:
β=α(κc+s Q). -/
def qThQ (g γ b : ℝ) (x : QControl) := qFreeP g γ b x-qThRadD x

lemma qThQ_C1 (g γ b : ℝ) : ContDiffAt ℝ 1 (qThQ g γ b) (0,b) :=
  (qFreeP_C1_center g γ b).sub (qThRadD_C1 b)

lemma qThQ_slice (g γ b : ℝ) : ∀ᶠ c : ℝ in 𝓝 b, qThQ g γ b (0,c)= -qBareFourth g γ-qShapeFactor*c/2 := by
  filter_upwards [qFreeP_slice g γ b] with c C
  rw [qThQ,C,qThRadD_slice,qShapeFactor]; ring

#print axioms qThTau_geometric
#print axioms qThK_slice
end
end AdS4CFT3.Scalar.Thermal

import AdS4CFT3.ThermalQuotientMetricRemainder

/-! Use the exact, rather than Taylor-truncated, Einstein metric. Its
remaining scalar residual is still rigorously order α⁵ at every exterior
point, for the same BF boundary/horizon scalar profile. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set
open scoped Topology
noncomputable section

def qLapseSlopeDiff (g γ s u:ℝ):ℝ:=2*γ*u*(2*deriv qStatic u*deriv (qThird g γ) u+s*(deriv (qThird g γ) u)^2)
def qMassSlopeDiff (g γ s u:ℝ):ℝ:=
  (deriv (qLapse2 γ) u+s*qLapseSlopeDiff g γ s u)*(qMass2 γ u+s*qMassDiff g γ s u)-γ*qBareDiff g γ s u
lemma qSolved_lapse_d4 (g γ a:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    deriv (qSolvedLapse γ (qTaylorScalar g γ a)) u=a^2*deriv (qLapse2 γ) u+a^4*qLapseSlopeDiff g γ (a^2) u:=by
  rw[(qSolvedLapse_jet (qTaylor_seed g γ a) γ U).deriv,(qLapse_jet γ ⟨U.1,U.2.le⟩).deriv,qSeedNorm,(qTaylor_d g γ a ⟨U.1,U.2.le⟩).deriv]
  unfold qNormSlope qLapseSlopeDiff;ring
lemma qSolved_mass_d4 (g γ a:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    deriv (qSolvedMass g γ (qTaylorScalar g γ a)) u=a^2*deriv (qMass2 γ) u+a^4*qMassSlopeDiff g γ (a^2) u:=by
  have P:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  rw[(qSolvedMass_jet (qTaylor_seed g γ a) g γ U).deriv,exact_mass_fourth_remainder g γ a P,(qMass_jet γ U).deriv,qSeedLoad,qSeedNorm,(qTaylor_d g γ a P).deriv]
  unfold qMassSlopeDiff;rw[(qLapse_jet γ P).deriv];unfold qLapseSlopeDiff qNormSlope qTaylorScalar qMassLoad qBareDiff;ring
lemma qMassSlopeDiff_cont (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun s=>qMassSlopeDiff g γ s u):=by have M:=qMassDiff_cont g γ U;unfold qMassSlopeDiff qLapseSlopeDiff qBareDiff;fun_prop
def qExtraKG (g γ s u:ℝ):ℝ:=
  -(2*qMassDiff g γ s u+2*u*qMassSlopeDiff g γ s u)*(deriv qStatic u+s*deriv (qThird g γ) u)-
  2*u*qMassDiff g γ s u*(deriv (deriv qStatic) u+s*deriv (deriv (qThird g γ)) u)-
  qLapseSlopeDiff g γ s u*qP u*(deriv qStatic u+s*deriv (qThird g γ) u)+
  s*2*u*((deriv (qLapse2 γ) u+s*qLapseSlopeDiff g γ s u)*qMassDiff g γ s u+qLapseSlopeDiff g γ s u*qMass2 γ u)*(deriv qStatic u+s*deriv (qThird g γ) u)
lemma qExtraKG_cont (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun s=>qExtraKG g γ s u):=by have M:=qMassDiff_cont g γ U;have D:=qMassSlopeDiff_cont g γ U;unfold qExtraKG qLapseSlopeDiff;fun_prop
lemma exact_scalar_shift (g γ a:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let v:=qTaylorScalar g γ a
    qMetricKG g (qSolvedMass g γ v) (qSolvedLapse γ v) v u-qMetricKG g (qTaylorMass γ a) (qTaylorLapse γ a) v u=
    a^5*qExtraKG g γ (a^2) u:=by
  dsimp only;have P:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩;have V:=qTaylor_seed g γ a;have D:=(qTaylor_dd g γ a U).differentiableAt
  rw[qMetricKG_eval g U.1 (qSolvedMass_jet V g γ U).differentiableAt (qSolvedLapse_jet V γ U).differentiableAt D,qMetricKG_eval g U.1 (qTaylor_mass_d γ a U).differentiableAt (qTaylor_lapse_d γ a P).differentiableAt D]
  rw[exact_mass_fourth_remainder g γ a P,qSolved_mass_d4 g γ a U,qSolved_lapse_d4 g γ a U,(qTaylor_mass_d γ a U).deriv,(qTaylor_lapse_d γ a P).deriv,(qTaylor_d g γ a P).deriv,(qTaylor_dd g γ a U).deriv]
  unfold qTaylorMass qExtraKG;ring
/-- Both independent Einstein equations vanish exactly, and the true
metric scalar equation is fifth order with a continuous coefficient at
zero. This does not assert a nonperturbative solution of scalar KG. -/
theorem exact_constrained_cubic_solution (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    ∃E:ℝ→ℝ,Continuous E ∧ ∀a:ℝ,
    let v:=qTaylorScalar g γ a
    let m:=qSolvedMass g γ v
    let χ:=qSolvedLapse γ v
    χ 0=0 ∧ m 1=0 ∧ qMassConstraint g γ m v u=0 ∧ qLapseConstraint γ χ v u=0 ∧
    qMetricKG g m χ v u=a^5*E a:=by
  obtain ⟨b₅,b₇,b₉,B⟩:=coupled_scalar_residual g γ U
  refine ⟨fun a=>b₅+a^2*(b₇+a^2*b₉)+qExtraKG g γ (a^2) u,?_,?_⟩
  · have C:=(qExtraKG_cont g γ ⟨U.1,U.2.le⟩).comp (continuous_id.pow 2);fun_prop
  · intro a;obtain ⟨C,M,I⟩:=exact_metric_for_matched_scalar g γ a;refine ⟨C,M,(I u U).1,(I u U).2,?_⟩
    have S:=exact_scalar_shift g γ a U;dsimp only at S ⊢;linear_combination S+B a
#print axioms exact_constrained_cubic_solution
end
end AdS4CFT3.Scalar.Thermal

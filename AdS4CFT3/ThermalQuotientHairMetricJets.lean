import AdS4CFT3.ThermalQuotientHairExteriorData
/-! All second derivatives of the metric coefficients are genuine
derivatives on the same exterior. They follow by differentiating the
exact first-order equations, not by freely assigning second jets. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set
open scoped Topology
noncomputable section

def qAF (M:ℝ→ℝ)(r:ℝ):ℝ:=qBlack r (M r)
def qAFP (g γ:ℝ)(M φ:ℝ→ℝ)(r:ℝ):ℝ:=qBlackD r (M r) (qMassPrime g γ M φ r)
def qAMPP (g γ:ℝ)(M φ:ℝ→ℝ)(r:ℝ):ℝ:=qEAdd r (qAF M r) (qAFP g γ M φ r) (deriv φ r) (deriv (deriv φ) r) (qPotential g (φ r)) (qPotentialD g (φ r)) γ
def qAFB (g γ:ℝ)(M φ:ℝ→ℝ)(r:ℝ):ℝ:=qBlackDD r (M r) (qMassPrime g γ M φ r) (qAMPP g γ M φ r)
def qACB (γ:ℝ)(φ:ℝ→ℝ)(r:ℝ):ℝ:=qEChidd r (deriv φ r) (deriv (deriv φ) r) γ
def qAT (M χ:ℝ→ℝ)(r:ℝ):ℝ:=Real.exp (-2*χ r)*qAF M r
def qATP (g γ:ℝ)(M χ φ:ℝ→ℝ)(r:ℝ):ℝ:=Real.exp (-2*χ r)*(qAFP g γ M φ r-2*qAF M r*qChiPrime γ φ r)
def qATB (g γ:ℝ)(M χ φ:ℝ→ℝ)(r:ℝ):ℝ:=qTimeDD (Real.exp (-2*χ r)) (qAF M r) (qAFP g γ M φ r) (qAFB g γ M φ r) (qChiPrime γ φ r) (qACB γ φ r)
variable {g γ R:ℝ}{M χ φ:ℝ→ℝ}(A:QArealExterior g γ R M χ φ){r:ℝ}(B:R<r)
include A B
lemma qMetricF_jet:HasDerivAt (qAF M) (qAFP g γ M φ r) r:=qBlack_jet (A.radius.trans B).ne' (A.mass r B)
lemma qMetricM_second:HasDerivAt (qMassPrime g γ M φ) (qAMPP g γ M φ r) r:=by
  have P:=A.scalar r B;have Z:=A.scalar₂ r B
  apply ((((hasDerivAt_id' r).fun_pow 2).const_mul γ).fun_mul ((((qMetricF_jet A B).fun_mul (Z.hasDerivAt.fun_pow 2)).div_const 2).fun_add ((qPotential_jet g _).comp r P.hasDerivAt))).congr_deriv
  unfold qAMPP qEAdd;dsimp;ring
lemma qMetricC_second:HasDerivAt (qChiPrime γ φ) (qACB γ φ r) r:=by
  apply (((hasDerivAt_id' r).const_mul (-γ)).fun_mul ((A.scalar₂ r B).hasDerivAt.fun_pow 2)).congr_deriv;unfold qACB qEChidd;dsimp;ring
lemma qMetricF_second:HasDerivAt (qAFP g γ M φ) (qAFB g γ M φ r) r:=by
  have P: r≠0:=(A.radius.trans B).ne';have M1:=A.mass r B;have M2:=qMetricM_second A B
  apply ((((hasDerivAt_id' r).const_mul 2).fun_sub ((M2.const_mul 2).fun_div (hasDerivAt_id' r) P)).fun_add ((M1.const_mul 2).fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 P))).congr_deriv
  unfold qAFB qBlackDD;dsimp;field_simp[P] <;> ring
lemma qMetricT_jet:HasDerivAt (qAT M χ) (qATP g γ M χ φ r) r:=qBlack_time_jet (qMetricF_jet A B) (A.lapse r B)
lemma qMetricT_second:HasDerivAt (qATP g γ M χ φ) (qATB g γ M χ φ r) r:=by
  have E:=((A.lapse r B).const_mul (-2)).exp
  have D:=(qMetricF_second A B).fun_sub (((qMetricF_jet A B).const_mul 2).fun_mul (qMetricC_second A B))
  apply (E.fun_mul D).congr_deriv;unfold qATB qTimeDD;try dsimp
  ring
omit A B
def qAInv (M:ℝ→ℝ)(r:ℝ):ℝ:=1/qAF M r
def qAInvP (g γ:ℝ)(M φ:ℝ→ℝ)(r:ℝ):ℝ:= -(qAFP g γ M φ r)/qAF M r^2
def qAInvB (g γ:ℝ)(M φ:ℝ→ℝ)(r:ℝ):ℝ:=2*qAFP g γ M φ r^2/qAF M r^3-qAFB g γ M φ r/qAF M r^2
include A B
lemma qMetricInv_jet:HasDerivAt (qAInv M) (qAInvP g γ M φ r) r:=by
  have P:qAF M r≠0:=(A.black r B).ne'
  apply ((hasDerivAt_const r 1).fun_div (qMetricF_jet A B) P).congr_deriv;unfold qAInvP;simp
lemma qMetricInv_second:HasDerivAt (qAInvP g γ M φ) (qAInvB g γ M φ r) r:=by
  have P:qAF M r≠0:=(A.black r B).ne'
  apply ((qMetricF_second A B).neg.fun_div ((qMetricF_jet A B).fun_pow 2) (pow_ne_zero 2 P)).congr_deriv;unfold qAInvB;simp only[Pi.neg_apply];field_simp[P] <;> ring
#print axioms qMetricT_second
end
end AdS4CFT3.Scalar.Thermal

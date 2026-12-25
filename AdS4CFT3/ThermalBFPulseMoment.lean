import AdS4CFT3.ThermalBFPulse
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Boundary-history spectroscopy at the saturated BF mass. One QNM
tower consists of ordinary polynomial moments after the compactifying
coordinate y=exp(-2u). Polynomial approximation is on a compact interval
and loses no late part of the original half-infinite time history. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def bfAgeCoord (u:ℝ):ℝ:=Real.exp (-(2*u))
def bfAgeBase (k:ℝ)(F:ℝ→ℂ)(u:ℝ):ℂ:=Complex.exp (bfRate 0 k*(u:ℂ))*F u
lemma bfAge_mem {u:ℝ}(U:0≤u):bfAgeCoord u∈Icc (0:ℝ) 1:=⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
lemma bfAgeMode_eq (n:ℕ)(k:ℝ)(F:ℝ→ℂ)(u:ℝ):bfAgeCoord u^n • bfAgeBase k F u=Complex.exp (bfRate n k*(u:ℂ))*F u:=by
  rw[bfAgeBase,bfRate_power 0,bfRate_power n,Complex.real_smul,bfAgeCoord,Complex.ofReal_pow];simp [mul_assoc]
lemma bfAgeBase_int {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(k:ℝ):IntegrableOn (bfAgeBase k F) (Ici 0):=bf_history_pair_int H 0 k
lemma bfMoment_poly {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0)){k:ℝ}(Z:∀n,bfHistoryMode n k F=0)(p:Polynomial ℝ):
    IntegrableOn (fun u:ℝ=>p.eval (bfAgeCoord u) • bfAgeBase k F u) (Ici 0) ∧
    (∫u in Ici (0:ℝ),p.eval (bfAgeCoord u) • bfAgeBase k F u)=0:=by
  let term:=fun n:ℕ=>fun u:ℝ=>Complex.exp (bfRate n k*(u:ℂ))*F u
  have E(u:ℝ):p.eval (bfAgeCoord u) • bfAgeBase k F u=∑n∈p.support,p.coeff n • term n u:=by
    rw[Polynomial.eval_eq_sum,Polynomial.sum,Finset.sum_smul];apply Finset.sum_congr rfl;intro n _;rw[mul_smul,bfAgeMode_eq]
  have A(n:ℕ):IntegrableOn (fun u=>p.coeff n • term n u) (Ici (0:ℝ)):=(bf_history_pair_int H n k).smul (p.coeff n)
  simp_rw[E];refine ⟨integrable_finsetSum _ (fun i _=>A i),?_⟩;rw[integral_finsetSum _ (fun i _=>A i)]
  apply Finset.sum_eq_zero;intro i _;rw[integral_smul];change p.coeff i • bfHistoryMode i k F=0;rw[Z,smul_zero]
lemma bfAge_test_approx {g:ℝ→ℝ}(G:Continuous g)(K:HasCompactSupport g){ε:ℝ}(E:0<ε):
    ∃p:Polynomial ℝ,∀u:ℝ,0≤u→|p.eval (bfAgeCoord u)-g u|<ε:=by
  have C:g=ᶠ[atTop] 0:=(hasCompactSupport_iff_eventuallyEq.mp K).filter_mono (by simpa [coclosedCompact_eq_cocompact] using (atTop_le_cocompact:atTop≤cocompact ℝ))
  obtain ⟨r,R⟩:=eventually_atTop.mp C
  let Y:=Real.exp (-(2*r))
  let h:=fun y:ℝ=>g (-Real.log (max Y y)/2)
  have YP:0<Y:=Real.exp_pos _
  have C':Continuous h:=by unfold h;apply G.comp;apply Continuous.div_const;apply Continuous.neg;apply Continuous.log (continuous_const.max continuous_id);intro x;exact (YP.trans_le (le_max_left _ _)).ne'
  obtain ⟨p,P⟩:=exists_polynomial_near_of_continuousOn 0 1 h C'.continuousOn ε E
  refine ⟨p,fun u U=>?_⟩
  have H:h (bfAgeCoord u)=g u:=by
    by_cases V:u≤r
    · unfold h;rw[max_eq_right (show Y≤bfAgeCoord u from Real.exp_le_exp.mpr (by linarith)),bfAgeCoord,Real.log_exp];congr 1;ring
    · unfold h;rw[max_eq_left (show bfAgeCoord u≤Y from Real.exp_le_exp.mpr (by linarith [lt_of_not_ge V]))];unfold Y;rw[Real.log_exp,show -(-(2*r))/2=r by ring,R r (le_refl _),R u (le_of_lt (lt_of_not_ge V))];rfl
  simpa only[H] using P (bfAgeCoord u) (bfAge_mem U)
#print axioms bfMoment_poly
end
end AdS4CFT3.Scalar.Thermal

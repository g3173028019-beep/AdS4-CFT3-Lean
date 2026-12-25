import AdS4CFT3.TwistedVacuumPositionPairs
import AdS4CFT3.TwistedVacuumExpCloud
import AdS4CFT3.TwistedVectorSparseLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Exact Laplace-layer representation of microscopic distance tests
Finite sums are integrated before any rank limit. Positive exponential
crowd control supplies an integrable bound uniform in rank. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Set Real MeasureTheory
open scoped Topology
def dampLayer (a s t:ℝ):ℝ:=a*exp (-a*t)*(if s≤t then 1 else 0)
def clippedLap {N:ℕ}(w:Point N)(f:ℝ→ℝ)(a d:ℝ):ℝ:=positionForm w (fun s=>exp (-a*max d s)) f
theorem layer_atom {a:ℝ}(ap:0<a)(d s:ℝ):
    IntegrableOn (dampLayer a s) (Ioi d) ∧ (∫t in Ioi d,dampLayer a s t)=exp (-a*max d s):=by
  have e:dampLayer a s=(Ici s).indicator (fun t=>a*exp (-a*t)):=by funext t;by_cases h:s≤t <;>simp [dampLayer,Set.indicator,h]
  rw [e]
  refine ⟨((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) d).const_mul a).indicator measurableSet_Ici,?_⟩
  rw [setIntegral_indicator measurableSet_Ici]
  have E(t:ℝ):(∫x in Ioi t,a*exp (-a*x))=exp (-a*t):=by rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ap)];field_simp [ap.ne'] <;>ring
  by_cases h:s≤d
  · have eq:Ioi d∩Ici s=Ioi d:=by ext x;exact ⟨fun h=>h.1,fun hx=>⟨hx,h.trans hx.le⟩⟩
    rw [eq,max_eq_left h];exact E d
  · have eq:Ioi d∩Ici s=Ici s:=by ext x;exact ⟨fun h=>h.2,fun hx=>⟨(lt_of_not_ge h).trans_le hx,hx⟩⟩
    rw [eq,max_eq_right (le_of_not_ge h),integral_Ici_eq_integral_Ioi];exact E s
theorem finite_layer {N:ℕ}(w:Point N)(f:ℝ→ℝ){a:ℝ}(ap:0<a)(d:ℝ):
    IntegrableOn (fun t=>a*exp (-a*t)*neighborCount w f t) (Ioi d) ∧
    (∫t in Ioi d,a*exp (-a*t)*neighborCount w f t)=clippedLap w f a d:=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|;let x:=radialX w
  let F:=fun t:ℝ=>∑i,∑j,f (x i)*dampLayer a (s i j) t
  have Fi(i j:Fin N):IntegrableOn (fun t=>f (x i)*dampLayer a (s i j) t) (Ioi d):=((layer_atom ap d _).1).const_mul _
  have eq:(fun t=>a*exp (-a*t)*neighborCount w f t)=fun t=>F t/scaleV N:=by
    funext t;change a*exp (-a*t)*((∑i,∑j,f (x i)*(if s i j≤t then 1 else 0))/scaleV N)=_
    rw [←mul_div_assoc];congr 1;unfold F dampLayer;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intros;ring
  rw [eq];refine ⟨(integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Fi i j))).div_const (scaleV N),?_⟩
  unfold F;rw [integral_div,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Fi i j))]
  simp_rw [integral_finsetSum _ (fun j _=>Fi _ j),integral_const_mul,(layer_atom ap d _).2];rfl
theorem neighbor_exp_dom {N:ℕ}{w:Point N}(S:State 1 w)(np:0<N)(f:ℝ→ℝ)(fb:∀x,f x∈Set.Icc 0 1){a:ℝ}(ap:0<a)(t:ℝ):
    0≤neighborCount w f t ∧ neighborCount w f t≤exp (a*t)*cloudBound a:=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|
  have p(i j:Fin N):0≤f (radialX w i)*(if s i j≤t then (1:ℝ) else 0) ∧
      f (radialX w i)*(if s i j≤t then (1:ℝ) else 0)≤exp (a*t)*exp (-a*(s i j)):=by
    split_ifs with h
    · rw [mul_one,←exp_add];exact ⟨(fb _).1,(fb _).2.trans (one_le_exp (by nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr h)]))⟩
    · rw [mul_zero];exact ⟨le_rfl,(mul_pos (exp_pos _) (exp_pos _)).le⟩
  refine ⟨div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>(p i j).1) (by positivity),?_⟩
  have h:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>(p i j).2))
  simp only [←mul_sum] at h
  have H:=div_le_div_of_nonneg_right h (show 0≤scaleV N by unfold scaleV;positivity)
  rw [mul_div_assoc] at H
  have eq:neighborCount w f t=(∑i,f (radialX w i)*(∑j,if s i j≤t then (1:ℝ) else 0))/scaleV N:=by
    change (∑i,∑j,f (radialX w i)*(if s i j≤t then (1:ℝ) else 0))/scaleV N=_;simp_rw [Finset.mul_sum]
  rw [eq];exact H.trans (mul_le_mul_of_nonneg_left (actual_exp_bound S np ap) (exp_pos _).le)
theorem exponential_linear_moment {a d:ℝ}(ap:0<a)(d0:0≤d):
    (∫t in Ioi d,a*exp (-a*t)*t)=(d+1/a)*exp (-a*d):=by
  let G:=fun x:ℝ=> -(x+1/a)*exp (-a*x)
  have der(t:ℝ):HasDerivAt G (a*exp (-a*t)*t) t:=by
    have v:HasDerivAt G ((-1)*exp (-a*t)+(-(t+1/a))*(exp (-a*t)*(-a*1))) t:=(((hasDerivAt_id' t).add_const (1/a)).neg).mul (((hasDerivAt_id' t).const_mul (-a)).exp)
    convert v using 1;field_simp [ap.ne'] <;>ring
  have exp0:Tendsto (fun x:ℝ=>exp (-a*x)) atTop (𝓝 0):=tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ap))
  have x0:Tendsto (fun x:ℝ=>x*exp (-a*x)) atTop (𝓝 0):=by simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) a ap
  have g0:Tendsto G atTop (𝓝 0):=by simpa [G,neg_add,add_mul] using (x0.add (exp0.const_mul (1/a))).neg
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=d) (fun x _=>der x) (fun x hx=>mul_nonneg (mul_pos ap (exp_pos _)).le (d0.trans hx.le)) g0
  change (∫t in Ioi d,a*exp (-a*t)*t)=0-(-(d+1/a)*exp (-a*d)) at H;linarith only [H]
#print axioms finite_layer
#print axioms exponential_linear_moment
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy


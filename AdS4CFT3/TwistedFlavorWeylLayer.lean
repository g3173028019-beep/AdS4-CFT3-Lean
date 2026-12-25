import AdS4CFT3.TwistedFlavorWeylPointwise
import AdS4CFT3.TwistedFlavorMesoscopicCensus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# A finite layer-cake bound for the true microscopic Weyl cost

The interval beginning at a>0 is resolved by the counting function at
all intermediate radii, not by bounding every pair by the worst logarithm.
Thus a linear crowd census loses only δ log(1/δ); the arbitrarily short
core is paid separately with the rank-dependent true chord cap.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def atRadius (s t:ℝ) : ℝ := if s≤t then 1 else 0
def logLayer (s t:ℝ) : ℝ := if s≤t then t⁻¹ else 0

theorem logLayer_int (s:ℝ) {a b:ℝ} (ap:0<a) (ab:a≤b) :
    IntervalIntegrable (logLayer s) volume a b := by
  have nz (t:ℝ) (ht:t∈uIcc a b) : t≠0 := by
    rw [uIcc_of_le ab] at ht;exact (ap.trans_le ht.1).ne'
  have ci : ContinuousOn (fun t:ℝ=>t⁻¹) (uIcc a b) := continuousOn_id.inv₀ nz
  have I := ci.intervalIntegrable (μ:=volume)
  rw [intervalIntegrable_iff] at I ⊢
  change Integrable ((Ici s).indicator (fun t:ℝ=>t⁻¹)) (volume.restrict _)
  exact I.indicator measurableSet_Ici

theorem logLayer_nonneg (s:ℝ) {a b:ℝ} (ap:0<a) (ab:a≤b) :
    0≤∫t in a..b,logLayer s t := by
  apply intervalIntegral.integral_nonneg ab; intro t ht
  unfold logLayer;split_ifs <;>simp_all [inv_nonneg.mpr (ap.le.trans ht.1)]

theorem resolved_log_layer {a s b:ℝ} (ap:0<a) (as':a≤s) (sb:s≤b) :
    (∫t in a..b,logLayer s t)=log b-log s := by
  have sp:=ap.trans_le as'
  have zero : (∫t in a..s,logLayer s t)=0 := by
    calc _=∫t in a..s,(0:ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le as'; intro t ht
          simp [logLayer,not_le.mpr ht.2]
         _=_ := by simp
  have right : (∫t in s..b,logLayer s t)=∫t in s..b,t⁻¹ := by
    apply intervalIntegral.integral_congr_Ioo_of_le sb;intro t ht;simp [logLayer,ht.1.le]
  rw [←intervalIntegral.integral_add_adjacent_intervals (logLayer_int s ap as') (logLayer_int s sp sb),
    zero,zero_add,right,integral_inv,Real.log_div (sp.trans_le sb).ne' sp.ne']
  rw [uIcc_of_le sb];intro ht;linarith only [ht.1,sp]

theorem finite_log_layer {a b s F L c:ℝ} (ap:0<a) (ab:a≤b)
    (l0:0≤L) (c0:0≤c-log b) (cap:s≤a→F≤L) (rad:s≤b→F≤c-log s) :
    (if s≤b then F else 0)≤L*atRadius s a+(c-log b)*atRadius s b+(∫t in a..b,logLayer s t) := by
  have n:=logLayer_nonneg s ap ab
  by_cases sb:s≤b
  · rw [if_pos sb];by_cases sa:s≤a
    · simp [atRadius,sa,sb];linarith only [cap sa,c0,n]
    · rw [resolved_log_layer ap (le_of_not_ge sa) sb]
      simp [atRadius,sa,sb];linarith only [rad sb]
  · have sa:¬s≤a:=fun z=>sb (z.trans ab)
    simpa [atRadius,sa,sb] using n

private theorem scale_count {N:ℕ} (w:Point N) (t:ℝ) (hn:0<N) :
    (∑i,∑j,atRadius |rpart w j-rpart w i| t) = crowdMass w t*sizeScale N := by
  have dp:=scale_pos hn
  unfold crowdMass atRadius
  rw [show (N:ℝ)*sqrt N=sizeScale N by rfl,div_mul_cancel₀ _ dp.ne']
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [abs_sub_comm]

private theorem finite_layer_sum {N:ℕ} (w:Point N) (hn:0<N) {a b:ℝ}
    (ap:0<a) (ab:a≤b) :
    (∑i,∑j,(∫t in a..b,logLayer |rpart w j-rpart w i| t))=
      ∫t in a..b,crowdMass w t*sizeScale N*t⁻¹ := by
  let s:=fun i j:Fin N=>|rpart w j-rpart w i|
  have row (i:Fin N) : IntervalIntegrable (fun t=>∑j,logLayer (s i j) t) volume a b :=
    by simp_rw [←Finset.sum_apply];exact IntervalIntegrable.sum univ (fun j _=>logLayer_int (s i j) ap ab)
  have e:(∫t in a..b,∑i,∑j,logLayer (s i j) t)=∑i,∑j,(∫t in a..b,logLayer (s i j) t) := by
    rw [intervalIntegral.integral_finsetSum (fun i _=>row i)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _=>logLayer_int (s _ j) ap ab)]
  rw [←e]
  apply intervalIntegral.integral_congr;intro t ht
  change (∑i,∑j,logLayer (s i j) t)=crowdMass w t*sizeScale N*t⁻¹
  rw [←scale_count w t hn,sum_mul];simp_rw [sum_mul]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  dsimp [s,logLayer,atRadius];split <;>simp

theorem finite_weyl_window {N k:ℕ} {p:Region} {η a b L B:ℝ} {w:Point N}
    (hk:0<k) (hn:0<N) (S:State p (levelTime k hk) η w)
    (ap:0<a) (ab:a≤b) (b1:b≤1) (l0:0≤L) (b0:0≤B)
    (cap:∀i j,i≠j→|rpart w j-rpart w i|≤a→weylChordCost w i j≤L)
    (count:∀t∈Icc a b,crowdMass w t≤B*t) :
    nearMass w b (weylChordCost w) ≤ L*(B*a)+(log 2+1-log b)*(B*b)+B*(b-a) := by
  let s:=fun i j:Fin N=>|rpart w j-rpart w i|
  let c:=log 2+1-log b
  let G:=fun i j:Fin N=> L*atRadius (s i j) a+c*atRadius (s i j) b+∫t in a..b,logLayer (s i j) t
  have c0:0≤c:=by have lb:=Real.log_nonpos (ap.le.trans ab) b1;have lg:=Real.log_nonneg (by norm_num:1≤(2:ℝ));dsimp [c];linarith
  have at0(x y:ℝ):0≤atRadius x y:=by unfold atRadius;split <;>norm_num
  have pos(i j:Fin N):0≤G i j:=add_nonneg (add_nonneg (mul_nonneg l0 (at0 ..)) (mul_nonneg c0 (at0 ..))) (logLayer_nonneg _ ap ab)
  have pair (i j:Fin N) (ij:i≠j) : (if s i j≤b then weylChordCost w i j else 0)≤G i j := by
    have sp:0<s i j:=abs_pos.mpr (sub_ne_zero.mpr ((strict_order hk S).injective.ne ij.symm))
    exact finite_log_layer ap ab l0 c0 (cap i j ij) (fun sb=>weyl_radial_majorant w sp (sb.trans b1))
  have q:=sum_le_sum (s:=univ) (fun i _=>(sum_le_sum (s:=univ.erase i)
    (fun j hj=>pair i j (ne_of_mem_erase hj).symm)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>pos i j)))
  have isum : IntervalIntegrable (fun t=>crowdMass w t*sizeScale N*t⁻¹) volume a b := by
    have pp:=IntervalIntegrable.sum univ (fun (i:Fin N) _=>
      IntervalIntegrable.sum univ (fun (j:Fin N) _=>logLayer_int (s i j) ap ab))
    have eq:(fun t=>∑i,∑j,logLayer (s i j) t)=(fun t=>crowdMass w t*sizeScale N*t⁻¹) := by
      funext t
      rw [←scale_count w t hn,sum_mul];simp_rw [sum_mul]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      dsimp [s,logLayer,atRadius];split <;>simp
    rw [←eq];simp_rw [←Finset.sum_apply];exact pp
  have z0:0<sizeScale N:=scale_pos hn
  have integral := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) ab isum
    (intervalIntegrable_const (b:=b) (a:=a) (c:=B*sizeScale N)) (fun t ht=>by
      have tp:=ap.trans ht.1
      have z:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (count t ⟨ht.1.le,ht.2.le⟩) z0.le) (inv_nonneg.mpr tp.le)
      simpa only [mul_right_comm _ (sizeScale N) t⁻¹,mul_assoc, mul_inv_cancel₀ tp.ne',mul_one,one_mul] using z)
  rw [intervalIntegral.integral_const] at integral
  simp only [smul_eq_mul] at integral
  dsimp only [G] at q
  simp only [sum_add_distrib,←mul_sum] at q
  dsimp only [s] at q
  rw [scale_count w a hn,scale_count w b hn,finite_layer_sum w hn ap ab] at q
  have left:=mul_le_mul_of_nonneg_left (count a ⟨le_rfl,ab⟩) l0
  have right:=mul_le_mul_of_nonneg_left (count b ⟨ab,le_rfl⟩) c0
  unfold nearMass;rw [div_le_iff₀ z0]
  change _≤(L*(B*a)+c*(B*b)+B*(b-a))*sizeScale N
  nlinarith only [q,integral,mul_le_mul_of_nonneg_right left z0.le,mul_le_mul_of_nonneg_right right z0.le]
#print axioms finite_weyl_window
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

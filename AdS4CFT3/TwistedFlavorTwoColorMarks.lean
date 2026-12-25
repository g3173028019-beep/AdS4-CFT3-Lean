import AdS4CFT3.TwistedFlavorThinGram
import AdS4CFT3.TwistedFlavorSharpNeighborLaw
/-! # The actual voltage marks on microscopic pairs, including thick tails
One-body voltage convergence in measure alone does not justify inserting
two marks in a microscopic observable. Here it is lifted using the genuine
pair no-concentration theorem, and the O(1/√N) macroscopic separation
of points in a bounded microscopic shell.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def gaugeBad {N:ℕ} (D:Charges) (k η e:ℝ) (w:Point N) :=
  let R:=chartRadius D k
  outsideSet w R ∪ offProfile D k η (-R) R e w

theorem true_angular_pair_outliers {k:ℕ} (hk:0<k) {p:Region} {η R e:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (rp:0<R) (ep:0<e)
    (w:∀N,Point N) (S:∀N,State p (levelTime k hk) η (w N)) :
    Tendsto (fun N=>thinGram (w N) R (gaugeBad (sortedD p η) k η e (w N))) atTop (𝓝 0) := by
  let D:=sortedD p η;let C:=chartRadius D k
  apply negligible_pair_outliers hk ha hb h rp w S
  have zz:=true_voltage_in_measure hk h w S (a:= -C) (b:=C) (by linarith only [chart_pos D k]) ep
  have out:=outside_vanish hk h w S
  have hi:=out.add zz
  simp only [add_zero] at hi
  apply squeeze_zero' _ _ hi
  · exact Filter.Eventually.of_forall (fun _=>by positivity)
  · filter_upwards with N
    have add:((gaugeBad D k η e (w N)).card:ℝ)≤((outsideSet (w N) C).card:ℝ)+
        ((offProfile D k η (-C) C e (w N)).card:ℝ):=by
          exact_mod_cast (Finset.card_union_le (outsideSet (w N) C) (offProfile D k η (-C) C e (w N)))
    simpa only [add_div] using div_le_div_of_nonneg_right add (Nat.cast_nonneg N)

theorem good_mark {N:ℕ} {D:Charges} {k η e:ℝ} {w:Point N} {i:Fin N}
    (g:i∉gaugeBad D k η e w) :
    position w i∈Set.Icc (-chartRadius D k) (chartRadius D k) ∧
      |voltage η w i-phaseLevel D k (position w i)|<e := by
  let W:=chartRadius D k
  have out:i∉outsideSet w W:=fun hi=>g (mem_union_left _ hi)
  have bad:i∉offProfile D k η (-W) W e w:=fun hi=>g (mem_union_right _ hi)
  have loc:position w i∈Set.Icc (-W) W:=by by_contra no;exact out (mem_filter.mpr ⟨mem_univ _,no⟩)
  refine ⟨loc,?_⟩
  by_contra! fail;exact bad (mem_filter.mpr ⟨mem_univ _,loc,fail⟩)

def diskDist {N:ℕ} (w:Point N) (i j:Fin N) := |rpart w i-rpart w j|
def windowBox (D:Charges) (u v:ℝ) :=
  (Set.Icc (-D.c) D.a ×ˢ Set.Icc (-D.c) D.a) ×ˢ Set.Icc u v

theorem window_compact (D:Charges) (u v:ℝ) : IsCompact (windowBox D u v) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

def frozenBand {N:ℕ} (D:Charges) (k u v:ℝ) (w:Point N) (F:(ℝ×ℝ)×ℝ→ℝ) :=
  (∑i,∑j,if u<diskDist w i j ∧ diskDist w i j≤v then
    F ((phaseLevel D k (position w i),phaseLevel D k (position w i)),diskDist w i j) else 0)/sizeScale N

def markedBand {N:ℕ} (η u v:ℝ) (w:Point N) (F:(ℝ×ℝ)×ℝ→ℝ) :=
  (∑i,∑j,if u<diskDist w i j ∧ diskDist w i j≤v then
    F ((voltage η w i,voltage η w j),diskDist w i j) else 0)/sizeScale N

theorem positive_window_probe {t R:ℝ} (tp:0≤t) (tR:t≤R) :
    (1:ℝ)≤2*probe (R+1) t := by
  rw [probe_eval (by linarith) tp,max_eq_left (by linarith : 0≤R+1-t)]
  have a:1≤R+1-t:=by linarith
  nlinarith only [sq_le_sq₀ (by norm_num : 0≤(1:ℝ)) (show 0≤R+1-t by linarith) |>.mpr a]

def lineBandError {N:ℕ} (D:Charges) (k η u v:ℝ) (w:Point N) (F:(ℝ×ℝ)×ℝ→ℝ) :=
  ∑i,∑j,if u<diskDist w i j ∧ diskDist w i j≤v then
    |F ((voltage η w i,voltage η w j),diskDist w i j)-
      F ((phaseLevel D k (position w i),phaseLevel D k (position w i)),diskDist w i j)|/sizeScale N else 0

theorem mark_difference_by_rows {N:ℕ} (D:Charges) (k η u v:ℝ) (w:Point N) (F:(ℝ×ℝ)×ℝ→ℝ) :
    |markedBand η u v w F-frozenBand D k u v w F|≤lineBandError D k η u v w F := by
  unfold markedBand frozenBand;rw [←sub_div,abs_div,abs_of_nonneg (show 0≤sizeScale N by unfold sizeScale;positivity)]
  rw [←sum_sub_distrib];simp_rw [←sum_sub_distrib]
  apply (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) (fun i _=>abs_sum_le_sum_abs _ _))) (show 0≤sizeScale N by unfold sizeScale;positivity)).trans_eq
  unfold lineBandError;rw [sum_div];apply sum_congr rfl;intro i _
  rw [sum_div];apply sum_congr rfl;intro j _
  split_ifs <;>simp

theorem frozen_mark_error_bound {N k:ℕ} (hk:0<k) (hn:0<N) {p:Region} {η u v:ℝ} (up:0<u) (uv:u≤v)
    {w:Point N} (S:State p (levelTime k hk) η w) (F:(ℝ×ℝ)×ℝ→ℝ) (bad:Finset (Fin N))
    {B e:ℝ} (bp:0≤B) (ep:0≤e)
    (global:∀i j,u<diskDist w i j → diskDist w i j≤v →
      |F ((voltage η w i,voltage η w j),diskDist w i j)-F ((phaseLevel (sortedD p η) k (position w i),phaseLevel (sortedD p η) k (position w i)),diskDist w i j)|≤B)
    (local':∀i j,i∉bad → j∉bad → u<diskDist w i j → diskDist w i j≤v →
      |F ((voltage η w i,voltage η w j),diskDist w i j)-F ((phaseLevel (sortedD p η) k (position w i),phaseLevel (sortedD p η) k (position w i)),diskDist w i j)|≤e) :
    |markedBand η u v w F-frozenBand (sortedD p η) k u v w F|≤
      (2*e)*fullGram w (v+1)+(2*B)*thinGram w (v+1) bad := by
  apply (mark_difference_by_rows _ _ _ _ _ _ _).trans
  let D:=sortedD p η;let K:=gramPair w (v+1)
  have rp:0<v+1:=by linarith
  have non(i j:Fin N):0≤K i j:=gramPair_nn _ rp.le _ _
  let Δ:=fun i j:Fin N=>|F ((voltage η w i,voltage η w j),diskDist w i j)-
    F ((phaseLevel D k (position w i),phaseLevel D k (position w i)),diskDist w i j)|
  have point(i j:Fin N):(if u<diskDist w i j ∧ diskDist w i j≤v then Δ i j/sizeScale N else 0)≤
      2*e*K i j+2*B*(if i∈bad ∨ j∈bad then K i j else 0):=by
    have nn:=non i j
    by_cases active:u<diskDist w i j ∧ diskDist w i j≤v
    · rw [ite_eq_left active]
      have z:=positive_window_probe (abs_nonneg (rpart w i-rpart w j)) active.2
      have scale:=div_le_div_of_nonneg_right z (scale_pos hn).le
      rw [mul_div_assoc] at scale
      change 1/sizeScale N≤2*K i j at scale
      by_cases hit:i∈bad ∨ j∈bad
      · rw [ite_eq_left hit]
        have row:=div_le_div_of_nonneg_right (global i j active.1 active.2) (scale_pos hn).le
        change Δ i j/sizeScale N≤B/sizeScale N at row
        have pay:=mul_le_mul_of_nonneg_left scale bp
        rw [←div_eq_mul_one_div B (sizeScale N)] at pay
        exact (row.trans (pay.trans_eq (by ring))).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right hit,mul_zero,add_zero]
        have hb:=not_or.mp hit
        have row:=div_le_div_of_nonneg_right (local' i j hb.1 hb.2 active.1 active.2) (scale_pos hn).le
        change Δ i j/sizeScale N≤e/sizeScale N at row
        have pay:=mul_le_mul_of_nonneg_left scale ep
        rw [←div_eq_mul_one_div e (sizeScale N)] at pay
        exact row.trans (pay.trans_eq (by ring))
    · rw [ite_eq_right active];split_ifs <;>positivity
  have total:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>point i j))
  simp only [sum_add_distrib,←mul_sum] at total
  rw [←gramPairs_total];exact total

#print axioms true_angular_pair_outliers
#print axioms frozen_mark_error_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

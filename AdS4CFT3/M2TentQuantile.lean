import AdS4CFT3.M2PlanarTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Function.Floor
/-! # Exact finite tent quantiles realize the protected planar-to-microscopic transfer
This constructs one deterministic finite spectrum at each positive rank.
It does not silently identify the random ABJM eigenvalue measure with these midpoints. -/
namespace AdS4CFT3.M2TentQuantile
noncomputable section
open Finset Real Set Filter MeasureTheory M2PlanarGraph M2PlanarTransfer
open scoped Topology ENNReal BigOperators
def A : ℝ := sqrt 2/2
lemma A_pos : 0<A :=by unfold A;positivity
lemma A_sq : A^2=1/2:=by unfold A;have h:=sq_sqrt (by norm_num : (0:ℝ)≤2);nlinarith
lemma two_A : 2*A=sqrt 2 :=by unfold A;ring
def P (x:ℝ) := 1/2+2*A*x-x*|x|
def Q (u:ℝ) := if u≤1/2 then sqrt u-A else A-sqrt (1-u)
lemma P_left {x:ℝ} (h:x≤0) : P x=(x+A)^2 :=by rw [P,abs_of_nonpos h];nlinarith [A_sq]
lemma P_right {x:ℝ} (h:0≤x) : P x=1-(A-x)^2 :=by rw [P,abs_of_nonneg h];nlinarith [A_sq]
lemma Q_left {u:ℝ} (h:u≤1/2) : Q u=sqrt u-A:=if_pos h
lemma Q_right {u:ℝ} (h:1/2≤u) : Q u=A-sqrt (1-u) :=by
  rcases h.eq_or_lt with rfl|hl
  · rw [Q_left (le_refl _),show (1:ℝ)-1/2=1/2 by norm_num,←A_sq,Real.sqrt_sq A_pos.le] <;> ring
  · exact if_neg hl.not_ge
lemma P_cont : Continuous P:=by unfold P;fun_prop
lemma inside {x:ℝ} (h:|x|≤A) : 0≤P x ∧ P x≤1 ∧ Q (P x)=x := by
  have hx:=abs_le.mp h
  rcases le_total x 0 with l|r
  · rw [P_left l];have hxa:0≤x+A:=by linarith
    have hxm : (x+A)^2≤1/2 :=by
      rw [←A_sq];exact pow_le_pow_left₀ hxa (by linarith) 2
    rw [Q_left hxm,sqrt_sq hxa];exact ⟨sq_nonneg _,by linarith,by ring⟩
  · rw [P_right r];have hxa:0≤A-x:=by linarith
    have hxm:(A-x)^2≤1/2:=by rw [←A_sq];exact pow_le_pow_left₀ hxa (by linarith) 2
    rw [Q_right (by linarith),show (1:ℝ)-(1-(A-x)^2)=(A-x)^2 by ring,sqrt_sq hxa]
    exact ⟨by linarith,by linarith [sq_nonneg (A-x)],by ring⟩
lemma inverse {u:ℝ} (h:0≤u) (h':u≤1) : |Q u|≤A ∧ P (Q u)=u := by
  rcases le_total u (1/2:ℝ) with l|r
  · rw [Q_left l];have sr:=sqrt_nonneg u;have sq:=sq_sqrt h
    have sA:sqrt u≤A:=by nlinarith [A_sq,A_pos]
    rw [P_left (by linarith)];exact ⟨abs_le.mpr ⟨by linarith,by linarith [A_pos]⟩,by nlinarith⟩
  · rw [Q_right r];have hh:0≤1-u:=by linarith
    have sr:=sqrt_nonneg (1-u);have sq:=sq_sqrt hh
    have sA:sqrt (1-u)≤A:=by nlinarith [A_sq,A_pos]
    rw [P_right (by linarith)];exact ⟨abs_le.mpr ⟨by linarith [A_pos],by linarith⟩,by nlinarith⟩
lemma positive_bulk {x:ℝ} (h:0<rho x) : |x|<A ∧ 0<P x ∧ P x<1 :=by
  have hx:|x|<A:=by unfold rho at h;rw [lt_max_iff] at h;obtain h|h:=h <;> linarith [two_A]
  refine ⟨hx,?_⟩;have hr:=abs_lt.mp hx
  rcases le_total x 0 with hl|hl
  · rw [P_left hl];constructor
    · exact sq_pos_of_pos (by linarith)
    · have q:(x+A)^2≤A^2:=pow_le_pow_left₀ (by linarith) (by linarith) _;linarith [A_sq]
  · rw [P_right hl];constructor
    · have q:(A-x)^2≤A^2:=pow_le_pow_left₀ (by linarith) (by linarith) _;linarith [A_sq]
    · linarith [sq_pos_of_pos (show 0<A-x by linarith)]

def idx (n:ℕ) (u:ℝ) : Fin (n+1) := ⟨min ⌊(M2Nonplanar.R n)*u⌋₊ n,by omega⟩
def midpoint (n:ℕ) (i:Fin (n+1)) : ℝ := ((i.val:ℝ)+1/2)/M2Nonplanar.R n
def nodes (n:ℕ) (i:Fin (n+1)) := Q (midpoint n i)
def transport (n:ℕ) (x:ℝ) := if |x|≤A then nodes n (idx n (P x)) else x
lemma mid_inside (n:ℕ) (i:Fin (n+1)) : 0≤midpoint n i ∧ midpoint n i≤1 := by
  have hR:=M2Nonplanar.R_pos n
  have hlow:(i.val:ℝ)≤n:=by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold midpoint;constructor
  · positivity
  · rw [div_le_iff₀ hR];unfold M2Nonplanar.R;push_cast;linarith

lemma idx_le (n:ℕ) {u:ℝ} (h:0≤u) (hu:u<1) : (idx n u).val=⌊M2Nonplanar.R n*u⌋₊ := by
  have lo:⌊M2Nonplanar.R n*u⌋₊ < n+1 := (Nat.floor_lt (by positivity [M2Nonplanar.R_pos n])).mpr (by
    change (M2Nonplanar.R n)*u<M2Nonplanar.R n;nlinarith [mul_pos (M2Nonplanar.R_pos n) (sub_pos.mpr hu)])
  exact min_eq_left (Nat.le_of_lt_succ lo)

lemma mid_error (n:ℕ) {u:ℝ} (h:0≤u) (hu:u≤1) :
    |midpoint n (idx n u)-u|≤(M2Nonplanar.R n)⁻¹ := by
  have hr:=M2Nonplanar.R_pos n;let r:=M2Nonplanar.R n
  have hh : ((idx n u).val:ℝ)≤r*u ∧ r*u≤(idx n u).val+1 :=by
    rcases hu.lt_or_eq with ht|rfl
    · rw [idx_le n h ht];exact ⟨Nat.floor_le (mul_nonneg hr.le h),(Nat.lt_floor_add_one _).le⟩
    · have e : (idx n 1).val=n :=by
        change min ⌊((n+1:ℕ):ℝ)*1⌋₊ n=n;rw [mul_one,Nat.floor_natCast,min_eq_right (Nat.le_succ n)]
      rw [e];unfold r M2Nonplanar.R;push_cast;constructor <;> linarith
  unfold midpoint;apply abs_le.mpr
  constructor <;> field_simp [hr.ne'] <;> dsimp [r] at hh <;> linarith

lemma ordered_gap {x y:ℝ} (hx:|x|≤A) (hy:|y|≤A) (h:x≤y) :
    P x≤P y ∧ (y-x)^2≤2*(P y-P x) ∧
    (A-|x|)*(y-x)≤P y-P x ∧ (A-|y|)*(y-x)≤P y-P x := by
  have ax:=abs_le.mp hx;have ay:=abs_le.mp hy;have dd:=sub_nonneg.mpr h
  by_cases hy0:y≤0
  · have hx0:x≤0:=h.trans hy0
    rw [P_left hx0,P_left hy0,abs_of_nonpos hx0,abs_of_nonpos hy0]
    have p1:=mul_nonneg dd (show 0≤x+A by linarith)
    have p2:=mul_nonneg dd (show 0≤y+A by linarith)
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (y-x)]
  by_cases hx0:0≤x
  · have hy1:0≤y:=hx0.trans h
    rw [P_right hx0,P_right hy1,abs_of_nonneg hx0,abs_of_nonneg hy1]
    have p1:=mul_nonneg dd (show 0≤A-x by linarith)
    have p2:=mul_nonneg dd (show 0≤A-y by linarith)
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (y-x)]
  have x0:x≤0:=le_of_not_ge hx0;have y0:0≤y:=le_of_not_ge hy0
  rw [P_left x0,P_right y0,abs_of_nonpos x0,abs_of_nonneg y0]
  have r1:=mul_nonneg (neg_nonneg.mpr x0) (show 0≤x+A by linarith)
  have r2:=mul_nonneg y0 (show 0≤A-y by linarith)
  have r3:=mul_nonneg (neg_nonneg.mpr x0) (show 0≤A+y by linarith [A_pos])
  have r4:=mul_nonneg y0 (show 0≤A-x by linarith [A_pos])
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [A_sq,sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
lemma gap {x y:ℝ} (hx:|x|≤A) (hy:|y|≤A) :
    |y-x|^2≤2*|P y-P x| ∧ (A-|x|)*|y-x|≤|P y-P x| := by
  rcases le_total x y with h|h
  · obtain ⟨h1,h2,h3,_⟩:=ordered_gap hx hy h;rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h1)];exact ⟨h2,h3⟩
  · obtain ⟨h1,h2,_,h4⟩:=ordered_gap hy hx h;rw [abs_sub_comm y x,abs_sub_comm (P y) (P x),abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h1)];exact ⟨h2,h4⟩

lemma squareScale (n:ℕ) : scale n^2=M2Nonplanar.R n := sq_sqrt (M2Nonplanar.R_pos n).le
lemma inside_displacement (n:ℕ) {x:ℝ} (h:|x|≤A) :
    |transport n x-x|^2≤2*(M2Nonplanar.R n)⁻¹ ∧ (A-|x|)*|transport n x-x|≤(M2Nonplanar.R n)⁻¹ := by
  have e:=inside h;let i:=idx n (P x);have b:=mid_inside n i
  have c:=inverse b.1 b.2;have G:=gap h c.1
  rw [c.2] at G;have dd:=mid_error n e.1 e.2.1
  rw [transport,if_pos h];change |Q (midpoint n i)-x|^2≤_ ∧ _*|Q (midpoint n i)-x|≤_
  exact ⟨G.1.trans (mul_le_mul_of_nonneg_left dd (by norm_num)),G.2.trans dd⟩
lemma global_error (n:ℕ) (x:ℝ) : |scale n*(transport n x-x)|≤2 := by
  by_cases hx:|x|≤A
  · have H:=(inside_displacement n hx).1
    have eq : M2Nonplanar.R n*(2*(M2Nonplanar.R n)⁻¹)=2:=by field_simp [(M2Nonplanar.R_pos n).ne']
    have hh:=mul_le_mul_of_nonneg_left H (M2Nonplanar.R_pos n).le;rw [eq] at hh
    rw [abs_mul,abs_of_pos (scale_pos n)]
    have sq : (scale n*|transport n x-x|)^2≤2 :=by rw [mul_pow,squareScale];exact hh
    nlinarith
  · simp [transport,hx]

lemma measurable_idx (n:ℕ) : Measurable (idx n) := by
  let g (k:ℕ) : Fin (n+1):=⟨min k n,by omega⟩
  have hf:Measurable (fun u:ℝ=>⌊(M2Nonplanar.R n)*u⌋₊) := Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  exact (measurable_of_countable g).comp hf
lemma measurable_Q : Measurable Q := by
  unfold Q;apply Measurable.ite _ (continuous_sqrt.measurable.sub measurable_const) (measurable_const.sub (continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)))
  exact measurableSet_le measurable_id measurable_const
lemma measurable_transport (n:ℕ) : Measurable (transport n) := by
  unfold transport;apply Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) _ measurable_id
  exact (measurable_of_finite (nodes n)).comp ((measurable_idx n).comp P_cont.measurable)

theorem quantile_local : LocalTransport scale transport where
  measurable:=measurable_transport
  positive:=scale_pos
  global:=⟨2,global_error⟩
  bulk:=by
    intro x hx y hy
    have px:|x|<A:=(positive_bulk hx).1
    let D:ℝ:=(A-|x|)/2
    have hd:D>0:=by unfold D;linarith
    have ey:Tendsto (fun j=>A-|y j|) atTop (𝓝 (A-|x|)):=tendsto_const_nhds.sub (continuous_abs.continuousAt.tendsto.comp hy)
    have hsmall:D<A-|x|:=by change (A-|x|)/2<A-|x|;linarith
    have good:∀ᶠj in atTop,D<A-|y j|:=(tendsto_order.mp ey).1 D hsmall
    have invL:Tendsto (fun j=>(scale j)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp scale_large
    have Hinv:Tendsto (fun j=>(scale j)⁻¹/D) atTop (𝓝 0):=by simpa only [zero_div] using invL.div_const D
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun j=>dist_nonneg) _ Hinv
    filter_upwards [good] with j hj
    have b:=(inside_displacement j (x:=y j) (by linarith)).2
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (scale_pos j)]
    apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ scale j*((A-|y j|)*|transport j (y j)-y j|) :=by
        rw [mul_right_comm,←mul_assoc];gcongr <;> first | exact (scale_pos j).le | exact hj.le
      _ ≤ scale j*(M2Nonplanar.R j)⁻¹:=mul_le_mul_of_nonneg_left b (scale_pos j).le
      _ = (scale j)⁻¹ :=by rw [←squareScale];field_simp [(scale_pos j).ne']

lemma tent_ae : ∀ᵐx∂tentMeasure,0<rho x := by
  apply (ae_withDensity_iff (μ:=volume) (f:=fun x:ℝ=>ENNReal.ofReal (rho x)) (ENNReal.measurable_ofReal.comp rho_cont.measurable)).mpr
  apply ae_of_all;intro x h;exact (ENNReal.ofReal_pos.mp (pos_of_ne_zero h))
lemma rho_left {x:ℝ} (ha:-A≤x) (hx:x≤0) : rho x=2*(x+A) := by
  rw [rho,abs_of_nonpos hx,←two_A,max_eq_left (by linarith)];ring
lemma rho_right {x:ℝ} (ha:x≤A) (hx:0≤x) : rho x=2*(A-x) := by
  rw [rho,abs_of_nonneg hx,←two_A,max_eq_left (by linarith)];ring

lemma primitive_left {a b:ℝ} (ha:-A≤a) (hb:b≤0) (hab:a≤b) :
    (∫x in a..b,rho x)=P b-P a := by
  rw [P_left hb,P_left (hab.trans hb)]
  let f (x:ℝ):=2*(x+A)
  have e:(∫x in a..b,rho x)=∫x in a..b,f x := by
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le hab] at hx;exact rho_left (ha.trans hx.1) (hx.2.trans hb)
  rw [e];apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>(x+A)^2)
  · intro x _;convert (((hasDerivAt_id x).add_const A).pow 2) using 1 <;> first | rfl | (funext t;dsimp [f];ring) | (dsimp [f];ring)
  · exact (show Continuous f by unfold f;fun_prop).intervalIntegrable ..
lemma primitive_right {a b:ℝ} (ha:0≤a) (hb:b≤A) (hab:a≤b) :
    (∫x in a..b,rho x)=P b-P a := by
  rw [P_right (ha.trans hab),P_right ha]
  let f (x:ℝ):=2*(A-x)
  have e:(∫x in a..b,rho x)=∫x in a..b,f x := by
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le hab] at hx;exact rho_right (hx.2.trans hb) (ha.trans hx.1)
  rw [e];apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>1-(A-x)^2)
  · intro x _;convert (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_const x A).sub (hasDerivAt_id x)).pow 2) using 1 <;> first | rfl | (funext t;dsimp [f];ring) | (dsimp [f];ring)
  · exact (show Continuous f by unfold f;fun_prop).intervalIntegrable ..
lemma mass_primitive {a b:ℝ} (ha:-A≤a) (hb:b≤A) (hab:a≤b) : (∫x in a..b,rho x)=P b-P a := by
  by_cases h1:b≤0
  · exact primitive_left ha h1 hab
  by_cases h2:0≤a
  · exact primitive_right h2 hb hab
  rw [←intervalIntegral.integral_add_adjacent_intervals (rho_cont.intervalIntegrable a 0) (rho_cont.intervalIntegrable 0 b),
    primitive_left ha le_rfl (le_of_not_ge h2),primitive_right le_rfl hb (le_of_not_ge h1)];ring

lemma tent_mass {a b:ℝ} (ha:-A≤a) (hb:b≤A) (hab:a≤b) :
    tentMeasure (Ico a b)=ENNReal.ofReal (P b-P a) := by
  rw [tentMeasure,withDensity_apply _ measurableSet_Ico,←ofReal_integral_eq_lintegral_ofReal density_int.integrableOn (ae_of_all _ rho_lo)]
  rw [←mass_primitive ha hb hab,intervalIntegral.integral_of_le hab]
  exact congrArg ENNReal.ofReal (setIntegral_congr_set Ico_ae_eq_Ioc)

lemma strict_P : StrictMonoOn P (Icc (-A) A) := by
  intro x hx y hy h
  obtain ⟨le,sq,_⟩:=ordered_gap (abs_le.mpr hx) (abs_le.mpr hy) h.le
  by_contra bad;have hh:P x=P y:=le.antisymm (le_of_not_gt bad)
  rw [hh,sub_self,mul_zero] at sq;exact (sq_pos_of_pos (sub_pos.mpr h)).not_ge sq

def left (n:ℕ) (i:Fin (n+1)) : ℝ := (i.val:ℝ)/M2Nonplanar.R n
def right (n:ℕ) (i:Fin (n+1)) : ℝ := ((i.val:ℝ)+1)/M2Nonplanar.R n
lemma cellBounds (n:ℕ) (i:Fin (n+1)) : 0≤left n i ∧ left n i<right n i ∧ right n i≤1 := by
  have hr:=M2Nonplanar.R_pos n;unfold left right
  refine ⟨by positivity,(div_lt_div_iff_of_pos_right hr).mpr (by linarith),?_⟩
  rw [div_le_iff₀ hr,one_mul];unfold M2Nonplanar.R;exact_mod_cast i.isLt
lemma idx_cell (n:ℕ) (i:Fin (n+1)) {u:ℝ} (hu:0≤u) (ht:u<1) :
    idx n u=i ↔ u∈Ico (left n i) (right n i) := by
  have hR:=M2Nonplanar.R_pos n
  rw [Fin.ext_iff,idx_le n hu ht,Nat.floor_eq_iff (mul_nonneg hR.le hu)]
  unfold left right;rw [Set.mem_Ico,div_le_iff₀ hR,lt_div_iff₀ hR,mul_comm u]

lemma supportQ {u:ℝ} (h:0≤u) (h':u≤1) : Q u∈Icc (-A) A := abs_le.mp (inverse h h').1
lemma P_coordinate {u v x:ℝ} (hu:0≤u) (hu':u≤1) (hv:0≤v) (hv':v≤1) (hx:|x|≤A) :
    P x∈Ico u v ↔ x∈Ico (Q u) (Q v) := by
  have a:=strict_P.le_iff_le (supportQ hu hu') (abs_le.mp hx)
  have b:=strict_P.lt_iff_lt (abs_le.mp hx) (supportQ hv hv')
  rw [(inverse hu hu').2] at a;rw [(inverse hv hv').2] at b
  exact and_congr a b

theorem bins_uniform (n:ℕ) : Measure.map (idx n ∘ P) tentMeasure=ProbabilityTheory.uniformOn (univ:Set (Fin (n+1))) := by
  apply Measure.ext_of_singleton;intro i
  obtain ⟨hl,hlr,hr⟩:=cellBounds n i
  have hl1:=hlr.le.trans hr;have hr0:=hl.trans hlr.le
  have bl:=inverse hl hl1;have br:=inverse hr0 hr
  have leQ:Q (left n i)≤Q (right n i):=by
    apply (strict_P.le_iff_le (supportQ hl hl1) (supportQ hr0 hr)).mp
    rw [bl.2,br.2];exact hlr.le
  have ep : (idx n ∘ P) ⁻¹' {i} =ᵐ[tentMeasure] Ico (Q (left n i)) (Q (right n i)) := by
    filter_upwards [tent_ae] with x hx
    obtain ⟨hs,hp,h1⟩:=positive_bulk hx
    change (idx n (P x)=i) ↔ x∈Set.Ico _ _
    rw [idx_cell n i hp.le h1];exact P_coordinate hl hl1 hr0 hr hs.le
  rw [Measure.map_apply ((measurable_idx n).comp P_cont.measurable) (measurableSet_singleton i),measure_congr ep,tent_mass (abs_le.mp bl.1).1 (abs_le.mp br.1).2 leQ,br.2,bl.2,
    ProbabilityTheory.uniformOn_univ,Measure.count_singleton,Fintype.card_fin]
  have eq:right n i-left n i=(M2Nonplanar.R n)⁻¹ :=by unfold right left;ring
  rw [eq,ENNReal.ofReal_inv_of_pos (M2Nonplanar.R_pos n)];simp [M2Nonplanar.R,ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
theorem quantile_law (n:ℕ) : Measure.map (transport n) tentMeasure=(M2Nonplanar.empirical (nodes n):Measure ℝ) := by
  calc
    _ = Measure.map (nodes n ∘ (idx n ∘ P)) tentMeasure := Measure.map_congr (by
      filter_upwards [tent_ae] with x hx;simp [transport,(positive_bulk hx).1.le])
    _ = Measure.map (nodes n) (Measure.map (idx n ∘ P) tentMeasure) :=
      (Measure.map_map (measurable_of_finite _) ((measurable_idx n).comp P_cont.measurable)).symm
    _ = _ := by rw [bins_uniform];rfl
theorem realized : Spectrum nodes scale transport := ⟨quantile_local,quantile_law⟩
/-- An actual finite deterministic sequence with the normalized full-matrix
all-genus OPE limit. No empirical premise remains in this theorem. -/
theorem actual_quantile_ratio (a b c:ℝ) :
    Tendsto (fun j=>(finiteC nodes a b c j)^2/(finiteB nodes a b j)^3) atTop (𝓝 (750/(π*sqrt 2))) :=
  complete_word_ratio realized a b c

/-- Actual independent-flux gravity tree comparison. Only the physical
Freund–Rubin flux normalization is a premise; not a large-N field theory/OPE
or graph-value premise. This theorem is about the deterministic finite spectra. -/
theorem realized_bulk_match (a b c:ℝ) {r:ℕ→ℝ} {ell:ℝ} (he:0<ell) (hr:∀n,0<n→0<r n)
    (flux:∀n,0<n→(6/r n)*(r n^7*Gravity.unitLensVolume 1)=(2*π*ell)^6*(n:ℝ)) :
    Tendsto (fun j=>(finiteC nodes a b c j)^2/(finiteB nodes a b j)^3-
      M2LocalizedThree.scale (j+1)*(M2LocalizedThree.full222 (KKChiralThree.prefactor (r (j+1)/2) (Gravity.reducedNewton ell (r (j+1)) 1)))^2)
      atTop (𝓝 0) := by
  have cont:=M2PlanarGraph.ratio_limit.comp scale_large
  have bulk:=(M2PlanarGraph.graph_bulk_match he hr flux).comp (tendsto_add_atTop_nat 1)
  have h:=((actual_quantile_ratio a b c).sub cont).add bulk
  simp only [sub_self,add_zero] at h
  apply h.congr;intro j
  change _ + (M2PlanarGraph.C (scale j)^2/M2PlanarGraph.B (scale j)^3-_) = _
  change (((finiteC nodes a b c j)^2/(finiteB nodes a b j)^3-M2PlanarGraph.C (scale j)^2/M2PlanarGraph.B (scale j)^3)+_)=_
  ring
end
#print axioms realized_bulk_match
#print axioms quantile_law
end AdS4CFT3.M2TentQuantile

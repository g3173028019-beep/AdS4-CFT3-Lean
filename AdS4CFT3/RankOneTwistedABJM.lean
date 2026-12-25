import AdS4CFT3.RankOneBFProjection
import AdS4CFT3.TwistedOmegaPochhammer
/-! The actual four Ω-refined bifundamental one-loop factors descend to
a pole-free compact holonomy contour. The common level-k BF integral
then evaluates as a finite root average of four previously derived
determinants at zero relative magnetic flux. This is conditional on
using this compact contour/regulator, not a proof of the JK prescription. -/
noncomputable section
namespace AdS4CFT3.RankOneTwistedABJM
open MeasureTheory Complex Filter RankOneBF TwistedCircleProduct TwistedChiralFactor TwistedABJMMatter TwistedOmegaSpectrum TwistedOmegaPochhammer
open scoped BigOperators Topology
theorem answer_shift (p:ℤ) (u ω:ℂ) (m:ℤ):
    answer p (u+2*(Real.pi:ℂ)*m) ω=(-1:ℂ)^(m*p)*answer p u ω:=by
  have e (j:Fin p.natAbs):weight (shift _ j (u+2*(Real.pi:ℂ)*m) ω)=(-1:ℂ)^m*weight (shift _ j u ω):=by
    convert weight_shift (shift p.natAbs j u ω) m using 2 <;> unfold shift <;>ring
  have a:p.sign*(p.natAbs:ℤ)=p:=by
    rcases lt_trichotomy p 0 with h|h|h
    · rw [Int.sign_eq_neg_one_of_neg h];omega
    · subst p;rfl
    · rw [Int.sign_eq_one_of_pos h];omega
  unfold answer;simp_rw [e,mul_zpow];rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←zpow_natCast,←zpow_mul,←zpow_mul,a]
def four (d:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (v ω:ℂ):ℂ:=
  answer (exponent d (n 0)) (v+a 0) ω*answer (exponent d (n 1)) (v+a 1) ω*
  answer (exponent (-d) (n 2)) (-v+a 2) ω*answer (exponent (-d) (n 3)) (-v+a 3) ω
def twist (n:Fl→ℤ):Prop:=n 0+n 1+n 2+n 3=2
theorem four_shift (d:ℤ) {n:Fl→ℤ} (tw:twist n) (a:Fl→ℂ) (v ω:ℂ) (m:ℤ):
    four d n a (v+2*(Real.pi:ℂ)*m) ω=four d n a v ω:=by
  have plus (z:ℂ):v+2*(Real.pi:ℂ)*m+z=(v+z)+2*(Real.pi:ℂ)*m:=by ring
  have minus (z:ℂ):-(v+2*(Real.pi:ℂ)*m)+z=(-v+z)+2*(Real.pi:ℂ)*(-m:ℤ):=by push_cast;ring
  have even:m*exponent d (n 0)+m*exponent d (n 1)+(-m)*exponent (-d) (n 2)+(-m)*exponent (-d) (n 3)=
      2*(m*(2*d+1-n 0-n 1)):=by unfold exponent;unfold twist at tw;linear_combination m*tw
  have phase:((-1:ℂ)^(m*exponent d (n 0)))*((-1:ℂ)^(m*exponent d (n 1)))*((-1:ℂ)^((-m)*exponent (-d) (n 2)))*
      ((-1:ℂ)^((-m)*exponent (-d) (n 3)))=1:=by
    have nz:(-1:ℂ)≠0:=by norm_num
    rw [←zpow_add₀ nz,←zpow_add₀ nz,←zpow_add₀ nz,even,zpow_mul];norm_num
  unfold four;rw [plus,plus,minus,minus,answer_shift,answer_shift,answer_shift,answer_shift]
  linear_combination (answer (exponent d (n 0)) (v+a 0) ω*answer (exponent d (n 1)) (v+a 1) ω*
      answer (exponent (-d) (n 2)) (-v+a 2) ω*answer (exponent (-d) (n 3)) (-v+a 3) ω)*phase
theorem zero_omega (d:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (v:ℂ):four d n a v 0=matter d n a v:=by
  simp only [four,unrefined,matter,factor]
def angle (s:ℝ):ℂ:=2*(Real.pi:ℂ)*(s:ℂ)
def pull (d:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (ω:ℂ) (s:ℝ):ℂ:=four d n a (angle s) ω
theorem periodic (d:ℤ) {n:Fl→ℤ} (tw:twist n) (a:Fl→ℂ) (ω:ℂ):Function.Periodic (pull d n a ω) 1:=by
  intro s;unfold pull;rw [show angle (s+1)=angle s+2*(Real.pi:ℂ)*(1:ℤ) by unfold angle;push_cast;ring,four_shift d tw]
def contour (n:Fl→ℤ) (a:Fl→ℂ) (ω:ℂ):Prop:=∀d:ℤ,∀s:ℝ,
  Nonzero (exponent d (n 0)) (angle s+a 0) ω ∧ Nonzero (exponent d (n 1)) (angle s+a 1) ω ∧
  Nonzero (exponent (-d) (n 2)) (-angle s+a 2) ω ∧ Nonzero (exponent (-d) (n 3)) (-angle s+a 3) ω
theorem horizontal_contour (n:Fl→ℤ) (a:Fl→ℂ) (ha:∀i,(a i).im≠0) (ω:ℝ):contour n a ω:=by
  intro d s
  have nz (g:ℝ) (p:ℤ) (i:Fl):Nonzero p ((g:ℂ)+a i) (ω:ℂ):=by
    intro j k h;apply ha i;apply_fun Complex.im at h
    simpa [shift,Complex.add_im,Complex.mul_im] using h
  have hangle:angle s=((2*Real.pi*s:ℝ):ℂ):=by simp [angle]
  rw [hangle,←Complex.ofReal_neg];exact ⟨nz _ _ _,nz _ _ _,nz _ _ _,nz _ _ _⟩
theorem cont_answer (p:ℤ) (ω:ℂ) (v:ℝ→ℂ) (hv:Continuous v) (h:∀t,Nonzero p (v t) ω):
    Continuous (fun t=>answer p (v t) ω):=by
  unfold answer;apply continuous_finsetProd;intro j _
  have D:Continuous (fun t=>denom (shift p.natAbs j (v t) ω)):=by unfold denom shift;fun_prop
  have W:Continuous (fun t=>weight (shift p.natAbs j (v t) ω)):=by simp_rw [inverse_denom];exact D.inv₀ fun t=>denominator_ne (h t j)
  exact W.zpow₀ _ (fun t=>Or.inl (off_poles (h t j)))
theorem cont_pull (d:ℤ) {n:Fl→ℤ} {a:Fl→ℂ} {ω:ℂ} (h:contour n a ω):Continuous (pull d n a ω):=by
  have A:Continuous angle:=by unfold angle;fun_prop
  exact (((cont_answer _ _ _ (A.add continuous_const) (fun t=>(h d t).1)).mul
    (cont_answer _ _ _ (A.add continuous_const) (fun t=>(h d t).2.1))).mul
    (cont_answer _ _ _ (A.neg.add continuous_const) (fun t=>(h d t).2.2.1))).mul
    (cont_answer _ _ _ (A.neg.add continuous_const) (fun t=>(h d t).2.2.2))
def hol (d:ℤ) {n:Fl→ℤ} {a:Fl→ℂ} {ω:ℂ} (tw:twist n) (h:contour n a ω):C(T,ℂ) where
  toFun:=(periodic d tw a ω).lift
  continuous_toFun:=(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr (cont_pull d h)
theorem hol_coe (d:ℤ) {n:Fl→ℤ} {a:Fl→ℂ} {ω:ℂ} (tw:twist n) (h:contour n a ω) (s:ℝ):
    hol d tw h (s:T)=four d n a (angle s) ω:=rfl
theorem index (k:ℕ) [NeZero k] (α:ℝ) {n:Fl→ℤ} {a:Fl→ℂ} {ω:ℂ} (tw:twist n) (h:contour n a ω)
    (D:ℕ→Finset ℤ) (hD:∀M,0∈D M):
    Tendsto (fun M=>rawProject k M (α:T) (D M) (fun d=>hol d tw h)) atTop
      (𝓝 ((k:ℂ)⁻¹*∑j∈Finset.range k,four 0 n a (angle (α+j/(k:ℝ))) ω)):=by
  have e (j:ℕ):hol 0 tw h (roots k (α:T) j)=four 0 n a (angle (α+j/(k:ℝ))) ω:=rfl
  simpa only [rootMean,e] using rank_one_bf k (α:T) D hD (fun d=>hol d tw h)
theorem level_one (α:ℝ) {n:Fl→ℤ} {a:Fl→ℂ} {ω:ℂ} (tw:twist n) (h:contour n a ω)
    (D:ℕ→Finset ℤ) (hD:∀M,0∈D M):
    Tendsto (fun M=>rawProject 1 M (α:T) (D M) (fun d=>hol d tw h)) atTop (𝓝 (four 0 n a (angle α) ω)):=by
  simpa using index 1 α tw h D hD
end AdS4CFT3.RankOneTwistedABJM
#print axioms AdS4CFT3.RankOneTwistedABJM.index
#print axioms AdS4CFT3.RankOneTwistedABJM.level_one

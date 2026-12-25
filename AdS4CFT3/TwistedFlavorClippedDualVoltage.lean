import AdS4CFT3.TwistedFlavorHandleProfileSampling
/-!
# Extracting the radial first-moment defect from the physical dual probe

Weak convergence does not rule out a small number of far-away eigenvalues
carrying finite linear mass. Clamp the *sampled dual certificate* to a
fixed macroscopic box. In the actual action evaluate the same voltage
at the original, unclamped positions. The two exterior Chern--Simons
slopes are minus Δ₃ and plus Δ₁ and pay for the absolute overshoot.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted
open scoped Topology

theorem clipping_extremes (D:Charges) (k:ℝ) :
    -chartRadius D k<start D k ∧ stop D k<chartRadius D k := by
  unfold chartRadius
  exact ⟨by linarith [neg_le_abs (start D k),le_max_left |start D k| |stop D k|],
    by linarith [le_abs_self (stop D k),le_max_right |start D k| |stop D k|]⟩

theorem exterior_phases {D:Charges} (H:D.positive) (ord:D.ordered) {k:ℝ} (hk:0<k) :
    (∀t,t≤start D k→phaseLevel D k t= -D.c) ∧
    (∀t,stop D k≤t→phaseLevel D k t=D.a) := by
  let μ:=price D;let d:=Real.sqrt k
  have dp:0<d:=Real.sqrt_pos.mpr hk
  obtain ⟨ab,bc,cd⟩:=chamber_order H ord (price_pos H)
  constructor
  · intro t ht
    have tt:t<tA D μ/d:=by change t≤tA D μ/d-1 at ht;linarith
    have a:d*t<tA D μ:=by rw [mul_comm];exact (lt_div_iff₀ dp).mp tt
    change (site D μ (d*t)).v= -D.c
    simp only [site,ite_eq_left a]
  · intro t ht
    have tt:tD D μ/d<t:=by change tD D μ/d+1≤t at ht;linarith
    have z:tD D μ<d*t:=by rw [mul_comm];exact (div_lt_iff₀ dp).mp tt
    have c:=cd.trans z.le;have b:=bc.le.trans c;have a:=ab.trans b
    change tA D μ≤d*t at a;change tB D μ≤d*t at b;change tC D μ≤d*t at c
    change (site D μ (d*t)).v=D.a
    simp only [site,ite_eq_right (not_lt.mpr a),ite_eq_right (not_lt.mpr b),ite_eq_right (not_lt.mpr c),ite_eq_right (not_lt.mpr z.le)]

theorem clip_below {R t:ℝ} (rp:0≤R) (h:t≤ -R) : chartClamp R t= -R := by
  have a:-R≤R:=by linarith
  unfold chartClamp;rw [min_eq_right (h.trans a),max_eq_left h]
theorem clip_above {R t:ℝ} (rp:0≤R) (h:R≤t) : chartClamp R t=R := by
  unfold chartClamp;rw [min_eq_left h,max_eq_right (by linarith)]

theorem clip_outside_support {D:Charges} (H:D.positive) (ord:D.ordered) {k t:ℝ} (hk:0<k)
    (out:t<start D k ∨ stop D k≤t) : rhoLevel D k (chartClamp (chartRadius D k) t)=0 := by
  let R:=chartRadius D k;have rp:0≤R:=(chart_pos D k).le
  obtain ⟨a,b⟩:=clipping_extremes D k
  by_cases lo:t< -R
  · rw [clip_below rp lo.le];exact outside_zero H ord hk (Or.inl a)
  by_cases hi:R<t
  · rw [clip_above rp hi.le];exact outside_zero H ord hk (Or.inr b.le)
  rw [chart_clamp_id (show t∈Icc (-R) R from ⟨le_of_not_gt lo,le_of_not_gt hi⟩)]
  exact outside_zero H ord hk out

theorem exterior_linear_gain {D:Charges} (H:D.positive) (ord:D.ordered) {k:ℝ} (hk:0<k) (t:ℝ) :
    let R:=chartRadius D k;let u:=chartClamp R t
    min D.a D.c*|t-u|≤(t-u)*phaseLevel D k u := by
  let R:=chartRadius D k;have rp:0≤R:=(chart_pos D k).le
  obtain ⟨a,b⟩:=clipping_extremes D k;obtain ⟨l,r⟩:=exterior_phases H ord hk
  change min D.a D.c*|t-chartClamp R t|≤(t-chartClamp R t)*phaseLevel D k (chartClamp R t)
  by_cases lo:t< -R
  · rw [clip_below rp lo.le,l _ a.le,abs_of_nonpos (sub_nonpos.mpr lo.le)]
    have z:=mul_le_mul_of_nonneg_right (min_le_right D.a D.c) (neg_nonneg.mpr (sub_nonpos.mpr lo.le))
    linarith
  by_cases hi:R<t
  · rw [clip_above rp hi.le,r _ b.le,abs_of_nonneg (sub_nonneg.mpr hi.le)]
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) (sub_nonneg.mpr hi.le)).trans_eq (mul_comm ..)
  rw [chart_clamp_id (show t∈Icc (-R) R from ⟨le_of_not_gt lo,le_of_not_gt hi⟩),sub_self,abs_zero,mul_zero,zero_mul]

def overshoot {n:ℕ} (D:Charges) (k:ℝ) (x:Fin n→ℝ) : ℝ :=
  (∑i,|x i-chartClamp (chartRadius D k) (x i)|)/(n:ℝ)

theorem frozen_clipping_gain {n M:ℕ} {D:Charges} (H:D.positive) (ord:D.ordered) {k:ℝ} (hk:0<k)
    (x:Fin n→ℝ) (q:Fin n→Option (Fin M)) (c:Fin M→ℝ)
    (inside:∀ j,∀i∈binFiber q (some j),x i∈Icc (-chartRadius D k) (chartRadius D k)) :
    let u:=fun i=>chartClamp (chartRadius D k) (x i)
    let v:=frozen D k u q c
    k*min D.a D.c*overshoot D k x + k*(∑i,u i*v i)/(n:ℝ)≤k*(∑i,x i*v i)/(n:ℝ) := by
  intro u v
  have row(i:Fin n):min D.a D.c*|x i-u i|≤x i*v i-u i*v i:=by
    cases e:q i with
    | none =>
      have eq:v i=phaseLevel D k (u i):=by simp [v,frozen,e]
      rw [eq,←sub_mul];exact exterior_linear_gain H ord hk _
    | some j =>
      have eq:u i=x i:=chart_clamp_id (inside j i (mem_filter.mpr ⟨mem_univ _,e⟩))
      rw [eq,sub_self,abs_zero,mul_zero,sub_self]
  have G:=sum_le_sum (s:=univ) (fun i _=>row i)
  rw [←mul_sum,sum_sub_distrib] at G
  have g:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left G hk.le) (Nat.cast_nonneg n (α:=ℝ))
  dsimp only [overshoot]
  change k*min D.a D.c*((∑i,|x i-u i|)/(n:ℝ))+k*(∑i,u i*v i)/(n:ℝ)≤_
  linear_combination g

#print axioms frozen_clipping_gain
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

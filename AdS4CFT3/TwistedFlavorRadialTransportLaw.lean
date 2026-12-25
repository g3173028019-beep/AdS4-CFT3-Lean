import AdS4CFT3.TwistedFlavorRadialFirstMoment
/-!
# Linear-growth statistics of the genuine four-flavor Cartan cloud

The previous bounded-continuous radial law and the new exterior work
estimate together admit arbitrary continuous tests of at most linear
growth. In particular the true first absolute moment converges to the
moment of the physical compact three-cell profile, even when the two
flavors of either doublet coincide.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter MeasureTheory FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted
open scoped Topology

theorem clip_and_radial_weight {D:Charges} (H:D.positive) (ord:D.ordered) {k:ℝ} (hk:0<k)
    (f:ℝ→ℝ) (t:ℝ) :
    f (chartClamp (chartRadius D k) t)*rhoLevel D k t=f t*rhoLevel D k t := by
  let R:=chartRadius D k
  by_cases ht:t∈Icc (-R) R
  · rw [chart_clamp_id ht]
  · have e:t<start D k ∨ stop D k≤t:=by
      by_contra! no
      obtain ⟨a,b⟩:=clipping_extremes D k
      exact ht ⟨a.le.trans no.1,no.2.le.trans b.le⟩
    rw [outside_zero H ord hk e,mul_zero,mul_zero]

theorem overhang_comparison {n:ℕ} (D:Charges) (k:ℝ) (w:Point n) (f:ℝ→ℝ) {A B:ℝ}
    (bp:0≤B) (growth:∀t,|f t|≤A+B*|t|) :
    let R:=chartRadius D k;let x:=position w;let g:=fun t=>f (chartClamp R t)
    |empirical x f-empirical x g|≤B*overshoot D k x+2*(A+B*R)*((outsideSet w R).card:ℝ)/n := by
  intro R x g
  let O:=outsideSet w R;let u:=fun i=>chartClamp R (x i);let C:=2*(A+B*R)
  have rp:0≤R:=(chart_pos D k).le
  have inside(i:Fin n):|u i|≤R:=abs_le.mpr (chart_clamp_mem rp _)
  have row(i:Fin n):|f (x i)-g (x i)|≤B*|x i-u i|+(if i∈O then C else 0):=by
    by_cases e:i∈O
    · rw [ite_eq_left e]
      have bound:|x i|≤|x i-u i|+|u i|:=by simpa using abs_sub_le (x i) (u i) 0
      have ub:=mul_le_mul_of_nonneg_left bound bp;have ub':=mul_le_mul_of_nonneg_left (inside i) bp
      have z:=abs_sub (f (x i)) (f (u i))
      change |f (x i)-f (u i)|≤B*|x i-u i|+2*(A+B*R)
      linarith only [growth (x i),growth (u i),ub,ub',z]
    · have ht:x i∈Icc (-R) R:=by by_contra no;exact e (mem_filter.mpr ⟨mem_univ _,no⟩)
      simp only [g,u,chart_clamp_id ht,ite_eq_right e,sub_self,abs_zero,mul_zero,add_zero,le_refl]
  have total:|(∑i,(f (x i)-g (x i)))|≤B*(∑i,|x i-u i|)+(O.card:ℝ)*C:=by
    apply (abs_sum_le_sum_abs _ _).trans
    have z:=sum_le_sum (s:=univ) (fun i _=>row i)
    rw [sum_add_distrib,←mul_sum] at z
    simpa only [←sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,Finset.univ_inter] using z
  have divided:=div_le_div_of_nonneg_right total (Nat.cast_nonneg n (α:=ℝ))
  change |(∑i,f (x i))/(n:ℝ)-(∑i,g (x i))/(n:ℝ)|≤_
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg n (α:=ℝ))]
  apply divided.trans_eq
  dsimp only [overshoot,O,C,u,R];ring

theorem genuine_radial_linear_growth {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) {f:ℝ→ℝ} (cf:Continuous f)
    {A B:ℝ} (bp:0≤B) (growth:∀t,|f t|≤A+B*|t|) :
    Tendsto (fun n=>empirical (position (w n)) f) atTop (𝓝 (average (sortedD p η) k f)) := by
  let D:=sortedD p η;let R:=chartRadius D k;let g:=fun t=>f (chartClamp R t)
  let U:=fun n=>overshoot D k (position (w n));let O:=fun n=>((outsideSet (w n) R).card:ℝ)/(n:ℝ)
  let C:=2*(A+B*R)
  have bound(t:ℝ):|g t|≤A+B*R:= (growth _).trans (by
    gcongr;exact abs_le.mpr (chart_clamp_mem (chart_pos D k).le t))
  have lim:=genuine_radial_law hk h w S (cf.comp (chart_clamp_cont R)) bound
  have eq:average D k g=average D k f:=by
    change (∫t:ℝ,f (chartClamp (chartRadius D k) t)*rhoLevel D k t)=(∫t:ℝ,f t*rhoLevel D k t)
    apply integral_congr_ae;filter_upwards with t;exact clip_and_radial_weight (sorted_pos h) (sorted_order p η) (show 0<(k:ℝ) by exact_mod_cast hk) f t
  change Tendsto (fun n=>empirical (position (w n)) g) atTop (𝓝 (average D k g)) at lim
  rw [eq] at lim
  have ou:Tendsto U atTop (𝓝 0):=genuine_overshoot_vanish hk h w S
  have os:Tendsto O atTop (𝓝 0):=outside_vanish hk h w S
  have cost:Tendsto (fun n=>B*U n+C*O n) atTop (𝓝 0):=by simpa using (ou.const_mul B).add (os.const_mul C)
  have diff:Tendsto (fun n=>empirical (position (w n)) f-empirical (position (w n)) g) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ cost;filter_upwards with n
    rw [Real.norm_eq_abs]
    have s:=overhang_comparison D k (w n) f bp growth
    change _≤B*U n+C*((outsideSet (w n) R).card:ℝ)/(n:ℝ) at s
    convert s using 1;unfold O;ring
  simpa only [sub_add_cancel,zero_add] using diff.add lim

theorem genuine_absolute_first_moment {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>(∑i,|position (w n) i|)/(n:ℝ)) atTop
      (𝓝 (∫t:ℝ,|t| * rhoLevel (sortedD p η) k t)) :=
  genuine_radial_linear_growth hk h w S continuous_abs (A:=0) (B:=1) zero_le_one (by simp)

#print axioms genuine_radial_linear_growth
#print axioms genuine_absolute_first_moment
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

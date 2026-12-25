import AdS4CFT3.TwistedFlavorMacroMesh
/-! # Recovery density bins chosen from the genuine continuum saddle
No smoothness assumption on the physical voltage is needed by these
upper bounds. Cauchy in the density variable and the pointwise angular
KKT inequality control every possible constant mark in a bin. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Finset Set Filter MeasureTheory
def cellI {M:ℕ}(D:Charges)(k:ℝ)(j:Fin M):Set ℝ:=Ico (base (start D k) (step D k M) j) (base (start D k) (step D k M) j+step D k M)
def weight {M:ℕ}(D:Charges)(k:ℝ)(j:Fin M):ℝ:=∫t in cellI D k j,rhoLevel D k t
def bulk {M:ℕ}(D:Charges)(k:ℝ)(j:Fin M):ℝ:=∫t in cellI D k j,loss D (k*t) (rhoLevel D k t) (phaseLevel D k t)
theorem sq_integrable {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):Integrable (fun t=>(rhoLevel D k t)^2):=by
  have R:Integrable (fun t=>(rho D (price D) t)^2):=evalSite_integrable (F:=fun _ r _=>r^2) H ho (price_pos H) (by simp) (by unfold continuousTest;fun_prop)
  simp only [rhoLevel,mul_pow];exact (R.comp_mul_left' (Real.sqrt_pos.mpr hk).ne').const_mul _
theorem weights_total {M:ℕ}{D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(hm:0<M):
    (∑j:Fin M,weight D k j)=1 ∧ (∑j:Fin M,bulk D k j)=Real.sqrt k*(2*price D/3):=by
  let δ:=step D k M;let a:=start D k;let U:=cellI (M:=M) D k
  have dp:0<δ:=step_pos H ho hk hm;have S:=separated (M:=M) a dp
  have zero (t:ℝ)(hz:t∉⋃j,U j):rhoLevel D k t=0:=by
    apply outside_zero H ho hk
    have idx:index (M:=M) a dp t=none:=by
      cases eq:index (M:=M) a dp t with
      | none=>rfl
      | some j=>exact (hz (mem_iUnion.mpr ⟨j,idx_inside dp eq⟩)).elim
    have e:=idx_outside dp idx
    change t<start D k ∨ start D k+(M:ℝ)*step D k M≤t at e;simpa only [step_end hm] using e
  have part {f:ℝ→ℝ}(I:Integrable f)(Z:∀t,t∉⋃j,U j→f t=0):(∑j,∫t in U j,f t)=∫t,f t:=by
    rw [←integral_iUnion_fintype (s:=U) (fun _=>measurableSet_Ico) S (fun _=>I.integrableOn),setIntegral_eq_integral_of_forall_compl_eq_zero Z]
  exact ⟨(part (level_rho_int H ho hk) zero).trans (level_normalized H ho hk),
    (part (level_saddle_int H ho hk) (by intro t h;simp [zero t h,loss])).trans (level_saddle_value H ho hk)⟩
theorem weight_nonneg {M:ℕ}{D:Charges}(H:D.positive){k:ℝ}(hk:0<k)(j:Fin M):0≤weight D k j:=
  setIntegral_nonneg measurableSet_Ico (fun t _=>(level_point H hk t).density)
theorem cauchy_cell {u δ:ℝ}(dp:0<δ){r:ℝ→ℝ}(R:Integrable r)(S:Integrable (fun t=>r t^2)):
    (∫t in Ico u (u+δ),r t)^2/δ≤∫t in Ico u (u+δ),r t^2:=by
  let U:=Ico u (u+δ);let m:=∫t in U,r t;let c:=m/δ
  have cst:IntegrableOn (fun _:ℝ=>c^2) U:=integrableOn_const (hs:=measure_Ico_lt_top.ne)
  have mult:IntegrableOn (fun t=>2*c*r t) U:=R.integrableOn.const_mul _
  have sr:Integrable (fun t=>r t^2) (volume.restrict U):=S.integrableOn
  have mr:Integrable (fun t=>2*c*r t) (volume.restrict U):=mult
  have Z:Integrable (fun t=>r t^2-2*c*r t) (volume.restrict U):=sr.sub mr
  have sq:0≤∫t in U,(r t^2-2*c*r t+c^2):=setIntegral_nonneg measurableSet_Ico fun t _=>by nlinarith [sq_nonneg (r t-c)]
  rw [integral_add (μ:=volume.restrict U) (f:=fun t=>r t^2-2*c*r t) (g:=fun _=>c^2) Z cst,integral_sub (μ:=volume.restrict U) (f:=fun t=>r t^2) (g:=fun t=>2*c*r t) sr mr,
    integral_const_mul,setIntegral_const,show volume.real U=max δ 0 by simp [U,Real.volume_real_Ico],max_eq_left dp.le,smul_eq_mul] at sq
  change 0≤(∫t in U,r t^2)-2*c*m+δ*c^2 at sq
  change m^2/δ≤_;have alg:2*c*m-δ*c^2=m^2/δ:=by dsimp [c];field_simp <;>ring
  linarith
theorem cell_upper {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){u δ v:ℝ}(dp:0<δ)(hv:volt D v):
    let U:=Ico u (u+δ);let m:=∫t in U,rhoLevel D k t
    k*u*m*v+P D v*m^2/δ≤(∫t in U,loss D (k*t) (rhoLevel D k t) (phaseLevel D k t))+k*δ*max D.c D.a*m:=by
  intro U m;let r:=rhoLevel D k;let w:=phaseLevel D k;let C:=k*δ*max D.c D.a
  have R:Integrable r:=level_rho_int H ho hk;have S:=sq_integrable H ho hk
  have A:Integrable (fun t=>loss D (k*t) (r t) (w t)):=level_saddle_int H ho hk
  have rn(t:ℝ):0≤r t:=(level_point H hk t).density
  have sn:0≤D.sum:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.sum;positivity
  have point(t:ℝ)(ht:t∈U):((k*u*v)*r t+P D v*(r t)^2)≤loss D (k*t) (r t) (w t)+C*r t:=by
    have gap:=voltage_gap (level_point H hk t) hv
    have pos:=mul_nonneg (mul_nonneg (div_nonneg sn (by norm_num:0≤(2:ℝ))) (sq_nonneg (r t))) (sq_nonneg (v-w t))
    have ang:loss D (k*t) (r t) v≤loss D (k*t) (r t) (w t):=sub_nonneg.mp (pos.trans gap)
    have d:|u-t|≤δ:=by apply abs_le.mpr;constructor <;>linarith [ht.1,ht.2]
    have bound:(u-t)*v≤δ*max D.c D.a:=by apply (le_abs_self _).trans;rw [abs_mul];exact mul_le_mul d (voltage_abs hv) (abs_nonneg _) dp.le
    change _≤_+k*δ*max D.c D.a*r t;unfold loss at ang ⊢;nlinarith only [ang,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound hk.le) (rn t)]
  have int:=setIntegral_mono_on ((R.const_mul (k*u*v)).add (S.const_mul (P D v))).integrableOn (A.add (R.const_mul C)).integrableOn measurableSet_Ico point
  change (∫t in U,(k*u*v)*r t+P D v*(r t)^2)≤∫t in U,loss D (k*t) (r t) (w t)+C*r t at int
  rw [integral_add (μ:=volume.restrict U) (f:=fun t=>(k*u*v)*r t) (g:=fun t=>P D v*(r t)^2) (R.const_mul _).integrableOn (S.const_mul _).integrableOn,
    integral_add (μ:=volume.restrict U) (f:=fun t=>loss D (k*t) (r t) (w t)) (g:=fun t=>C*r t) A.integrableOn (R.const_mul _).integrableOn,integral_const_mul,integral_const_mul,integral_const_mul] at int
  have c:=mul_le_mul_of_nonneg_left (cauchy_cell (u:=u) dp R S) (P_nonneg H ho hv)
  change P D v*(m^2/δ)≤P D v*(∫t in U,(r t)^2) at c
  change k*u*v*m+P D v*(∫t in U,(r t)^2)≤(∫t in U,loss D (k*t) (r t) (w t))+C*m at int
  change k*u*m*v+P D v*m^2/δ≤(∫t in U,loss D (k*t) (r t) (w t))+C*m
  linear_combination int+c
#print axioms weights_total
#print axioms cell_upper
end AdS4CFT3.Twisted.FlavorCertificate

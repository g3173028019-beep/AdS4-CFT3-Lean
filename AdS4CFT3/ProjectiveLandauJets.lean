import AdS4CFT3.ProjectiveLandauMonomials
/-! Linear regularity domain for the local divergence operator. First
derivatives, differentiated radial currents and angular covariant derivatives
are genuinely differentiable on the regular cell, so differentiation of finite
biform expansions does not rely on totalized deriv being linear everywhere. -/
noncomputable section
namespace AdS4CFT3.ProjectiveLandauJets
open ToricGram ProjectiveKKMetric ProjectiveLandauWaves ProjectiveLandauOperator ProjectiveLandauMonomials Filter Complex
open scoped BigOperators Topology
def R {n:ℕ} (f:Fun n):Prop:=∀t p,Regular t→∀i,DifferentiableAt ℝ (fun s=>f (move t i s) p) 0
def A {n:ℕ} (f:Fun n):Prop:=∀t p,Regular t→∀i,DifferentiableAt ℝ (fun s=>f t (move p i s)) 0
structure Smooth {n:ℕ} (q:ℝ) (f:Fun n):Prop where
  r:R f
  a:A f
  rr:∀t p,Regular t→∀i,DifferentiableAt ℝ (fun s=>current f i (move t i s) p) 0
  aa:∀j,A (cov q f j)
def EqOn {n:ℕ} (f g:Fun n):Prop:=∀t p,Regular t→f t p=g t p
theorem current_congr {n:ℕ} {f g:Fun n} (e:EqOn f g) (i:Fin n):EqOn (current f i) (current g i):=by
  intro t p H;unfold current;congr 1;funext j;congr 1;exact Filter.EventuallyEq.deriv_eq (f₁:=fun s=>f (move t j s) p) (f:=fun s=>g (move t j s) p) ((regular_near H j).mono (fun s hs=>e _ p hs))
theorem cov_congr {n:ℕ} (q:ℝ) {f g:Fun n} (e:EqOn f g) (i:Fin n):EqOn (cov q f i) (cov q g i):=by intro t p H;simp only [cov,dp,fun x=>e t x H]
theorem smooth_congr {n:ℕ} {q:ℝ} {f g:Fun n} (e:EqOn f g) (h:Smooth q g):Smooth q f where
  r t p H i:=(h.r t p H i).congr_of_eventuallyEq ((regular_near H i).mono (fun s hs=>e _ p hs))
  a t p H i:=(h.a t p H i).congr_of_eventuallyEq (Eventually.of_forall (fun s=>e _ _ H))
  rr t p H i:=(h.rr t p H i).congr_of_eventuallyEq ((regular_near H i).mono (fun s hs=>current_congr e i _ _ hs))
  aa j t p H i:=(h.aa j t p H i).congr_of_eventuallyEq (Eventually.of_forall (fun _=>cov_congr q e j _ _ H))
theorem wave_smooth {n:ℕ} (q u:ℝ) (d m:Vec n):Smooth q (wave u d m) where
  r t p H i:=(wave_radial u d m t p H i).differentiableAt
  a t p _ i:=(wave_angular u d m t p i).differentiableAt
  rr t p H i:=by
    have V:HasDerivAt (fun s=>4*(d i-D u d*(move t i s i))) (-4*D u d) 0:=by simpa using ((hasDerivAt_const (0:ℝ) (d i)).fun_sub ((line t i i).const_mul (D u d))).const_mul 4
    exact (V.ofReal_comp.fun_mul (wave_radial u d m t p H i)).differentiableAt.congr_of_eventuallyEq ((regular_near H i).mono (fun s hs=>C u d m _ p hs i))
  aa j t p _ i:=by simpa only [wave_cov] using ((wave_angular u d m t p i).const_mul (I*(shifted t m q j:ℂ))).differentiableAt
theorem mon_smooth {n:ℕ} (q:ℝ) (a b:Fin (n+1)→ℕ):Smooth q (mon a b):=smooth_congr (lift_eq a b) (wave_smooth _ _ _ _)
theorem add_current {n:ℕ} {f g:Fun n} (F:R f) (G:R g) (i:Fin n):EqOn (current (f+g) i) (current f i+current g i):=by
  intro t p H;change (∑j,_*deriv (fun s=>f (move t j s) p+g (move t j s) p) 0)=_+_
  simp only [fun j=>deriv_fun_add (F t p H j) (G t p H j),current,dt,mul_add,Finset.sum_add_distrib]
theorem add_cov {n:ℕ} (q:ℝ) {f g:Fun n} (F:A f) (G:A g) (i:Fin n):EqOn (cov q (f+g) i) (cov q f i+cov q g i):=by
  intro t p H;change deriv (fun s=>f t (move p i s)+g t (move p i s)) 0-_*(_+_)=_+_
  rw [deriv_fun_add (F t p H i) (G t p H i)];unfold cov dp;ring
theorem add_smooth {n:ℕ} {q:ℝ} {f g:Fun n} (F:Smooth q f) (G:Smooth q g):Smooth q (f+g) where
  r t p H i:=(F.r t p H i).fun_add (G.r t p H i)
  a t p H i:=(F.a t p H i).fun_add (G.a t p H i)
  rr t p H i:=((F.rr t p H i).fun_add (G.rr t p H i)).congr_of_eventuallyEq ((regular_near H i).mono (fun s hs=>add_current F.r G.r i _ _ hs))
  aa j t p H i:=((F.aa j t p H i).fun_add (G.aa j t p H i)).congr_of_eventuallyEq (Eventually.of_forall (fun _=>add_cov q F.a G.a j _ _ H))
theorem lap_add {n:ℕ} {q:ℝ} {f g:Fun n} (F:Smooth q f) (G:Smooth q g):EqOn (lap q (f+g)) (lap q f+lap q g):=by
  intro t p H
  have r (i):dt (current (f+g) i) i t p=dt (current f i) i t p+dt (current g i) i t p:=by
    rw [dt,Filter.EventuallyEq.deriv_eq (f₁:=fun s=>current (f+g) i (move t i s) p) (f:=fun s=>current f i (move t i s) p+current g i (move t i s) p) ((regular_near H i).mono (fun s hs=>add_current F.r G.r i _ _ hs)),deriv_fun_add (F.rr t p H i) (G.rr t p H i)];rfl
  have a (i j):cov q (cov q (f+g) j) i t p=cov q (cov q f j) i t p+cov q (cov q g j) i t p:=(cov_congr q (add_cov q F.a G.a j) i t p H).trans (add_cov q (F.aa j) (G.aa j) i t p H)
  simp only [Pi.add_apply,lap,radial,angular,r,a,mul_add,Finset.sum_add_distrib];ring
theorem sm_current {n:ℕ} (c:ℂ) {f:Fun n} (F:R f) (i:Fin n):EqOn (current (c • f) i) (c • current f i):=by
  intro t p H
  simp only [current,dt,Pi.smul_apply,smul_eq_mul,fun j=>deriv_const_mul c (F t p H j),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;ring
theorem sm_cov {n:ℕ} (c:ℂ) (q:ℝ) {f:Fun n} (F:A f) (i:Fin n):EqOn (cov q (c • f) i) (c • cov q f i):=by
  intro t p H;simp only [cov,dp,Pi.smul_apply,smul_eq_mul,deriv_const_mul c (F t p H i)];ring
theorem sm_smooth {n:ℕ} (c:ℂ) {q:ℝ} {f:Fun n} (F:Smooth q f):Smooth q (c • f) where
  r t p H i:=(F.r t p H i).const_mul c
  a t p H i:=(F.a t p H i).const_mul c
  rr t p H i:=((F.rr t p H i).const_mul c).congr_of_eventuallyEq ((regular_near H i).mono (fun _ hs=>sm_current c F.r i _ _ hs))
  aa j t p H i:=((F.aa j t p H i).const_mul c).congr_of_eventuallyEq (Eventually.of_forall (fun _=>sm_cov c q F.a j _ _ H))
set_option maxHeartbeats 500000 in
theorem lap_smul {n:ℕ} (c:ℂ) {q:ℝ} {f:Fun n} (F:Smooth q f):EqOn (lap q (c • f)) (c •lap q f):=by
  intro t p H
  have r (i):dt (current (c • f) i) i t p=c*dt (current f i) i t p:=by
    rw [dt,Filter.EventuallyEq.deriv_eq (f₁:=fun s=>current (c • f) i (move t i s) p) (f:=fun s=>c*current f i (move t i s) p) ((regular_near H i).mono (fun s hs=>sm_current c F.r i _ _ hs)),deriv_const_mul c (F.rr t p H i)];rfl
  have a (i j):cov q (cov q (c • f) j) i t p=c*cov q (cov q f j) i t p:=(cov_congr q (sm_cov c q F.a j) i t p H).trans (sm_cov c q (F.aa j) i t p H)
  simp only [Pi.smul_apply,smul_eq_mul,lap,radial,angular,r,a,mul_add,Finset.mul_sum]
  exact congrArg₂ (·+·) rfl (Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>mul_left_comm _ c _)))
end AdS4CFT3.ProjectiveLandauJets
#print axioms AdS4CFT3.ProjectiveLandauJets.mon_smooth
#print axioms AdS4CFT3.ProjectiveLandauJets.lap_add
#print axioms AdS4CFT3.ProjectiveLandauJets.lap_smul

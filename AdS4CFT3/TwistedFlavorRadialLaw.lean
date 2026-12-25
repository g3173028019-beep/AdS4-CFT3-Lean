import AdS4CFT3.TwistedFlavorSupportedTests
import AdS4CFT3.TwistedFlavorCoreMass
import AdS4CFT3.TwistedFlavorSoftCutoff
import AdS4CFT3.TwistedFlavorTrueBarycenter
/-! # The unequal-flavor Bethe eigenvalue law from actual finite roots
All bounded continuous radial statistics converge to the explicit generally
nonuniform three-piece BHZ density. Assumptions permit coinciding flavors
and collapsed tails. Neither a spacing ansatz nor convergence of input
empirical measures is assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate RadialBethe
open scoped Topology
theorem genuine_radial_law {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)){f:ℝ→ℝ}(hf:Continuous f){B:ℝ}(bd:∀t,|f t|≤B):
    Tendsto (fun N=>empirical (position (w N)) f) atTop (𝓝 (average (sortedD p η) k f)):=by
  let D:=sortedD p η;have H:D.positive:=sorted_pos h;have ho:D.ordered:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have bp:0≤B:=(abs_nonneg _).trans (bd 0)
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let e:=ε/(8*(B+1));have den:0<8*(B+1):=by linarith
  have ee:0<e:=div_pos ep den
  have ident:(8*(B+1))*e=ε:=by dsimp [e];field_simp [den.ne']
  obtain ⟨n,ng⟩:=((core_mass H ho kp).eventually_const_lt (show 1-e<1 by linarith)).exists
  let u:=clip D k n;let g:=fun t=>f t*u t;let X:=fun N=>position (w N)
  have uc:Continuous u:=clip_cont H ho k n;have gc:Continuous g:=hf.mul uc
  have ur(t:ℝ):u t∈Set.Icc 0 1:=clip_range H ho kp n t
  have ub(t:ℝ):|u t|≤1:=by rw [abs_of_nonneg (ur t).1];exact (ur t).2
  have gb(t:ℝ):|g t|≤B:=by dsimp [g];rw [abs_mul];exact (mul_le_mul_of_nonneg_left (ub t) (abs_nonneg _)).trans (by simpa using bd t)
  have uo(t:ℝ)(o:t<start D k ∨ stop D k≤t):u t=0:=clip_out o n
  have go(t:ℝ)(o:t<start D k ∨ stop D k≤t):g t=0:=by simp [g,uo t o]
  have us(t:ℝ):(u t)^2≤(n:ℝ)*P D (phaseLevel D k t):=clip_sq H ho kp n t
  have gs(t:ℝ):(g t)^2≤(B^2*(n:ℝ))*P D (phaseLevel D k t):=by
    have ff:(f t)^2≤B^2:=by simpa using pow_le_pow_left₀ (abs_nonneg (f t)) (bd t) 2
    change (f t*u t)^2≤_;rw [mul_pow,mul_assoc]
    exact mul_le_mul ff (us t) (sq_nonneg _) (sq_nonneg _)
  have Ul:=supported_test_limit hk h w S uc (Nat.cast_nonneg n) zero_le_one ub uo us
  have Gl:=supported_test_limit hk h w S gc (mul_nonneg (sq_nonneg B) (Nat.cast_nonneg n)) bp gb go gs
  have eq:0<ε/4:=by linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),Ul.eventually_const_lt (show average D k u-e<average D k u by linarith),Metric.tendsto_nhds.mp Gl (ε/4) eq] with N hn un gn
  change average D k u-e<empirical (X N) u at un
  change 1-e<average D k u at ng
  rw [Real.dist_eq] at gn ⊢
  have one:=empirical_soft hn (X N) f u bd ur
  have two:=average_soft H ho kp hf uc bd ur
  have l:B*(1-empirical (X N) u)≤B*(2*e):=mul_le_mul_of_nonneg_left (by linarith) bp
  have r:B*(1-average D k u)≤B*e:=mul_le_mul_of_nonneg_left (by linarith) bp
  change |empirical (X N) g-average D k g|<ε/4 at gn
  change |empirical (X N) f-empirical (X N) g|≤_ at one
  change |average D k f-average D k g|≤_ at two
  rw [abs_sub_comm] at two
  calc
    |empirical (X N) f-average D k f|≤|empirical (X N) f-empirical (X N) g|+|empirical (X N) g-average D k g|+|average D k g-average D k f|:=
      (abs_sub_le _ (average D k g) _).trans (add_le_add (abs_sub_le _ (empirical (X N) g) _) le_rfl)
    _<ε:=by nlinarith only [one.trans l,two.trans r,gn,ident,ee,ep,mul_nonneg bp ee.le]
theorem physical_radial_law {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)){f:ℝ→ℝ}(hf:Continuous f){B:ℝ}(bd:∀t,|f t|≤B):
    Tendsto (fun N=>(∑i,f ((gaugeU (Baryonic.physicalPoint k η (w N)) (low i)).im/Real.sqrt N))/(N:ℝ)) atTop
      (𝓝 (∫t:ℝ,f t*rhoLevel (sortedD p η) k t)):=by
  simp_rw [←radius_observable];exact genuine_radial_law hk h w S hf bd
#print axioms genuine_radial_law
#print axioms physical_radial_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

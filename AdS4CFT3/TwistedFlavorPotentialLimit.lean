import AdS4CFT3.TwistedFlavorLiminf
import AdS4CFT3.TwistedFlavorCloudBound
import AdS4CFT3.TwistedFlavorRoundedCells
/-! # Genuine unequal-flavor large-rank Bethe potential, including thick tails
Both inequalities start with the finite physical four-dilogarithm and CS
potential. The upper bound uses equal-spaced recovery blocks with angular
cyclic Jensen; the lower bound uses the positive true Hessian and the
sharp spotwise density dual. The conclusion is for the canonical
physical Bethe vacuum; it is not a dominance statement for the sum. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
theorem genuine_finite_upper {N M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hm:0<M)(hn:0<N)(h:Independent.allowed p η){w:Point N}(S:Baryonic.State p (levelTime k hk) η w):
    let D:=sortedD p η;let δ:=step D k M;let d:=Real.sqrt N
    vacuumValue k p η w≤2*μk D k/3+3*(k:ℝ)*δ*max D.c D.a+
    (((M:ℝ)+1)/(N:ℝ)*meshSensitivity D k M+2*Vbound/d+
      d*(Vbound*Real.exp (-(d*FlavorCertificate.gap M δ)))):=by
  intro D δ d
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have H:D.positive:=sorted_pos h;have ho:D.ordered:=sorted_order p η;have dp:0<δ:=step_pos H ho kp hm
  let m:=weight (M:=M) D k;let j0:Fin M:=⟨0,hm⟩;let s:=count j0 N m
  have tot:∑j,s j=N:=count_total j0 N (weight_nonneg H kp) (weights_total H ho kp hm).1
  obtain ⟨v,V,ub⟩:=cloud_upper hk hn h S s tot (start D k) dp
  have cells:=rounded_cells H ho kp hm hn j0 v V
  let A:=∑j:Fin M,((k:ℝ)*base (start D k) δ j*((s j:ℝ)/(N:ℝ))*v j+((s j:ℝ)/(N:ℝ))^2/δ*P D (v j))
  change vacuumValue k p η w≤A+2*(k:ℝ)*δ*max D.c D.a+2*Vbound/d+d*(Vbound*Real.exp (-(d*FlavorCertificate.gap M δ))) at ub
  change A≤Real.sqrt k*(2*price D/3)+k*δ*max D.c D.a+((M:ℝ)+1)/N*meshSensitivity D k M at cells
  unfold μk;linarith
theorem scaled_cross_vanish {γ:ℝ}(hg:0<γ):
    Tendsto (fun N:ℕ=>Real.sqrt N*(Vbound*Real.exp (-(Real.sqrt N*γ)))) atTop (𝓝 0):=by
  have sn:Tendsto (fun N:ℕ=>Real.sqrt N) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have y:Tendsto (fun N:ℕ=>Real.sqrt N*γ) atTop atTop:=(tendsto_mul_const_atTop_of_pos hg).2 sn
  have l:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp y
  have e:=l.const_mul (Vbound/γ);rw [mul_zero] at e
  apply e.congr;intro n;dsimp;rw [pow_one];field_simp [hg.ne'] <;>ring
theorem genuine_limsup {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η){ε:ℝ}(he:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,Baryonic.State p (levelTime k hk) η w→
      vacuumValue k p η w≤2*μk (sortedD p η) k/3+ε:=by
  let D:=sortedD p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have e:0<ε/2:=by linarith
  have ml:Tendsto (fun M:ℕ=>3*(k:ℝ)*step D k M*max D.c D.a) atTop (𝓝 0):=by simpa using ((step_zero D k).const_mul (3*(k:ℝ))).mul_const (max D.c D.a)
  obtain ⟨M,mp,ma⟩:=((eventually_gt_atTop (0:ℕ)).and (ml.eventually_lt_const e)).exists
  let δ:=step D k M;have hg:=FlavorCertificate.gap_pos M (step_pos (sorted_pos h) (sorted_order p η) kp mp)
  have sn:Tendsto (fun N:ℕ=>Real.sqrt N) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have z₁:Tendsto (fun N:ℕ=>((M:ℝ)+1)/(N:ℝ)*meshSensitivity D k M) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=(M:ℝ)+1)).div_atTop tendsto_natCast_atTop_atTop).mul_const (meshSensitivity D k M)
  have z₂:Tendsto (fun N:ℕ=>2*Vbound/Real.sqrt N) atTop (𝓝 0):=(tendsto_const_nhds (x:=2*Vbound)).div_atTop sn
  have z₃:=scaled_cross_vanish hg
  have z:Tendsto (fun N:ℕ=>((M:ℝ)+1)/(N:ℝ)*meshSensitivity D k M+2*Vbound/Real.sqrt N+Real.sqrt N*(Vbound*Real.exp (-(Real.sqrt N*FlavorCertificate.gap M δ)))) atTop (𝓝 0):=by simpa only [add_zero] using ((z₁.add z₂).add z₃)
  filter_upwards [eventually_gt_atTop (0:ℕ),z.eventually_lt_const e] with N hn zN;intro w S
  have E:=genuine_finite_upper hk mp hn h S
  change vacuumValue k p η w≤2*μk D k/3+3*(k:ℝ)*δ*max D.c D.a+_ at E
  change 3*(k:ℝ)*δ*max D.c D.a<ε/2 at ma
  change vacuumValue k p η w≤2*μk D k/3+ε;linarith
theorem genuine_flavor_limit {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)):
    Tendsto (fun N=>vacuumValue k p η (w N)) atTop (𝓝 (2*μk (sortedD p η) k/3)):=by
  apply Metric.tendsto_nhds.mpr;intro ε he;have hp:0<ε/2:=by linarith
  filter_upwards [genuine_liminf hk h hp,genuine_limsup hk h hp] with N L U
  rw [Real.dist_eq,abs_lt];constructor <;>linarith [L (w N) (S N),U (w N) (S N)]
theorem on_physical_chamber {k:ℕ}(hk:0<k)(p:Region){η:ℝ}(h:Independent.allowed p η):
    ∃z:∀N,Point N,(∀N,Baryonic.fullActive k p η (z N)) ∧
    Tendsto (fun N=>physical (chemical p η) k (z N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (2*μk (sortedD p η) k/3)):=by
  have tp:0<(levelTime k hk:ℝ):=inv_pos.mpr (by exact_mod_cast hk)
  choose w S using (fun N:ℕ=>(Baryonic.threeFlavorState N p tp h).exists)
  refine ⟨fun N=>Baryonic.physicalPoint k η (w N),?_,genuine_flavor_limit hk h w S⟩
  intro N;obtain ⟨z,A,_⟩:=Baryonic.fullPositiveCanonical N k hk p h
  have eq:z=Baryonic.physicalPoint k η (w N):=Baryonic.fullInj p (by exact_mod_cast hk.ne':(k:ℝ)≠0) η A.1 (Baryonic.physical_window k (S N)) (funext fun i=>(A.2.1 i).trans (Baryonic.logPhysical hk (S N) i).symm)
  change Baryonic.fullActive k p η (Baryonic.physicalPoint k η (w N));rw [←eq];exact A
#print axioms genuine_flavor_limit
#print axioms on_physical_chamber
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

import AdS4CFT3.TwistedFlavorSplitTangent
import AdS4CFT3.TwistedFlavorTrueBarycenter
/-! # A non-baryonic magnetic response from the true finite saddle
The smaller SU(2) flavor split has a supporting hyperplane even when its
open gauge-angle chamber moves. Use the original transfer logarithms, then
take two-sided difference quotients of the already established Bethe value. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
def alphaMoment {N:ℕ}(p:Region)(w:Point N):ℝ:=
  (∑i,∑j,alphaSlope p (orderedGap (rpart w) i j) (apart w i+apart w j))/((N:ℝ)*Real.sqrt N)
theorem split_supergradient {N k:ℕ}{p p':Region}(hk:0<k)(hn:0<N)(b:p.β≤π/2)(A:p.α≤p.β)(A':p'.α≤p'.β)(B:p'.β=p.β)
    {η:ℝ}{w y:Point N}(S:Baryonic.State p (levelTime k hk) η w)(T:Baryonic.State p' (levelTime k hk) η y):
    vacuumValue k p' η y≤vacuumValue k p η w+alphaMoment p w*(p'.α-p.α):=by
  let r:=rpart w;let a:=apart w;let u:=apart y;let d:=fun i=>u i-a i
  let g:=fun i j=>radK p (orderedGap r i j) (a i+a j)
  let L:=fun i j=>alphaSlope p (orderedGap r i j) (a i+a j)
  have sym(i j):g i j=g j i:=by dsimp [g];rw [gap_symm,add_comm]
  have rs(i):(∑j,g i j)=(k:ℝ)*r i:=by
    have e:=Baryonic.radialEq S i;change r i=(k:ℝ)⁻¹*(∑j,radK p (r i-r j) (a i+a j)) at e
    have kp:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    rw [Finset.sum_congr rfl (g:=fun j=>radK p (r i-r j) (a i+a j)) (by intro j _;exact force_gap p r i j (Baryonic.halfOk S i j))]
    field_simp [kp] at e;linarith
  have cmp(i j):pair p' r u i j≤pair p r a i j-g i j*(d i+d j)+L i j*(p'.α-p.α):=by
    have e:=split_tangent b A A' B (Baryonic.halfOk S i j) (Baryonic.halfOk T i j) (orderedGap r i j)
    have eq:u i+u j-(a i+a j)=d i+d j:=by unfold d;ring
    change V p' _ _≤V p _ _-_ * _+_ at e ⊢;rw [←eq];exact e
  have cmpS:=sum_le_sum (s:=Finset.univ) (fun i _=>sum_le_sum (s:=Finset.univ) (fun j _=>cmp i j))
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul] at cmpS
  rw [symmetric_double_sum sym] at cmpS;simp_rw [rs,mul_assoc,←Finset.mul_sum] at cmpS
  have lin:(∑i,r i*(u i-η/2))=(∑i,r i*(a i-η/2))+∑i,r i*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  have step:energy p' k η r u≤energy p k η r a+(∑i,∑j,L i j)*(p'.α-p.α)/2:=by
    unfold energy;nlinarith only [cmpS,congrArg (fun x:ℝ=>(k:ℝ)*x) lin]
  have e:= (saddle_min hk T r).trans step
  have np:0≤(N:ℝ)*Real.sqrt N:=by positivity
  unfold vacuumValue;rw [true_bethe_potential hk S,true_bethe_potential hk T]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num:0≤(2:ℝ))) np).trans_eq
  unfold alphaMoment;dsimp [L,r,a];ring
def splitD (x β η:ℝ):Charges:=⟨π/2+η-x,π/2+η+x,π/2-η-β,π/2-η+β⟩
def alphaResponse (D:Charges)(k:ℝ):ℝ:=μk D k/3*(1/D.b-1/D.a)
theorem splitValue_deriv {p:Region}{η:ℝ}(h:Independent.allowed p η)(k:ℝ):
    HasDerivAt (fun x=>2*μk (splitD x p.β η) k/3) (alphaResponse (sortedD p η) k) p.α:=by
  let D:=sortedD p η;have H:D.positive:=sorted_pos h
  have A:HasDerivAt (fun x=>(splitD x p.β η).a) (-1) p.α:=(hasDerivAt_id' p.α).const_sub _
  have B:HasDerivAt (fun x=>(splitD x p.β η).b) 1 p.α:=(hasDerivAt_id' p.α).const_add _
  have C:HasDerivAt (fun x=>(splitD x p.β η).c) 0 p.α:=hasDerivAt_const _ _
  have E:HasDerivAt (fun x=>(splitD x p.β η).d) 0 p.α:=hasDerivAt_const _ _
  have prod:HasDerivAt (fun x=>(splitD x p.β η).prod) ((D.a-D.b)*D.c*D.d) p.α:=by
    apply (((A.mul B).mul C).mul E).congr_deriv;change ((-1*D.b+D.a*1)*D.c+D.a*D.b*0)*D.d+D.a*D.b*D.c*0=(D.a-D.b)*D.c*D.d;ring
  have P:0<2*D.prod:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.prod;positivity
  have μp:0<price D:=price_pos H
  have μ:HasDerivAt (fun x=>price (splitD x p.β η)) (2*((D.a-D.b)*D.c*D.d)/(2*price D)) p.α:=(prod.const_mul 2).sqrt P.ne'
  apply (((μ.const_mul (Real.sqrt k)).const_mul 2).div_const 3).congr_deriv
  have sq:(price D)^2=2*(D.a*D.b*D.c*D.d):=Real.sq_sqrt P.le
  change 2*(Real.sqrt k*(2*((D.a-D.b)*D.c*D.d)/(2*price D)))/3=Real.sqrt k*price D/3*(1/D.b-1/D.a)
  field_simp [μp.ne',H.1.ne',H.2.1.ne'];linear_combination (Real.sqrt k)*(D.b-D.a)*sq
theorem genuine_split_log_law {k:ℕ}(hk:0<k){p:Region}(aa:0<p.α)(ab:p.α<p.β)(b:p.β≤π/2){η:ℝ}(h:Independent.allowed p η)
    (w:∀N,Point N)(S:∀N,Baryonic.State p (levelTime k hk) η (w N)):
    Tendsto (fun N=>alphaMoment p (w N)) atTop (𝓝 (alphaResponse (sortedD p η) k)):=by
  let U:=Ioo 0 (min p.β (η+π/2))
  have oh:η> -(π/2)+p.α:=h.1
  have ax:p.α∈U:=⟨aa,lt_min ab (by linarith)⟩
  let param:=fun x:ℝ=>if e:x∈U then (⟨x,p.β,e.1.le,p.β0,by have z:=lt_min_iff.mp e.2;linarith [z.1]⟩:Region) else p
  have edata(x:ℝ)(e:x∈U):(param x).α=x ∧ (param x).β=p.β:=by simp [param,e]
  have allow(x:ℝ)(e:x∈U):Independent.allowed (param x) η:=by
    have z:=lt_min_iff.mp e.2;obtain ⟨a,b⟩:=edata x e
    change -(π/2)+(param x).α<η ∧ η<π/2-(param x).β;rw [a,b];exact ⟨by linarith [z.2],h.2⟩
  have eqp:param p.α=p:=by obtain ⟨a,b⟩:=edata _ ax;cases p;cases h':param _;simp_all
  let W:=fun N x=>chosen N hk (param x) η;let F:=fun N x=>vacuumValue k (param x) η (W N x)
  have tp:0<(levelTime k hk:ℝ):=inv_pos.mpr (by exact_mod_cast hk)
  have WE(N:ℕ):W N p.α=w N:=by
    apply (Baryonic.threeFlavorState N p tp h).unique _ (S N)
    simpa only [W,eqp] using (chosen_state N hk (allow _ ax))
  apply slope_probe (U:=U) (F:=F) isOpen_Ioo ax (splitValue_deriv h k)
  · intro x ex;have e:(sortedD (param x) η)=splitD x p.β η:=by unfold sortedD splitD;rw [(edata x ex).1,(edata x ex).2]
    rw [←e];exact genuine_flavor_limit hk (allow x ex) _ (fun N=>chosen_state N hk (allow x ex))
  · intro x ex;filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    have z:=lt_min_iff.mp ex.2;have E:=edata x ex
    have A':(param x).α≤(param x).β:=by rw [E.1,E.2];exact z.1.le
    have g:=split_supergradient hk hn b ab.le A' E.2 (S N) (chosen_state N hk (allow x ex))
    change vacuumValue k (param x) η _≤vacuumValue k (param p.α) η (W N p.α)+_*(x-p.α)
    rw [WE,eqp];rw [E.1] at g;exact g
#print axioms genuine_split_log_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

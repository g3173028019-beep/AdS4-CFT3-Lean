import AdS4CFT3.TwistedFlavorClosedSaddle
/-! # Uniform angular Jensen gap, including both physical flavor walls
The exact dilogarithmic kernel is continuous at a collision even when
its angular derivative diverges there. Strict secants in the open
window plus the mean value theorem handle the closed endpoints. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Filter Chamber Chamber.Homotopy Independent RadialBethe
def markJ (p:Region)(s x y:ℝ):ℝ:=V p s ((x+y)/2)-(V p s x+V p s y)/2
theorem markJ_comm (p:Region)(s x y:ℝ):markJ p s x y=markJ p s y x:=by unfold markJ;rw [add_comm x y,add_comm (V p s x)]
theorem jensen_strict {p:Region}{s x y:ℝ}(sn:0≤s)(X:x∈Icc (lower p) (upper p))(Y:y∈Icc (lower p) (upper p))(ne:x≠y):0<markJ p s x y:=by
  have run(a b:ℝ)(A:a∈Icc (lower p) (upper p))(B:b∈Icc (lower p) (upper p))(ab:a<b):0<markJ p s a b:=by
    let m:=(a+b)/2;have am:a<m:=by unfold m;linarith
    have mb:m<b:=by unfold m;linarith
    have U:Continuous (V p s):=V_angle_cont p sn
    have L(z:ℝ)(h:z∈Ioo a m):allowed p z:=⟨A.1.trans_lt h.1,(h.2.trans mb).trans_le B.2⟩
    have R(z:ℝ)(h:z∈Ioo m b):allowed p z:=⟨A.1.trans_lt (am.trans h.1),h.2.trans_le B.2⟩
    obtain ⟨l,hl,l'⟩:=exists_hasDerivAt_eq_slope (V p s) (fun q=> -radK p s q) am U.continuousOn (fun z hz=>V_q (L z hz) s)
    obtain ⟨r,hr,r'⟩:=exists_hasDerivAt_eq_slope (V p s) (fun q=> -radK p s q) mb U.continuousOn (fun z hz=>V_q (R z hz) s)
    have a':=angular_mono p s (L _ hl) (R _ hr) (hl.2.trans hr.1)
    have le':(-radK p s l)*(m-a)=V p s m-V p s a:=by exact (eq_div_iff (sub_ne_zero.mpr am.ne')).mp l'
    have re':(-radK p s r)*(b-m)=V p s b-V p s m:=by exact (eq_div_iff (sub_ne_zero.mpr mb.ne')).mp r'
    have E:b-m=m-a:=by unfold m;ring
    rw [E] at re';have G:=mul_lt_mul_of_pos_right a' (sub_pos.mpr am)
    change 0<V p s m-(V p s a+V p s b)/2;nlinarith only [le',re',G]
  rcases lt_or_gt_of_ne ne with h|h
  · exact run x y X Y h
  · rw [markJ_comm];exact run y x Y X h
theorem jensen_nn {p:Region}{s x y:ℝ}(sn:0≤s)(X:x∈Icc (lower p) (upper p))(Y:y∈Icc (lower p) (upper p)):0≤markJ p s x y:=by
  by_cases h:x=y
  · subst y;unfold markJ;rw [show (x+x)/2=x by ring];linarith
  · exact (jensen_strict sn X Y h).le
theorem V_joint (p:Region):Continuous (fun z:ℝ×ℝ=>V p (max 0 z.1) z.2):=by
  have one(g:ℝ→ℝ)(h:Continuous g):Continuous (fun z:ℝ×ℝ=>radial (g z.2) (-(max 0 z.1))):=by
    have maps:MapsTo (fun z:ℝ×ℝ=>(max 0 z.1,g z.2)) univ {x:ℝ×ℝ|0≤x.1}:=fun z _=>show (0:ℝ)≤max 0 z.1 from le_max_left ..
    have c:Continuous (fun z:ℝ×ℝ=>(max 0 z.1,g z.2)):=(continuous_const.max continuous_fst).prodMk (h.comp continuous_snd)
    exact continuousOn_univ.mp (ContinuousOn.comp (g:=fun z:ℝ×ℝ=>radial z.2 (-z.1)) (f:=fun z:ℝ×ℝ=>(max 0 z.1,g z.2)) disk_cont c.continuousOn maps)
  exact (((one (cPlus p) (by unfold cPlus;fun_prop)).add (one (cMinus p) (by unfold cMinus;fun_prop))).sub (one (aMinus p) (by unfold aMinus;fun_prop))).sub (one (aPlus p) (by unfold aPlus;fun_prop))
def markSpace (p:Region)(e:ℝ):Set (ℝ×ℝ×ℝ):=
  (Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (lower p) (upper p) ×ˢ Set.Icc (lower p) (upper p))) ∩ {z|e≤|z.2.1-z.2.2|}
def markFun (p:Region)(z:ℝ×ℝ×ℝ):ℝ:=markJ p (max 0 z.1) z.2.1 z.2.2
theorem space_compact (p:Region)(e:ℝ):IsCompact (markSpace p e):=by
  have A:IsCompact (Set.Icc (0:ℝ) 1):=isCompact_Icc
  have B:IsCompact (Set.Icc (lower p) (upper p)):=isCompact_Icc
  have c₁:Continuous (fun z:ℝ×ℝ×ℝ=>z.2.1):=continuous_fst.comp continuous_snd
  have c₂:Continuous (fun z:ℝ×ℝ×ℝ=>z.2.2):=continuous_snd.comp continuous_snd
  have F:IsClosed {z:ℝ×ℝ×ℝ|e≤|z.2.1-z.2.2|}:=isClosed_le continuous_const ((c₁.sub c₂).abs)
  exact (A.prod (B.prod B)).inter_right F
attribute [local irreducible] V in
theorem markFun_cont (p:Region):Continuous (markFun p):=by
  have con(g:ℝ×ℝ×ℝ→ℝ)(cg:Continuous g):Continuous (fun z:ℝ×ℝ×ℝ=>V p (max 0 z.1) (g z)):=by
    let F:=fun z:ℝ×ℝ×ℝ=>(z.1,g z);have h:Continuous F:=(show Continuous (fun z:ℝ×ℝ×ℝ=>z.1) from continuous_fst).prodMk cg
    exact Continuous.comp (g:=fun z:ℝ×ℝ=>V p (max 0 z.1) z.2) (f:=F) (V_joint p) h
  have l:Continuous (fun z:ℝ×ℝ×ℝ=>z.2.1):=continuous_fst.comp continuous_snd
  have r:Continuous (fun z:ℝ×ℝ×ℝ=>z.2.2):=continuous_snd.comp continuous_snd
  have m:=con (fun z=>(z.2.1+z.2.2)/2) ((l.add r).div_const 2)
  exact m.sub (((con _ l).add (con _ r)).div_const 2)
theorem uniform_jensen (p:Region){e:ℝ}(ep:0<e):
    ∃d>0,∀s∈Icc (0:ℝ) 1,∀x∈Icc (lower p) (upper p),∀y∈Icc (lower p) (upper p),e≤|x-y|→d≤markJ p s x y:=by
  let K:=markSpace p e
  have point(z:ℝ×ℝ×ℝ)(hz:z∈K):0<markFun p z:=by
    have x:z.2.1∈Set.Icc (lower p) (upper p):=hz.1.2.1
    have y:z.2.2∈Set.Icc (lower p) (upper p):=hz.1.2.2
    have far:e≤|z.2.1-z.2.2|:=hz.2
    have ne:z.2.1≠z.2.2:=by intro eq;rw [eq,sub_self,abs_zero] at far;linarith
    exact jensen_strict (le_max_left 0 z.1) x y ne
  by_cases non:K.Nonempty
  · obtain ⟨q,hq,m⟩:=(space_compact p e).exists_isMinOn non (markFun_cont p).continuousOn
    refine ⟨markFun p q,point q hq,?_⟩
    intro s hs x hx y hy dist;have mem:(s,x,y)∈K:=⟨⟨hs,hx,hy⟩,dist⟩
    have b:markFun p q≤markFun p (s,x,y):=m mem
    change _≤markJ p (max 0 s) x y at b;rwa [max_eq_right hs.1] at b
  · refine ⟨1,zero_lt_one,?_⟩;intro s hs x hx y hy dist
    exact (non ⟨(s,x,y),⟨⟨hs,hx,hy⟩,dist⟩⟩).elim
#print axioms uniform_jensen
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

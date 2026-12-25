import AdS4CFT3.MellinJet
/-! # Twist four: the genuine s=4 double pole and the surviving logarithm
For the Y11 projection the external Gamma kernel is z² times the twist-two
kernel. Both crossed exchanges are kept on their proper charts. -/
namespace AdS4CFT3.MellinTwistFourPole
open Filter Set Real MellinRCurrent MellinSpin MellinScalarTower MellinDoublePole
open BarnesProfile MellinExchangeMoment
open scoped Topology
noncomputable section
theorem pval4 {U:ℝ}(hU:0<U):powU U 4=(U:ℂ)^2:=by
  rw [←pval hU,pow_two];unfold powU;rw [←Complex.exp_add];congr 1;ring
theorem pderiv4 {U:ℝ}(hU:0<U):HasDerivAt (powU U) (((U:ℂ)^2*(log U:ℂ))/2) 4:=by
  have h:=(((hasDerivAt_id (4:ℂ)).div_const 2).mul_const (log U:ℂ)).cexp
  convert! h using 1
  change (U:ℂ)^2*(log U:ℂ)/2=powU U 4*(1/2*(log U:ℂ));rw [pval4 hU];ring
theorem gamma_pole : Tendsto (fun s:ℂ=>(s-4)^2*Complex.Gamma (1-s/2)^2) (𝓝[≠] 4) (𝓝 4):=by
  have hc:ContinuousAt (fun s:ℂ=>4*Complex.Gamma (3-s/2)^2/(1-s/2)^2) 4:=by
    have hg:ContinuousAt (fun s:ℂ=>Complex.Gamma (3-s/2)) 4:=Complex.continuousAt_Gamma_one.comp_of_eq (by fun_prop) (by norm_num)
    exact (continuousAt_const.mul (hg.pow 2)).div (by fun_prop) (by norm_num)
  have H:=hc.continuousWithinAt.tendsto (s:={(4:ℂ)}ᶜ);norm_num at H
  apply H.congr'
  have hn:∀ᶠ s in 𝓝 (4:ℂ),1-s/2≠0:=by
    have h:ContinuousAt (fun s:ℂ=>1-s/2) 4:=by fun_prop
    exact h.eventually_ne (by norm_num)
  filter_upwards [self_mem_nhdsWithin,hn.filter_mono nhdsWithin_le_nhds] with s hs ha
  have hb:2-s/2≠0:=by intro e;apply (show s≠4 from hs);linear_combination -2*e
  change 4*Complex.Gamma (3-s/2)^2/(1-s/2)^2=(s-4)^2*Complex.Gamma (1-s/2)^2
  apply (div_eq_iff (pow_ne_zero 2 ha)).2
  rw [show 3-s/2=(2-s/2)+1 by ring,Complex.Gamma_add_one _ hb,show 2-s/2=(1-s/2)+1 by ring,Complex.Gamma_add_one _ ha]
  ring
theorem amp_cont {t:ℂ}(ht:clean t)(hu:clean (-t))(l:ℂ):
    ContinuousAt (fun s:ℂ=>select (MellinTree.amplitude l s t (4-s-t))) 4:=by
  let s (v:ℂ):=v;let tc (v:ℂ):=t;let u (v:ℂ):=4-v-t
  have h4:clean (s 4):=⟨by convert MellinShift.regularEven 2 using 1 <;> norm_num [s],by norm_num [s],by norm_num [s]⟩
  have hu':clean (u 4):=by simpa [u] using hu
  have hsc:ContinuousAt s 4:=continuousAt_id
  have htc:ContinuousAt tc 4:=continuousAt_const
  have huc:ContinuousAt u 4:=by unfold u;fun_prop
  have M (x y z:ℂ):ContinuousAt (fun v=>MellinTree.amplitude l (s v) (tc v) (u v) x y z) 4:=
    (((econt hsc htc huc h4 l x y z).add (econt htc hsc huc ht l z y x)).add
        (econt huc htc hsc hu' l y x z)).add (MellinTreePole.ccont hsc htc huc l x y z)
  change ContinuousAt (fun v=>select (MellinTree.amplitude l (s v) (tc v) (u v))) 4
  simp only [select,R,MellinSinglet.components];fun_prop (disch:=exact M _ _ _)
def pref4 (l t s:ℂ):=outer t s*select (MellinTree.amplitude l s t (4-s-t))
theorem pre_cont {t:ℂ}(ht:clean t)(hu:clean (-t))(hr:0<(1+t/2).re)(l:ℂ):ContinuousAt (pref4 l t) 4:=by
  have hz:0<(1-(4-(4:ℂ)-t)/2).re:=by convert hr using 2 <;> ring
  have arg:ContinuousAt (fun s:ℂ=>1-(4-s-t)/2) 4:=by fun_prop
  have gg:ContinuousAt (fun s:ℂ=>Complex.Gamma (1-(4-s-t)/2)) 4:=(Complex.hasDerivAt_Gamma_of_re_pos hz).continuousAt.comp (f:=fun s:ℂ=>1-(4-s-t)/2) arg
  exact (continuousAt_const.mul (gg.pow 2)).mul (amp_cont ht hu l)
theorem logarithm {U:ℝ}(hU:0<U){t:ℂ}(ht:clean t)(hu:clean (-t))(hr:0<(1+t/2).re)(l:ℂ):
    Tendsto (fun s:ℂ=>(s-4)*(powU U s-(U:ℂ)^2)*Complex.Gamma (1-s/2)^2*pref4 l t s)
      (𝓝[≠] 4) (𝓝 (2*(U:ℂ)^2*(log U:ℂ)*pref4 l t 4)):=by
  have h:=hasDerivAt_iff_tendsto_slope.mp (pderiv4 hU)
  simp only [slope_fun_def_field,pval4 hU] at h
  have H:=(gamma_pole.mul h).mul ((pre_cont ht hu hr l).continuousWithinAt.tendsto (s:={(4:ℂ)}ᶜ))
  rw [show (4:ℂ)*((U:ℂ)^2*↑(log U)/2)*pref4 l t 4=2*(U:ℂ)^2*↑(log U)*pref4 l t 4 by ring] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with s hs
  change ((s-4)^2*Complex.Gamma (1-s/2)^2)*((powU U s-(U:ℂ)^2)/(s-4))*pref4 l t s=_
  field_simp [sub_ne_zero.mpr hs] <;>ring
theorem outer4 (v:ℝ):outer (line v) 4=(z (1/4) v)^2*K₀ v:=by
  have hn:line v/2≠0:=div_ne_zero (MellinAnomalous.qa v).2.1 (by norm_num)
  rw [outer,show 1-(4-(4:ℂ)-line v)/2=line v/2+1 by ring,Complex.Gamma_add_one _ hn,←kernel]
  unfold line;ring
theorem direct4 (t u:ℂ):D 4 t u=0:=by
  rw [(channels 4 t u).1,show F 4=0 by convert MellinShift.even_zero 1 using 1 <;> norm_num,mul_zero]
theorem contact4 (q:ℂ):MellinRCurrent.C 4 q (-q)=8*(π:ℂ):=by
  unfold MellinRCurrent.C select R MellinSinglet.components MellinTree.contact;ring
def pc (z:ℂ):=2*z^3/9+4*z^2/3+8*z/3
def px (z:ℂ):=4*z^2+16*z/3
theorem crossed4 {q:ℂ}(h₀:q≠0)(h₂:q+2≠0)(hr:Regular q):
    (q/2)^2*T 4 q (-q)=px (q/2)*F q+(π:ℂ)*pc (q/2) ∧
    (q/2)^2*U 4 (-q) q=px (q/2)*F q+(π:ℂ)*pc (q/2):=by
  have x:=parity q (4+q)
  constructor
  · rw [(channels 4 q (-q)).2.1,vector_closed h₀ hr,grav_closed h₀ h₂ hr]
    unfold px pc MellinSpin.A MellinSpin.B MellinSpin.C MellinWeights.N;field_simp [h₀,h₂];ring
  · rw [(channels 4 (-q) q).2.2,show -q-4= -(4+q) by ring,x.1,x.2,vector_closed h₀ hr,grav_closed h₀ h₂ hr]
    unfold px pc MellinSpin.A MellinSpin.B MellinSpin.C MellinWeights.N;field_simp [h₀,h₂];ring
#print axioms logarithm
#print axioms crossed4
end
end AdS4CFT3.MellinTwistFourPole

import AdS4CFT3.HydroSoundPolar
/-! # Independent, physically applied longitudinal metric and electric sources
For v=(h^t_t,a_t), all other boundary sources vanish, so the two gauge
invariants (EJL 52,53) are (-K h^t_t,K a_t) in horizon units. Solve the
*two* EJL UV equations 50,54 for π^t_t and π_t and the two infalling
amplitudes. Neither master coordinate is conflated with a physical source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
def cplus(a:ℝ)(p:E):=mix a p.1
def cminus(a:ℝ)(p:E):=mix a (Double.other a p).1
def gap(a:ℝ)(p:E):=cplus a p-cminus a p
def lin(c ν:ℂ)(v:E):=c*v.1/8-ν*v.2
def mode{a:ℝ}(ha:a<3)(p:E):=W ha p 0/ev ha p
def drive{a:ℝ}(ha:a<3)(ν:ℂ)(p:E)(v:E):E:=
 (-(4*K a p.1)/(3*gap a p)*(lin (cplus a p) ν v*mode ha p-lin (cminus a p) ν v*mode ha (Double.other a p)),
 (cminus a p*lin (cplus a p) ν v*mode ha p-cplus a p*lin (cminus a p) ν v*mode ha (Double.other a p))/(ν*gap a p)-(a:ℂ)*v.1/(2*ν))
def amp{a:ℝ}(ha:a<3)(ν:ℂ)(p:E)(v:E):=K a p.1*lin (cplus a p) ν v/ev ha p
def physicalRows{a:ℝ}(ha:a<3)(ν:ℂ)(p:E)(v obs:E)(R J:ℂ):Prop:=
 Hor.RN.UV.EJL a (K a p.1) (cplus a p) ν (-K a p.1*v.1) (K a p.1*v.2) obs.1 obs.2 0 v.1 (W ha p 0) (W1 ha p 0) p.2 R ∧
 Hor.RN.UV.EJL a (K a p.1) (cminus a p) ν (-K a p.1*v.1) (K a p.1*v.2) obs.1 obs.2 0 v.1 (W ha (Double.other a p) 0) (W1 ha (Double.other a p) 0) p.2 J
lemma src_lin(K c ν:ℂ)(v:E):Hor.RN.UV.src c ν (-K*v.1) (K*v.2)=K*lin c ν v:=by unfold Hor.RN.UV.src lin;ring
theorem forced_rows{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(hn:ν≠0){p:E}
 (u:IsUnit (S ha p))(o:IsUnit (S ha (Double.other a p)))(cp:cplus a p≠0)(cm:cminus a p≠0)(g:gap a p≠0)
 (ep:ev ha p≠0)(em:ev ha (Double.other a p)≠0)(v:E):
 physicalRows ha ν p v (drive ha ν p v) (amp ha ν p v) (amp ha ν (Double.other a p) v):=by
 have es:=physical_uv h ha u cp
 have et:=physical_uv h ha o cm
 have ko:=Double.sameK a p
 change Hor.RN.UV.source p.2 _ _=_ at et;rw[ko] at et
 have r:amp ha ν p v*W ha p 0=K a p.1*lin (cplus a p) ν v*mode ha p:=by unfold amp mode;ring
 have j:amp ha ν (Double.other a p) v*W ha (Double.other a p) 0=K a p.1*lin (cminus a p) ν v*mode ha (Double.other a p):=by unfold amp mode;rw[ko];change _*lin (cminus a p) ν v/_*_= _;ring
 have den:cplus a p-cminus a p≠0:=g
 constructor
 · constructor
   · rw[r];unfold drive Hor.RN.UV.resp Hor.RN.UV.localTerm;dsimp only;unfold gap;field_simp[hn,den] <;> ring
   · rw[es,src_lin];unfold amp;field_simp[ep]
 · constructor
   · rw[j];unfold drive Hor.RN.UV.resp Hor.RN.UV.localTerm;dsimp only;unfold gap;field_simp[hn,den] <;> ring
   · rw[et,src_lin];unfold amp;rw[ko];change _*lin (cminus a p) ν v/_*_= _;field_simp[em]
theorem sourcefree_rows{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(hn:ν≠0){p:E}(u:IsUnit (S ha p))(cp:cplus a p≠0)
 (g:gap a p≠0)(hk:K a p.1≠0)(ep:ev ha p=0)(n:W ha p 0≠0):
 ∃v:E,v.1≠0 ∧ physicalRows ha ν p 0 v 1 0:=by
 let e:=W ha p 0
 let Z:E:=(-4*e/(3*gap a p),cminus a p*e/(ν*K a p.1*gap a p))
 have den:cplus a p-cminus a p≠0:=g
 have so:=physical_uv h ha u cp
 refine ⟨Z,div_ne_zero (mul_ne_zero (by norm_num) n) (mul_ne_zero (by norm_num) g),?_,?_⟩
 · constructor
   · change 1*e=Hor.RN.UV.resp _ _ _ Z.1 Z.2+Hor.RN.UV.localTerm _ _ _ _ _
     unfold Hor.RN.UV.resp Hor.RN.UV.localTerm Z gap;dsimp only;change _= _+(_*(0:ℂ)-_*0);field_simp[hk,hn,den] <;> ring
   · rw[so,ep];simp[Hor.RN.UV.src]
 · constructor
   · unfold Hor.RN.UV.resp Hor.RN.UV.localTerm Z;dsimp only;change _= _+(_*(0:ℂ)-_*0);field_simp[hk,hn,g] <;> ring
   · simp[Hor.RN.UV.src]
end AdS4CFT3.Planar.Hydro.Sound

import AdS4CFT3.MellinEvenKKTomoRows
import AdS4CFT3.MellinEvenKKWardKernel
import AdS4CFT3.MellinD6MixedTomography
/-! # Full first-threshold KK tensor tomography

Two actual mixed Barnes measurements distinguish the entire six-component
Mellin amplitude at s=p, for every even external KK charge p≥6. This is
injectivity, not an assumption of independent physical Wilson coefficients.
The endpoint p=4 is covered by the adjacent-chart residue in the separate
2244 tomography theorem. No assertion is made for later twists. -/
namespace AdS4CFT3.MellinEvenKKTomography
open MellinWard MellinD6MixedWard MellinEvenKKThreshold MellinEvenKKLocality MellinEvenKKTomoRows
open MellinEvenKKSupport
noncomputable section
theorem kill {n:ℕ}(hn:0<n)(a:Fin 4→ℂ)(c:Fin 8→ℂ)
    (hi:c 6=0 ∧ c 7=0)(s:c 2=0)(t:c 4=0)(W:∀v,JH (H n) (xp a) (yp c) v=0):
    yp c=fun _=>0:=by
  let h:=H n
  have non (i j:ℕ)(u:0 < i)(v:0 < j):(-4:ℂ)*((h+i)*(4*h+j))≠0:=by
    have b1:h+i≠0:=by simpa only [Nat.cast_one,one_mul] using pos (n:=n) 1 i u
    have b2:4*h+j≠0:=by exact_mod_cast pos (n:=n) 4 j v
    exact mul_ne_zero (by norm_num) (mul_ne_zero b1 b2)
  have x: (4*h+5)*(4*h+7)*c 0=0:=by simpa only [scalarRow,s,t,mul_zero,sub_zero,add_zero] using scalar hn a c hi W
  have c0:c 0=0:=(mul_eq_zero.mp x).resolve_left (mul_ne_zero (by exact_mod_cast pos (n:=n) 4 5 (by decide))
    (by exact_mod_cast pos (n:=n) 4 7 (by decide)))
  obtain ⟨_,r₂,r₄,r₆⟩:=rows h a c hi W
  have c5:c 5=0:=by
    have e:-4*((h+3)*(4*h+7))*c 5=0:=by unfold row₆ at r₆;rw [t] at r₆;linear_combination r₆
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast non 3 7 (by decide) (by decide))
  have c3:c 3=0:=by
    have e:-4*((h+2)*(4*h+5))*c 3=0:=by unfold row₄ at r₄;rw [s,t,c5] at r₄;linear_combination r₄
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast non 2 5 (by decide) (by decide))
  have c1:c 1=0:=by
    have e:-4*((h+1)*(4*h+3))*c 1=0:=by unfold row₂ at r₂;rw [s,t,c5,c3,c0] at r₂;linear_combination r₂
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast non 1 3 (by decide) (by decide))
  funext v;simp [yp,s,t,c0,c1,c3,c5,hi.1,hi.2]
structure Contact (n:ℕ)(M:Amp) where
  loc : Local (tag n M)
  ward : Input n M
  reg : MellinD6MixedTomography.Regular (tag n M)
theorem rcont {n:ℕ}{M:Amp}(F:Contact n M):Continuous (fun v=>MellinRCurrent.R (sh n M v)):=by
  have y:Continuous (fun v=>(sh n M v).xy):=by
    rw [show (fun u=>(sh n M u).xy)=(fun u=>F.loc.PY.eval u) from funext F.loc.xy]
    exact F.loc.PY.continuous
  have z:Continuous (fun v=>(sh n M v).xz):=by
    have eq (u:ℂ):(sh n M u).xz=(sh n M (-u)).xy:=by rw [(forms F.loc u).2.2,(forms F.loc (-u)).2.1]
    rw [show (fun u=>(sh n M u).xz)=(fun u=>(sh n M (-u)).xy) from funext eq]
    exact y.comp continuous_neg
  exact ((y.add z).div_const 2).add (((continuous_const.mul (F.reg.yy.add F.reg.zz)).add F.reg.yz).div_const 18)
theorem same_low {n:ℕ}{M N:Amp}(F:Contact n M)(G:Contact n N)(m₀:measurement n 0 M=measurement n 0 N)
    (m₂:measurement n 2 M=measurement n 2 N):F.loc.PY.coeff 2=G.loc.PY.coeff 2 ∧ F.loc.PY.coeff 4=G.loc.PY.coeff 4:=by
  have f:=MellinEvenKKData.invert n F.loc F.ward (rcont F)
  have g:=MellinEvenKKData.invert n G.loc G.ward (rcont G)
  have e:F.loc.PY.coeff 4=G.loc.PY.coeff 4:=by rw [f.1,g.1,m₂]
  exact ⟨by rw [f.2,g.2,m₀,e],e⟩
theorem zeroQuad {n:ℕ}{M:Amp}(F:Contact n M)(v:ℂ):(sh n M v).yy=0 ∧ (sh n M v).yz=0 ∧ (sh n M v).zz=0:=by
  have e:=quad F.ward
  exact ⟨extend n _ (fun _=>0) F.reg.yy continuous_const (fun u g=>(e u g).1) v,
    extend n _ (fun _=>0) F.reg.yz continuous_const (fun u g=>(e u g).2.1) v,
    extend n _ (fun _=>0) F.reg.zz continuous_const (fun u g=>(e u g).2.2) v⟩
theorem injective {n:ℕ}(hn:0<n){M N:Amp}(F:Contact n M)(G:Contact n N)
    (m₀:measurement n 0 M=measurement n 0 N)(m₂:measurement n 2 M=measurement n 2 N):
    ∀v,sh n M v=sh n N v:=by
  obtain ⟨low2,low4⟩:=same_low F G m₀ m₂
  let a:Fin 4→ℂ:=fun i=>F.loc.PX.coeff (2*i.val)-G.loc.PX.coeff (2*i.val)
  let c:Fin 8→ℂ:=fun i=>F.loc.PY.coeff i-G.loc.PY.coeff i
  have x (u:ℂ):xp a u=(sh n M u).xx-(sh n N u).xx:=by simp only [(forms F.loc u).1,(forms G.loc u).1,xp,a];ring
  have y (u:ℂ):yp c u=(sh n M u).xy-(sh n N u).xy:=by simp only [(forms F.loc u).2.1,(forms G.loc u).2.1,yp,c];ring
  have ej (v:ℂ)(g:Regular n v):JH (H n) (xp a) (yp c) v=0:=by
    have w:=MellinEvenKKThreshold.equation F.ward v g
    have w':=MellinEvenKKThreshold.equation G.ward v g
    linear_combination (norm:=(simp only [JH,x,y];ring)) w - w'
  have global:=everywhere n a c ej
  have yy:=kill hn a c (highest n a c ej) (sub_eq_zero.mpr low2) (sub_eq_zero.mpr low4) global
  have py (u:ℂ):(sh n M u).xy=(sh n N u).xy:=by apply sub_eq_zero.mp;rw [←y,yy]
  have px:F.loc.PX=G.loc.PX:=by
    apply MellinEvenKKWardKernel.polynomials hn
    have xx:(fun u=>F.loc.PX.eval u-G.loc.PX.eval u)=xp a:=by funext u;rw [x,F.loc.xx,G.loc.xx]
    intro v;rw [xx,←yy];exact global v
  intro v
  have xz (f:Amp)(D:Local (tag n f)):(sh n f v).xz=(sh n f (-v)).xy:=by rw [(forms D v).2.2,(forms D (-v)).2.1]
  obtain ⟨fy,fm,fz⟩:=zeroQuad F v
  obtain ⟨gy,gm,gz⟩:=zeroQuad G v
  exact MellinD6MixedTomography.quad_ext _ _ (by rw [F.loc.xx,G.loc.xx,px]) (py v)
    (by rw [xz M F.loc,xz N G.loc,py]) (fy.trans gy.symm) (fm.trans gm.symm) (fz.trans gz.symm)
#print axioms injective
end
end AdS4CFT3.MellinEvenKKTomography

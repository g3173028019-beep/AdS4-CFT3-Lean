import AdS4CFT3.MellinD6TwistFourCut
/-! # The on-shell mixed Ward identity constrains the unknown 2244 D⁶R⁴ contact

Only polynomial locality (total degree at most seven implies the displayed
one-variable bounds), t/u Bose crossing, and the usual N=8 Ward identities
are input. No mixed OPE coefficients, bulk Wilson coefficients, flat-space
limit or assumed spin cutoff enter the Ward selection rule. -/
namespace AdS4CFT3.MellinD6MixedWard
open MellinWard MellinR4Vertex Polynomial
noncomputable section
abbrev Amp:=ℂ→ℂ→Quad ℂ
def lift (M:Amp)(s t:ℂ):Quad ℂ:=times (1-s/2) (M s (1+t))
def on (M:Amp)(v:ℂ):=M 4 (1+2*v)
def Good (v:ℂ):Prop:=v≠0 ∧ v≠1
/-- The polynomial gamma-density factor is derived in MellinR4Vertex.density.
We only require the two Ward equations on the shared twist-four shell. -/
structure Ward (M:Amp):Prop where
  first:∀v b:ℂ,Good v→ward₀ (lift M) 4 (2*v) b=0
  second:∀v b:ℂ,Good v→ward₁ (lift M) 4 (2*v) b=0
structure Local (M:Amp) where
  PX : Polynomial ℂ
  PY : Polynomial ℂ
  dx:PX.natDegree≤7
  dy:PY.natDegree≤7
  xx:∀v,(on M v).xx=PX.eval v
  xy:∀v,(on M v).xy=PY.eval v
  crossing:∀v,on M (-v)=swap (on M v)
def yp (c:Fin 8→ℂ)(v:ℂ):=c 0+c 1*v+c 2*v^2+c 3*v^3+c 4*v^4+c 5*v^5+c 6*v^6+c 7*v^7
def xp (a:Fin 4→ℂ)(v:ℂ):=a 0+a 1*v^2+a 2*v^4+a 3*v^6
theorem expand₇ (p:ℂ[X])(hp:p.natDegree≤7)(v:ℂ):p.eval v=yp (fun i=>p.coeff i) v:=by
  rw [Polynomial.eval_eq_sum_range' (n:=8) (by omega)]
  norm_num [Finset.sum_range_succ,yp]
theorem forms {M:Amp}(D:Local M)(v:ℂ):
    (on M v).xx=xp (fun i=>D.PX.coeff (2*i.val)) v ∧
    (on M v).xy=yp (fun i=>D.PY.coeff i) v ∧
    (on M v).xz=yp (fun i=>D.PY.coeff i) (-v):=by
  have x: (on M (-v)).xx=(on M v).xx:=by simpa only [swap] using congrArg Quad.xx (D.crossing v)
  have y: (on M (-v)).xy=(on M v).xz:=by simpa only [swap] using congrArg Quad.xy (D.crossing v)
  have xy:=expand₇ D.PY D.dy
  constructor
  · rw [D.xx, D.xx] at x
    rw [D.xx,expand₇ D.PX D.dx v];simp only [expand₇ D.PX D.dx] at x
    simp [yp,xp] at x ⊢
    linear_combination -x/2
  · exact ⟨(D.xy v).trans (xy v),y.symm.trans ((D.xy _).trans (xy _))⟩
theorem quadratic {M:Amp}(W:Ward M){v:ℂ}(g:Good v):
    (on M v).yy=0 ∧ (on M v).yz=0 ∧ (on M v).zz=0:=by
  have e (b:ℂ):ward₀ (lift M) 4 (2*v) b=
    -2*(b^2*(on M v).yy+b*(b-1)*(on M v).yz+(b-1)^2*(on M v).zz):=by
    simp [ward₀,a00,a10,a20,a11,r20,lift,times,on] <;> ring
  have a:=W.first v 1 g;have b:=W.first v 0 g;have c:=W.first v (-1) g
  rw [e] at a b c
  exact ⟨by linear_combination -a/2,by linear_combination a/4+b-c/4,by linear_combination -b/2⟩
def J (X Y:ℂ→ℂ)(v:ℂ):=
  -2*v^2*(X v+Y v)+(v-1)*((4*v-4)*X (v-1)+(2*v-1)*Y (v-1))-2*(v-2)^2*X (v-2)
theorem equation {M:Amp}(W:Ward M){v:ℂ}(g:Good v):
    J (fun u=>(on M u).xx) (fun u=>(on M u).xy) v=0:=by
  have h:=W.second v 1 g
  have y:=(quadratic W g).1
  have v₀:=g.1;have v₁:=sub_ne_zero.mpr g.2
  have d:2-2*v≠0:=by intro z;apply g.2;linear_combination -z/2
  have d':-2*v+2≠0:=by simpa only [sub_eq_add_neg,add_comm,neg_mul] using d
  have v₀':-2*v≠0:=mul_ne_zero (by norm_num) v₀
  have rr : r10 (2*v) (-2*v)=(v-1)^2/v^2:=by unfold r10;field_simp [v₀];ring
  have rr' : r20 (2*v) (-2*v)=(v-2)^2/v^2:=by
    unfold r20
    rw [show 2-2*v= -2*v+2 by ring,mul_comm (-2*v+2),mul_div_mul_right _ _ d']
    field_simp [v₀];ring
  have eq: (v-1)*J (fun u=>(on M u).xx) (fun u=>(on M u).xy) v=
      -(v^2)*ward₁ (lift M) 4 (2*v) 1:=by
    unfold ward₁
    dsimp only
    rw [show 4-(4:ℂ)-2*v= -2*v by ring,rr,rr']
    simp only [lift,times,a10,a20,a11,b00,b01,b02,r20,J,on]
    rw [show 1+2*(v-1)=1+(2*v-2) by ring,show 1+2*(v-2)=1+(2*v-4) by ring]
    dsimp only [on] at y;rw [y]
    norm_num
    field_simp [v₀,v₁];ring_nf
  rw [h,mul_zero] at eq;exact (mul_eq_zero.mp eq).resolve_left v₁

set_option maxHeartbeats 1900000 in
/-- The ninth forward sample is used only to extract the two leading
coefficients of a polynomial of degree at most eight. Equivalently,
the coefficients of (v−1)^8 and (v−1)^7 are −17 c₇ and −15 c₆−72 c₇. -/
theorem leading (a:Fin 4→ℂ)(c:Fin 8→ℂ)
    (h:∀v:ℂ,Good v→J (xp a) (yp c) v=0):c 6=0 ∧ c 7=0:=by
  have e2:=h 2 ⟨by norm_num,by norm_num⟩
  have e3:=h 3 ⟨by norm_num,by norm_num⟩
  have e4:=h 4 ⟨by norm_num,by norm_num⟩
  have e5:=h 5 ⟨by norm_num,by norm_num⟩
  have e6:=h 6 ⟨by norm_num,by norm_num⟩
  have e7:=h 7 ⟨by norm_num,by norm_num⟩
  have e8:=h 8 ⟨by norm_num,by norm_num⟩
  have e9:=h 9 ⟨by norm_num,by norm_num⟩
  have e10:=h 10 ⟨by norm_num,by norm_num⟩
  have e8top : -685440*c 7=0:=by
    linear_combination (norm:=(norm_num [J,xp,yp] <;> ring)) e2-8*e3+28*e4-56*e5+70*e6-56*e7+28*e8-8*e9+e10
  have e7top : -604800*c 6-2903040*c 7=0:=by
    linear_combination (norm:=(norm_num [J,xp,yp] <;> ring)) -44*e2+344*e3-1176*e4+2296*e5-2800*e6+2184*e7-1064*e8+296*e9-36*e10
  have g:c 7=0:=by linear_combination -e8top/685440
  exact ⟨by linear_combination -e7top/604800-24*g/5,g⟩

theorem selection {M:Amp}(D:Local M)(W:Ward M){v:ℂ}(hv:Good v):
    MellinRCurrent.R (on M v)=D.PY.coeff 0+D.PY.coeff 2*v^2+D.PY.coeff 4*v^4:=by
  let a:Fin 4→ℂ:=fun i=>D.PX.coeff (2*i.val)
  let c:Fin 8→ℂ:=fun i=>D.PY.coeff i
  have x:(fun u=>(on M u).xx)=xp a:=funext fun u=>(forms D u).1
  have y:(fun u=>(on M u).xy)=yp c:=funext fun u=>(forms D u).2.1
  have T:=leading a c (fun u g=>by rw [←x,←y];exact equation W g)
  have z:=quadratic W hv;have A:=forms D v
  change D.PY.coeff 6=0 ∧ D.PY.coeff 7=0 at T
  simp only [MellinRCurrent.R,z.1,z.2.1,z.2.2,A.2.1,A.2.2,yp]
  norm_num [T.1,T.2];ring
#print axioms selection

end
end AdS4CFT3.MellinD6MixedWard

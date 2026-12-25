import AdS4CFT3.MellinMixedExchange
/-! # Direct 2244 Barnes projection at the common leading double-trace twist
The external spacing is t=1+2z, u=1−2z; the s-Gamma product contributes
the sign opposite to the 2222 twist-four logarithm. No mixed OPE data enter. -/
namespace AdS4CFT3.MellinMixedBarnes
open Real MeasureTheory Filter Set BarnesProfile BarnesFirst MellinExchangeMoment MellinQuadrature
open MellinTwistFour MellinTwistFourTransform MellinTwistFourMoments MellinRisingTransform MellinLegendre
open MellinProjection MellinAllSpin MellinTwistFourAll MellinMixedExchange
open scoped Topology
noncomputable section
def outerMix (t s:ℂ):=Complex.Gamma (3/2-t/2)^2*Complex.Gamma (3/2-(6-s-t)/2)^2
theorem kout (v:ℝ):outerMix (1+line v) 4= (z (1/4) v)^2*K₀ v:=by
  rw [←MellinTwistFourPole.outer4];unfold outerMix MellinDoublePole.outer
  rw [show (3:ℂ)/2-(1+line v)/2=1-line v/2 by ring,
    show (3:ℂ)/2-(6-4-(1+line v))/2=1-(4-4-line v)/2 by ring]
theorem mixed_pole:Tendsto (fun s:ℂ=>(s-4)^2*Complex.Gamma (2-s/2)*Complex.Gamma (1-s/2)) (𝓝[≠] 4) (𝓝 (-4)):=by
  have h:ContinuousAt (fun s:ℂ=>1-s/2) 4:=by fun_prop
  have hn:∀ᶠ s in 𝓝 (4:ℂ),1-s/2≠0:=h.eventually_ne (by norm_num)
  have H:=MellinTwistFourPole.gamma_pole.mul (h.continuousWithinAt.tendsto (s:={(4:ℂ)}ᶜ))
  norm_num at H;apply H.congr';filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with s hs
  rw [show (2:ℂ)-s/2=(1-s/2)+1 by ring,Complex.Gamma_add_one _ hs];ring
def polyK (p:List ℚ):=add (scale (-96) (Zp (Zp (Zp p)))) (add (scale (-352) (Zp (Zp p))) (scale (-512) (Zp p)))
def mK (n:ℕ):=add (scale (-320) (Zp (Zp (MellinTwistFour.left n)))) (polyK (MellinTwistFour.pair n))
def mX (n:ℕ):=scale (-1024) (Zp (MellinTwistFour.pair n))
def R (n:ℕ):ℚ:=moment 1 0 (mK n)-moment 2 0 (mX n)
def point (n:ℕ)(v:ℝ):ℂ:=
  let q:=line v;let v':=z (1/4) v;
  outerMix (1+q) 4*(binomC (v'-1) n*(MellinRCurrent.select (direct q)+MellinRCurrent.select (tchan q))+
       binomC (-v'-1) n*MellinRCurrent.select (uchan q))
theorem cr (v:ℝ):
    z (1/4) v^2*(2048*cross (line v))= -1024*z (1/4) v*MellinScalarTower.F (line v)+
      (π:ℂ)*(-96*z (1/4) v^3-352*z (1/4) v^2-512*z (1/4) v):=by
  have h:= (MellinAnomalous.qa v).2.1
  have hn:z (1/4) v≠0:=by intro e;apply h;rw [line,e];ring
  unfold cross line;field_simp [hn];ring
theorem reduce (n:ℕ)(v:ℝ):point n v=(π:ℂ)*(evalAt (z (1/4) v) 0 (mK n)*B₀ v)+evalAt (z (1/4) v) 0 (mX n)*Bx v:=by
  have h:=MellinAnomalous.qa v;have a:=y₁₁ h.2.1 h.1
  simp only [point,kout,a.1,a.2.1,a.2.2,mK,mX,polyK,Zp,MellinTwistFour.pair,MellinTwistFour.left,MellinTwistFour.right,eval_add,eval_scale,eval_z,eval_taylor,B₀,Bx]
  push_cast;simp only [one_mul,neg_one_mul]
  linear_combination (K₀ v*(binomC (z (1/4) v-1) n+binomC (-z (1/4) v-1) n))*cr v
theorem quadR (n:ℕ):B (point n)=(π:ℂ)*(R n:ℂ):=by
  let f (v:ℝ):=evalAt (z (1/4) v) 0 (mK n)*B₀ v;let g (v:ℝ):=evalAt (z (1/4) v) 0 (mX n)*Bx v
  have E:point n=fun v=>(π:ℂ)*f v+g v:=funext (reduce n)
  have Q:B (fun y=>(π:ℂ)*f y+g y)=(π:ℂ)*B f+B g:=by
    unfold B;rw [integral_add ((integrand B₀ ki 0 (mK n)).const_mul _) (integrand Bx xi 0 (mX n)),integral_const_mul];ring
  rw [E,Q];dsimp only [f,g];rw [(exact_quadrature _).1,(exact_quadrature _).2,R];push_cast;ring
def M:Lin:=(-96:ℚ) • Λ 1 3+(-352:ℚ) • Λ 1 2+(-512:ℚ) • Λ 1 1+(512:ℚ) • Λ (1/2) 1
def Lm:Lin:=(-320:ℚ) • Λ 1 2+M
theorem reductions (n:ℕ):R n=Lm ((Polynomial.X-1)^n)+M ((-1)^n*geom n):=by
  have m:moment 2 0 (mX n)=L (1/2) (φ 0 (mX n))/2:=by rw [(MellinAllSpin.moments _ _).2];ring
  rw [R,←(MellinAllSpin.moments 0 (mK n)).1,m]
  have q:φ 0 (MellinTwistFour.left n)=(Polynomial.X-1)^n:=(towers n).1
  simp only [mK,mX,polyK,MellinTwistFour.pair,Zp,φ_scale,φ_add,φ_z,q,φ_right,
    L_C_mul,map_add,Z_add,Λ,M,Lm,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Module.End.pow_apply,Function.iterate_succ_apply',Function.iterate_zero_apply,smul_eq_mul,
    show ∀p:Polynomial ℚ,zL p=Z p from fun p=>rfl];ring
def projected (j:ℕ):ℚ:=∑k∈Finset.range (j+3),anti (j+3) k*R (j+2-k)
theorem closed_mix (j:ℕ)(hj:Even j):N (j+3)*projected j=1024/(2*((j:ℚ)+3)+1):=by
  let h:=j+3;have ho:Odd h:=by obtain ⟨k,hk⟩:=hj;exact ⟨k+1,by dsimp [h];omega⟩
  have eq:N h*projected j=Lm (Lp h)+M (Rp h):=by
    have E₁:=MellinTwistFourAll.project h (fun n=>(Polynomial.X-1)^n) Lm
    have E₂:=MellinTwistFourAll.project h (fun n=>(-1)^n*geom n) M
    change _=Lm (slice h (fun n=>(Polynomial.X-1)^n))+M (slice h (fun n=>(-1)^n*geom n))
    rw [←E₁,←E₂,projected];simp only [h,Nat.add_one_sub_one,reductions,mul_add,Finset.sum_add_distrib] <;>ring
  have num:=numerator h ho
  have ev (p:Polynomial ℚ)(hp:(1-Polynomial.X)*p=1+leg h):Λ 1 2 p=0 ∧ M p=256*S (1/2) h:=by
    have a:S 1 h=0:=(ones (j+2)).1;have b:S 2 h=0:=(ones (j+1)).2;have c:S 3 h=0:=zero₃ j
    have t:=step h hp (by norm_num:0<(1:ℚ));have tt:=twice h hp (by norm_num:0<(1:ℚ));have ttt:=thrice h hp (by norm_num:0<(1:ℚ))
    have f:=step h hp (by norm_num:0<(1/2:ℚ));norm_num [a,b,c] at t tt ttt f
    change L 1 (Z (Z p))=0 ∧ (-96*L 1 (Z (Z (Z p)))+-352*L 1 (Z (Z p))+-512*L 1 (Z p)+512*L (1/2) (Z p))=256*S (1/2) h
    rw [t,tt,ttt,f];constructor <;>ring
  rw [show N (j+3)*projected j=N h*projected j from rfl,eq]
  change (-320)*Λ 1 2 (Lp h)+M (Lp h)+M (Rp h)=_
  rw [(ev _ num.1).1,(ev _ num.1).2,(ev _ num.2).2,half];dsimp [h];push_cast;ring
theorem mixed_integral (j:ℕ)(hj:Even j):
    (∑k∈Finset.range (j+3),(anti (j+3) k:ℂ)*B (point (j+2-k)))=
    (π:ℂ)*(1024/((2*((j:ℂ)+3)+1)*(N (j+3):ℂ))):=by
  have proj: (∑k∈Finset.range (j+3),(anti (j+3) k:ℂ)*B (point (j+2-k)))=(π:ℂ)*(projected j:ℂ):=by
    simp only [projected,quadR,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
  rw [proj];have hn:=N_ne (j+3)
  have e:projected j=1024/((2*((j:ℚ)+3)+1)*N (j+3)):=by
    have h:=closed_mix j hj;field_simp [hn] at h ⊢;linear_combination h
  rw [e];push_cast;ring
#print axioms mixed_integral
end
end AdS4CFT3.MellinMixedBarnes

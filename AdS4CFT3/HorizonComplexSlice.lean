import AdS4CFT3.HorizonComplexUV
import AdS4CFT3.HorizonFrobeniusCenter
/-! # The joint complex UV map is the actual continuation of the infalling data
Its central M is nonzero. The exact special-frequency solution fixes
the K-directional derivative of A without differentiating the resolvent. -/
noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor.UV
open Joint
def pt(k x:ℝ):E:=((k:ℂ),(x:ℂ))
def freqR(k x:ℝ):=k^2/6+x
lemma fq(k x:ℝ):freq (pt k x)=((freqR k x:ℝ):ℂ):=by simp[freq,pt,freqR]
lemma sk(k x:ℝ):toSK (pt k x)=(((freqR k x:ℝ):ℂ),(k:ℂ)):=by apply Prod.ext <;> simp [toSK,pt,freqR]
lemma rwnd{k x:ℝ}(h:close (pt k x)):Frob.Window ((freqR k x:ℝ):ℂ) (k:ℂ):=by
  have e:=region (small (by norm_num : (0:ℝ)<1/16) ctr h)
  rw[sk] at e;exact e
lemma vy(k x:ℝ):value (pt k x)=(Frob.Y (freqR k x) k 0:ℂ):=by
  rw[value,sk];unfold uv Frob.Y Frob.z;simpa using (Frob.real_mom 0 (freqR k x) k 1).symm
lemma py{k x:ℝ}(w:Frob.Window ((freqR k x:ℝ):ℂ) (k:ℂ)):slope (pt k x)=(Frob.P (freqR k x) k 0:ℂ):=by
  have E:=Frob.euler 0 (t:=(1:ℂ)) w (by norm_num)
  change (1:ℂ)*Frob.zp _ _ 1=Frob.mom 1 _ _ 1 at E;rw[one_mul] at E
  rw[slope,sk];unfold uv Frob.P;simp only [sub_zero,Complex.ofReal_one,Complex.ofReal_neg,E]
  exact congrArg Neg.neg (by simpa using (Frob.real_mom 1 (freqR k x) k 1).symm)
lemma ar{k x:ℝ}(w:Frob.Window ((freqR k x:ℝ):ℂ) (k:ℂ)):
 A (pt k x)=(Frob.ev (freqR k x) k 0:ℂ):=by
  rw[A,py w,fq,vy];unfold Frob.ev Darboux.even Master.den Master.ff Darboux.special
  simp [pt] <;> ring
lemma mr{k x:ℝ}(w:Frob.Window ((freqR k x:ℝ):ℂ) (k:ℂ)):
 M (pt k x)=(Frob.realM (freqR k x) k:ℂ):=by rw[M,py w,vy];simp [pt,Frob.realM]
lemma br{k x:ℝ}(w:Frob.Window ((freqR k x:ℝ):ℂ) (k:ℂ)):B (pt k x)=(Frob.ep (freqR k x) k 0:ℂ):=by
  rw[B,mr w];unfold Frob.ep Darboux.one Darboux.x Master.den Darboux.special;unfold Frob.realM
  simp only [pt,Prod.snd,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_zero,mul_zero,add_zero]
  unfold freqR;push_cast;ring
lemma central_close:close centre:=by rw[close,centre_sk];exact mem_ball_self (by norm_num)
lemma central_real:centre=pt (-3) 0:=by apply Prod.ext <;> simp [centre,pt]
lemma starF:freqR (-3) 0=Paths.star:=by norm_num [freqR,Paths.star]
lemma real_axis{k:ℝ}(h:close (pt k 0)):A (pt k 0)= -((k:ℂ)^2/3)*((k:ℂ)+3):=by
  have w:=rwnd h
  rw[ar w]
  have e:freqR k 0=Darboux.special k:=by simp[freqR,Darboux.special]
  rw[e] at w ⊢;rw[Frob.along_real w];unfold Darboux.special;push_cast;ring
lemma centre_A:A centre=0:=by rw[central_real,real_axis (central_real ▸ central_close)];norm_num
lemma centre_M:M centre=((-9*OddK.core 0:ℝ):ℂ):=by
  have w:=rwnd (central_real ▸ central_close);rw[central_real,mr w,starF,Frob.cM]
lemma centre_M_ne:M centre≠0:=by rw[centre_M];apply Complex.ofReal_ne_zero.mpr;exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
lemma centre_B:B centre=0:=by simp[B,centre]
lemma centre_N:N centre=0:=by rw[N,centre_A,mul_zero]
lemma centre_S:S centre=0:=by rw[S,centre_B,centre_A,mul_zero,sub_zero]
lemma centre_map:map centre=0:=by apply Prod.ext <;> simp [map,centre_N,centre_S]
def e₁:E:=(1,0)
def e₂:E:=(0,1)
private lemma axisD {G:E→ℂ}{L:E→L[ℂ]ℂ}(hg:HasFDerivAt G L ((-3:ℂ),0))
    (h:∀ᶠ k:ℝ in 𝓝 (-3),G ((k:ℂ),0)= -((k:ℂ)^2/3)*((k:ℂ)+3)):
    L ((1:ℂ),0)= -3:=by
  have l:HasDerivAt (fun z:ℂ=>(z,(0:ℂ))) ((1:ℂ),0) (-3):=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0:ℂ))
  have d:HasDerivAt (fun z:ℂ=>G (z,0)) (L ((1:ℂ),0)) (-3):=hg.comp_hasDerivAt (f:=fun z:ℂ=>(z,(0:ℂ))) (-3) l
  have d0:HasDerivAt (fun z:ℂ=>G (z,0)) (L ((1:ℂ),0)) (↑(-3:ℝ):ℂ):=by simpa only [Complex.ofReal_neg,Complex.ofReal_ofNat] using d
  have R:HasDerivAt (fun k:ℝ=>G ((k:ℂ),0)) (L ((1:ℂ),0)) (-3):=d0.comp_ofReal
  have poly:HasDerivAt (fun z:ℂ=> -(z^2/3)*(z+3)) (-3) (-3):=by
    apply ((((hasDerivAt_pow 2 (-3:ℂ)).div_const 3).neg).fun_mul ((hasDerivAt_id' (-3:ℂ)).add_const 3)).congr_deriv;norm_num
  have p0:HasDerivAt (fun z:ℂ=> -(z^2/3)*(z+3)) (-3) (↑(-3:ℝ):ℂ):=by simpa only [Complex.ofReal_neg,Complex.ofReal_ofNat] using poly
  have realD:HasDerivAt (fun k:ℝ=> -((k:ℂ)^2/3)*((k:ℂ)+3)) (-3:ℂ) (-3):=p0.comp_ofReal
  exact R.unique (realD.congr_of_eventuallyEq h)
theorem derivative_along_axis:(fderiv ℂ A centre) e₁= -3:=by
  have a:strong A centre:=(jets central_close).2.2.2.1
  apply axisD a.der.hasFDerivAt
  have c:Continuous (fun j:ℝ=>pt j 0):=Complex.continuous_ofReal.prodMk continuous_const
  have e:Tendsto (fun j:ℝ=>pt j 0) (𝓝 (-3)) (𝓝 centre):=by
    rw[central_real];exact c.continuousAt.tendsto
  exact (e.eventually around).mono (fun k hk=>real_axis hk)
end AdS4CFT3.Planar.Hor.UV

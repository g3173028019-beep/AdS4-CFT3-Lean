import AdS4CFT3.TwistedFlavorBlockMarks
/-! # True finite vacuum bounded by its recovery cloud
Combines the original finite radial minimum, the cyclic angular estimate,
and the exact within-block and cross-block terms with all N factors. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
theorem cloud_upper {M N k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N)(h:Independent.allowed p η){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)
    (s:Fin M→ℕ)(total:∑j,s j=N)(u:ℝ){δ:ℝ}(hd:0<δ):
    let D:=sortedD p η;let n:ℝ:=N;let d:=Real.sqrt n;let ν:=fun j=>(s j:ℝ)/n
    ∃v:Fin M→ℝ,(∀j,volt D (v j)) ∧ vacuumValue k p η w≤
    (∑j,((k:ℝ)*base u δ j*ν j*v j+(ν j)^2/δ*P D (v j)))+
    2*(k:ℝ)*δ*max D.c D.a+2*Vbound/d+d*(Vbound*Real.exp (-(d*FlavorCertificate.gap M δ))):=by
  intro D n d ν
  have np:0<n:=by change 0<(N:ℝ);exact_mod_cast hn
  have dp:0<d:=Real.sqrt_pos.mpr np;have sq:d^2=n:=Real.sq_sqrt np.le
  have kp:0≤(k:ℝ):=Nat.cast_nonneg _
  have sz:Fintype.card (Labels s)=N:=(labels_card s).trans total
  let e:Fin N≃Labels s:=(Fintype.equivFinOfCardEq sz).symm
  let t:=place s u δ
  obtain ⟨a,B,H⟩:=trial_cloud hk hn S e t
  let v:=meanV s a η;let Y:=2*δ*max D.c D.a;let Z:=Vbound*Real.exp (-(d*FlavorCertificate.gap M δ))
  let cs:=∑i,t i*(η-2*a i);let J:=∑i,∑j,V p (d*|t i-t j|) (a i+a j)
  have c:=marks_cs s h a B u hd
  rw [sz] at c;change cs≤(∑j,base u δ j*((s j:ℝ)*v j))+n*Y at c
  have C:(k:ℝ)*cs/n≤(∑j,(k:ℝ)*base u δ j*ν j*v j)+k*Y:=by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c kp) np.le).trans_eq
    rw [mul_add,add_div,mul_sum,sum_div]
    congr 1
    · apply sum_congr rfl;intro j _;dsimp [ν];ring
    · field_simp
  have b:=marks_pairs (η:=η) s a B u hd dp;rw [sz] at b
  change J≤(∑j, (2*(s j:ℝ)*Vbound+(s j:ℝ)^2/(d*δ)*P D (v j)))+n^2*Z at b
  have totR:(∑j,(s j:ℝ))=n:=by change (∑j,(s j:ℝ))=(N:ℝ);exact_mod_cast total
  have coef:(∑j,2*(s j:ℝ)*Vbound)=2*n*Vbound:=by simp only [←sum_mul,←mul_sum,totR]
  rw [sum_add_distrib,coef] at b
  have Jb:J/(n*d)≤(∑j,(ν j)^2/δ*P D (v j))+2*Vbound/d+d*Z:=by
    apply (div_le_div_of_nonneg_right b (mul_nonneg np.le dp.le)).trans_eq
    rw [add_div,add_div,sum_div]
    have eq(j:Fin M):((s j:ℝ)^2/(d*δ)*P D (v j))/(n*d)=ν j^2/δ*P D (v j):=by dsimp [ν];rw [←sq];field_simp [hd.ne',dp.ne'] <;>ring
    simp_rw [eq]
    have e1:2*n*Vbound/(n*d)=2*Vbound/d:=by field_simp [np.ne',dp.ne']
    have e2:n^2*Z/(n*d)=d*Z:=by rw [←sq];field_simp [dp.ne'] <;>ring
    rw [e1,e2];ring
  refine ⟨v,meanV_volt s h a B,?_⟩
  change vacuumValue k p η w≤(k:ℝ)*cs/n+J/(n*d) at H
  apply H.trans ((add_le_add C Jb).trans_eq ?_)
  rw [sum_add_distrib];dsimp only [Y];ring
#print axioms cloud_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

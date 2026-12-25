import AdS4CFT3.M2StressWardAlgebra
import AdS4CFT3.M2RankThreeExtremal
/-! # All polarizations of the actual finite-N relative stress four-point function -/
namespace AdS4CFT3.M2GeneralStressFour
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2GaugeKMS M2FlavorRotation M2RankThreeCoupling M2StressWardAlgebra MesonPolarization M2StressWardAlgebra.Letter
open Real MeasureTheory
variable {N:ℕ} [NeZero N]
def two (z:Config N):ℝ:=trace z [u,v]
def aligned (z:Config N):ℝ:=trace z [u,u,v,v]
private lemma cy_vu (z:Config N):trace z [v,u]=trace z [u,v]:=(cycle z v [u])
private lemma cy_vuh (z:Config N):trace z [v,u,h]=trace z [u,h,v]:=(cycle z v [u,h])
private lemma cy_vhu (z:Config N):trace z [v,h,u]=trace z [u,v,h]:=(cycle z v [h,u]).trans (cycle z h [u,v])
private lemma cy_huv (z:Config N):trace z [h,u,v]=trace z [u,v,h]:=(cycle z h [u,v])
private lemma cy_hvu (z:Config N):trace z [h,v,u]=trace z [u,h,v]:=(cycle z h [v,u]).trans (cycle z v [u,h])
private lemma cy_uvvu (z:Config N):trace z [u,v,v,u]=trace z [u,u,v,v]:=((cycle z u [v,v,u]).trans (cycle z v [v,u,u])).trans (cycle z v [u,u,v])
private lemma cy_vuuv (z:Config N):trace z [v,u,u,v]=trace z [u,u,v,v]:=(cycle z v [u,u,v])
private lemma cy_vuvu (z:Config N):trace z [v,u,v,u]=trace z [u,v,u,v]:=(cycle z v [u,v,u])
private lemma cy_vuhh (z:Config N):trace z [v,u,h,h]=trace z [u,h,h,v]:=(cycle z v [u,h,h])
private lemma cy_vvuu (z:Config N):trace z [v,v,u,u]=trace z [u,u,v,v]:=(cycle z v [v,u,u]).trans (cycle z v [u,u,v])
private lemma cy_vhuh (z:Config N):trace z [v,h,u,h]=trace z [u,h,v,h]:=(cycle z v [h,u,h]).trans (cycle z h [u,h,v])
private lemma cy_vhhu (z:Config N):trace z [v,h,h,u]=trace z [u,v,h,h]:=((cycle z v [h,h,u]).trans (cycle z h [h,u,v])).trans (cycle z h [u,v,h])
private lemma cy_huvh (z:Config N):trace z [h,u,v,h]=trace z [u,v,h,h]:=(cycle z h [u,v,h])
private lemma cy_huhv (z:Config N):trace z [h,u,h,v]=trace z [u,h,v,h]:=(cycle z h [u,h,v])
private lemma cy_hvuh (z:Config N):trace z [h,v,u,h]=trace z [u,h,h,v]:=(cycle z h [v,u,h]).trans (cycle z v [u,h,h])
private lemma cy_hvhu (z:Config N):trace z [h,v,h,u]=trace z [u,h,v,h]:=((cycle z h [v,h,u]).trans (cycle z v [h,u,h])).trans (cycle z h [u,h,v])
private lemma cy_hhuv (z:Config N):trace z [h,h,u,v]=trace z [u,v,h,h]:=(cycle z h [h,u,v]).trans (cycle z h [u,v,h])
private lemma cy_hhvu (z:Config N):trace z [h,h,v,u]=trace z [u,h,h,v]:=((cycle z h [h,v,u]).trans (cycle z h [v,u,h])).trans (cycle z v [u,h,h])

theorem three (z:Config N):trace z [u,v,h]=two z ∧ trace z [u,h,v]= -two z:=by
  have a:=ward z u [u,v,v];have b:=swap z [] [v] h u
  norm_num [response,constants,cy_vu,cy_vuh,cy_vhu,cy_huv,cy_hvu] at a b
  unfold two;constructor <;>linarith
theorem four_types (z:Config N):
    trace z [u,v,u,v]=aligned z-16*two z ∧
    trace z [u,v,h,h]=two z-aligned z/16 ∧
    trace z [u,h,v,h]= -two z-aligned z/16 ∧
    trace z [u,h,h,v]=two z-aligned z/16 ∧
    trace z [h,h,h,h]=3*aligned z/128-two z/8:=by
  have h1:=swap z [u] [v] v u
  have h2:=ward z u [u,v,v,h]
  have h3:=swap z [] [h,v] h u
  have h4:=swap z [u] [h] v h
  have h5:=ward z u [v,h,h,h]
  norm_num [response,constants,cy_vu,cy_vuh,cy_vhu,cy_huv,cy_hvu,cy_uvvu,cy_vuuv,cy_vuvu,cy_vuhh,cy_vvuu,cy_vhuh,cy_vhhu,cy_huvh,cy_huhv,cy_hvuh,cy_hvhu,cy_hhuv,cy_hhvu] at h1 h2 h3 h4 h5
  have ht:=(three z).1;have ht':=(three z).2
  unfold aligned
  refine ⟨?_,?_,?_,?_,?_⟩ <;>linarith

/-- Cyclic four-letter types of the genuine localized stress operator. -/
def table (A B:ℝ):List Letter→ℝ
| [u,u,v,v] | [u,v,v,u] | [v,u,u,v] | [v,v,u,u]=>A
| [u,v,u,v] | [v,u,v,u]=>A-16*B
| [u,v,h,h] | [u,h,h,v] | [v,u,h,h] | [v,h,h,u] | [h,u,v,h] | [h,v,u,h] | [h,h,u,v] | [h,h,v,u]=>B-A/16
| [u,h,v,h] | [v,h,u,h] | [h,u,h,v] | [h,v,h,u]=>-B-A/16
| [h,h,h,h]=>3*A/128-B/8
| _=>0
set_option maxHeartbeats 900000 in
lemma four_word (z:Config N) (a b c d:Letter):trace z [a,b,c,d]=table (aligned z) (two z) [a,b,c,d]:=by
  rcases four_types z with ⟨f1,f2,f3,f4,f5⟩
  cases a <;>cases b <;>cases c <;>cases d
  · exact off_weight z [u,u,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,u,u,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,u,u,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,u,v,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact rfl
  · exact off_weight z [u,u,v,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,u,h,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,u,h,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,u,h,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,v,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact f1
  · exact off_weight z [u,v,u,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact cy_uvvu z
  · exact off_weight z [u,v,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,v,v,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,v,h,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,v,h,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact f2
  · exact off_weight z [u,h,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,h,u,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,h,u,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,h,v,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [u,h,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact f3
  · exact off_weight z [u,h,h,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact f4
  · exact off_weight z [u,h,h,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,u,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact cy_vuuv z
  · exact off_weight z [v,u,u,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_vuvu z).trans f1
  · exact off_weight z [v,u,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,u,v,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,u,h,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,u,h,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_vuhh z).trans f4
  · exact cy_vvuu z
  · exact off_weight z [v,v,u,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,v,u,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,v,v,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,v,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,v,v,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,v,h,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,v,h,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,v,h,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,h,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,h,u,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_vhuh z).trans f3
  · exact off_weight z [v,h,v,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,h,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,h,v,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_vhhu z).trans f2
  · exact off_weight z [v,h,h,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [v,h,h,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,u,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,u,u,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,u,u,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,u,v,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,u,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_huvh z).trans f2
  · exact off_weight z [h,u,h,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_huhv z).trans f3
  · exact off_weight z [h,u,h,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,v,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,v,u,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_hvuh z).trans f4
  · exact off_weight z [h,v,v,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,v,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,v,v,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_hvhu z).trans f3
  · exact off_weight z [h,v,h,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,v,h,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,h,u,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_hhuv z).trans f2
  · exact off_weight z [h,h,u,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact (cy_hhvu z).trans f4
  · exact off_weight z [h,h,v,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,h,v,h] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,h,h,u] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact off_weight z [h,h,h,v] (by norm_num [weight,M2StressWardAlgebra.wt])
  · exact f5

/-- The left prefix records operator order; this expansion is multilinearity, not Wick fitting. -/
def expand (z:Config N) (prefixL:List Letter):List Spinor→ℝ
| []=>trace z prefixL
| p::q=>p.1^2*expand z (prefixL++[u]) q+p.2^2*expand z (prefixL++[v]) q-
    4*p.1*p.2*expand z (prefixL++[h]) q
lemma expand_eq (z:Config N) (l:List Letter) (q:List Spinor):
    expand z l q=vacuum (word z l*(q.map (fun p=>trR z p 2)).prod):=by
  induction q generalizing l with
  | nil=>simp [expand,trace]
  | cons p q ih=>
    simp only [expand,ih,word_join,word,mul_one,List.map_cons,List.prod_cons,polarization,gen,
      sub_mul,add_mul,smul_mul_assoc,mul_sub,mul_add,mul_smul_comm,map_sub,map_add,map_smul,smul_eq_mul,mul_assoc]
def fixedFour (z:Config N) (y:ℕ→Spinor):ℝ:=vacuum
    (trR z (y 0) 2*(trR z (y 1) 2*(trR z (y 2) 2*trR z (y 3) 2)))
def Pdet (y:ℕ→Spinor):ℝ:=M2RankTwoStress.A (M2RankTwoStress.flavor y)
def Qdet (y:ℕ→Spinor):ℝ:=M2RankTwoStress.B (M2RankTwoStress.flavor y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem fixed_four (z:Config N) (y:ℕ→Spinor):fixedFour z y=
    (Pdet y^2-Pdet y*Qdet y+Qdet y^2)*aligned z+
    (16*(Pdet y*Qdet y-Pdet y^2))*two z:=by
  have he:=expand_eq z [] [y 0,y 1,y 2,y 3]
  simp only [word,one_mul,mul_one,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil] at he
  change vacuum _=_
  rw [←he];simp only [expand,List.nil_append,List.cons_append,four_word,table]
  norm_num [Pdet,Qdet,M2RankTwoStress.A,M2RankTwoStress.B,M2RankTwoStress.flavor,M2RankTwoStress.det] <;> ring

lemma two_gaussian (z:Config N):two z=ev z (pairedBC (rel N 2) (rel N 2)):=by
  unfold two trace
  simp only [word,gen,mul_one,U,V]
  rw [←show W z (rel N 2)=trR z e0 2 from actual_rel z 2,←M2RankThreeExtremal.opposite,operator_norm]
lemma aligned_gaussian (z:Config N):aligned z=ev z (pairedBC ((rel N 2)^2) ((rel N 2)^2)):=by
  unfold aligned trace
  simp only [word,gen,mul_one,U,V]
  simpa only [pow_two,mul_assoc] using M2RankThreeExtremal.fused z
def B2 (n:ℕ):ℝ:=paired (rel n 2) (rel n 2)
def A4 (n:ℕ):ℝ:=paired ((rel n 2)^2) ((rel n 2)^2)
def packet (n:ℕ) (y:ℕ→Spinor):BC n:=
  (Pdet y^2-Pdet y*Qdet y+Qdet y^2) • pairedBC ((rel n 2)^2) ((rel n 2)^2)+
  (16*(Pdet y*Qdet y-Pdet y^2)) • pairedBC (rel n 2) (rel n 2)
lemma packet_fixed (z:Config N) (y:ℕ→Spinor):fixedFour z y=ev z (packet N y):=by
  rw [fixed_four,two_gaussian,aligned_gaussian,packet,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
/-- Normalized positive mirror integral of the literal four separated trace insertions,
before dividing by the square of the separately averaged two-point norm. -/
def physical (n:ℕ) (y:ℕ→Spinor):ℝ:=
  (∫x:Config n,QuantumGas.minor 1 x*fixedFour (coord x) y)/den n
theorem integrated (n:ℕ) [NeZero n] (y:ℕ→Spinor):physical n y=
    (Pdet y^2-Pdet y*Qdet y+Qdet y^2)*A4 n+
    (16*(Pdet y*Qdet y-Pdet y^2))*B2 n:=by
  unfold physical;simp_rw [packet_fixed]
  change avg (packet n y)=_
  rw [packet,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];rfl
/-- Fixed kinematical block conventions of Chester–Lee–Pufu–Yacoby, not physical OPE data. -/
def Fits (n:ℕ) (s b c:ℝ):Prop:=∀y,physical n y/(B2 n)^2=M2RankTwoStress.block s b c y
theorem finite_fit (n:ℕ) [NeZero n] (hn:B2 n≠0):
    Fits n (32/B2 n) (8*A4 n/(3*(B2 n)^2)) (5*(8*A4 n/(3*(B2 n)^2))-4*(32/B2 n)-16):=by
  intro y;rw [integrated];change _=(1+_/16)*Pdet y^2+_/4*(2*Qdet y-Pdet y)*Pdet y+
      _/16*(6*Qdet y^2-6*Qdet y*Pdet y+Pdet y^2)
  field_simp [hn];ring
theorem positive_norm (n:ℕ):0<B2 (n+2):=by
  have he:=relative_gram (n+1) (MvPolynomial.X_ne_zero (R:=ℝ) (0:Fin (n+1)))
  simpa only [relative,MvPolynomial.aeval_X,Fin.val_zero,Nat.zero_add,B2] using he
theorem all_finite (n:ℕ):Fits (n+2) (32/B2 (n+2)) (8*A4 (n+2)/(3*(B2 (n+2))^2))
    (5*(8*A4 (n+2)/(3*(B2 (n+2))^2))-4*(32/B2 (n+2))-16):=finite_fit _ (positive_norm n).ne'
lemma fit_unique {n:ℕ} {s b c s' b' c':ℝ} (hh:Fits n s b c) (jj:Fits n s' b' c'):
    s=s' ∧ b=b' ∧ c=c':=by
  have atx (t:ℝ):= (hh (M2RankTwoStress.frame t)).symm.trans (jj (M2RankTwoStress.frame t))
  have h0:=atx 0;have h1:=atx 1;have h2:=atx 2
  norm_num [M2RankTwoStress.frame_block] at h0 h1 h2;exact ⟨by linarith,by linarith,by linarith⟩
theorem rank_three (s b c:ℝ):Fits 3 s b c ↔
    s=16*(π-3)/(10*π-31) ∧
    b=16*(840*π-2629)*(π-3)/(15*(10*π-31)^2) ∧
    c=16*(3888+π*(420*π-2557))/(3*(10*π-31)^2):=by
  have hh:π-3≠0:=by linarith [pi_gt_three]
  have hj:10*π-31≠0:=by linarith [pi_gt_d2]
  have hb:B2 3=2*(10*π-31)/(π-3):=M2RankThreeStress.relative_quadratic
  have ha:A4 3=8*(840*π-2629)/(5*(π-3)):=M2RankThreeExtremal.extremal_gram
  have nz:B2 3≠0:=by rw [hb];exact div_ne_zero (mul_ne_zero (by norm_num) hj) hh
  have he:=finite_fit 3 nz
  have hj':π*10-31≠0:=by linarith [pi_gt_d2]
  have se:32/B2 3=16*(π-3)/(10*π-31):=by rw [hb];field_simp [hh,hj,hj'] <;>ring
  have be:8*A4 3/(3*(B2 3)^2)=16*(840*π-2629)*(π-3)/(15*(10*π-31)^2):=by rw [hb,ha];field_simp [hh,hj,hj'] <;>ring
  rw [se,be] at he
  have ce:5*(16*(840*π-2629)*(π-3)/(15*(10*π-31)^2))-4*(16*(π-3)/(10*π-31))-16=
      16*(3888+π*(420*π-2557))/(3*(10*π-31)^2):=by field_simp [hh,hj,hj'] <;>ring
  rw [ce] at he
  exact ⟨fun h=>fit_unique h he,by rintro ⟨rfl,rfl,rfl⟩;exact he⟩
/-- In the conventional Ward normalization c_T·λ_stress²=256, this yields the
absolute interacting charge. Its microscopic S³ inputs are proved above. -/
theorem central_charge (ct s b c:ℝ) (hf:Fits 3 s b c) (hT:ct*s=256):
    ct=16*(10*π-31)/(π-3):=by
  have hs:=((rank_three _ _ _).mp hf).1
  have hh:π-3≠0:=by linarith [pi_gt_three]
  have hj:10*π-31≠0:=by linarith [pi_gt_d2]
  rw [hs] at hT
  have eq:ct*(16*(π-3))=256*(10*π-31):=(div_eq_iff hj).mp (by rw [mul_div_assoc];exact hT)
  apply (eq_div_iff hh).mpr;linear_combination eq/16
#print axioms fixed_four
#print axioms finite_fit
#print axioms rank_three
#print axioms central_charge

end
end AdS4CFT3.M2GeneralStressFour


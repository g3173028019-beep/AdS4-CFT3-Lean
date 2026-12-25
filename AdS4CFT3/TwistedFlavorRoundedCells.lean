import AdS4CFT3.TwistedFlavorRecoveryCounts
import AdS4CFT3.TwistedFlavorRecoveryCells
/-! # Uniform error for rounded trial occupancies and arbitrary cell marks -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset Set
def pcap (D:Charges):ℝ:=|D.e| *max D.c D.a+|D.T|/2
theorem P_le_cap {D:Charges}(H:D.positive){v:ℝ}(h:volt D v):P D v≤pcap D:=by
  have sn:0≤D.sum:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.sum;positivity
  have l:D.e*v≤|D.e| *max D.c D.a:=by apply (le_abs_self _).trans;rw [abs_mul];exact mul_le_mul_of_nonneg_left (voltage_abs h) (abs_nonneg _)
  unfold P pcap;nlinarith [mul_nonneg sn (sq_nonneg v),le_abs_self D.T]
def sensitivity (D:Charges)(k u δ:ℝ):ℝ:=k*|u| *max D.c D.a+2*pcap D/δ
def meshSensitivity (D:Charges)(k:ℝ)(M:ℕ):ℝ:=∑j:Fin M,sensitivity D k (base (start D k) (step D k M) j) (step D k M)
theorem row_round {D:Charges}(H:D.positive)(ho:D.ordered){k u δ m ν v e:ℝ}(hk:0≤k)(dp:0<δ)(m0:m∈Set.Icc 0 1)(v0:ν∈Set.Icc 0 1)(h:volt D v)(diff:|ν-m|≤e):
    k*u*ν*v+ν^2/δ*P D v≤k*u*m*v+P D v*m^2/δ+e*sensitivity D k u δ:=by
  have dur:(ν-m)*(k*u*v)≤e*(k*|u| *max D.c D.a):=by
    apply (le_abs_self _).trans;rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hk]
    exact mul_le_mul diff (mul_le_mul_of_nonneg_left (voltage_abs h) (mul_nonneg hk (abs_nonneg _))) (mul_nonneg (mul_nonneg hk (abs_nonneg _)) (abs_nonneg _)) ((abs_nonneg _).trans diff)
  have sq:ν^2-m^2≤2*e:=by
    have q:|ν+m|≤2:=by rw [abs_of_nonneg (add_nonneg v0.1 m0.1)];linarith [m0.2,v0.2]
    calc
      _≤|(ν-m)*(ν+m)|:=by rw [show (ν-m)*(ν+m)=ν^2-m^2 by ring];exact le_abs_self _
      _≤e*2:=by rw [abs_mul];exact mul_le_mul diff q (abs_nonneg _) ((abs_nonneg _).trans diff)
      _=_:=mul_comm .. 
  have A:0≤P D v/δ:=div_nonneg (P_nonneg H ho h) dp.le
  have B:P D v/δ≤pcap D/δ:=div_le_div_of_nonneg_right (P_le_cap H h) dp.le
  have ee:0≤2*e:=by linarith [(abs_nonneg _).trans diff]
  have sa:=(mul_le_mul_of_nonneg_right sq A).trans (mul_le_mul_of_nonneg_left B ee)
  unfold sensitivity;linear_combination dur+sa
theorem rounded_cells {N M:ℕ}{D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(hm:0<M)(hn:0<N)(j0:Fin M)(v:Fin M→ℝ)(hb:∀j,volt D (v j)):
    let δ:=step D k M;let c:=base (M:=M) (start D k) δ;let m:=weight (M:=M) D k;let s:=count j0 N m
    (∑j,(k*c j*((s j:ℝ)/(N:ℝ))*v j+((s j:ℝ)/(N:ℝ))^2/δ*P D (v j)))≤
      Real.sqrt k*(2*price D/3)+k*δ*max D.c D.a+((M:ℝ)+1)/(N:ℝ)*meshSensitivity D k M:=by
  intro δ c m s;let E:=((M:ℝ)+1)/(N:ℝ);let ν:=fun j=>(s j:ℝ)/(N:ℝ)
  have dp:0<δ:=step_pos H ho hk hm;have np:0<(N:ℝ):=by exact_mod_cast hn
  have W0(j:Fin M):0≤m j:=weight_nonneg H hk j
  obtain ⟨mass,val⟩:=weights_total H ho hk hm
  have W:∑j,m j=1:=mass
  have SZ:∑j,s j=N:=count_total j0 N W0 W
  have R(j:Fin M):ν j∈Set.Icc 0 1:=by
    have le:s j≤N:=SZ ▸ single_le_sum (fun i _=>Nat.zero_le (s i)) (mem_univ j)
    exact ⟨div_nonneg (Nat.cast_nonneg _) np.le,(div_le_one np).mpr (by exact_mod_cast le)⟩
  have L(j:Fin M):m j∈Set.Icc 0 1:=⟨W0 j,W ▸ single_le_sum (fun i _=>W0 i) (mem_univ j)⟩
  have row(j:Fin M):k*c j*ν j*v j+(ν j)^2/δ*P D (v j)≤bulk D k j+k*δ*max D.c D.a*m j+E*sensitivity D k (c j) δ:=by
    have RR:=row_round H ho (u:=c j) hk.le dp (L j) (R j) (hb j) (count_fraction j0 hn W0 W j)
    have UC:=cell_upper (u:=c j) H ho hk dp (hb j)
    change k*c j*m j*v j+P D (v j)*(m j)^2/δ≤bulk D k j+k*δ*max D.c D.a*m j at UC
    change _≤k*c j*m j*v j+P D (v j)*(m j)^2/δ+E*sensitivity D k (c j) δ at RR
    exact RR.trans (add_le_add_left UC _)
  have X:=sum_le_sum (s:=univ) (fun j _=>row j)
  simp only [sum_add_distrib,←mul_sum,W,mul_one,val] at X;rw [sum_add_distrib];exact X
#print axioms rounded_cells
end AdS4CFT3.Twisted.FlavorCertificate

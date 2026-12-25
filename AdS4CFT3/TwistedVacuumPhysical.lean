import AdS4CFT3.TwistedVacuumDilogKernel
/-! # The original localized finite Bethe potential at the genuine vacuum
At equal fugacities and k=1 in the BHR polynomial convention, one keeps
both complex Chern–Simons squares, all four physical radial dilogarithms
for every ordered color pair (including the diagonal), and both canonical
integer linear terms. Their exact sum is twice our real Yang–Yang
functional. No extra symmetric-Ramond sign is silently inserted. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Complex Real Filter RadialBethe
open scoped Topology
def rawBetheIm {N:ℕ}(u v:Fin N→ℂ):ℝ:=
  (∑i,((v i^2-u i^2)/2).im)+
  (∑i,∑j,bare symQ ((v j).re-(u i).re) ((u i).im-(v j).im))+
  2*Real.pi*(∑i,(((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im))
def gaugeU {N:ℕ}(w:Point N)(p:Cartan N):ℂ:= -I*w p
def physicalBetheIm {N:ℕ}(w:Point N):ℝ:=rawBetheIm (fun i=>gaugeU w (low i)) (fun i=>gaugeU w (high i))
theorem physicalBethe_log_coordinates {N:ℕ}(w:Point N)(p:Cartan N):Complex.exp (I*gaugeU w p)=hol w p:=by
  unfold gaugeU hol;congr 1;rw [←mul_assoc,mul_neg,←pow_two,Complex.I_sq,neg_neg,one_mul]
theorem sorted_positive_differences {N:ℕ}(r:Fin N→ℝ)(hr:Antitone r):
    (∑i,∑j,max (r j-r i) 0)=∑i,(((N:ℝ)-1-i)*r i-(i:ℝ)*r i):=by
  have v(i j:Fin N):max (r j-r i) 0=(if j < i then r j else 0)-(if j < i then r i else 0):=by
    by_cases h:j < i
    · rw [if_pos h,if_pos h,max_eq_left (sub_nonneg.mpr (hr h.le))]
    · rw [if_neg h,if_neg h,max_eq_right (sub_nonpos.mpr (hr (le_of_not_gt h))),sub_zero]
  have below(i:Fin N):(∑j:Fin N,if j < i then r i else 0)=(i:ℝ)*r i:=by
    rw [←sum_filter,show univ.filter (fun j:Fin N=>j < i)=Finset.Iio i by ext z;simp,sum_const,nsmul_eq_mul,Fin.card_Iio]
  have above(j:Fin N):(∑i:Fin N,if j < i then r j else 0)=((N:ℝ)-1-j)*r j:=by
    rw [←sum_filter,show univ.filter (fun i:Fin N=>j < i)=Finset.Ioi j by ext z;simp,sum_const,nsmul_eq_mul,Fin.card_Ioi]
    have z:=j.isLt;rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  simp_rw [v,sum_sub_distrib,below]
  rw [Finset.sum_comm (f:=fun (i j:Fin N)=>if j < i then r j else 0)];simp_rw [above]
theorem physicalBethe_exact {N:ℕ}{w:Point N}(S:State 1 w):physicalBetheIm w=2*yangYang (rpart w) (apart w):=by
  let r:=rpart w;let a:=apart w;let u:=fun i=>gaugeU w (low i);let v:=fun i=>gaugeU w (high i)
  have uu(i:Fin N):(u i).re=Real.pi+a i ∧ (u i).im= -r i:=by
    dsimp [u,gaugeU,a,apart,r,rpart];simp [Complex.mul_re,Complex.mul_im]
  have vv(i:Fin N):(v i).re=Real.pi-a i ∧ (v i).im= -r i:=by
    dsimp [v,gaugeU,a,apart,r,rpart];rw [high_im S i];simp [bar,period,Complex.mul_re,Complex.mul_im];ring
  have cs(i:Fin N):((v i^2-u i^2)/2).im=2*(r i*a i):=by
    simp only [Complex.div_ofNat_im,Complex.sub_im,pow_two,Complex.mul_im,(uu i).1,(uu i).2,(vv i).1,(vv i).2];ring
  have branch(i:Fin N):((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im= -(((N:ℝ)-1-i)*r i-(i:ℝ)*r i):=by rw [(uu i).2,(vv i).2];ring
  have pair(i j:Fin N):bare symQ ((v j).re-(u i).re) ((u i).im-(v j).im)=vpair r a i j+2*Real.pi*max (r j-r i) 0:=by
    rw [(vv j).1,(uu i).1,(vv j).2,(uu i).2,show Real.pi-a j-(Real.pi+a i)= -(a i+a j) by ring,neg_sub_neg]
    have hh:=halfangles S i j
    have ang:angle (-(a i+a j)):=by constructor <;>linarith [hh.1,hh.2]
    rw [bare_full_branch ang,potential_angle_even,abs_sub_comm]
    unfold vpair;rw [true_gap S]
  change (∑i,((v i^2-u i^2)/2).im)+(∑i,∑j,bare symQ ((v j).re-(u i).re) ((u i).im-(v j).im))+2*Real.pi*(∑i,(((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im))=2*((∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2)
  simp_rw [cs,branch,pair,sum_neg_distrib,sum_add_distrib,←mul_sum]
  rw [sorted_positive_differences r (strict_radial_order S).antitone];ring
theorem physical_potential_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):
    Tendsto (fun N=>physicalBetheIm (w N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (Real.pi^2/(3*Real.sqrt 2))):=by
  have lim:=(actual_value_limit w S).const_mul 2
  rw [show 2*optimalValue=Real.pi^2/(3*Real.sqrt 2) by unfold optimalValue;ring] at lim
  apply lim.congr (fun N=>by rw [physicalBethe_exact (S N)];unfold vacValue;ring)
theorem genuine_bethe_over_round:Tendsto (fun N:ℕ=>(2*physicalBetheIm (genuineVacuum N)/Real.pi)/(-Real.log (QuantumGas.reducedPartition 1 N))) atTop (𝓝 1):=by
  have h:=(physical_potential_limit genuineVacuum genuineVacuum_state).const_mul (2/Real.pi)
  rw [show 2/Real.pi*(Real.pi^2/(3*Real.sqrt 2))=Real.pi/3*Real.sqrt 2 by field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity];rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]] at h
  have F:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition 1 N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (Real.pi/3*Real.sqrt 2)):=by simpa using QuantumGas.reduced_partition_large_N (k:=1) (by decide)
  have ratio:=h.div F (by positivity)
  rw [div_self (by positivity : Real.pi/3*Real.sqrt 2≠0)] at ratio
  apply ratio.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  change (2/Real.pi*(physicalBetheIm (genuineVacuum N)/((N:ℝ)*Real.sqrt N)))/(-Real.log _/((N:ℝ)*Real.sqrt N))=_
  rw [←mul_div_assoc,div_div_div_cancel_right₀ (by positivity : (N:ℝ)*Real.sqrt N≠0)];ring
#print axioms physicalBethe_exact
#print axioms genuine_bethe_over_round
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy


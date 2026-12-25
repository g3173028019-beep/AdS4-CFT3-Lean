import AdS4CFT3.TwistedGeneralLevelTangent
/-! # Sharp finite upper bound using the level-dependent lattice spacing. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
def levelRefError (N k:ℕ)(h η:ℝ):ℝ:=gridError N (compactMajor (refWindow η)) ((k:ℝ)/(4*Real.pi)) h
theorem level_sharp_finite_upper {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w){h η:ℝ}(hp:0<h)(ep:0<η)(e1:η≤1)(scale:(k:ℝ)*N*h^2=2*Real.pi^2):
    h*levelYang k (rpart w) (apart w)≤Real.pi^3/6*N+(1/2+Real.pi/2)*levelRefError N k h η+η*(Real.pi^3/2)*N:=by
  let r:Fin N→ℝ:=refR h;let a:Fin N→ℝ:=levelRefA k h η;let b:=apart w;let E:=levelRefError N k h η
  have v0:0≤(k:ℝ)/(4*Real.pi):=by positivity
  have W0:0≤refWindow η:=by unfold refWindow;positivity
  have W1:refWindow η<Real.pi/2:=by unfold refWindow;nlinarith [mul_pos ep Real.pi_pos]
  obtain ⟨Ka,Kf⟩:=kernel_control W0 W1
  obtain ⟨inside,dr,ok⟩:=level_angular_ref hk hp ep e1 scale
  have intA:=grid_freezing Ka v0 hp a inside dr
  have intF:=grid_freezing Kf v0 hp a inside dr
  let V:=fun i j=>vpair r a i j;let F:=fun i j=>A (orderedGap r i j) (a i+a j)
  have vv(i j:Fin N):potential (gridGap h i j) (a i+a j)=V i j:=by dsimp [V,vpair,r];rw [radius_gap]
  have ff(i j:Fin N):A (gridGap h i j) (a i+a j)=F i j:=by dsimp [F,r];rw [radius_gap]
  have fm(i:Fin N):2*(Real.pi*(2*a i))=(1-η)*h*(k:ℝ)*r i:=by dsimp [a,r,levelRefA,refA];field_simp [Real.pi_ne_zero];ring
  simp_rw [vv] at intA;simp_rw [ff,fm] at intF
  change (∑i,|h*(∑j,V i j)-2*pairMass (2*a i)|)≤E at intA
  change (∑i,|h*(∑j,F i j)-(1-η)*h*(k:ℝ)*r i|)≤E at intF
  have drsum:h*(∑i,∑j,V i j)-2*(∑i,pairMass (2*a i))≤E:=by
    have z:=sum_le_sum (s:=univ) (fun i _=>le_abs_self (h*(∑j,V i j)-2*pairMass (2*a i)))
    simp only [sum_sub_distrib,←mul_sum] at z;exact z.trans intA
  have cv:=level_quadratic_comparison hk hp scale a ok
  rw [sum_add_distrib] at cv
  have csum:(∑i,(k:ℝ)*h*r i*a i)=(k:ℝ)*h*(∑i,r i*a i):=by simp_rw [mul_assoc,Finset.mul_sum]
  change (∑i,(k:ℝ)*h*r i*a i)+(∑i,pairMass (2*a i))≤_ at cv;rw [csum] at cv
  have p1:h*levelYang k r a≤Real.pi^3/6*N+E/2:=by
    change h*((k:ℝ)*(∑i,r i*a i)+(∑i,∑j,V i j)/2)≤_;linarith
  have T:=level_tangent k r a b ok (angles S)
  have R(i:Fin N): h*(((k:ℝ)*r i-(∑j,F i j))*(b i-a i))≤
      (Real.pi/2)*(|h*(∑j,F i j)-(1-η)*h*(k:ℝ)*r i|+η*h*(k:ℝ)*|r i|):=by
    have bd:|b i-a i|≤Real.pi/2:=by
      have x:=angles S i;have y:=ok i;dsimp [b];apply abs_le.mpr;constructor <;>linarith [x.1,x.2,y.1,y.2]
    have eq: h*((k:ℝ)*r i-(∑j,F i j))= η*h*(k:ℝ)*r i-(h*(∑j,F i j)-(1-η)*h*(k:ℝ)*r i):=by ring
    have hr:|h*((k:ℝ)*r i-(∑j,F i j))|≤|h*(∑j,F i j)-(1-η)*h*(k:ℝ)*r i|+η*h*(k:ℝ)*|r i|:=by
      rw [eq];apply (abs_sub _ _).trans;rw [abs_mul,abs_of_nonneg ((by positivity : 0≤η*h*(k:ℝ))),add_comm]
    calc
      _≤|h*((k:ℝ)*r i-(∑j,F i j))| * |b i-a i|:=by rw [←abs_mul,mul_assoc];exact le_abs_self _
      _≤_:=by rw [mul_comm (Real.pi/2)];exact mul_le_mul hr bd (abs_nonneg _) (by positivity)
  have S1:=sum_le_sum (s:=univ) (fun i _=>R i)
  simp only [←mul_sum,sum_add_distrib] at S1
  have rad:η*h*(k:ℝ)*(∑i,|r i|)≤η*Real.pi^2*N:=by
    have q:=sum_le_sum (s:=univ) (fun (i:Fin N) _=>radius_bound hp.le i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
    apply (mul_le_mul_of_nonneg_left q (show 0≤η*h*(k:ℝ) by positivity)).trans_eq
    linear_combination (η*(N:ℝ)/2)*scale
  have Rb:=add_le_add intF rad
  have tot:=S1.trans (mul_le_mul_of_nonneg_left Rb (by positivity:0≤Real.pi/2))
  change levelYang k r b≤levelYang k r a+∑i,((k:ℝ)*r i-(∑j,F i j))*(b i-a i) at T
  have t:=mul_le_mul_of_nonneg_left T hp.le;have Z:=mul_le_mul_of_nonneg_left (level_saddle_min hk S r) hp.le
  change h*levelYang k (rpart w) b≤h*levelYang k r b at Z
  change h*levelYang k (rpart w) b≤Real.pi^3/6*N+(1/2+Real.pi/2)*E+η*(Real.pi^3/2)*N
  linarith

#print axioms level_sharp_finite_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

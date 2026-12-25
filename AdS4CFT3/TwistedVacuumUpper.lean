import AdS4CFT3.TwistedVacuumVariance
/-! # Sharp finite comparison for the Yang–Yang value at the genuine vacuum
This is an upper bound for the *true* finite-rank global minimax point,
not a limit evaluated at inserted trial roots. The only correction terms
are the explicit finite mesh error and a removable angular cutoff. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
def refWindow (η:ℝ):ℝ:=(1-η)*(Real.pi/2)
def refError (N:ℕ)(h η:ℝ):ℝ:=gridError N (compactMajor (refWindow η)) (1/(4*Real.pi)) h
theorem sharp_finite_upper {N:ℕ}{w:Point N}(S:State 1 w){h η:ℝ}(hp:0<h)(ep:0<η)(e1:η≤1)(scale:(N:ℝ)*h^2=2*Real.pi^2):
    h*yangYang (rpart w) (apart w)≤Real.pi^3/6*N+(1/2+Real.pi/2)*refError N h η+η*(Real.pi^3/2)*N:=by
  let r:Fin N→ℝ:=refR h;let a:Fin N→ℝ:=refA h η;let b:=apart w;let E:=refError N h η
  have v0:0≤1/(4*Real.pi):=by positivity
  have W0:0≤refWindow η:=by unfold refWindow;positivity
  have W1:refWindow η<Real.pi/2:=by unfold refWindow;nlinarith [mul_pos ep Real.pi_pos]
  obtain ⟨Ka,Kf⟩:=kernel_control W0 W1
  obtain ⟨inside,dr,ok⟩:=angular_ref hp ep e1 scale
  have intA:=grid_freezing Ka v0 hp a inside dr
  have intF:=grid_freezing Kf v0 hp a inside dr
  let V:=fun i j=>vpair r a i j;let F:=fun i j=>A (orderedGap r i j) (a i+a j)
  have vv(i j:Fin N):potential (gridGap h i j) (a i+a j)=V i j:=by dsimp [V,vpair,r];rw [radius_gap]
  have ff(i j:Fin N):A (gridGap h i j) (a i+a j)=F i j:=by dsimp [F,r];rw [radius_gap]
  have fm(i:Fin N):2*(Real.pi*(2*a i))=(1-η)*h*r i:=by dsimp [a,r,refA];field_simp [Real.pi_ne_zero];ring
  simp_rw [vv] at intA;simp_rw [ff,fm] at intF
  change (∑i,|h*(∑j,V i j)-2*pairMass (2*a i)|)≤E at intA
  change (∑i,|h*(∑j,F i j)-(1-η)*h*r i|)≤E at intF
  have drsum:h*(∑i,∑j,V i j)-2*(∑i,pairMass (2*a i))≤E:=by
    have z:=sum_le_sum (s:=univ) (fun i _=>le_abs_self (h*(∑j,V i j)-2*pairMass (2*a i)))
    simp only [sum_sub_distrib,←mul_sum] at z;exact z.trans intA
  have cv:=quadratic_comparison hp scale a ok
  rw [sum_add_distrib] at cv
  have csum:(∑i,h*r i*a i)=h*(∑i,r i*a i):=by simp_rw [mul_assoc,Finset.mul_sum]
  change (∑i,h*r i*a i)+(∑i,pairMass (2*a i))≤_ at cv;rw [csum] at cv
  have p1:h*yangYang r a≤Real.pi^3/6*N+E/2:=by
    change h*((∑i,r i*a i)+(∑i,∑j,V i j)/2)≤_;linarith
  have T:=yangYang_tangent r a b ok (angles S)
  have R(i:Fin N): h*((r i-(∑j,F i j))*(b i-a i))≤
      (Real.pi/2)*(|h*(∑j,F i j)-(1-η)*h*r i|+η*h*|r i|):=by
    have bd:|b i-a i|≤Real.pi/2:=by
      have x:=angles S i;have y:=ok i;dsimp [b];apply abs_le.mpr;constructor <;>linarith [x.1,x.2,y.1,y.2]
    have eq: h*(r i-(∑j,F i j))= η*h*r i-(h*(∑j,F i j)-(1-η)*h*r i):=by ring
    have hr:|h*(r i-(∑j,F i j))|≤|h*(∑j,F i j)-(1-η)*h*r i|+η*h*|r i|:=by
      rw [eq];apply (abs_sub _ _).trans;rw [abs_mul,abs_of_nonneg (mul_nonneg ep.le hp.le),add_comm]
    calc
      _≤|h*(r i-(∑j,F i j))| * |b i-a i|:=by rw [←abs_mul,mul_assoc];exact le_abs_self _
      _≤_:=by rw [mul_comm (Real.pi/2)];exact mul_le_mul hr bd (abs_nonneg _) (by positivity)
  have S1:=sum_le_sum (s:=univ) (fun i _=>R i)
  simp only [←mul_sum,sum_add_distrib] at S1
  have rad:η*h*(∑i,|r i|)≤η*Real.pi^2*N:=by
    have q:=sum_le_sum (s:=univ) (fun (i:Fin N) _=>radius_bound hp.le i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
    apply (mul_le_mul_of_nonneg_left q (show 0≤η*h by positivity)).trans_eq
    linear_combination (η*(N:ℝ)/2)*scale
  have Rb:=add_le_add intF rad
  have tot:=S1.trans (mul_le_mul_of_nonneg_left Rb (by positivity:0≤Real.pi/2))
  change yangYang r b≤yangYang r a+∑i,(r i-(∑j,F i j))*(b i-a i) at T
  have t:=mul_le_mul_of_nonneg_left T hp.le;have Z:=mul_le_mul_of_nonneg_left (saddle_min S r) hp.le
  change h*yangYang (rpart w) b≤h*yangYang r b at Z
  change h*yangYang (rpart w) b≤Real.pi^3/6*N+(1/2+Real.pi/2)*E+η*(Real.pi^3/2)*N
  linarith
#print axioms sharp_finite_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy


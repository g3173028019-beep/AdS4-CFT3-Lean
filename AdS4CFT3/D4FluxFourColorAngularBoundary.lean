import AdS4CFT3.D4FluxFourColorGaussOccupations

/-! # General four-charge ABJM angular momentum: flux boundary term plus circulation

On the complete two-left/two-right graph, scalar azimuthal windings
split into node shifts plus one gauge-invariant circulation around
the square. The contraction of the *full* mixed matter stress tensor
with the axial Killing field integrates to an explicit flux boundary
term and precisely that circulation times the fourth tile population.
This derives, rather than imposes, the degree penalty for that tile. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorAngularBoundary
open Set MeasureTheory
open D4FluxFourColorAxialCurrents (C Tile)
open D4FluxFourColorGaussOccupations (Profile MatrixProfile System spatial occ flux integrable)
open D4FluxNonuniformMonopoleBPS (I)
open D4FluxNonuniformMonopoleCharges (interval)
def leftShift (m:Tile ℝ):C→ℝ:=![0,m 1 1-m 0 1]
def rightShift (m:Tile ℝ):C→ℝ:=![-m 0 0,-m 0 1]
def curl (m:Tile ℝ):ℝ:=m 1 0+m 0 1-m 0 0-m 1 1
def gauge (a:Profile) (p:C→ℝ):Profile:=fun i x=>a i x+p i
def potential (h H:Profile) (m:Tile ℝ) (x:ℝ):ℝ:=
  ((gauge h (leftShift m) 0 x)^2+(gauge h (leftShift m) 1 x)^2-
   (gauge H (rightShift m) 0 x)^2-(gauge H (rightShift m) 1 x)^2)/2
def stress (h H:Profile) (m:Tile ℝ) (T:MatrixProfile) (x:ℝ):ℝ:=
  ∑i:C,∑j:C,spatial h H m i j x*T i j x
def J (k:ℝ) (h H:Profile) (m:Tile ℝ) (T:MatrixProfile):ℝ:= -k*(∫x in (-1:ℝ)..1,stress h H m T x)
theorem decomposition (m:Tile ℝ) (i j:C):m i j=leftShift m i-rightShift m j+
    if i=1 ∧ j=0 then curl m else 0 := by
  fin_cases i <;>fin_cases j <;>simp [leftShift,rightShift,curl] <;>ring
theorem potential_slope {h H:Profile} {T:MatrixProfile} (S:System h H T) (m:Tile ℝ)
    {x:ℝ} (px:x∈I):HasDerivAt (potential h H m) (stress h H m T x-curl m*T 1 0 x) x := by
  let A:=gauge h (leftShift m);let B:=gauge H (rightShift m)
  have a (i:C):HasDerivAt (A i) (∑j:C,T i j x) x:=(S.left i x px).add_const _
  have b (j:C):HasDerivAt (B j) (∑i:C,T i j x) x:=(S.right j x px).add_const _
  have P:=(((((a 0).pow 2).fun_add ((a 1).pow 2)).fun_sub ((b 0).pow 2)).fun_sub ((b 1).pow 2)).div_const 2
  apply P.congr_deriv
  simp [stress,spatial,D4FluxFourColorGaussOccupations.diff,Fin.sum_univ_two,A,B,gauge,leftShift,rightShift,curl]
  ring
theorem stress_cont {h H:Profile} {T:MatrixProfile} (S:System h H T) (m:Tile ℝ):
    ContinuousOn (stress h H m T) interval := by
  unfold stress;apply continuousOn_finsetSum;intro i _;apply continuousOn_finsetSum;intro j _
  exact ((((S.ch i).sub (S.cH j)).add continuousOn_const).mul (S.cT i j))
theorem pot_cont {h H:Profile} {T:MatrixProfile} (S:System h H T) (m:Tile ℝ):
    ContinuousOn (potential h H m) interval := by
  have A (i:C):ContinuousOn (gauge h (leftShift m) i) interval:=(S.ch i).add continuousOn_const
  have B (i:C):ContinuousOn (gauge H (rightShift m) i) interval:=(S.cH i).add continuousOn_const
  exact (((((A 0).pow 2).add ((A 1).pow 2)).sub ((B 0).pow 2)).sub ((B 1).pow 2)).div_const 2
theorem integrated {h H:Profile} {T:MatrixProfile} (S:System h H T) (m:Tile ℝ) (k:ℝ):
    J k h H m T=k*(potential h H m (-1)-potential h H m 1)+curl m*occ k T 1 0 := by
  have scale:ContinuousOn (fun x=>curl m*T 1 0 x) interval:=continuousOn_const.mul (S.cT 1 0)
  have FT:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=potential h H m)
    (f':=fun x=>stress h H m T x-curl m*T 1 0 x) (show (-1:ℝ)≤1 by norm_num)
    (pot_cont S m) (fun x px=>potential_slope S m px) (integrable ((stress_cont S m).sub scale))
  rw [intervalIntegral.integral_sub (integrable (stress_cont S m)) (integrable scale),
    intervalIntegral.integral_const_mul] at FT
  unfold J occ;linear_combination -k*FT
/-- The north regularity conditions on the two negative-flux links and
    the choice of the second left angular origin of (3.49),(3.55). -/
structure North (h H:Profile) (m:Tile ℝ):Prop where
  first:H 0 1-h 0 1=m 0 0
  second:H 1 1-h 0 1=m 0 1
  low:(h 1 1+leftShift m 1)-h 0 1=flux H 1-flux h 1
theorem endpoint {h H:Profile} {T:MatrixProfile} (S:System h H T) (m:Tile ℝ)
    (N:North h H m):potential h H m (-1)-potential h H m 1=flux H 0*(flux H 1-flux h 1) := by
  let t:=h 0 1;let a:=flux h 0;let b:=flux h 1;let c:=flux H 0;let d:=flux H 1
  have sum:a+b=c+d:=D4FluxFourColorGaussOccupations.trace_flux S
  have left0:gauge h (leftShift m) 0 1=t:=by simp [gauge,leftShift,t]
  have left1:gauge h (leftShift m) 1 1=t+(d-b):=by change _+_=_+(_-_);linarith [N.low]
  have right0:gauge H (rightShift m) 0 1=t:=by simp [gauge,rightShift,t];linarith [N.first]
  have right1:gauge H (rightShift m) 1 1=t:=by simp [gauge,rightShift,t];linarith [N.second]
  have delta (u:Profile) (v:C→ℝ) (i:C):gauge u v i (-1)=gauge u v i 1+flux u i:=by unfold gauge flux;ring
  unfold potential
  rw [delta,delta h _ 1,delta H _ 0,delta H _ 1,left0,left1,right0,right1]
  change ((t+a)^2+(t+(d-b)+b)^2-(t+c)^2-(t+d)^2)/2-
    (t^2+(t+(d-b))^2-t^2-t^2)/2=c*(d-b)
  rw [show a=c+d-b by linarith];ring
theorem general_spin {h H:Profile} {T:MatrixProfile} (S:System h H T) (m:Tile ℝ)
    (N:North h H m) (k:ℝ):J k h H m T=k*flux H 0*(flux H 1-flux h 1)+curl m*occ k T 1 0 := by
  rw [integrated S,endpoint S m N];ring
end AdS4CFT3.D4FluxFourColorAngularBoundary
#print axioms AdS4CFT3.D4FluxFourColorAngularBoundary.general_spin

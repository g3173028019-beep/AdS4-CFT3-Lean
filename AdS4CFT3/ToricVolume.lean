import AdS4CFT3.ToricProjective
/-! The pulled-back Fubini--Study Riemannian volume on the actual
complex projective coordinate cycles. Full closed simplex is covered;
deleting zero-measure faces and angular seams gives a once-covered
regular parametrization. Vol(CP²)=π²/2, Vol(CP³)=π³/6. -/
noncomputable section
namespace AdS4CFT3.ToricVolume
open ToricGram ToricLift ToricProjective Matrix MeasureTheory Set
open scoped BigOperators Interval
theorem block_form {n:ℕ} (t a b:Vec n):dotProduct (Sum.elim a b) ((ToricGram.metric t).mulVec (Sum.elim a b))=
    dotProduct a ((Rad t).mulVec a)/4+dotProduct b ((Ang t).mulVec b):=by
  rw [ToricGram.metric,Matrix.fromBlocks_mulVec,sumElim_dotProduct_sumElim]
  change dotProduct a (((1/4:ℝ) • Rad t).mulVec a+(0:Matrix _ _ _).mulVec b)+dotProduct b ((0:Matrix _ _ _).mulVec a+(Ang t).mulVec b)=_
  simp only [zero_mulVec,add_zero,zero_add,smul_mulVec,dotProduct_smul,smul_eq_mul];ring

def jac {n:ℕ} (t:Vec n):ℝ:=Real.sqrt (ToricGram.metric t).det
theorem simplex_2 {x y:ℝ} (hx:0<x) (hy:0<y) (h:x+y<1):jac ![x,y]=1/4:=by
  rw [jac,density _ (by intro i;fin_cases i <;> simpa) (by simp [head,Fin.sum_univ_two];linarith)];norm_num
theorem simplex_3 {x y z:ℝ} (hx:0<x) (hy:0<y) (hz:0<z) (h:x+y+z<1):jac ![x,y,z]=1/8:=by
  rw [jac,density _ (by intro i;fin_cases i <;> simpa) (by simp [head,Fin.sum_univ_three];linarith)];norm_num

theorem slice (r:ℝ) (hr:0≤r) (m:ℕ):(∫x in Ioo (0:ℝ) r,(r-x)^m)=r^(m+1)/(m+1):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hr,intervalIntegral.integral_comp_sub_left (fun y:ℝ=>y^m),sub_self,sub_zero,_root_.integral_pow];simp
theorem flat (r:ℝ) (hr:0≤r) (q:ℝ):(∫_:ℝ in Ioo (0:ℝ) r,q)=r*q:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hr,intervalIntegral.integral_const];simp
def cp2:ℝ:=(2*Real.pi)^2*∫x in Ioo (0:ℝ) 1,∫y in Ioo (0:ℝ) (1-x),jac ![x,y]
def cp3:ℝ:=(2*Real.pi)^3*∫x in Ioo (0:ℝ) 1,∫y in Ioo (0:ℝ) (1-x),∫z in Ioo (0:ℝ) (1-x-y),jac ![x,y,z]
theorem volume_two:cp2=Real.pi^2/2:=by
  have cut (x:ℝ) (h:x∈Ioo (0:ℝ) 1):
      (∫y in Ioo (0:ℝ) (1-x),jac ![x,y])=(1-x)*(1/4):=by
    rw [←flat (1-x) (by linarith [h.2])];apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy;exact simplex_2 h.1 hy.1 (by linarith [hy.2])
  unfold cp2
  rw [setIntegral_congr_fun measurableSet_Ioo cut,integral_mul_const]
  have h:=slice 1 (by norm_num) 1;simp only [pow_one] at h;rw [h];norm_num;ring
theorem volume_three:cp3=Real.pi^3/6:=by
  have inner (x y:ℝ) (hx:x∈Ioo (0:ℝ) 1) (hy:y∈Ioo (0:ℝ) (1-x)):
      (∫z in Ioo (0:ℝ) (1-x-y),jac ![x,y,z])=(1-x-y)*(1/8):=by
    rw [←flat (1-x-y) (by linarith [hy.2])];apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz;exact simplex_3 hx.1 hy.1 hz.1 (by linarith [hz.2])
  have middle (x:ℝ) (hx:x∈Ioo (0:ℝ) 1):
      (∫y in Ioo (0:ℝ) (1-x),∫z in Ioo (0:ℝ) (1-x-y),jac ![x,y,z])=(1-x)^2*(1/16):=by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun y hy=>inner x y hx hy),integral_mul_const]
    have h:=slice (1-x) (by linarith [hx.2]) 1;simp only [pow_one] at h;rw [h];norm_num;ring
  unfold cp3;rw [setIntegral_congr_fun measurableSet_Ioo middle,integral_mul_const,slice 1 (by norm_num) 2];norm_num;ring
end AdS4CFT3.ToricVolume
#print axioms AdS4CFT3.ToricVolume.block_form
#print axioms AdS4CFT3.ToricVolume.volume_two
#print axioms AdS4CFT3.ToricVolume.volume_three

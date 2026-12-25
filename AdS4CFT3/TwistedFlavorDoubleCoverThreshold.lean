import AdS4CFT3.TwistedFlavorDoubleCoverChemistry
/-! # Sharp comparison of the two independently normalized continuum candidates
This compares only the original selected coefficient and the reduced
selected coefficient divided by √2. The latter is a covering upper
candidate, not the signed index or a lower estimate. In particular no
choice of principal phases can force it to be lower everywhere. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Real Finset
def selectedCoefficient (k:ℝ)(D:Fin 4→ℝ):ℝ:=Real.sqrt (2*k*(∏i,D i))/3*(∑i,1/D i)
def branchLabels (b x y z:ℝ):Fin 4→ℝ:=![b,x,y,z]
def crossedLabels (a x y z:ℝ):Fin 4→ℝ:=![2*a,2*x,2*y,2*z]

theorem original_squared (k b x y z:ℝ)(h:0≤2*k*(b*x*y*z)):
    selectedCoefficient k (branchLabels b x y z)^2=2*k*(b*x*y*z)/9*(1/b+1/x+1/y+1/z)^2:=by
  have P:(∏i,branchLabels b x y z i)=b*x*y*z:=by simp [Fin.prod_univ_four,branchLabels]
  have S:(∑i,1/branchLabels b x y z i)=1/b+1/x+1/y+1/z:=by simp [Fin.sum_univ_four,branchLabels]
  rw [selectedCoefficient,P,S,mul_pow,div_pow,Real.sq_sqrt h];norm_num

/-- The common positive normalization in the difference retains the
doubling of the level and of the rank. b=a+π in the physical chamber. -/
theorem exact_two_branch_discriminant {k a b x y z:ℝ}(kp:0<k)(ap:0<a)(bp:0<b)(xp:0<x)(yp:0<y)(zp:0<z):
    selectedCoefficient (2*k) (branchLabels b x y z)^2-
      (selectedCoefficient k (crossedLabels a x y z)/Real.sqrt 2)^2=
    4*k*x*y*z/9*(b-a)*((1/x+1/y+1/z)^2-1/(a*b)):=by
  have ec:crossedLabels a x y z=branchLabels (2*a) (2*x) (2*y) (2*z):=rfl
  rw [ec,div_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),original_squared _ _ _ _ _ (by positivity),
    original_squared _ _ _ _ _ (by positivity)]
  field_simp;ring

theorem covering_candidate_strictly_below_iff {k a b x y z:ℝ}(kp:0<k)(ap:0<a)
    (ab:a<b)(xp:0<x)(yp:0<y)(zp:0<z):
    selectedCoefficient k (crossedLabels a x y z)/Real.sqrt 2<
      selectedCoefficient (2*k) (branchLabels b x y z) ↔ 1<a*b*(1/x+1/y+1/z)^2:=by
  have bp:=ap.trans ab
  have o:0<selectedCoefficient (2*k) (branchLabels b x y z):=by
    simp [selectedCoefficient,Fin.prod_univ_four,Fin.sum_univ_four,branchLabels];positivity
  have c:0<selectedCoefficient k (crossedLabels a x y z)/Real.sqrt 2:=by
    simp [selectedCoefficient,Fin.prod_univ_four,Fin.sum_univ_four,crossedLabels];positivity
  have mul:0<4*k*x*y*z/9*(b-a):=by positivity
  have ba:0<a*b:=mul_pos ap bp
  have e:=exact_two_branch_discriminant kp ap bp xp yp zp
  rw [←sq_lt_sq₀ c.le o.le,←sub_pos,e,mul_pos_iff_of_pos_left mul,sub_pos,
    div_lt_iff₀ ba,mul_comm ((1/x+1/y+1/z)^2)]

theorem covering_candidate_strictly_above_iff {k a b x y z:ℝ}(kp:0<k)(ap:0<a)
    (ab:a<b)(xp:0<x)(yp:0<y)(zp:0<z):
    selectedCoefficient (2*k) (branchLabels b x y z)<
      selectedCoefficient k (crossedLabels a x y z)/Real.sqrt 2 ↔ a*b*(1/x+1/y+1/z)^2<1:=by
  have bp:=ap.trans ab
  have o:0<selectedCoefficient (2*k) (branchLabels b x y z):=by
    simp [selectedCoefficient,Fin.prod_univ_four,Fin.sum_univ_four,branchLabels];positivity
  have c:0<selectedCoefficient k (crossedLabels a x y z)/Real.sqrt 2:=by
    simp [selectedCoefficient,Fin.prod_univ_four,Fin.sum_univ_four,crossedLabels];positivity
  have mul:0<4*k*x*y*z/9*(b-a):=by positivity
  have ba:0<a*b:=mul_pos ap bp
  have e:=exact_two_branch_discriminant kp ap bp xp yp zp
  rw [←sq_lt_sq₀ o.le c.le,←sub_neg,e,show 4*k*x*y*z/9*(b-a)*((1/x+1/y+1/z)^2-1/(a*b))<0 ↔ (1/x+1/y+1/z)^2-1/(a*b)<0 by
      constructor
      · intro e;by_contra! hn;exact (not_lt_of_ge (mul_nonneg mul.le hn)) e
      · exact mul_neg_of_pos_of_neg mul,sub_neg,
    lt_div_iff₀ ba,mul_comm ((1/x+1/y+1/z)^2)]

theorem genuine_chamber_has_both_orders {k:ℝ}(kp:0<k):
    (selectedCoefficient (2*k) (nearWall (Real.pi/1000))<
       selectedCoefficient k (nearWallReduced (Real.pi/1000))/Real.sqrt 2) ∧
    (selectedCoefficient k (nearWallReduced (Real.pi/64))/Real.sqrt 2<
       selectedCoefficient (2*k) (nearWall (Real.pi/64))):=by
  have lab(e:ℝ):nearWallReduced e=crossedLabels e ((Real.pi-e)/6) ((Real.pi-e)/3) ((Real.pi-e)/2):=by
    funext i;fin_cases i <;>simp [nearWallReduced,crossedLabels] <;>ring
  have i1:0<Real.pi-Real.pi/1000:=by linarith only [Real.pi_pos]
  have i2:0<Real.pi-Real.pi/64:=by linarith only [Real.pi_pos]
  constructor
  · rw [lab];change selectedCoefficient _ (branchLabels _ _ _ _)<_
    rw [covering_candidate_strictly_above_iff kp (by positivity) (by linarith only [Real.pi_pos])
      (by positivity) (by positivity) (by positivity)]
    field_simp [ne_of_gt Real.pi_pos];nlinarith only [sq_pos_of_pos Real.pi_pos]
  · rw [lab];change _<selectedCoefficient _ (branchLabels _ _ _ _)
    rw [covering_candidate_strictly_below_iff kp (by positivity) (by linarith only [Real.pi_pos])
      (by positivity) (by positivity) (by positivity)]
    field_simp [ne_of_gt Real.pi_pos];nlinarith only [sq_pos_of_pos Real.pi_pos]

#print axioms exact_two_branch_discriminant
#print axioms genuine_chamber_has_both_orders
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover


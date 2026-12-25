import AdS4CFT3.MABJMMagneticBranchExistence
/-! The two equal-flux branch-2 horizons have genuinely different
entropies. For n>1/3 the smaller repeated fugacity has strictly
larger entropy. Compare the exact positive squared entropies
after reducing the rational functions by their common quadratic,
not a numerical comparison or a choice of dominant path integral. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def areaShape (u:ℝ):ℝ:=sqrt (1-2*u)*(1-2*u+3*u^2)/(2-3*u)
def areaNumReduced (n u:ℝ):ℝ:=
  -(54*n^4*u-36*n^4-9*n^3*u+12*n^3+9*n^2*u-9*n^2+n*u+2*n+u-1)/3
def areaDenReduced (n u:ℝ):ℝ:= -9*n*u+6*n-3*u+1

theorem area_positive {u:ℝ}(h:u∈Ioo 0 (1/2)):0<areaShape u:=by
  unfold areaShape
  have a:0<1-2*u:=by linarith [h.2]
  have b:0<1-2*u+3*u^2:=by nlinarith [sq_nonneg u]
  have c:0<2-3*u:=by linarith [h.2]
  positivity

theorem area_num_reduction {n u:ℝ}(e:3*u^2+(3*n-3)*u+1-2*n=0):
    (1-2*u)*(1-2*u+3*u^2)^2=areaNumReduced n u:=by
  unfold areaNumReduced
  linear_combination (-(-18*n^3+18*n^2*u-3*n^2-18*n*u^2+9*n*u-6*n+18*u^3-15*u^2+11*u-2)/3)*e

theorem area_den_reduction {n u:ℝ}(e:3*u^2+(3*n-3)*u+1-2*n=0):
    (2-3*u)^2=areaDenReduced n u:=by unfold areaDenReduced;linear_combination 3*e

theorem area_sq_reduced {n u:ℝ}(h:u∈Ioo 0 (1/2))(e:3*u^2+(3*n-3)*u+1-2*n=0):
    areaShape u^2=areaNumReduced n u/areaDenReduced n u:=by
  unfold areaShape
  rw [div_pow,mul_pow,sq_sqrt (by linarith [h.2]:0≤1-2*u),area_num_reduction e,area_den_reduction e]

theorem area_cross (n u v:ℝ):
    areaNumReduced n u*areaDenReduced n v-areaNumReduced n v*areaDenReduced n u=
      (2/3)*(n+1)*(3*n-1)*(v-u):=by unfold areaNumReduced areaDenReduced;ring

theorem branch2_entropy_order {n:ℝ}(h:n∈Ioo (1/3) (1/2)):
    areaShape (branch2plus n)<areaShape (branch2minus n):=by
  have hh:n∈Ico (1/3) (1/2):=⟨h.1.le,h.2⟩
  obtain ⟨⟨l,r⟩,ep,em⟩:=branch2_data hh
  have D:0<branch2Disc n:=by unfold branch2Disc;exact mul_pos (by linarith [h.1]) (by linarith [h.1])
  have d:branch2minus n<branch2plus n:=by unfold branch2minus branch2plus;linarith [sqrt_pos.mpr D]
  have hl:branch2minus n∈Ioo 0 (1/2):=⟨l,d.trans r⟩
  have hr:branch2plus n∈Ioo 0 (1/2):=⟨l.trans d,r⟩
  apply (sq_lt_sq₀ (area_positive hr).le (area_positive hl).le).mp
  rw [area_sq_reduced hr ep,area_sq_reduced hl em]
  have e1:0<areaDenReduced n (branch2minus n):=by rw [←area_den_reduction em];exact sq_pos_of_pos (by linarith [hl.2])
  have e2:0<areaDenReduced n (branch2plus n):=by rw [←area_den_reduction ep];exact sq_pos_of_pos (by linarith [hr.2])
  apply (div_lt_div_iff₀ e2 e1).mpr
  have e:=area_cross n (branch2minus n) (branch2plus n)
  have p:0<(2/3:ℝ)*(n+1)*(3*n-1)*(branch2plus n-branch2minus n):=by positivity [show 0<n+1 by linarith [h.1],show 0<3*n-1 by linarith [h.1],sub_pos.mpr d]
  linarith

theorem branch2_entropy_formula {G g n u:ℝ}(hG:0<G)(hg:0<g)(hu:u∈Ioo 0 (1/2)):
    magneticEntropy G g n u u (1-2*u)=π*n/(2*G*g^2)*areaShape u:=by
  unfold magneticEntropy horizonH2 rootProd ps areaShape
  rw [show u*u*(1-2*u)=u^2*(1-2*u) by ring,sqrt_mul (sq_nonneg u),sqrt_sq hu.1.le]
  have e:u*u+u*(1-2*u)+u*(1-2*u)=u*(2-3*u):=by ring
  rw [e]
  field_simp [hG.ne',hg.ne',hu.1.ne',show 2-3*u≠0 by linarith [hu.2]]
  ring

theorem actual_entropy_order {G g n k:ℝ}(hG:0<G)(hg:0<g)(hk:0<k)(h:n∈Ioo (1/3) (1/2)):
    magneticEntropy G g k (branch2plus n) (branch2plus n) (1-2*branch2plus n)<
    magneticEntropy G g k (branch2minus n) (branch2minus n) (1-2*branch2minus n):=by
  have hh:n∈Ico (1/3) (1/2):=⟨h.1.le,h.2⟩
  obtain ⟨⟨l,r⟩,ep,em⟩:=branch2_data hh
  have d:branch2minus n≤branch2plus n:=by
    unfold branch2minus branch2plus
    linarith [sqrt_nonneg (branch2Disc n)]
  have hl:branch2minus n∈Ioo 0 (1/2):=⟨l,d.trans_lt r⟩
  have hr:branch2plus n∈Ioo 0 (1/2):=⟨l.trans_le d,r⟩
  rw [branch2_entropy_formula hG hg hr,branch2_entropy_formula hG hg hl]
  exact mul_lt_mul_of_pos_left (branch2_entropy_order h) (by positivity)

#print axioms branch2_entropy_order
#print axioms actual_entropy_order
end AdS4CFT3.MABJM.Magnetic

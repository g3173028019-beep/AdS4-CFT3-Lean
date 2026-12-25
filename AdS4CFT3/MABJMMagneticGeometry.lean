import AdS4CFT3.MABJMMagneticSurjection
/-! Regular geometric near-horizon data for the entire physical
mABJM magnetic triangle. The physical hypermultiplet radius X
and AdS2/Σ scales are derived from the actual xi formulas
(1801.03135, eq.5.11), and positivity follows from the simplex.
No claim of global asymptotically Warner interpolation. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set Filter
open scoped Topology

def horizonF2 (g a b c:ℝ):ℝ:=rootProd a b c/(2*g^2)
def horizonH2 (g a b c:ℝ):ℝ:=rootProd a b c*(1-ps a b c)/(2*g^2*ps a b c)
def horizonX (a b c:ℝ):ℝ:=ps a b c

theorem xi_pair {a b c:ℝ}(h:simplex a b c):
    xi a b c*xi b c a+xi a b c*xi c a b+xi b c a*xi c a b=ps a b c/(a*b*c):=by
  have p:0<a*b*c:=by positivity [h.1,h.2.1,h.2.2.1]
  have r:0<rootProd a b c:=sqrt_pos.mpr p
  have e:rootProd a b c^2=a*b*c:=sq_sqrt p.le
  unfold xi ps
  rw [root_cycle b c a,root_cycle a b c,←e]
  field_simp [r.ne']

theorem xi_inverse_pair {a b c:ℝ}(h:simplex a b c):
    1/xi a b c+1/xi b c a+1/xi c a b=ps a b c/rootProd a b c:=by
  have p:0<a*b*c:=by positivity [h.1,h.2.1,h.2.2.1]
  have r:0<rootProd a b c:=sqrt_pos.mpr p
  have e:rootProd a b c^2=a*b*c:=sq_sqrt p.le
  unfold xi ps
  rw [root_cycle b c a,root_cycle a b c]
  field_simp [r.ne',h.1.ne',h.2.1.ne',h.2.2.1.ne']
  rw [e]
  ring

theorem hyper_radius_constraint {a b c:ℝ}(h:simplex a b c):
    1+(xi a b c^2+xi b c a^2+xi c a b^2)/
      (xi a b c*xi b c a+xi a b c*xi c a b+xi b c a*xi c a b)=
      (1-horizonX a b c)/horizonX a b c:=by
  have hp:=pair_pos h
  have p:0<a*b*c:=by positivity [h.1,h.2.1,h.2.2.1]
  have r:0<rootProd a b c:=sqrt_pos.mpr p
  have e:rootProd a b c^2=a*b*c:=sq_sqrt p.le
  rw [xi_pair h]
  unfold xi horizonX
  rw [root_cycle b c a,root_cycle a b c,div_pow,div_pow,div_pow,e]
  field_simp [p.ne',hp.ne']
  unfold ps
  rw [mul_div_cancel_left₀ _ p.ne']
  nlinarith [congrArg (fun x:ℝ=>x^2) h.2.2.2]

theorem actual_horizon_scales {g a b c:ℝ}(hg:g≠0)(h:simplex a b c):
    horizonF2 g a b c=1/(2*g^2*(xi a b c*xi b c a*xi c a b)) ∧
    horizonH2 g a b c=1/(2*g^2)*(xi a b c*xi b c a*xi c a b-
      (1/xi a b c+1/xi b c a+1/xi c a b))/
      (xi a b c*xi b c a+xi a b c*xi c a b+xi b c a*xi c a b):=by
  rw [xi_product h,xi_inverse_pair h,xi_pair h]
  have hp:=pair_pos h
  have p:0<a*b*c:=by positivity [h.1,h.2.1,h.2.2.1]
  have r:0<rootProd a b c:=sqrt_pos.mpr p
  have e:rootProd a b c^2=a*b*c:=sq_sqrt p.le
  unfold horizonF2 horizonH2
  constructor
  · field_simp [hg,r.ne']
  · rw [←e]
    field_simp [hg,r.ne',hp.ne']

theorem regular_data {g a b c:ℝ}(hg:g≠0)(h:simplex a b c):
    0<horizonF2 g a b c ∧ 0<horizonH2 g a b c ∧ 0<horizonX a b c ∧ horizonX a b c<1:=by
  have p:=pair_pos h
  have q:=pair_le h
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  unfold horizonF2 horizonH2 horizonX
  exact ⟨by positivity,by positivity [show 0<1-ps a b c by linarith],p,by linarith⟩

theorem horizon_ratio {g a b c:ℝ}(hg:g≠0)(h:simplex a b c):
    horizonH2 g a b c/horizonF2 g a b c=(1-ps a b c)/ps a b c ∧
      2≤horizonH2 g a b c/horizonF2 g a b c:=by
  have p:=pair_pos h
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  have e:horizonH2 g a b c/horizonF2 g a b c=(1-ps a b c)/ps a b c:=by
    unfold horizonH2 horizonF2
    field_simp [hg,r.ne',p.ne']
  rw [e]
  exact ⟨rfl,(le_div_iff₀ p).mpr (by linarith [pair_le h])⟩

#print axioms actual_horizon_scales
#print axioms regular_data
end AdS4CFT3.MABJM.Magnetic

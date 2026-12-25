import AdS4CFT3.MABJMFullScalarJet
/-! Complete simultaneous seven-real-scalar quadratic form of the
actual Warner-vacuum truncation. All mixed terms are fixed by a
joint exact potential jet; real/imaginary and flavor-singlet
decoupling are conclusions, not assumptions. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

def fullMassForm (A B C a b c d:ℝ):ℝ:=
  2/(1-warner^2)^2*(axMassForm A B C+axMassForm a b c)-
  (6+4*sqrt 3)*(A+B+C)*d+27/2*d^2

theorem full_stationarity (A B C a b c d:ℝ):
    (fullN A B C a b c d).v1*(fullD A B C a b c d).v0-
    (fullN A B C a b c d).v0*(fullD A B C a b c d).v1=0:=by
  rw [fullN_first,fullD_zero,fullN_zero,fullD_first]
  unfold denBase numBase
  linear_combination (-512*(A+B+C))*warner_poly

theorem full_coefficient (A B C a b c d:ℝ):
    ((fullN A B C a b c d).v2*(fullD A B C a b c d).v0-
    (fullN A B C a b c d).v0*(fullD A B C a b c d).v2)/(fullD A B C a b c d).v0^2=
      w0^2*fullMassForm A B C a b c d:=by
  rw [fullN_second,fullD_second,fullN_zero,fullD_zero]
  have h:0<1-warner^2:=disk_pos warner_abs
  have d0:0<denBase/2:=by positivity [denBase_pos]
  have w:w0^2=3*sqrt 3/4:=ir_warp_square
  have t:sqrt 3=warner+2:=by unfold warner;ring
  rw [w,t]
  unfold fullMassForm
  rw [t]
  have cross:3*(warner+2)/4*(6+4*(warner+2))=9/2*(warner+4):=by nlinarith [warner_poly]
  have e:3*(warner+2)/4*(2/(1-warner^2)^2*(axMassForm A B C+axMassForm a b c)-
    (6+4*(warner+2))*(A+B+C)*d+27/2*d^2)=
    ((warner+2)*(-allQ A B C a b c+4*(pairSum A B C+pairSum a b c))+
    (-(9/2)*(warner+4)*(A+B+C)*d+81/8*(warner+2)*d^2)*(1-warner^2)^2)/(1-warner^2)^2:=by
    calc
      _ = 3*(warner+2)/4*(2/(1-warner^2)^2*(axMassForm A B C+axMassForm a b c))-
          (3*(warner+2)/4*(6+4*(warner+2)))*(A+B+C)*d+3*(warner+2)/4*(27/2*d^2):=by ring
      _ = _ := by
        rw [cross]
        unfold axMassForm allQ pairSum chargeNorm
        field_simp [h.ne']
        ring
  rw [e]
  apply (div_eq_div_iff (pow_ne_zero _ d0.ne') (pow_ne_zero _ h.ne')).mpr
  unfold denBase numBase allQ pairSum chargeNorm
  linear_combination
    (256*(44*warner^4-97*warner^3+274*warner^2+1547*warner+410)/9*(A^2+B^2+C^2+a^2+b^2+c^2)-
      1024*(26*warner+7)*(warner^3-4*warner^2+13*warner+56)/9*(A*B+A*C+B*C+a*b+a*c+b*c)+
      512*(warner-1)^2*(warner+1)^2*(676*warner+185)*(A+B+C)*d-
      29952*(warner-1)^2*(warner+1)^2*(26*warner+7)*d^2)*warner_poly

theorem full_physical_hessian (A B C a b c d:ℝ):
    Tendsto (fun r=>(complexPotential (warner+A*r) (warner+B*r) (warner+C*r)
      (a*r) (b*r) (c*r) (1/3+d*r)-potential warner (1/3))/r^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (w0^2*fullMassForm A B C a b c d)):=by
  have d0:(fullD A B C a b c d).v0≠0:=by rw [fullD_zero];exact (show 0<denBase/2 by positivity [denBase_pos]).ne'
  have e:=QJet.ratio_stationary (fullN A B C a b c d) (fullD A B C a b c d) d0 (full_stationarity A B C a b c d)
  rw [full_coefficient] at e
  have ebase:(fullN A B C a b c d).v0/(fullD A B C a b c d).v0=potential warner (1/3):=by
    rw [fullN_zero,fullD_zero,←potential_base]
    ring
  simpa [fullN_eval,fullD_eval,ebase,complexPotential] using e

#print axioms full_physical_hessian
end AdS4CFT3.MABJM

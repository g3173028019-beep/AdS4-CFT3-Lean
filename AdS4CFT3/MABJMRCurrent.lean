import AdS4CFT3.MABJMUVFullSpectrum
/-! Independent R-current ratio from the actual gauging moment maps
(arXiv:1801.03135 (B.23)-(B.24)). Fix gravitino R charge to unity
on both vacua, and project to the massless hyper-neutral direction.
The resulting positive Maxwell norm ratio equals the holographic
radius-squared and independently extremized sphere free energy
ratio. This uses the same Ward normalization at both endpoints. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped BigOperators

def momentP (X:ℝ)(i:Fin 4):ℝ:=
  if i=0 then -(1-2*X)/(1-X) else -1/(1-X)

def Ruv (i:Fin 4):ℝ:=1/4
def Rir (i:Fin 4):ℝ:=if i=0 then 1/2 else 1/6
def Rcharge (X:ℝ)(v:Fin 4→ℝ):ℝ:=∑ i,momentP X i*v i
def MaxwellNorm (t:ℝ)(v:Fin 4→ℝ):ℝ:=∑ i,vectorK t i*(v i)^2

theorem R_uv_charge:Rcharge 0 Ruv= -1:=by norm_num [Rcharge,momentP,Ruv,Fin.sum_univ_four]
theorem R_ir_charge:Rcharge (1/3) Rir= -1:=by norm_num [Rcharge,momentP,Rir,Fin.sum_univ_four]
theorem R_ir_neutral:phaseGauge Rir=0:=by norm_num [phaseGauge,Rir,massiveCharge,Fin.sum_univ_four]
theorem UV_kinetic (i:Fin 4):vectorK 0 i=1:=by
  unfold vectorK
  by_cases e:i=0
  · subst i;rw [zeroth_coupling (by norm_num)];norm_num
  · rw [flavor_coupling (by norm_num) e];norm_num

theorem Ruv_norm:MaxwellNorm 0 Ruv=1/4:=by
  unfold MaxwellNorm
  simp_rw [UV_kinetic]
  norm_num [Ruv,Fin.sum_univ_four]

theorem Rir_norm:MaxwellNorm warner Rir=sqrt 3/9:=by
  unfold MaxwellNorm
  simp_rw [IR_kinetic_entries]
  norm_num [Rir,Fin.sum_univ_four]
  have h:0<sqrt (3:ℝ):=by positivity
  field_simp [h.ne']
  nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤3)]

theorem Rcurrent_ratio:MaxwellNorm warner Rir/MaxwellNorm 0 Ruv=bulkRatio warner (1/3):=by
  rw [Rir_norm,Ruv_norm,IR_bulk_value]
  have h:0<sqrt (3:ℝ):=by positivity
  field_simp [h.ne']
  nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤3)]

theorem Rcurrent_minimum_UV {v:Fin 4→ℝ}(h:Rcharge 0 v= -1):
    MaxwellNorm 0 Ruv≤MaxwellNorm 0 v:=by
  unfold Rcharge at h
  norm_num [momentP,Fin.sum_univ_four] at h
  rw [Ruv_norm]
  unfold MaxwellNorm
  simp_rw [UV_kinetic]
  norm_num [Fin.sum_univ_four]
  nlinarith [sq_nonneg (v 0-1/4),sq_nonneg (v 1-1/4),sq_nonneg (v 2-1/4),sq_nonneg (v 3-1/4)]

theorem Rcurrent_minimum_IR {v:Fin 4→ℝ}(h:Rcharge (1/3) v= -1)(hn:phaseGauge v=0):
    MaxwellNorm warner Rir≤MaxwellNorm warner v:=by
  unfold Rcharge at h
  norm_num [momentP,Fin.sum_univ_four] at h
  unfold phaseGauge at hn
  norm_num [massiveCharge,Fin.sum_univ_four] at hn
  have e:v 0=1/2:=by linarith
  have s:v 1+v 2+v 3=1/2:=by linarith
  rw [Rir_norm]
  unfold MaxwellNorm
  simp_rw [IR_kinetic_entries]
  norm_num [Fin.sum_univ_four,e]
  have hs:0<sqrt (3:ℝ):=by positivity
  have q:(1/(sqrt (3:ℝ))^3)*(1/2)^2=sqrt 3/36:=by
    field_simp [hs.ne']
    rw [show sqrt (3:ℝ)^4=(sqrt (3:ℝ)^2)^2 by ring,sq_sqrt (by norm_num)];norm_num
  rw [show (sqrt (3:ℝ)^3)⁻¹*(1/4)=sqrt 3/36 by convert q using 1 <;> ring]
  have w:1/12≤v 1^2+v 2^2+v 3^2:=by nlinarith [sq_nonneg (v 1-1/6),sq_nonneg (v 2-1/6),sq_nonneg (v 3-1/6)]
  nlinarith [mul_le_mul_of_nonneg_left w hs.le]

#print axioms Rcurrent_ratio
#print axioms Rcurrent_minimum_IR
end AdS4CFT3.MABJM

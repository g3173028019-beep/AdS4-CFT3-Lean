import AdS4CFT3.HydroElectricRNShearUVBoundaryValue
/-!
# Exactly unit Dirichlet data at the regulator and vacuum subtraction

The normalization V(δ) used for the monotone gluing proof is harmless
but is not literally unit source at positive cutoff. Scaling the entire
test space, not just a chosen minimizing path, fixes this distinction.
The regulated *unit-source* RN action minus its pure Poincaré-AdS
answer tends to the same continuum answer.
-/
noncomputable section
set_option maxHeartbeats 345000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

theorem density_homogeneous (a k s:ℝ) (Y D:ℝ→ℝ):
    density a k (fun t=>s*Y t) (fun t=>s*D t)=fun t=>s^2*density a k Y D t:=by
  funext t;unfold density energy;ring

theorem Chain.scale {a k l u v w E:ℝ} (path:Chain a k l v u w E) (s:ℝ):
    Chain a k l (s*v) u (s*w) (s^2*E):=by
  induction path with
  | @single l u ord p=>
    let h:=density_homogeneous a k s p.y p.d
    let f:Piece a k l u:=⟨fun t=>s*p.y t,fun t=>s*p.d t,continuousOn_const.mul p.cy,
      continuousOn_const.mul p.cd,fun t z=>(p.slope t z).const_mul s,by rw [h];exact p.finite.const_mul _⟩
    have A:=Chain.single ord f
    change Chain a k l (s*p.y l) u (s*p.y u)
      (∫x in l..u,density a k (fun t=>s*p.y t) (fun t=>s*p.d t) x) at A
    rwa [h,intervalIntegral.integral_const_mul] at A
  | glue _ _ A B=>
    simpa only [mul_add] using A.glue B

def atSource (a k δ S:ℝ):Set ℝ:={E|∃v w e g t,
  Chain a k δ S b v e ∧ Chain a k b v c w g ∧ Chain a k c w 1 0 t ∧ E=e+g+t}
def action (a k δ S:ℝ):ℝ:=sInf (atSource a k δ S)
def unitSubtraction (a k δ:ℝ):ℝ:=action a k δ 1-k^2/(δ*(1+k*δ))

theorem membership_scale {a k δ S E:ℝ} (h:E∈atSource a k δ S) (r:ℝ):
    r^2*E∈atSource a k δ (r*S):=by
  obtain ⟨v,w,e,g,t,A,B,C,rfl⟩:=h
  have H:=C.scale r;rw [mul_zero] at H
  exact ⟨_,_,_,_,_,A.scale r,B.scale r,H,by ring⟩

theorem lower_zero {a k δ:ℝ} (hot:a<3) (dp:0<δ) (S:ℝ): BddBelow (atSource a k δ S):=by
  refine ⟨0,?_⟩;rintro _ ⟨v,w,e,g,t,A,B,C,rfl⟩
  have H:=(A.glue (B.glue C)).positive (fun x h=>(Tensor.black_positive hot ⟨(dp.trans h.1).le,h.2⟩).le)
  linarith only [H]

theorem scaling_le {a k δ S r:ℝ} (hot:a<3) (dp:0<δ)
    (ne:(atSource a k δ S).Nonempty) (rn:r≠0):
    action a k δ (r*S)≤r^2*action a k δ S:=by
  have rp:0<r^2:=sq_pos_of_ne_zero rn
  have L:action a k δ (r*S)/r^2≤action a k δ S:=by
    apply le_csInf ne;intro x h
    apply (div_le_iff₀ rp).mpr
    change sInf (atSource a k δ (r*S))≤x*r^2
    rw [mul_comm x (r^2)];exact csInf_le (lower_zero hot dp (r*S)) (membership_scale h r)
  exact (div_le_iff₀ rp).mp L|>.trans_eq (mul_comm _ _)

theorem vacuum_pos {k δ:ℝ} (kp:0<k) (dp:0<δ):0<vac k δ:=by unfold vac decay;positivity

theorem regulator_normalized {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b):
    unitSubtraction a k δ=renormalized a k δ/(vac k δ)^2:=by
  let v:=vac k δ
  have vp:0<v:=vacuum_pos kp dp
  have raw:(atSource a k δ v).Nonempty:=⟨_,vacuum_competitor an hot dp db⟩
  have mul:v⁻¹*v=1:=inv_mul_cancel₀ vp.ne'
  have mono:=scaling_le (r:=v⁻¹) hot dp raw (inv_ne_zero vp.ne');rw [mul] at mono
  have unit:(atSource a k δ 1).Nonempty:=by obtain ⟨e,h⟩:=raw;rw [←mul];exact ⟨_,membership_scale h v⁻¹⟩
  have rev:=scaling_le (r:=v) hot dp unit vp.ne';rw [mul_one] at rev
  have S:action a k δ 1=value a k δ/v^2:=by
    apply le_antisymm
    · change action a k δ 1≤action a k δ v/v^2
      calc _≤(v⁻¹)^2*action a k δ v:=mono
           _=_:=by field_simp [vp.ne']
    · apply (div_le_iff₀ (sq_pos_of_pos vp)).mpr;change action a k δ v≤_;simpa only [mul_comm] using rev
  have sub:flux k δ/v= -k^2/(δ*(1+k*δ)):=by
    have d:decay k δ≠0:=(Real.exp_pos _).ne'
    have n:1+k*δ≠0:=by positivity
    unfold v vac flux;field_simp [d,n,dp.ne'] <;>ring
  change action a k δ 1-k^2/(δ*(1+k*δ))=(value a k δ+flux k δ*v)/v^2
  rw [S,show k^2/(δ*(1+k*δ))= -(flux k δ/v) by rw [sub];ring]
  field_simp [vp.ne'] <;>ring

theorem unit_source_limit {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    Tendsto (unitSubtraction a k) (𝓝[>]0) (𝓝 (boundaryValue a k)):=by
  have Z:Tendsto (vac k) (𝓝[>]0) (𝓝 1):=by
    have C:=((native_continuity a k).2.1.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa [vac,decay] using C
  have R:=(renormalized_limit an hot kp).div (Z.pow 2) (by norm_num)
  rw [one_pow,div_one] at R
  apply R.congr';filter_upwards [Ioo_mem_nhdsGT (show 0<b by norm_num [b])] with δ h using
    (regulator_normalized an hot kp h.1 h.2.le).symm

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

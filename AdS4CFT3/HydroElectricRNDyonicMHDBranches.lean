import AdS4CFT3.HydroElectricRNDyonicMHDSpectral
/-!
# Existence of both real dissipative branches at small wave number

The hydrodynamic (not full QNM) system has a quadratic decay and a
quartic decay. The latter is lost by dividing the stationary constraint
by a nonzero leading diffusion constant. Rescaling the exact determinant
separately for each branch and bracketing its simple roots establishes
existence at genuine nonzero wave number, not just formal roots of
the zero-momentum determinant.
-/
noncomputable section
set_option maxHeartbeats 365000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MHD
namespace Data

def diffusion (a:Data):ℝ:=a.w^2*a.sig*a.chi/(a.T*a.C*a.jac)
def subdiffusion (a:Data):ℝ:=a.eta/(a.b^2*a.chi)
def fastFactor (a:Data):ℝ:=a.b^2*a.C*a.jac/(a.w*a.sig)
def slowRow (a:Data) (q S t m:ℝ):ℝ:=
  (a.eta-a.w*q*S)*(a.grad t m-q*S*a.dn t m/a.sig+
    a.n*q*S*a.de t m/(a.w*a.sig))-a.b^2*S*a.dn t m
def slowDet (a:Data) (q S:ℝ):ℝ:=det₂ (a.longitudinal q (q*S)) (a.slowRow q S)

theorem slow_factor (a:Data) (q S:ℝ):a.determinant q (q*S)=q*a.slowDet q S:=by
  have f (t m:ℝ):a.transverse q (q*S) t m=q*a.slowRow q S t m:=by
    unfold transverse slowRow friction;ring
  unfold determinant slowDet det₂;rw [f,f];ring

theorem fast_tip (a:Data) (w0:a.w≠0) (T0:a.T≠0) (s0:a.sig≠0)
    (c0:a.C≠0) (j0:a.jac≠0) (D:ℝ):
    a.determinant 0 D=a.fastFactor*D*(D-a.diffusion):=by
  unfold determinant det₂ longitudinal transverse friction fastFactor diffusion
  simp only [zero_mul,zero_add,zero_sub,mul_zero,mul_one,add_zero,one_mul]
  unfold de dn;field_simp [w0,T0,s0,c0,j0];unfold jac;ring

theorem slow_tip (a:Data) (bp:a.b≠0) (cp:a.chi≠0) (S:ℝ):
    a.slowDet 0 S=(a.w/a.T)*a.b^2*a.chi*(a.subdiffusion-S):=by
  unfold slowDet det₂ slowRow longitudinal friction subdiffusion dn grad
  simp only [zero_mul,zero_add,zero_sub,mul_zero,mul_one,add_zero,one_mul,sub_zero,zero_div]
  field_simp [bp,cp] <;>ring

theorem determinant_cont (a:Data):Continuous (fun p:ℝ×ℝ=>a.determinant p.1 p.2) ∧
    Continuous (fun p:ℝ×ℝ=>a.slowDet p.1 p.2):=by
  constructor <;>simp only [determinant,slowDet,det₂,longitudinal,transverse,slowRow,friction] <;>fun_prop

/-- A sign crossing that persists under small changes of q supplies a
true root for each sufficiently small q. Signs may be in either order. -/
theorem bracket {F:ℝ×ℝ→ℝ} (c:Continuous F) {l r:ℝ} (lr:l<r)
    (sg:(F (0,l)<0 ∧ 0<F (0,r)) ∨ (F (0,r)<0 ∧ 0<F (0,l))):
    ∀ᶠ q in 𝓝 (0:ℝ), ∃z∈Icc l r,F (q,z)=0:=by
  have L:Continuous (fun q:ℝ=>F (q,l)):=c.comp (continuous_id.prodMk continuous_const)
  have R:Continuous (fun q:ℝ=>F (q,r)):=c.comp (continuous_id.prodMk continuous_const)
  have sl (q:ℝ):Continuous (fun x:ℝ=>F (q,x)):=c.comp (continuous_const.prodMk continuous_id)
  rcases sg with ⟨n,p⟩ | ⟨n,p⟩
  · filter_upwards [L.continuousAt.tendsto.eventually_lt_const n,R.continuousAt.tendsto.eventually_const_lt p] with q h k
    exact intermediate_value_Icc lr.le (sl q).continuousOn ⟨h.le,k.le⟩
  · filter_upwards [R.continuousAt.tendsto.eventually_lt_const n,L.continuousAt.tendsto.eventually_const_lt p] with q h k
    exact intermediate_value_Icc' lr.le (sl q).continuousOn ⟨h.le,k.le⟩

theorem both_branches (a:Data) (wp:0<a.w) (tp:0<a.T) (sp:0<a.sig)
    (bp:a.b≠0) (cp:0<a.chi) (jp:0<a.jac) (ep:0<a.eta) {ε:ℝ} (ee:0<ε):
    ∀ᶠ q in 𝓝 (0:ℝ),
      (∃D,0<D ∧ |D-a.diffusion|<ε ∧ a.hasMode q D) ∧
      (∃S,0<S ∧ |S-a.subdiffusion|<ε ∧ a.hasMode q (q*S)):=by
  have C:0<a.C:=add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero bp) (sq_pos_of_pos sp))
  have D:0<a.diffusion:=div_pos (by positivity) (mul_pos (mul_pos tp C) jp)
  have S:0<a.subdiffusion:=div_pos ep (mul_pos (sq_pos_of_ne_zero bp) cp)
  have K:0<a.fastFactor:=div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero bp) C) jp) (mul_pos wp sp)
  let d:=min (min a.diffusion a.subdiffusion) ε/2
  have dp:0<d:=div_pos (lt_min (lt_min D S) ee) (by norm_num)
  have smD:d<a.diffusion:=by
    have h:= (min_le_left (min a.diffusion a.subdiffusion) ε).trans (min_le_left ..)
    dsimp only [d];linarith
  have smS:d<a.subdiffusion:=by
    have h:= (min_le_left (min a.diffusion a.subdiffusion) ε).trans (min_le_right ..)
    dsimp only [d];linarith
  have smE:d<ε:=by have:=min_le_right (min a.diffusion a.subdiffusion) ε;dsimp only [d];linarith
  have fd:=a.fast_tip wp.ne' tp.ne' sp.ne' C.ne' jp.ne'
  have sd:=a.slow_tip bp cp.ne'
  have gf:∀ᶠ q in 𝓝 (0:ℝ),∃z∈Icc (a.diffusion-d) (a.diffusion+d), a.determinant q z=0:=by
    apply bracket a.determinant_cont.1 (by linarith)
    left;rw [fd,fd];constructor
    · exact mul_neg_of_pos_of_neg (mul_pos K (sub_pos.mpr smD)) (by linarith)
    · exact mul_pos (mul_pos K (add_pos D dp)) (by linarith)
  have gs:∀ᶠ q in 𝓝 (0:ℝ),∃z∈Icc (a.subdiffusion-d) (a.subdiffusion+d),a.slowDet q z=0:=by
    apply bracket a.determinant_cont.2 (by linarith)
    right;rw [sd,sd];constructor
    · exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (div_pos wp tp) (sq_pos_of_ne_zero bp)) cp) (by linarith)
    · exact mul_pos (mul_pos (mul_pos (div_pos wp tp) (sq_pos_of_ne_zero bp)) cp) (by linarith)
  filter_upwards [gf,gs] with q h g
  obtain ⟨v,⟨vL,vR⟩,V⟩:=h;obtain ⟨z,⟨zL,zR⟩,Z⟩:=g
  refine ⟨⟨v,by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩,(a.mode_iff wp.ne' bp sp.ne' tp.ne' ..).mpr V⟩,
    ⟨z,by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩,(a.mode_iff wp.ne' bp sp.ne' tp.ne' ..).mpr ?_⟩⟩
  rw [slow_factor,Z,mul_zero]

/-- At k=0 velocities precess and decay instead of being conserved.
This is separate from the two gapless roots obtained after d=qD. -/
def uniform (a:Data) (z:ℂ):ℂ:=(a.w*z+a.b^2*a.sig)^2+(a.b*a.n)^2
theorem cyclotron (a:Data) (w0:a.w≠0) (z:ℂ):
    a.uniform z=0 ↔ z=(-(a.b:ℂ)^2*a.sig+Complex.I*a.b*a.n)/a.w ∨
      z=(-(a.b:ℂ)^2*a.sig-Complex.I*a.b*a.n)/a.w:=by
  have W:=Complex.ofReal_ne_zero.mpr w0
  have h:a.uniform z=((a.w:ℂ)*z+a.b^2*a.sig-Complex.I*a.b*a.n)*((a.w:ℂ)*z+a.b^2*a.sig+Complex.I*a.b*a.n):=by
    unfold uniform;linear_combination (norm:=ring) (a.b:ℂ)^2*(a.n:ℂ)^2*Complex.I_sq
  rw [h,mul_eq_zero];constructor
  · rintro (A|A)
    · left;apply (eq_div_iff W).mpr;linear_combination (norm:=ring) A
    · right;apply (eq_div_iff W).mpr;linear_combination (norm:=ring) A
  · rintro (rfl|rfl)
    · left;field_simp [W] <;>ring
    · right;field_simp [W] <;>ring

end Data
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MHD

import AdS4CFT3.MonopoleHorizontal

/-! # Magnetic spherical harmonics on an actual ABJM color-charged line

On the unit S² in Hopf coordinates its positive horizontal Laplacian is
minus one fourth of the sum of squared horizontal derivatives in the unit
quaternion frame. The frame has brackets twice the unit angular-momentum
ones. We prove its factorization and compute its eigenvalue on explicit
sections. The dimension below is the rank of the constructed full left
multiplet, not an assertion about all weak solutions of the PDE. -/
noncomputable section
namespace AdS4CFT3.D4FluxMagneticLaplacian
open OneLoop.Frame OneLoop.MatrixModes MonopoleHorizontal MonopoleHopf Complex

def angular (f:H→ℂ) (q:H) := (lower (raise f) q+raise (lower f) q)/2
def rough (f:H→ℂ) (q:H) := -(E 0 (E 0 f) q+E 1 (E 1 f) q)/4

theorem addE {f g:H→ℂ} {q:H} (h:DifferentiableAt ℝ f q)
    (d:DifferentiableAt ℝ g q) (i:Fin 3) :
    E i (fun u=>f u+g u) q=E i f q+E i g q := by
  change E i (f+g) q=_
  unfold E;rw [(h.hasFDerivAt.add d.hasFDerivAt).fderiv];rfl
theorem scaledSum {f g:H→ℂ} {q:H} (h:DifferentiableAt ℝ f q)
    (d:DifferentiableAt ℝ g q) (a b:ℂ) (i:Fin 3) :
    E i (fun u=>a*f u+b*g u) q=a*E i f q+b*E i g q := by
  rw [addE (h.const_mul _) (d.const_mul _),dscale a h,dscale b d]
theorem geometric (f:H→ℂ) (q:H) (a:DifferentiableAt ℝ (E 0 f) q)
    (b:DifferentiableAt ℝ (E 1 f) q) : angular f q=rough f q := by
  have u:raise f=fun z=>(I/2)*E 0 f z+(-1/2)*E 1 f z:=by funext z;unfold raise;ring
  have l:lower f=fun z=>(I/2)*E 0 f z+(1/2)*E 1 f z:=by funext z;unfold lower;ring
  change ((I*E 0 (raise f) q+E 1 (raise f) q)/2+(I*E 0 (lower f) q-E 1 (lower f) q)/2)/2=_
  rw [u,l,scaledSum a b,scaledSum a b,scaledSum a b,scaledSum a b]
  unfold rough;ring_nf;simp [Complex.I_sq];ring

theorem raise_scale (c:ℂ) {f:H→ℂ} {q:H} (h:DifferentiableAt ℝ f q) :
    raise (fun u=>c*f u) q=c*raise f q := by unfold raise;rw [dscale c h,dscale c h];ring
theorem lower_scale (c:ℂ) {f:H→ℂ} {q:H} (h:DifferentiableAt ℝ f q) :
    lower (fun u=>c*f u) q=c*lower f q := by unfold lower;rw [dscale c h,dscale c h];ring

theorem down_up {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (q:H) :
    lower (raise (poly w r s)) q=(s:ℂ)*((r:ℂ)+1)*poly w r s q := by
  rw [show raise (poly w r s)=fun z=>(s:ℂ)*poly w (r+1) (s-1) z from
    funext fun z=>(ladders w r s z).1,lower_scale _ (poly_differentiable w (r+1) (s-1) q),(ladders w (r+1) (s-1) q).2]
  cases s <;> simp [mul_assoc]
theorem up_down {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (q:H) :
    raise (lower (poly w r s)) q=(r:ℂ)*((s:ℂ)+1)*poly w r s q := by
  rw [show lower (poly w r s)=fun z=>(r:ℂ)*poly w (r-1) (s+1) z from
    funext fun z=>(ladders w r s z).2,raise_scale _ (poly_differentiable w (r-1) (s+1) q),(ladders w (r-1) (s+1) q).1]
  cases r <;> simp [mul_assoc]

def spin (r s:ℕ):ℝ:=((r:ℝ)+s)/2
def magnetic (p:ℤ):ℝ:=(p:ℝ)/2
def eigenvalue (j q:ℝ):ℝ:=j*(j+1)-q^2

theorem polynomial {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (q:H) :
    angular (poly w r s) q=(eigenvalue (spin r s) (magnetic ((r:ℤ)-s)):ℂ)*poly w r s q := by
  rw [angular,down_up,up_down];unfold eigenvalue spin magnetic;push_cast;ring

theorem smooth_horizontal_poly {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) :
    Differentiable ℝ (E 0 (poly w r s)) ∧ Differentiable ℝ (E 1 (poly w r s)) := by
  let f:=poly w r s
  have U:Differentiable ℝ (raise f):=by
    rw [show raise f=fun q=>(s:ℂ)*poly w (r+1) (s-1) q from funext fun q=>(ladders w r s q).1]
    exact (differentiable_const _).mul (poly_differentiable w (r+1) (s-1))
  have L:Differentiable ℝ (lower f):=by
    rw [show lower f=fun q=>(r:ℂ)*poly w (r-1) (s+1) q from funext fun q=>(ladders w r s q).2]
    exact (differentiable_const _).mul (poly_differentiable w (r-1) (s+1))
  have e:E 0 f=fun q=>(-I)*(raise f q+lower f q):=by
    funext q;unfold raise lower;ring_nf;simp [Complex.I_sq]
  have g:E 1 f=fun q=>lower f q-raise f q:=by funext q;unfold raise lower;ring
  change Differentiable ℝ (E 0 f) ∧ Differentiable ℝ (E 1 f)
  rw [e,g];exact ⟨(differentiable_const _).mul (U.add L),L.sub U⟩
theorem geometric_poly {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (q:H) :
    rough (poly w r s) q=(eigenvalue (spin r s) (magnetic ((r:ℤ)-s)):ℂ)*poly w r s q := by
  obtain ⟨a,b⟩:=smooth_horizontal_poly w r s
  rw [← geometric _ q (a q) (b q),polynomial]

/-- For each integer flux p and nonnegative excitation n, solve r−s=p,
    r+s=2n+|p| without dropping one orientation or the lowest level. -/
def up (p:ℤ) (n:ℕ) := n+p.toNat
def down (p:ℤ) (n:ℕ) := n+(-p).toNat
def total (p:ℤ) (n:ℕ):=2*n+p.natAbs
def jmag (p:ℤ) (n:ℕ):ℝ:=(p.natAbs:ℝ)/2+n
theorem labels (p:ℤ) (n:ℕ) :
    (up p n:ℤ)-down p n=p ∧ up p n+down p n=total p n := by
  cases p <;> simp [up,down,total,Int.natAbs_negSucc] <;> omega
theorem all_levels {r s:ℕ} (p:ℤ) (h:(r:ℤ)-s=p) :
    ∃! n:ℕ,up p n=r ∧ down p n=s := by
  refine ⟨min r s,?_,?_⟩
  · cases p with
    | ofNat k =>
      change (r:ℤ)-(s:ℤ)=(k:ℤ) at h
      have hsr:s≤r:=by omega
      rw [Nat.min_eq_right hsr];simp [up,down];omega
    | negSucc k =>
      have hrs:r≤s:=by omega
      rw [Nat.min_eq_left hrs];simp [up,down];omega
  · intro n v
    obtain ⟨hr,hs⟩:=v
    cases p with
    | ofNat k =>
      change (r:ℤ)-(s:ℤ)=(k:ℤ) at h
      have hsr:s≤r:=by omega
      rw [Nat.min_eq_right hsr];simpa [down] using hs
    | negSucc k =>
      have hrs:r≤s:=by omega
      rw [Nat.min_eq_left hrs];simpa [up] using hr
theorem spin_of (p:ℤ) (n:ℕ):spin (up p n) (down p n)=jmag p n := by
  have h:= (labels p n).2
  have e:(up p n:ℝ)+down p n=2*n+(p.natAbs:ℝ):=by exact_mod_cast h
  unfold spin jmag;linarith
theorem charged_mode {N:ℕ} (w:Fin N→ℂ) (p:ℤ) (n:ℕ) :
    Charged p (poly w (up p n) (down p n)) ∧ ∀q,
    angular (poly w (up p n) (down p n)) q=
      (eigenvalue (jmag p n) (magnetic p):ℂ)*poly w (up p n) (down p n) q := by
  constructor
  · simpa only [(labels p n).1] using poly_char w (up p n) (down p n)
  · intro q;rw [polynomial,(labels p n).1,spin_of]

def slot (p:ℤ) (n:ℕ):Fin (total p n+1):=⟨up p n,by have h:=(labels p n).2;omega⟩
theorem continuous_modes (p:ℤ) (n:ℕ) (m:Fin (total p n+1)) :
    Charged p (physicalY m (slot p n)) ∧ ∀q,angular (physicalY m (slot p n)) q=
      (eigenvalue (jmag p n) (magnetic p):ℂ)*physicalY m (slot p n) q := by
  rw [← poly_spectator]
  change Charged _ (poly _ (up p n) (total p n-up p n)) ∧ _
  have d:total p n-up p n=down p n:=by have l:=(labels p n).2;omega
  simp only [slot,d];exact charged_mode _ p n
theorem multiplicity (p:ℤ) (n:ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun m:Fin (total p n+1)=>Y (total p n) (slot p n,m))))=
    2*n+p.natAbs+1:=spectator_rank (total p n) (slot p n)

end AdS4CFT3.D4FluxMagneticLaplacian
#print axioms AdS4CFT3.D4FluxMagneticLaplacian.geometric
#print axioms AdS4CFT3.D4FluxMagneticLaplacian.continuous_modes
#print axioms AdS4CFT3.D4FluxMagneticLaplacian.multiplicity

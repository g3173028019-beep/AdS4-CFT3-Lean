import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureInput
/-!
# Four successive quadratures reconstruct the global compatible components

Let U=Y−xΦ and Ξ=(X+wS/(2q))/f. Eliminating C gives

  U' = f' U/(2 f) − (K+4a x²)Φ/H + 4x V/H.

Hence U is solved by a square-root integrating factor.
Then S'=−x H U/f, Ξ'=−w S'/(2q f), and scaled a_x'
is determined algebraically by the preceding fields. Every
one of these integrals is over a genuine compact segment
inside the physical interval [0,1). The endpoint x=0 is
included and all four free component source values are
retained. The remaining t,T are fixed by the two verified
Einstein compatibility rows.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure FreeData where
  S : ℂ
  Y : ℂ
  X : ℂ
  l : ℂ

def uSource (A:Input) (x:ℝ):ℂ:=
  -((A.K+4*A.a*x^2:ℝ):ℂ)*A.Φ x/(A.H x:ℂ)+4*(x:ℂ)*A.V x/(A.H x:ℂ)

def quadU (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  rootF A u*(z.Y/rootF A 0+primitive (fun x=>uSource A x/rootF A x) u)

def quadY (A:Input) (z:FreeData) (u:ℝ):ℂ:=quadU A z u+(u:ℂ)*A.Φ u

def quadSd (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  -(u:ℂ)*(A.H u:ℂ)/(A.f u:ℂ)*quadU A z u

def quadS (A:Input) (z:FreeData) (u:ℝ):ℂ:=z.S+primitive (quadSd A z) u

def quadΞd (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  -A.w/(2*(A.q:ℂ)*(A.f u:ℂ))*quadSd A z u

def quadΞ (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  (z.X+A.w/(2*(A.q:ℂ))*z.S)/(A.f 0:ℂ)+primitive (quadΞd A z) u

def quadX (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  (A.f u:ℂ)*quadΞ A z u-A.w/(2*(A.q:ℂ))*quadS A z u

def quadLd (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  (A.w*A.V u+(A.a:ℂ)*A.w*(quadS A z u/2-quadY A z u)+
    (A.a:ℂ)*(A.q:ℂ)*quadX A z u)/((A.q:ℂ)*(A.f u:ℂ))

def quadL (A:Input) (z:FreeData) (u:ℝ):ℂ:=z.l+primitive (quadLd A z) u

lemma uSourceC {A:Input} (O:InputOK A):
    ContinuousOn (uSource A) (Ico 0 1):=by
  have H:ContinuousOn (fun u=>(A.H u:ℂ)) (Ico 0 1):=
    Complex.continuous_ofReal.comp_continuousOn O.HC
  have h:∀u∈Ico (0:ℝ) 1,(A.H u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (O.HPos u U).ne'
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  unfold uSource
  push_cast
  exact (((((x.pow 2).const_mul (4*(A.a:ℂ))).const_add (A.K:ℂ)).neg.mul O.ΦC).div H h).add
    (((x.const_mul 4).mul O.VC).div H h)

lemma quadUC {A:Input} (O:InputOK A) (z:FreeData):
    ContinuousOn (quadU A z) (Ico 0 1):=
  O.rootC.mul ((primitive_continuous ((uSourceC O).div O.rootC
    (fun _ U=>O.rootPos U))).const_add _)

lemma quadYC {A:Input} (O:InputOK A) (z:FreeData):
    ContinuousOn (quadY A z) (Ico 0 1):=
  (quadUC O z).add (Complex.continuous_ofReal.continuousOn.mul O.ΦC)

lemma quadSdC {A:Input} (O:InputOK A) (z:FreeData):
    ContinuousOn (quadSd A z) (Ico 0 1):=
  ((Complex.continuous_ofReal.continuousOn.neg.mul
    (Complex.continuous_ofReal.comp_continuousOn O.HC)).div
      (Complex.continuous_ofReal.comp_continuousOn O.fC)
      (fun u U=>ofReal_ne_zero.mpr (O.fPos u U).ne')).mul (quadUC O z)

lemma quadSC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadS A z) (Ico 0 1):=
  (primitive_continuous (quadSdC O z)).const_add _

lemma quadΞdC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadΞd A z) (Ico 0 1):=
  (continuousOn_const.div ((Complex.continuous_ofReal.comp_continuousOn O.fC).const_mul (2*(A.q:ℂ)))
    (fun u U=>mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr O.q0))
      (ofReal_ne_zero.mpr (O.fPos u U).ne'))).mul (quadSdC O z)

lemma quadΞC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadΞ A z) (Ico 0 1):=
  (primitive_continuous (quadΞdC O z)).const_add _

lemma quadXC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadX A z) (Ico 0 1):=
  ((Complex.continuous_ofReal.comp_continuousOn O.fC).mul (quadΞC O z)).sub
    ((quadSC O z).const_mul _)

lemma quadLdC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadLd A z) (Ico 0 1):=
  (((O.VC.const_mul A.w).add (((quadSC O z).div_const 2).sub (quadYC O z) |>.const_mul ((A.a:ℂ)*A.w))).add
    ((quadXC O z).const_mul ((A.a:ℂ)*(A.q:ℂ)))).div
    ((Complex.continuous_ofReal.comp_continuousOn O.fC).const_mul (A.q:ℂ))
    (fun u U=>mul_ne_zero (ofReal_ne_zero.mpr O.q0) (ofReal_ne_zero.mpr (O.fPos u U).ne'))

lemma quadLC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadL A z) (Ico 0 1):=
  (primitive_continuous (quadLdC O z)).const_add _

/-- The actual scalar integrating-factor equation on the entire
open exterior. No formal ODE existence assumption remains. -/
theorem quadUD {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadU A z) ((A.b u).fp/(2*(A.f u:ℂ))*quadU A z u+uSource A u) u:=by
  have n:rootF A u≠0:=O.rootPos ⟨U.1.le,U.2⟩
  have f0:(A.f u:ℂ)≠0:=ofReal_ne_zero.mpr (O.fPos u ⟨U.1.le,U.2⟩).ne'
  have d:=primitive_deriv (G:=fun x=>uSource A x/rootF A x) ((uSourceC O).div O.rootC (fun _ X=>O.rootPos X)) U
  apply ((O.rootD U).mul (d.const_add (z.Y/rootF A 0))).congr_deriv
  unfold quadU
  rw [←O.rootSq ⟨U.1.le,U.2⟩]
  field_simp [n] <;>ring

theorem quadSD {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadS A z) (quadSd A z u) u:=
  (primitive_deriv (quadSdC O z) U).const_add z.S

theorem quadΞD {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadΞ A z) (quadΞd A z u) u:=
  (primitive_deriv (quadΞdC O z) U).const_add _

theorem quadLD {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadL A z) (quadLd A z u) u:=
  (primitive_deriv (quadLdC O z) U).const_add z.l

/-- The four independent compatible component boundary values
are attained exactly, not just as limiting integration constants. -/
theorem quadrature_free_boundary {A:Input} (O:InputOK A) (z:FreeData):
    quadS A z 0=z.S ∧ quadY A z 0=z.Y ∧ quadX A z 0=z.X ∧ quadL A z 0=z.l:=by
  have F:(A.f 0:ℂ)≠0:=ofReal_ne_zero.mpr (O.fPos 0 (by norm_num)).ne'
  have root0:rootF A 0≠0:=O.rootPos (by norm_num)
  have Q:(A.q:ℂ)≠0:=ofReal_ne_zero.mpr O.q0
  constructor
  · simp [quadS,primitive_zero]
  constructor
  · unfold quadY quadU
    simp only [primitive_zero,add_zero,ofReal_zero,zero_mul]
    field_simp [root0]
  constructor
  · unfold quadX quadΞ quadS
    simp only [primitive_zero,add_zero]
    field_simp [F,Q]
    ring
  · simp [quadL,primitive_zero]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

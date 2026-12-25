import AdS4CFT3.ThermalHairHomogeneousCompactLapseProfile

/-! # Genuine horizon-band first-order profile algebra

Unlike a local interior readout, a horizon-band profile
represents actual data on the closed band [1/4,1], including
the physical u=1 endpoint. Bounded Banach algebra operations
preserve this genuine endpoint representation. This supplies
the original on-shell mass derivative at the compact
horizon rather than postulating an extra mass-normal
first-order profile for the Hawking temperature.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace CompactHorizonBandProfile
variable {t:ℝ} {F G:ℝ→ℝ→ℝ}

def combine (A:CompactHorizonBandProfile t F) (B:CompactHorizonBandProfile t G)
    (op:ℝ→ℝ→ℝ) (OP:C(PhysicalCompactInterval,ℂ)→C(PhysicalCompactInterval,ℂ)→C(PhysicalCompactInterval,ℂ))
    (D:∀{q v:ℝ→C(PhysicalCompactInterval,ℂ)},DifferentiableAt ℝ q t→DifferentiableAt ℝ v t→
      DifferentiableAt ℝ (fun s=>OP (q s) (v s)) t)
    (E:∀q v x {a b:ℝ},q x=(a:ℂ)→v x=(b:ℂ)→OP q v x=(op a b:ℂ)):
    CompactHorizonBandProfile t (fun s u=>op (F s u) (G s u)):=by
  have H:=D (q:=A.path) (v:=B.path) A.parameter.differentiableAt B.parameter.differentiableAt
  refine ⟨_,_,H.hasDerivAt,?_⟩
  filter_upwards [A.represents,B.represents] with s A0 B0 u U
  exact E _ _ _ (A0 u U) (B0 u U)

def add (A:CompactHorizonBandProfile t F) (B:CompactHorizonBandProfile t G):
    CompactHorizonBandProfile t (fun s u=>F s u+G s u):=
  A.combine B (·+·) (·+·) (fun D E=>D.add E)
    (fun q v x a b H J=>by change q x+v x=(↑(a+b):ℂ); rw [H,J,Complex.ofReal_add])

def sub (A:CompactHorizonBandProfile t F) (B:CompactHorizonBandProfile t G):
    CompactHorizonBandProfile t (fun s u=>F s u-G s u):=
  A.combine B (·-·) (·-·) (fun D E=>D.sub E)
    (fun q v x a b H J=>by change q x-v x=(↑(a-b):ℂ);rw [H,J,Complex.ofReal_sub])

def mul (A:CompactHorizonBandProfile t F) (B:CompactHorizonBandProfile t G):
    CompactHorizonBandProfile t (fun s u=>F s u*G s u):=
  A.combine B (·*·) (·*·) (fun D E=>D.mul E)
    (fun q v x a b H J=>by change q x*v x=(↑(a*b):ℂ);rw [H,J,Complex.ofReal_mul])

def neg (A:CompactHorizonBandProfile t F):
    CompactHorizonBandProfile t (fun s u=> -F s u):=by
  have H:=A.parameter.neg
  refine ⟨_,_,H,?_⟩
  filter_upwards [A.represents] with s H u U
  change -(A.path s (clampedPhysicalCompactCoordinate u))=_
  rw [H u U,Complex.ofReal_neg]

def pow (A:CompactHorizonBandProfile t F) (n:ℕ):
    CompactHorizonBandProfile t (fun s u=>F s u^n):=by
  have H:=A.parameter.differentiableAt.pow n
  refine ⟨_,_,H.hasDerivAt,?_⟩
  filter_upwards [A.represents] with s H u U
  change (A.path s (clampedPhysicalCompactCoordinate u))^n=_
  rw [H u U,Complex.ofReal_pow]

def constantParameter (c:ℝ→ℝ) (D:DifferentiableAt ℝ c t):
    CompactHorizonBandProfile t (fun s _=>c s):=by
  have H:=D.smul (differentiableAt_const (1:C(PhysicalCompactInterval,ℂ)))
  refine ⟨_,_,H.hasDerivAt,?_⟩
  filter_upwards with s u U
  change c s • ((1:C(PhysicalCompactInterval,ℂ)) (clampedPhysicalCompactCoordinate u))=_
  change c s • (1:ℂ)=_
  simp [Complex.real_smul]

def const (c:ℝ):CompactHorizonBandProfile t (fun _ _=>c):=
  constantParameter (fun _=>c) (differentiableAt_const c)

def radial (F:ℝ→ℝ) (P:C(PhysicalCompactInterval,ℂ))
    (H:∀u∈Icc (1/4:ℝ) 1,P (clampedPhysicalCompactCoordinate u)=(F u:ℂ)):
    CompactHorizonBandProfile t (fun _ u=>F u):=
  ⟨fun _=>P,0,hasDerivAt_const t P,Eventually.of_forall fun _=>H⟩

def congr (A:CompactHorizonBandProfile t F) (E:∀ᶠ s in 𝓝 t,∀u∈Icc (1/4:ℝ) 1,G s u=F s u):
    CompactHorizonBandProfile t G where
  path:=A.path
  jet:=A.jet
  parameter:=A.parameter
  represents:=by
    filter_upwards [A.represents,E] with s A0 Es u U
    rw [Es u U]
    exact A0 u U

end CompactHorizonBandProfile

#print axioms CompactHorizonBandProfile.combine
end AdS4CFT3.Scalar.Thermal.Homogeneous

import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectors
/-! # Discrete determinant charge is constant on genuine continuous local branches

The normalized label a(t)^N det(y(t))/det(x(t)) is continuous
at a regular base and belongs to the finite kth-root set
whenever original regular Bethe rows hold and a(t)^k=τ(t).
It is therefore locally constant. This supports determinant
sector source responses without differentiating a discontinuous
indicator, and holds for arbitrary continuous local parameter
paths preserving regularity eventually. Not a continuation
theorem across loss of active support. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Set Polynomial
variable {N k:ℕ}{τ a:ℂ}{Y:Flavors}

def actualRootNormalizedDet(a:ℂ)(z:CoeffPoint N):ℂ:=a^N*actualRelativeCartanDet z

theorem actual_root_normalized_det_constraint(A:a^k=τ){z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    (actualRootNormalizedDet a z)^k=1:=by
  unfold actualRootNormalizedDet
  rw [mul_pow,←pow_mul,Nat.mul_comm N k,pow_mul,A,actual_relative_cartan_det_constraint R S]

theorem actual_root_normalized_det_continuousAt {I:Type*}[TopologicalSpace I]{t₀:I}
    {αt:I→ℂ}{zt:I→CoeffPoint N}
    (A:ContinuousAt αt t₀)(Z:ContinuousAt zt t₀)(nz:∀i:Fin N,lowerTuple (zt t₀) i≠0):
    ContinuousAt (fun t=>actualRootNormalizedDet (αt t) (zt t)) t₀:=by
  have X(i:Fin N):ContinuousAt (fun t=>lowerTuple (zt t) i) t₀:=by
    change ContinuousAt ((fun p:CoeffPoint N=>p (.inl i))∘zt) t₀
    exact (continuous_apply (Sum.inl i:CoeffIndex N)).continuousAt.comp Z
  have Y(j:Fin N):ContinuousAt (fun t=>upperTuple (zt t) j) t₀:=by
    change ContinuousAt ((fun p:CoeffPoint N=>p (.inr j))∘zt) t₀
    exact (continuous_apply (Sum.inr j:CoeffIndex N)).continuousAt.comp Z
  have Xprod:ContinuousAt (fun t=>∏i:Fin N,lowerTuple (zt t) i) t₀:=
    tendsto_finsetProd univ (fun i _=>X i)
  have Yprod:ContinuousAt (fun t=>∏j:Fin N,upperTuple (zt t) j) t₀:=
    tendsto_finsetProd univ (fun j _=>Y j)
  have Xnz:(∏i:Fin N,lowerTuple (zt t₀) i)≠0:=prod_ne_zero_iff.mpr fun i _=>nz i
  exact (A.pow N).mul (Yprod.div Xprod Xnz)

theorem actual_finite_root_charge_eventually_constant {I:Type*}[TopologicalSpace I]{t₀:I}{q:I→ℂ}
    (hk:0<k)(C:ContinuousAt q t₀)(Q:∀ᶠt in 𝓝 t₀,q t^k=1):
    q=ᶠ[𝓝 t₀]fun _=>q t₀:=by
  let S:=nthRootsFinset k (1:ℂ)
  let F:=S.erase (q t₀)
  have NF:q t₀∈(F:Set ℂ)ᶜ:=by simp [F]
  have Open:IsOpen ((F:Set ℂ)ᶜ):=F.finite_toSet.isClosed.isOpen_compl
  have E:=C.eventually (Open.mem_nhds NF)
  filter_upwards [Q,E] with t T U
  have M:q t∈S:=(mem_nthRootsFinset hk _).mpr T
  by_contra NE
  exact U (mem_erase.mpr ⟨NE,M⟩)

theorem actual_root_normalized_det_branch_constant {I:Type*}[TopologicalSpace I]{t₀:I}
    {αt:I→ℂ}{zt:I→CoeffPoint N}{Yt:I→Flavors}{τt:I→ℂ}(hk:0<k)
    (AC:ContinuousAt αt t₀)(ZC:ContinuousAt zt t₀)
    (R0:configurationRegular (Yt t₀) (lowerTuple (zt t₀)) (upperTuple (zt t₀)))
    (AS:∀ᶠt in 𝓝 t₀,(αt t)^k=τt t)
    (R:∀ᶠt in 𝓝 t₀,configurationRegular (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))∧
      solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))):
    (fun t=>actualRootNormalizedDet (αt t) (zt t))=ᶠ[𝓝 t₀]fun _=>actualRootNormalizedDet (αt t₀) (zt t₀):=by
  have E:∀ᶠt in 𝓝 t₀,(actualRootNormalizedDet (αt t) (zt t))^k=1:=by
    filter_upwards [AS,R] with t A RS
    exact actual_root_normalized_det_constraint A RS.1 RS.2
  exact actual_finite_root_charge_eventually_constant hk (actual_root_normalized_det_continuousAt AC ZC R0.1) E

#print axioms actual_root_normalized_det_branch_constant
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

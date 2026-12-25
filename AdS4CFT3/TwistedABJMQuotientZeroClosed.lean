import AdS4CFT3.TwistedABJMJointQuotientSmooth
/-! # Closedness of the actual symmetric Bethe equations
At a nonzero chemical limit, the actual polynomial quotient rows
are jointly continuous. Limits of solutions of the moving
coefficient equations therefore remain solutions, without any
root ordering, nonzero determinant, or distinct-root hypothesis. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter
variable {N:ℕ}{ι:Type*}{F:Filter ι}[NeBot F]

theorem moving_quotient_zero_closed(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(c:ι→CoeffPoint N)
    (Y₀:Flavors)(c₀:CoeffPoint N)(ny:∀a,Y₀ a≠0)
    (HY:Tendsto Y F (𝓝 Y₀))(HC:Tendsto c F (𝓝 c₀))
    (Q:∀ᶠt in F,quotientRows k τ (Y t) (c t)=0):
    quotientRows k τ Y₀ c₀=0:=by
  have CT:Tendsto (fun t=>jointQuotientRows k τ (Y t,c t)) F
      (𝓝 (jointQuotientRows k τ (Y₀,c₀))):=
    (joint_quotient_smooth_at k τ (Y₀,c₀) ny).continuousAt.tendsto.comp (HY.prodMk_nhds HC)
  exact tendsto_nhds_unique CT (tendsto_const_nhds.congr' (Q.mono (fun t h=>h.symm)))

theorem moving_original_quotient_zero_closed(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(z:ι→CoeffPoint N)
    (Y₀:Flavors)(z₀:CoeffPoint N)(ny:∀a,Y₀ a≠0)
    (HY:Tendsto Y F (𝓝 Y₀))(HZ:Tendsto z F (𝓝 z₀))
    (Q:∀ᶠt in F,quotientRows k τ (Y t) (coefficientMap (z t))=0):
    quotientRows k τ Y₀ (coefficientMap z₀)=0:=
  moving_quotient_zero_closed k τ Y (coefficientMap∘z) Y₀ (coefficientMap z₀) ny HY
    ((coefficient_map_contDiff N).continuous.continuousAt.tendsto.comp HZ) Q

#print axioms moving_original_quotient_zero_closed
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

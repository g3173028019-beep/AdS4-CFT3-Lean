import AdS4CFT3.MellinOddKKDirichletNodeFunctional
/-!
# Signed beta moments required by the exact highest descendant root

At the top-isolating root the auxiliary beta parameters are both
negative. The original algebraic finite moment rule remains
valid because the denominator stays strictly negative along all
required rising factors. This is a finite polynomial functional,
not a continued or probabilistic density.
-/
namespace AdS4CFT3.MellinOddKKTopRootNegativeBeta
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B rule node power)
noncomputable section

theorem nonzero {x:ℚ} {n:ℕ} (h:x+n<0):poch x n≠0:=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>
    rw [poch]
    exact mul_ne_zero (by push_cast at h;linarith: x+n≠0) (ih (by push_cast at h;linarith))

theorem raising {u v:ℚ} (a b:ℕ) (H:u+v+((a+b+1:ℕ):ℚ)<0):
    B u v a (b+1)=B u v a b-B u v (a+1) b:=by
  have d:poch (u+v) (a+b)≠0:=nonzero (by push_cast at *;linarith)
  have z:u+v+(a+b:ℕ)≠0:=by push_cast at *;linarith
  unfold B
  rw [show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega]
  simp only [poch]
  field_simp [d,z]
  push_cast
  ring

theorem mixed {u v:ℚ} (J a b:ℕ) (H:u+v+J<0) (hj:a+b≤J):
    rule J u v (fun i=>node i^a*(1-node i)^b)=B u v a b:=by
  induction b generalizing a with
  | zero=>simpa only [pow_zero,mul_one] using power (by omega:a≤J) u v
  | succ b ih=>
    have F:(fun i=>node i^a*(1-node i)^(b+1))=
      (fun i=>node i^a*(1-node i)^b)-(fun i=>node i^(a+1)*(1-node i)^b):=by
      funext i
      change node i^a*(1-node i)^(b+1)=node i^a*(1-node i)^b-node i^(a+1)*(1-node i)^b
      rw [pow_succ,pow_succ];ring
    have T:((a+b+1:ℕ):ℚ)≤J:=by exact_mod_cast hj
    rw [F,map_sub,ih a (by omega),ih (a+1) (by omega),raising a b (by linarith)]

#print axioms mixed
end
end AdS4CFT3.MellinOddKKTopRootNegativeBeta

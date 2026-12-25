import AdS4CFT3.MellinOddKKNineteenTraceQ6
import AdS4CFT3.MellinOddKKNineteenTraceQ7
/-! The measured original Ward/Barnes equations, assembled from bounded radial and spin strips. -/
namespace AdS4CFT3.MellinOddKKWardNineteenP3Q6
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKHigherRowCertificate (trial)
theorem radial6 : trial at3 3 6 2=at3 6 2 := MellinOddKKNineteenTraceQ6.measured
theorem radial7 : trial at3 3 7 1=at3 7 1 := MellinOddKKNineteenTraceQ7.measured
end AdS4CFT3.MellinOddKKWardNineteenP3Q6

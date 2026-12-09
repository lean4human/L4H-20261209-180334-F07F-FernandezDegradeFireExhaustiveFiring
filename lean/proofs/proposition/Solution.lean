-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.DegradeFireNonExhaustiveOrbitRefutation

open D5.S3.StatisticalMechanics in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, DegradeFireNonExhaustiveOrbitRefutation.claim,
    FernandezDegradeFire.IsRun, DegradeFireNonExhaustiveOrbitRefutation.IsRun,
    FernandezDegradeFire.IsPeriodic, DegradeFireNonExhaustiveOrbitRefutation.IsPeriodic,
    FernandezDegradeFire.IsExhaustive, DegradeFireNonExhaustiveOrbitRefutation.IsExhaustive,
    FernandezDegradeFire.coupling, DegradeFireNonExhaustiveOrbitRefutation.coupling,
    FernandezDegradeFire.cut, D5.S3.Geometry.FiniteCoordinateTruncation.cut, max_comm,
    FernandezDegradeFire.reset, DegradeFireNonExhaustiveOrbitRefutation.reset] using
    DegradeFireNonExhaustiveOrbitRefutation.result

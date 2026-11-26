import Bootstrap.Absorb
import Bootstrap.AdjacentGeometry
import Bootstrap.AdjacentProbability
import Bootstrap.AxisFace
import Bootstrap.Backward
import Bootstrap.BalanceLower
import Bootstrap.BaseEstimate
import Bootstrap.Bernoulli
import Bootstrap.Binomial
import Bootstrap.BinomialDeviation
import Bootstrap.BinomialRatios
import Bootstrap.BlockGrowth
import Bootstrap.BoundarySum
import Bootstrap.BoundedBase
import Bootstrap.BoundedDeviation
import Bootstrap.Box
import Bootstrap.BoxAboveHalf
import Bootstrap.BoxDensity
import Bootstrap.BoxLateGeometry
import Bootstrap.BoxLateProbability
import Bootstrap.BoxLateTheorem
import Bootstrap.BoxSchedule
import Bootstrap.CandidateCubes
import Bootstrap.CanonicalLines
import Bootstrap.CellProbability
import Bootstrap.Cells
import Bootstrap.Coefficient
import Bootstrap.CompactBox
import Bootstrap.CompactComponents
import Bootstrap.CompactFineLate
import Bootstrap.CompactFirst
import Bootstrap.CompactLate
import Bootstrap.CompactMany
import Bootstrap.CompactRarity
import Bootstrap.CompensatedGain
import Bootstrap.ComponentRarity
import Bootstrap.Concentration
import Bootstrap.ConditionalLines
import Bootstrap.Continuity
import Bootstrap.CornerEdges
import Bootstrap.Cover
import Bootstrap.CoverProbability
import Bootstrap.CoverStages
import Bootstrap.CreditScale
import Bootstrap.CriticalCut
import Bootstrap.CubeCover
import Bootstrap.Density
import Bootstrap.DensityLimit
import Bootstrap.DensityTheorem
import Bootstrap.DiagonalMedian
import Bootstrap.Dynamics
import Bootstrap.EndpointExpansion
import Bootstrap.EndpointFilling
import Bootstrap.EndpointLimit
import Bootstrap.EndpointMedian
import Bootstrap.EndpointReal
import Bootstrap.EndpointVariance
import Bootstrap.ExponentialFloor
import Bootstrap.ExponentialTail
import Bootstrap.FaceMaximum
import Bootstrap.FaceRateLimit
import Bootstrap.FaceSurvival
import Bootstrap.FaceTranslation
import Bootstrap.FaceTwoRounds
import Bootstrap.Faces
import Bootstrap.FineAmplification
import Bootstrap.FineCrossing
import Bootstrap.FineCrossingAnalytic
import Bootstrap.FineGain
import Bootstrap.FineInversion
import Bootstrap.FineLate
import Bootstrap.FineLinear
import Bootstrap.FineLocal
import Bootstrap.FineLocalGeometry
import Bootstrap.FineLocalOutcome
import Bootstrap.FineLocalProbability
import Bootstrap.FineLower
import Bootstrap.FineLowerBalance
import Bootstrap.FineProfile
import Bootstrap.FineScale
import Bootstrap.FineSchedule
import Bootstrap.FineTorus
import Bootstrap.FineUpper
import Bootstrap.Finner
import Bootstrap.FirstCrossing
import Bootstrap.FirstRound
import Bootstrap.FixedFaces
import Bootstrap.FixedInternal
import Bootstrap.FixedLine
import Bootstrap.FixedRate
import Bootstrap.GainPopulation
import Bootstrap.GainScales
import Bootstrap.GeneralBase
import Bootstrap.GeometricUnion
import Bootstrap.GridProbability
import Bootstrap.Growth
import Bootstrap.GrowthFailure
import Bootstrap.GrowthHeight
import Bootstrap.GrowthStep
import Bootstrap.HeterogeneousRead
import Bootstrap.Holder
import Bootstrap.InternalFace
import Bootstrap.InternalPacking
import Bootstrap.InternalSchedule
import Bootstrap.InternalTail
import Bootstrap.LateDensity
import Bootstrap.LateError
import Bootstrap.LateGlobal
import Bootstrap.LateInfections
import Bootstrap.LateTheorem
import Bootstrap.LeadingUpper
import Bootstrap.LineMixture
import Bootstrap.LinearLower
import Bootstrap.LinearUpper
import Bootstrap.LinesProbability
import Bootstrap.LoadBound
import Bootstrap.LocalIndependence
import Bootstrap.LogLikelihood
import Bootstrap.LogScale
import Bootstrap.MainTheorems
import Bootstrap.ManyCentres
import Bootstrap.Mean
import Bootstrap.MedianCalibration
import Bootstrap.MillsRatio
import Bootstrap.ModerateAsymptotic
import Bootstrap.ModerateCut
import Bootstrap.ModerateTail
import Bootstrap.Multiscale
import Bootstrap.NaturalGrowth
import Bootstrap.NucleusGrowth
import Bootstrap.NucleusProbability
import Bootstrap.OneScaleSharp
import Bootstrap.OneSidedReal
import Bootstrap.OptimizedChernoff
import Bootstrap.OutwardProbability
import Bootstrap.PairCoefficient
import Bootstrap.PeriodicCover
import Bootstrap.Poisson
import Bootstrap.PoissonFilling
import Bootstrap.PoissonMixture
import Bootstrap.ProductPolynomial
import Bootstrap.ProfileDeficit
import Bootstrap.ProfileGrowth
import Bootstrap.RandomShortPath
import Bootstrap.RateAlgebra
import Bootstrap.ReadChernoff
import Bootstrap.ReadLower
import Bootstrap.RealAspect
import Bootstrap.RealBinomial
import Bootstrap.RealBoundedDeviation
import Bootstrap.RealCover
import Bootstrap.RealCoverSharp
import Bootstrap.RealCritical
import Bootstrap.RealDensity
import Bootstrap.RealFaces
import Bootstrap.RealFine
import Bootstrap.RealFineLate
import Bootstrap.RealFixedRate
import Bootstrap.RealGeneralBase
import Bootstrap.RealGrowth
import Bootstrap.RealLate
import Bootstrap.RealLateDensity
import Bootstrap.RealLeading
import Bootstrap.RealLinear
import Bootstrap.RealModerate
import Bootstrap.RealOneScale
import Bootstrap.RealOneScaleSharp
import Bootstrap.RealOutward
import Bootstrap.Rectangles
import Bootstrap.RefinedAnalytic
import Bootstrap.RefinedCritical
import Bootstrap.RelativeLateError
import Bootstrap.ScaleGrowth
import Bootstrap.ScheduledFaces
import Bootstrap.SharpRead
import Bootstrap.SharpReadLower
import Bootstrap.SharpTail
import Bootstrap.ShiftedGain
import Bootstrap.ShortBoxes
import Bootstrap.ShortPath
import Bootstrap.SlabBound
import Bootstrap.SlabPatches
import Bootstrap.SlabScale
import Bootstrap.SlabToCube
import Bootstrap.Slabs
import Bootstrap.SmallCells
import Bootstrap.StirlingShape
import Bootstrap.SubcriticalDensity
import Bootstrap.SuperquadraticCover
import Bootstrap.SurvivorAmplification
import Bootstrap.SurvivorSpheres
import Bootstrap.Tilt
import Bootstrap.TorusSurvival
import Bootstrap.Tower
import Bootstrap.Transition
import Bootstrap.TwoRounds
import Bootstrap.UniformDeficit
import Bootstrap.UniformEvents
import Bootstrap.UniformLower
import Bootstrap.UniformMarks
import Bootstrap.UniformUpper
import Bootstrap.VariableBase
import Bootstrap.Wallis
import Bootstrap.Witness

import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit all project theorems, including private helper lemmas, by their
defining module. Share the visited set across proofs to traverse each
dependency only once. Reject new project axioms even if unused. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut state : CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless `Bootstrap |>.isPrefixOf env.header.moduleNames[idx]! do continue
    match info with
    | .axiomInfo _ => throwError "Project axiom {name}"
    | .thmInfo _ =>
      let (_, next) := ((CollectAxioms.collect name).run env).run state
      for dep in next.axioms do
        unless allowed.contains dep do
          throwError "Unexpected axiom {dep} in {name}"
      state := next
      checked := checked + 1
    | _ => pure ()
  if checked == 0 then throwError "No Bootstrap theorems found"
  logInfo m!"Audited axiom dependencies of {checked} Bootstrap theorems"

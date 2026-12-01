import LeanChecker
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCalculus
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftNorms
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftThird
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftScale
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftTaylor
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftHolder
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftSecond
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBoundary
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftContinuous
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftAssembly
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.Reflection
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftGeometry
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftPullback
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Kernel
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Newtonian
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Singular
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelScale
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelDerivative
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelVariation
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialIntegral
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.TailIntegral
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarField
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialMoments
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Annulus
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cancellation
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearField
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PrincipalValue
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Potential
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialDerivatives
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Regularized
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedBounds
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PolarBall
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialFlux
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.BallMoments
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedMass
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Green
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Reflection
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cutoff
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearCutoff
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Truncation
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedLimit
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.DeltaMass
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Distribution
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialHessian
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Poisson
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationCancellation
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationBounds
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationIntegral
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Convolution
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decomposition
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarConvolution
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarDerivative
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarLipschitz
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Sharp
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Bilinear
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Mollification
import OAI.Analysis.Normed.Function.Holder.Banach
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRegularization
import OAI.Analysis.Calculus.Quaternion.Bochner
import OAI.Analysis.Calculus.Quaternion.CompactAverage
import OAI.Analysis.Calculus.Quaternion.CompactSmooth
import OAI.Analysis.PDE.Green.ParametricIntegral
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelIntegral
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierKernel
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierSmooth
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelJets
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierUnit
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.AffineDerivatives
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierScaling
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierEstimates
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierThree
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftData
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftFirst
import OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRaw
import OAI.Analysis.Normed.Function.Holder.Banach.Construct
import OAI.Analysis.Normed.Function.Holder.Banach.Norm
import OAI.Analysis.Normed.Function.Holder.Banach.Maps
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderPullback
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.HessianBound
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.GradientBound
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialBound
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationDerivatives
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderApprox
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationSupport
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Stability
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.DataCauchy
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.SolutionCauchy
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformLimit
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderSolution
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonInverse
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonSharp
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonHolder
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.LowerHolder
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderBound
import OAI.Analysis.PDE.Dirichlet.HolderCompactness
import OAI.Analysis.Calculus.Quaternion.Algebra
import OAI.Analysis.PDE.Dirichlet.Maximum
import OAI.Analysis.PDE.Dirichlet.Hessian
import OAI.LinearAlgebra.Moore.Basic
import OAI.Analysis.PDE.Energy.Algebra
import OAI.LinearAlgebra.Moore.Rank.One
import OAI.LinearAlgebra.Moore.Derivative
import OAI.LinearAlgebra.Moore.Normalize
import OAI.LinearAlgebra.Moore.Inverse
import OAI.LinearAlgebra.Moore.Elliptic
import OAI.Analysis.PDE.Dirichlet.Quaternion
import OAI.LinearAlgebra.Moore.Form
import OAI.LinearAlgebra.Moore.PositiveInverse
import OAI.LinearAlgebra.Moore.ODE
import OAI.LinearAlgebra.Moore.Positive
import OAI.LinearAlgebra.Moore.Monotone
import OAI.LinearAlgebra.Moore.Boundary
import OAI.Analysis.PDE.Dirichlet.Continuity
import OAI.Analysis.PDE.Dirichlet.DerivativeLimit
import OAI.Analysis.PDE.Dirichlet.JetCompactness
import OAI.Analysis.PDE.Dirichlet.Linearized
import OAI.Analysis.PDE.Dirichlet.Comparison
import OAI.Analysis.PDE.Dirichlet.Barriers
import OAI.Analysis.PDE.Dirichlet.Estimates
import OAI.Analysis.PDE.Dirichlet.Derivative
import OAI.Analysis.PDE.Dirichlet.MatrixBounds
import OAI.Analysis.PDE.Dirichlet.Gradient
import OAI.LinearAlgebra.Moore.Square
import OAI.Analysis.PDE.Dirichlet.CoerciveData
import OAI.LinearAlgebra.Moore.Concavity
import OAI.Analysis.PDE.Dirichlet.SecondDerivative
import OAI.Analysis.PDE.Dirichlet.HessianBounds
import OAI.Analysis.PDE.Dirichlet.RigidMotion
import OAI.Analysis.PDE.Dirichlet.AffineField
import OAI.Analysis.PDE.Dirichlet.Covariance
import OAI.Analysis.PDE.Dirichlet.Symbol
import OAI.Analysis.PDE.Dirichlet.QuaternionCoordinates
import OAI.Analysis.PDE.Dirichlet.NormalRemainder
import OAI.Analysis.PDE.Dirichlet.HessianMapNorm
import OAI.Analysis.PDE.Dirichlet.RigidEquation
import OAI.Analysis.PDE.Dirichlet.LocalBarrier
import OAI.Analysis.PDE.Dirichlet.RigidBounds
import OAI.Analysis.PDE.Dirichlet.FixedData
import OAI.Analysis.PDE.Dirichlet.PositiveDeterminant
import OAI.Analysis.PDE.Dirichlet.EquationLimit
import OAI.Analysis.PDE.Dirichlet.CompactLimit
import OAI.Analysis.Normed.Function.Holder.DerivativeBanach
import OAI.Analysis.Normed.Function.Holder.C2HolderBanach
import OAI.Analysis.Normed.Function.Holder.C2HolderRegularity
import OAI.Analysis.Normed.Function.Holder.C2HolderConstruct
import OAI.Analysis.Normed.Function.Holder.C2HolderNorm
import OAI.Analysis.Normed.Function.Holder.C2HolderExt
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachData
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachInverse
import OAI.Analysis.Normed.Function.Holder.C2HolderDirichlet
import OAI.Analysis.Normed.Function.Holder.Banach.Operator
import OAI.Analysis.Normed.Function.Holder.C2HolderOperator
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Representation
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Compact
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interpolation
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Perturbation
import OAI.Analysis.Normed.Function.Holder.Banach.Linear
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Neumann
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decay
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.MaximumInfinity
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Linear
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Constant
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.Normalization
import OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixMaximum
import OAI.Analysis.Normed.Function.Holder.Banach.Bilinear
import OAI.Analysis.Normed.Function.Holder.Banach.Polynomial
import OAI.Analysis.PDE.Dirichlet.CoordinateTransport
import OAI.Analysis.Normed.Function.Holder.C2HolderIsometry
import OAI.Analysis.PDE.Dirichlet.Boundary.Gradient
import OAI.Analysis.PDE.Dirichlet.Boundary.Normal
import OAI.Analysis.PDE.Dirichlet.LevelSet
import OAI.Analysis.PDE.Elliptic.Boundary.Flattening
import OAI.Analysis.PDE.Elliptic.Boundary.Chart.Bounds
import OAI.Analysis.PDE.Elliptic.Boundary.PullbackEllipticity
import OAI.Analysis.PDE.Elliptic.Boundary.ChainRule
import OAI.Analysis.PDE.Elliptic.Contact
import OAI.Analysis.PDE.Elliptic.ContactMeasure
import OAI.Analysis.PDE.Elliptic.Determinant
import OAI.Analysis.PDE.Elliptic.HessianTrace
import OAI.Analysis.PDE.Elliptic.TraceCoercivity
import OAI.Analysis.PDE.Elliptic.LinearCalculus
import OAI.Analysis.PDE.Elliptic.Boundary.Pullback
import OAI.Analysis.PDE.Elliptic.Boundary.PullbackBounds
import OAI.Analysis.PDE.Elliptic.Boundary.InversePullback
import OAI.Analysis.PDE.Green.LocalExtension
import OAI.Analysis.PDE.Elliptic.Scaling
import OAI.Analysis.PDE.Elliptic.Quadratic
import OAI.Analysis.PDE.Elliptic.Boundary.Comparison
import OAI.Analysis.PDE.Elliptic.Gaussian
import OAI.Analysis.PDE.Elliptic.GaussianBarrier
import OAI.Analysis.PDE.Elliptic.Boundary.GaussianHopf
import OAI.Analysis.PDE.Elliptic.Boundary.HalfBall
import OAI.Analysis.PDE.Elliptic.ABP
import OAI.Analysis.PDE.Elliptic.NegativeABP
import OAI.Analysis.PDE.Elliptic.LocalizedABP
import OAI.Analysis.PDE.Elliptic.Growth
import OAI.Analysis.PDE.Elliptic.GrowthFraction
import OAI.Analysis.PDE.Elliptic.RescaleMeasure
import OAI.Analysis.PDE.Elliptic.GrowthBalls
import OAI.Analysis.PDE.Elliptic.LaminarCover
import OAI.Analysis.PDE.Elliptic.DyadicBoxes
import OAI.Analysis.PDE.Elliptic.DyadicNeighborhoods
import OAI.Analysis.PDE.Elliptic.DyadicCover
import OAI.Analysis.PDE.Elliptic.CubeGeometry
import OAI.Analysis.PDE.Elliptic.CubeParents
import OAI.Analysis.PDE.Elliptic.EuclideanCover
import OAI.Analysis.PDE.Elliptic.CubeMeasure
import OAI.Analysis.PDE.Elliptic.Superlevel
import OAI.Analysis.PDE.Elliptic.LevelMeasure
import OAI.Analysis.PDE.Elliptic.CubeGrowth
import OAI.Analysis.PDE.Elliptic.CubeDomains
import OAI.Analysis.PDE.Elliptic.MeasureDecay
import OAI.Analysis.PDE.Elliptic.GeometricTail
import OAI.Analysis.PDE.Elliptic.TailPointwise
import OAI.Analysis.PDE.Elliptic.TailIntegral
import OAI.Analysis.PDE.Elliptic.TailMoment
import OAI.Analysis.PDE.Elliptic.WeakHarnack
import OAI.Analysis.PDE.Elliptic.HarnackScaling
import OAI.Analysis.PDE.Elliptic.HarnackSource
import OAI.Analysis.PDE.Elliptic.Evans.CommonPoint
import OAI.Analysis.PDE.Elliptic.Evans.MomentPoint
import OAI.Analysis.PDE.Elliptic.Boundary.HarnackPair
import OAI.Analysis.PDE.Elliptic.Evans.OscillationMoment
import OAI.Analysis.PDE.Elliptic.RankOneFrame
import OAI.Analysis.PDE.Elliptic.FrameCompletion
import OAI.Analysis.PDE.Elliptic.Evans.DeficitComparison
import OAI.Analysis.PDE.Elliptic.Evans.CubeOscillation
import OAI.Analysis.PDE.Elliptic.Evans.BallExtrema
import OAI.Analysis.PDE.Elliptic.Evans.CenteredCube
import OAI.Analysis.PDE.Elliptic.Boundary.HalfBallPair
import OAI.Analysis.PDE.Elliptic.Boundary.Slope
import OAI.Analysis.PDE.Elliptic.Boundary.SlopeScaling
import OAI.Analysis.PDE.Elliptic.Boundary.Quotient
import OAI.Analysis.PDE.Elliptic.Evans.GeometricIteration
import OAI.Analysis.PDE.Elliptic.Evans.HolderDecay
import OAI.Analysis.PDE.Elliptic.Boundary.HolderOscillation
import OAI.Analysis.PDE.Elliptic.Boundary.Holder
import OAI.Analysis.PDE.Elliptic.Boundary.Translate
import OAI.Analysis.PDE.Elliptic.Boundary.CenteredHolder
import OAI.Analysis.PDE.Elliptic.Boundary.NormalHolder
import OAI.Analysis.PDE.Elliptic.Boundary.LocalExtension
import OAI.Analysis.PDE.Elliptic.Boundary.SlopeFromGradient
import OAI.Analysis.PDE.Elliptic.Boundary.CurvedHolder
import OAI.Analysis.PDE.Elliptic.Boundary.FieldCalculus
import OAI.Analysis.PDE.Elliptic.TraceDual
import OAI.LinearAlgebra.Moore.Cofactor
import OAI.LinearAlgebra.Moore.Kernel
import OAI.LinearAlgebra.Moore.Adjugate
import OAI.LinearAlgebra.Moore.Corank
import OAI.LinearAlgebra.Moore.Outer
import OAI.Analysis.PDE.Dirichlet.AdaptedBasis
import OAI.LinearAlgebra.Moore.Blocks
import OAI.LinearAlgebra.Moore.Schur
import OAI.Analysis.PDE.Dirichlet.NormalEntry
import OAI.Analysis.PDE.Dirichlet.Coercivity
import OAI.Analysis.PDE.Elliptic.HessianNorm
import OAI.Analysis.PDE.Elliptic.Boundary.Normal
import OAI.Analysis.PDE.Elliptic.Boundary.NormalizedChart
import OAI.Analysis.PDE.Elliptic.Boundary.Interpolation
import OAI.Analysis.PDE.Elliptic.Boundary.ScaledInterpolation
import OAI.Analysis.PDE.Elliptic.Boundary.RestrictedInterpolation
import OAI.Analysis.PDE.Elliptic.Boundary.GradientRestricted
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.Glue
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenExtension
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenHolder
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Glue
import OAI.Analysis.Normed.Function.Sobolev.Reflection.Coefficients
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Moments
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Map
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Taylor
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Local
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCalculus","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftNorms","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftThird","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftScale","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftTaylor","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftHolder","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftSecond","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBoundary","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftContinuous","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftAssembly","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftGeometry","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftPullback","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Kernel","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Newtonian","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Singular","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelScale","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelDerivative","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelVariation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TailIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarField","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialMoments","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Annulus","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cancellation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearField","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PrincipalValue","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Potential","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Regularized","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedBounds","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PolarBall","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialFlux","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BallMoments","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedMass","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Green","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Reflection","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cutoff","OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearCutoff","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Truncation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedLimit","OAI.Analysis.PDE.Schauder.Calculus.Schauder.DeltaMass","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Distribution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialHessian","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Poisson","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationCancellation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationBounds","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Convolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decomposition","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarConvolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarDerivative","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarLipschitz","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Sharp","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Bilinear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Mollification","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRegularization","OAI.Analysis.Calculus.Quaternion.Bochner","OAI.Analysis.Calculus.Quaternion.CompactAverage","OAI.Analysis.Calculus.Quaternion.CompactSmooth","OAI.Analysis.PDE.Green.ParametricIntegral","OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelIntegral","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierKernel","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierSmooth","OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelJets","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierUnit","OAI.Analysis.PDE.Schauder.Calculus.Boundary.AffineDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierScaling","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierEstimates","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierThree","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftData","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftFirst","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRaw","OAI.Analysis.Normed.Function.Holder.Banach.Norm","OAI.Analysis.Normed.Function.Holder.Banach.Maps","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderPullback","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HessianBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.GradientBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderApprox","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationSupport","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Stability","OAI.Analysis.PDE.Schauder.Calculus.Schauder.DataCauchy","OAI.Analysis.PDE.Schauder.Calculus.Schauder.SolutionCauchy","OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformLimit","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderSolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonInverse","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonSharp","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonHolder","OAI.Analysis.PDE.Schauder.Calculus.Schauder.LowerHolder","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderBound","OAI.Analysis.PDE.Dirichlet.HolderCompactness","OAI.Analysis.Calculus.Quaternion.Algebra","OAI.Analysis.PDE.Dirichlet.Maximum","OAI.Analysis.PDE.Dirichlet.Hessian","OAI.LinearAlgebra.Moore.Basic","OAI.Analysis.PDE.Energy.Algebra","OAI.LinearAlgebra.Moore.Rank.One","OAI.LinearAlgebra.Moore.Derivative","OAI.LinearAlgebra.Moore.Normalize","OAI.LinearAlgebra.Moore.Inverse","OAI.LinearAlgebra.Moore.Elliptic","OAI.Analysis.PDE.Dirichlet.Quaternion","OAI.LinearAlgebra.Moore.Form","OAI.LinearAlgebra.Moore.PositiveInverse","OAI.LinearAlgebra.Moore.ODE","OAI.LinearAlgebra.Moore.Positive","OAI.LinearAlgebra.Moore.Monotone","OAI.LinearAlgebra.Moore.Boundary","OAI.Analysis.PDE.Dirichlet.Continuity","OAI.Analysis.PDE.Dirichlet.DerivativeLimit","OAI.Analysis.PDE.Dirichlet.JetCompactness","OAI.Analysis.PDE.Dirichlet.Linearized","OAI.Analysis.PDE.Dirichlet.Comparison","OAI.Analysis.PDE.Dirichlet.Barriers","OAI.Analysis.PDE.Dirichlet.Estimates","OAI.Analysis.PDE.Dirichlet.Derivative","OAI.Analysis.PDE.Dirichlet.MatrixBounds","OAI.Analysis.PDE.Dirichlet.Gradient","OAI.LinearAlgebra.Moore.Square","OAI.Analysis.PDE.Dirichlet.CoerciveData","OAI.LinearAlgebra.Moore.Concavity","OAI.Analysis.PDE.Dirichlet.SecondDerivative","OAI.Analysis.PDE.Dirichlet.HessianBounds","OAI.Analysis.PDE.Dirichlet.RigidMotion","OAI.Analysis.PDE.Dirichlet.AffineField","OAI.Analysis.PDE.Dirichlet.Covariance","OAI.Analysis.PDE.Dirichlet.Symbol","OAI.Analysis.PDE.Dirichlet.QuaternionCoordinates","OAI.Analysis.PDE.Dirichlet.NormalRemainder","OAI.Analysis.PDE.Dirichlet.HessianMapNorm","OAI.Analysis.PDE.Dirichlet.RigidEquation","OAI.Analysis.PDE.Dirichlet.LocalBarrier","OAI.Analysis.PDE.Dirichlet.RigidBounds","OAI.Analysis.PDE.Dirichlet.FixedData","OAI.Analysis.PDE.Dirichlet.PositiveDeterminant","OAI.Analysis.PDE.Dirichlet.EquationLimit","OAI.Analysis.PDE.Dirichlet.CompactLimit","OAI.Analysis.Normed.Function.Holder.DerivativeBanach","OAI.Analysis.Normed.Function.Holder.C2HolderBanach","OAI.Analysis.Normed.Function.Holder.C2HolderRegularity","OAI.Analysis.Normed.Function.Holder.C2HolderConstruct","OAI.Analysis.Normed.Function.Holder.C2HolderNorm","OAI.Analysis.Normed.Function.Holder.C2HolderExt","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachData","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachInverse","OAI.Analysis.Normed.Function.Holder.C2HolderDirichlet","OAI.Analysis.Normed.Function.Holder.Banach.Operator","OAI.Analysis.Normed.Function.Holder.C2HolderOperator","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Representation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Compact","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interpolation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Perturbation","OAI.Analysis.Normed.Function.Holder.Banach.Linear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Neumann","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decay","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MaximumInfinity","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Linear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Constant","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Normalization","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixMaximum","OAI.Analysis.Normed.Function.Holder.Banach.Bilinear","OAI.Analysis.Normed.Function.Holder.Banach.Polynomial","OAI.Analysis.PDE.Dirichlet.CoordinateTransport","OAI.Analysis.Normed.Function.Holder.C2HolderIsometry","OAI.Analysis.PDE.Dirichlet.Boundary.Gradient","OAI.Analysis.PDE.Dirichlet.Boundary.Normal","OAI.Analysis.PDE.Dirichlet.LevelSet","OAI.Analysis.PDE.Elliptic.Boundary.Flattening","OAI.Analysis.PDE.Elliptic.Boundary.Chart.Bounds","OAI.Analysis.PDE.Elliptic.Boundary.PullbackEllipticity","OAI.Analysis.PDE.Elliptic.Boundary.ChainRule","OAI.Analysis.PDE.Elliptic.Contact","OAI.Analysis.PDE.Elliptic.ContactMeasure","OAI.Analysis.PDE.Elliptic.Determinant","OAI.Analysis.PDE.Elliptic.HessianTrace","OAI.Analysis.PDE.Elliptic.TraceCoercivity","OAI.Analysis.PDE.Elliptic.LinearCalculus","OAI.Analysis.PDE.Elliptic.Boundary.Pullback","OAI.Analysis.PDE.Elliptic.Boundary.PullbackBounds","OAI.Analysis.PDE.Elliptic.Boundary.InversePullback","OAI.Analysis.PDE.Green.LocalExtension","OAI.Analysis.PDE.Elliptic.Scaling","OAI.Analysis.PDE.Elliptic.Quadratic","OAI.Analysis.PDE.Elliptic.Boundary.Comparison","OAI.Analysis.PDE.Elliptic.Gaussian","OAI.Analysis.PDE.Elliptic.GaussianBarrier","OAI.Analysis.PDE.Elliptic.Boundary.GaussianHopf","OAI.Analysis.PDE.Elliptic.Boundary.HalfBall","OAI.Analysis.PDE.Elliptic.ABP","OAI.Analysis.PDE.Elliptic.NegativeABP","OAI.Analysis.PDE.Elliptic.LocalizedABP","OAI.Analysis.PDE.Elliptic.Growth","OAI.Analysis.PDE.Elliptic.GrowthFraction","OAI.Analysis.PDE.Elliptic.RescaleMeasure","OAI.Analysis.PDE.Elliptic.GrowthBalls","OAI.Analysis.PDE.Elliptic.LaminarCover","OAI.Analysis.PDE.Elliptic.DyadicBoxes","OAI.Analysis.PDE.Elliptic.DyadicNeighborhoods","OAI.Analysis.PDE.Elliptic.DyadicCover","OAI.Analysis.PDE.Elliptic.CubeGeometry","OAI.Analysis.PDE.Elliptic.CubeParents","OAI.Analysis.PDE.Elliptic.EuclideanCover","OAI.Analysis.PDE.Elliptic.CubeMeasure","OAI.Analysis.PDE.Elliptic.Superlevel","OAI.Analysis.PDE.Elliptic.LevelMeasure","OAI.Analysis.PDE.Elliptic.CubeGrowth","OAI.Analysis.PDE.Elliptic.CubeDomains","OAI.Analysis.PDE.Elliptic.MeasureDecay","OAI.Analysis.PDE.Elliptic.GeometricTail","OAI.Analysis.PDE.Elliptic.TailPointwise","OAI.Analysis.PDE.Elliptic.TailIntegral","OAI.Analysis.PDE.Elliptic.TailMoment","OAI.Analysis.PDE.Elliptic.WeakHarnack","OAI.Analysis.PDE.Elliptic.HarnackScaling","OAI.Analysis.PDE.Elliptic.HarnackSource","OAI.Analysis.PDE.Elliptic.Evans.CommonPoint","OAI.Analysis.PDE.Elliptic.Evans.MomentPoint","OAI.Analysis.PDE.Elliptic.Boundary.HarnackPair","OAI.Analysis.PDE.Elliptic.Evans.OscillationMoment","OAI.Analysis.PDE.Elliptic.RankOneFrame","OAI.Analysis.PDE.Elliptic.FrameCompletion","OAI.Analysis.PDE.Elliptic.Evans.DeficitComparison","OAI.Analysis.PDE.Elliptic.Evans.CubeOscillation","OAI.Analysis.PDE.Elliptic.Evans.BallExtrema","OAI.Analysis.PDE.Elliptic.Evans.CenteredCube","OAI.Analysis.PDE.Elliptic.Boundary.HalfBallPair","OAI.Analysis.PDE.Elliptic.Boundary.Slope","OAI.Analysis.PDE.Elliptic.Boundary.SlopeScaling","OAI.Analysis.PDE.Elliptic.Boundary.Quotient","OAI.Analysis.PDE.Elliptic.Evans.GeometricIteration","OAI.Analysis.PDE.Elliptic.Evans.HolderDecay","OAI.Analysis.PDE.Elliptic.Boundary.HolderOscillation","OAI.Analysis.PDE.Elliptic.Boundary.Holder","OAI.Analysis.PDE.Elliptic.Boundary.Translate","OAI.Analysis.PDE.Elliptic.Boundary.CenteredHolder","OAI.Analysis.PDE.Elliptic.Boundary.NormalHolder","OAI.Analysis.PDE.Elliptic.Boundary.LocalExtension","OAI.Analysis.PDE.Elliptic.Boundary.SlopeFromGradient","OAI.Analysis.PDE.Elliptic.Boundary.CurvedHolder","OAI.Analysis.PDE.Elliptic.Boundary.FieldCalculus","OAI.Analysis.PDE.Elliptic.TraceDual","OAI.LinearAlgebra.Moore.Cofactor","OAI.LinearAlgebra.Moore.Kernel","OAI.LinearAlgebra.Moore.Adjugate","OAI.LinearAlgebra.Moore.Corank","OAI.LinearAlgebra.Moore.Outer","OAI.Analysis.PDE.Dirichlet.AdaptedBasis","OAI.LinearAlgebra.Moore.Blocks","OAI.LinearAlgebra.Moore.Schur","OAI.Analysis.PDE.Dirichlet.NormalEntry","OAI.Analysis.PDE.Dirichlet.Coercivity","OAI.Analysis.PDE.Elliptic.HessianNorm","OAI.Analysis.PDE.Elliptic.Boundary.Normal","OAI.Analysis.PDE.Elliptic.Boundary.NormalizedChart","OAI.Analysis.PDE.Elliptic.Boundary.Interpolation","OAI.Analysis.PDE.Elliptic.Boundary.ScaledInterpolation","OAI.Analysis.PDE.Elliptic.Boundary.RestrictedInterpolation","OAI.Analysis.PDE.Elliptic.Boundary.GradientRestricted"] : Array String) do
    let some idx := env.getModuleIdx? mod.toName | throwError "no such module {mod}"
    let mut count : Nat := 0
    for info in env.header.moduleData[idx.toNat]!.constants do
      if info.isAxiom then throwError "new axiom {info.name}"
      if info.isUnsafe || info.isPartial then
        unless info.name.toString.endsWith "._unsafe_rec" do
          throwError "unexpected compiler declaration {info.name}"
        let some original := env.find? info.name.getPrefix |
          throwError "missing safe original {info.name}"
        if original.isAxiom || original.isUnsafe || original.isPartial then
          throwError "original is not a safe declaration {info.name}"
        logInfo m!"COMPILER_ONLY_RECURSOR {mod} {info.name}"
        continue
      unless info.isTheorem || info.isDefinition do continue
      let ax ← collectAxioms info.name
      unless ax.all allow.contains do throwError "{info.name}: {ax}"
      count := count+1
    logInfo m!"AXIOMS_OK {mod} declarations={count}"

-- Adapted from LeanChecker.replayFromImports (Lean 4.33.1, Apache 2.0).
-- Import Mathlib and the previously audited OAI modules once, then replay all
-- new OAI declarations as a dependency-closed set in that baseline.
unsafe def replayOAIBatch : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let imports : Array Import := #[{module := `Mathlib}] ++
    (#["OAI.Analysis.PDE.Schauder.Calculus.Boundary.Reflection","OAI.Analysis.Normed.Function.Holder.Banach","OAI.Analysis.Normed.Function.Holder.Banach.Construct","OAI.Analysis.PDE.Schauder.Calculus.Boundary.Glue","OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenExtension","OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenHolder","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Glue","OAI.Analysis.Normed.Function.Sobolev.Reflection.Coefficients","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Moments","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Map","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Taylor","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Local","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball"] : Array String).map (fun m => {module := m.toName})
  let (_, s) ← importModulesCore imports |>.run
  let base ← finalizeImport s imports {} 0 false false (isModule := true)
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut compilerOnly : Array Name := #[]
  for mod in (#["OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCalculus","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftNorms","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftThird","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftScale","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftTaylor","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftHolder","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftSecond","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBoundary","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftContinuous","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftAssembly","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftGeometry","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftPullback","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Kernel","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Newtonian","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Singular","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelScale","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelDerivative","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelVariation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TailIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarField","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialMoments","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Annulus","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cancellation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearField","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PrincipalValue","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Potential","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Regularized","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedBounds","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PolarBall","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialFlux","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BallMoments","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedMass","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Green","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Reflection","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cutoff","OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearCutoff","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Truncation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedLimit","OAI.Analysis.PDE.Schauder.Calculus.Schauder.DeltaMass","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Distribution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialHessian","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Poisson","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationCancellation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationBounds","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Convolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decomposition","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarConvolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarDerivative","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarLipschitz","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Sharp","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Bilinear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Mollification","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRegularization","OAI.Analysis.Calculus.Quaternion.Bochner","OAI.Analysis.Calculus.Quaternion.CompactAverage","OAI.Analysis.Calculus.Quaternion.CompactSmooth","OAI.Analysis.PDE.Green.ParametricIntegral","OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelIntegral","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierKernel","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierSmooth","OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelJets","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierUnit","OAI.Analysis.PDE.Schauder.Calculus.Boundary.AffineDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierScaling","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierEstimates","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierThree","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftData","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftFirst","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRaw","OAI.Analysis.Normed.Function.Holder.Banach.Norm","OAI.Analysis.Normed.Function.Holder.Banach.Maps","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderPullback","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HessianBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.GradientBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderApprox","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationSupport","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Stability","OAI.Analysis.PDE.Schauder.Calculus.Schauder.DataCauchy","OAI.Analysis.PDE.Schauder.Calculus.Schauder.SolutionCauchy","OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformLimit","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderSolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonInverse","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonSharp","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonHolder","OAI.Analysis.PDE.Schauder.Calculus.Schauder.LowerHolder","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderBound","OAI.Analysis.PDE.Dirichlet.HolderCompactness","OAI.Analysis.Calculus.Quaternion.Algebra","OAI.Analysis.PDE.Dirichlet.Maximum","OAI.Analysis.PDE.Dirichlet.Hessian","OAI.LinearAlgebra.Moore.Basic","OAI.Analysis.PDE.Energy.Algebra","OAI.LinearAlgebra.Moore.Rank.One","OAI.LinearAlgebra.Moore.Derivative","OAI.LinearAlgebra.Moore.Normalize","OAI.LinearAlgebra.Moore.Inverse","OAI.LinearAlgebra.Moore.Elliptic","OAI.Analysis.PDE.Dirichlet.Quaternion","OAI.LinearAlgebra.Moore.Form","OAI.LinearAlgebra.Moore.PositiveInverse","OAI.LinearAlgebra.Moore.ODE","OAI.LinearAlgebra.Moore.Positive","OAI.LinearAlgebra.Moore.Monotone","OAI.LinearAlgebra.Moore.Boundary","OAI.Analysis.PDE.Dirichlet.Continuity","OAI.Analysis.PDE.Dirichlet.DerivativeLimit","OAI.Analysis.PDE.Dirichlet.JetCompactness","OAI.Analysis.PDE.Dirichlet.Linearized","OAI.Analysis.PDE.Dirichlet.Comparison","OAI.Analysis.PDE.Dirichlet.Barriers","OAI.Analysis.PDE.Dirichlet.Estimates","OAI.Analysis.PDE.Dirichlet.Derivative","OAI.Analysis.PDE.Dirichlet.MatrixBounds","OAI.Analysis.PDE.Dirichlet.Gradient","OAI.LinearAlgebra.Moore.Square","OAI.Analysis.PDE.Dirichlet.CoerciveData","OAI.LinearAlgebra.Moore.Concavity","OAI.Analysis.PDE.Dirichlet.SecondDerivative","OAI.Analysis.PDE.Dirichlet.HessianBounds","OAI.Analysis.PDE.Dirichlet.RigidMotion","OAI.Analysis.PDE.Dirichlet.AffineField","OAI.Analysis.PDE.Dirichlet.Covariance","OAI.Analysis.PDE.Dirichlet.Symbol","OAI.Analysis.PDE.Dirichlet.QuaternionCoordinates","OAI.Analysis.PDE.Dirichlet.NormalRemainder","OAI.Analysis.PDE.Dirichlet.HessianMapNorm","OAI.Analysis.PDE.Dirichlet.RigidEquation","OAI.Analysis.PDE.Dirichlet.LocalBarrier","OAI.Analysis.PDE.Dirichlet.RigidBounds","OAI.Analysis.PDE.Dirichlet.FixedData","OAI.Analysis.PDE.Dirichlet.PositiveDeterminant","OAI.Analysis.PDE.Dirichlet.EquationLimit","OAI.Analysis.PDE.Dirichlet.CompactLimit","OAI.Analysis.Normed.Function.Holder.DerivativeBanach","OAI.Analysis.Normed.Function.Holder.C2HolderBanach","OAI.Analysis.Normed.Function.Holder.C2HolderRegularity","OAI.Analysis.Normed.Function.Holder.C2HolderConstruct","OAI.Analysis.Normed.Function.Holder.C2HolderNorm","OAI.Analysis.Normed.Function.Holder.C2HolderExt","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachData","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachInverse","OAI.Analysis.Normed.Function.Holder.C2HolderDirichlet","OAI.Analysis.Normed.Function.Holder.Banach.Operator","OAI.Analysis.Normed.Function.Holder.C2HolderOperator","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Representation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Compact","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interpolation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Perturbation","OAI.Analysis.Normed.Function.Holder.Banach.Linear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Neumann","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decay","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MaximumInfinity","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Linear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Constant","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Normalization","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixMaximum","OAI.Analysis.Normed.Function.Holder.Banach.Bilinear","OAI.Analysis.Normed.Function.Holder.Banach.Polynomial","OAI.Analysis.PDE.Dirichlet.CoordinateTransport","OAI.Analysis.Normed.Function.Holder.C2HolderIsometry","OAI.Analysis.PDE.Dirichlet.Boundary.Gradient","OAI.Analysis.PDE.Dirichlet.Boundary.Normal","OAI.Analysis.PDE.Dirichlet.LevelSet","OAI.Analysis.PDE.Elliptic.Boundary.Flattening","OAI.Analysis.PDE.Elliptic.Boundary.Chart.Bounds","OAI.Analysis.PDE.Elliptic.Boundary.PullbackEllipticity","OAI.Analysis.PDE.Elliptic.Boundary.ChainRule","OAI.Analysis.PDE.Elliptic.Contact","OAI.Analysis.PDE.Elliptic.ContactMeasure","OAI.Analysis.PDE.Elliptic.Determinant","OAI.Analysis.PDE.Elliptic.HessianTrace","OAI.Analysis.PDE.Elliptic.TraceCoercivity","OAI.Analysis.PDE.Elliptic.LinearCalculus","OAI.Analysis.PDE.Elliptic.Boundary.Pullback","OAI.Analysis.PDE.Elliptic.Boundary.PullbackBounds","OAI.Analysis.PDE.Elliptic.Boundary.InversePullback","OAI.Analysis.PDE.Green.LocalExtension","OAI.Analysis.PDE.Elliptic.Scaling","OAI.Analysis.PDE.Elliptic.Quadratic","OAI.Analysis.PDE.Elliptic.Boundary.Comparison","OAI.Analysis.PDE.Elliptic.Gaussian","OAI.Analysis.PDE.Elliptic.GaussianBarrier","OAI.Analysis.PDE.Elliptic.Boundary.GaussianHopf","OAI.Analysis.PDE.Elliptic.Boundary.HalfBall","OAI.Analysis.PDE.Elliptic.ABP","OAI.Analysis.PDE.Elliptic.NegativeABP","OAI.Analysis.PDE.Elliptic.LocalizedABP","OAI.Analysis.PDE.Elliptic.Growth","OAI.Analysis.PDE.Elliptic.GrowthFraction","OAI.Analysis.PDE.Elliptic.RescaleMeasure","OAI.Analysis.PDE.Elliptic.GrowthBalls","OAI.Analysis.PDE.Elliptic.LaminarCover","OAI.Analysis.PDE.Elliptic.DyadicBoxes","OAI.Analysis.PDE.Elliptic.DyadicNeighborhoods","OAI.Analysis.PDE.Elliptic.DyadicCover","OAI.Analysis.PDE.Elliptic.CubeGeometry","OAI.Analysis.PDE.Elliptic.CubeParents","OAI.Analysis.PDE.Elliptic.EuclideanCover","OAI.Analysis.PDE.Elliptic.CubeMeasure","OAI.Analysis.PDE.Elliptic.Superlevel","OAI.Analysis.PDE.Elliptic.LevelMeasure","OAI.Analysis.PDE.Elliptic.CubeGrowth","OAI.Analysis.PDE.Elliptic.CubeDomains","OAI.Analysis.PDE.Elliptic.MeasureDecay","OAI.Analysis.PDE.Elliptic.GeometricTail","OAI.Analysis.PDE.Elliptic.TailPointwise","OAI.Analysis.PDE.Elliptic.TailIntegral","OAI.Analysis.PDE.Elliptic.TailMoment","OAI.Analysis.PDE.Elliptic.WeakHarnack","OAI.Analysis.PDE.Elliptic.HarnackScaling","OAI.Analysis.PDE.Elliptic.HarnackSource","OAI.Analysis.PDE.Elliptic.Evans.CommonPoint","OAI.Analysis.PDE.Elliptic.Evans.MomentPoint","OAI.Analysis.PDE.Elliptic.Boundary.HarnackPair","OAI.Analysis.PDE.Elliptic.Evans.OscillationMoment","OAI.Analysis.PDE.Elliptic.RankOneFrame","OAI.Analysis.PDE.Elliptic.FrameCompletion","OAI.Analysis.PDE.Elliptic.Evans.DeficitComparison","OAI.Analysis.PDE.Elliptic.Evans.CubeOscillation","OAI.Analysis.PDE.Elliptic.Evans.BallExtrema","OAI.Analysis.PDE.Elliptic.Evans.CenteredCube","OAI.Analysis.PDE.Elliptic.Boundary.HalfBallPair","OAI.Analysis.PDE.Elliptic.Boundary.Slope","OAI.Analysis.PDE.Elliptic.Boundary.SlopeScaling","OAI.Analysis.PDE.Elliptic.Boundary.Quotient","OAI.Analysis.PDE.Elliptic.Evans.GeometricIteration","OAI.Analysis.PDE.Elliptic.Evans.HolderDecay","OAI.Analysis.PDE.Elliptic.Boundary.HolderOscillation","OAI.Analysis.PDE.Elliptic.Boundary.Holder","OAI.Analysis.PDE.Elliptic.Boundary.Translate","OAI.Analysis.PDE.Elliptic.Boundary.CenteredHolder","OAI.Analysis.PDE.Elliptic.Boundary.NormalHolder","OAI.Analysis.PDE.Elliptic.Boundary.LocalExtension","OAI.Analysis.PDE.Elliptic.Boundary.SlopeFromGradient","OAI.Analysis.PDE.Elliptic.Boundary.CurvedHolder","OAI.Analysis.PDE.Elliptic.Boundary.FieldCalculus","OAI.Analysis.PDE.Elliptic.TraceDual","OAI.LinearAlgebra.Moore.Cofactor","OAI.LinearAlgebra.Moore.Kernel","OAI.LinearAlgebra.Moore.Adjugate","OAI.LinearAlgebra.Moore.Corank","OAI.LinearAlgebra.Moore.Outer","OAI.Analysis.PDE.Dirichlet.AdaptedBasis","OAI.LinearAlgebra.Moore.Blocks","OAI.LinearAlgebra.Moore.Schur","OAI.Analysis.PDE.Dirichlet.NormalEntry","OAI.Analysis.PDE.Dirichlet.Coercivity","OAI.Analysis.PDE.Elliptic.HessianNorm","OAI.Analysis.PDE.Elliptic.Boundary.Normal","OAI.Analysis.PDE.Elliptic.Boundary.NormalizedChart","OAI.Analysis.PDE.Elliptic.Boundary.Interpolation","OAI.Analysis.PDE.Elliptic.Boundary.ScaledInterpolation","OAI.Analysis.PDE.Elliptic.Boundary.RestrictedInterpolation","OAI.Analysis.PDE.Elliptic.Boundary.GradientRestricted"] : Array String) do
    let mFile ← findOLean mod.toName
    unless (← mFile.pathExists) do throw <| IO.userError s!"missing {mod}"
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    if (← sFile.pathExists) then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName mFile
      if (← pFile.pathExists) then fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    if h : parts.size = 0 then throw <| IO.userError s!"empty {mod}" else
    for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
      if base.contains name then throw <| IO.userError s!"batch already in baseline: {name}"
      if let some old := newConstants[name]? then
        match old, ci with
        | .thmInfo a, .thmInfo b =>
          unless a == b do throw <| IO.userError s!"nonidentical duplicate theorem: {name}"
          IO.println s!"IDENTICAL_DUPLICATE_THEOREM {name}"
          continue
        | _, _ => throw <| IO.userError s!"duplicate non-theorem: {name}"
      if ci.isUnsafe || ci.isPartial then
        unless name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"unexpected compiler declaration: {name}"
        compilerOnly := compilerOnly.push name
        IO.println s!"COMPILER_ONLY_RECURSOR {mod} {name}"
        continue
      if ci.isAxiom then
        throw <| IO.userError s!"unchecked declaration: {name}; axiom={ci.isAxiom}; unsafe={ci.isUnsafe}; partial={ci.isPartial}"
      newConstants := newConstants.insert name ci
    IO.println s!"KERNEL_QUEUED {mod}"
  for name in compilerOnly do
    let some original := newConstants[name.getPrefix]? |
      throw <| IO.userError s!"safe original is missing from replay batch: {name}"
    if original.isAxiom || original.isUnsafe || original.isPartial then
      throw <| IO.userError s!"original is not a safe declaration: {name}"
  IO.println s!"KERNEL_BATCH_START declarations={newConstants.size}"
  let checked ← base.replay newConstants
  checked.freeRegions
  for mod in (#["OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCalculus","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftNorms","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftThird","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftScale","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftTaylor","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftHolder","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftSecond","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBoundary","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftContinuous","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftAssembly","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftGeometry","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftPullback","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Kernel","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Newtonian","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Singular","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelScale","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelDerivative","OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelVariation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TailIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarField","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialMoments","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Annulus","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cancellation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearField","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PrincipalValue","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Potential","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Regularized","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedBounds","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PolarBall","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialFlux","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BallMoments","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedMass","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Green","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Reflection","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cutoff","OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearCutoff","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Truncation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedLimit","OAI.Analysis.PDE.Schauder.Calculus.Schauder.DeltaMass","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Distribution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialHessian","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Poisson","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationCancellation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationBounds","OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationIntegral","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Convolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decomposition","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarConvolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarDerivative","OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarLipschitz","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Sharp","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Bilinear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Mollification","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRegularization","OAI.Analysis.Calculus.Quaternion.Bochner","OAI.Analysis.Calculus.Quaternion.CompactAverage","OAI.Analysis.Calculus.Quaternion.CompactSmooth","OAI.Analysis.PDE.Green.ParametricIntegral","OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelIntegral","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierKernel","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierSmooth","OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelJets","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierUnit","OAI.Analysis.PDE.Schauder.Calculus.Boundary.AffineDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierScaling","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierEstimates","OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierThree","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftData","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftFirst","OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRaw","OAI.Analysis.Normed.Function.Holder.Banach.Norm","OAI.Analysis.Normed.Function.Holder.Banach.Maps","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderPullback","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HessianBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.GradientBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialBound","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationDerivatives","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderApprox","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationSupport","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Stability","OAI.Analysis.PDE.Schauder.Calculus.Schauder.DataCauchy","OAI.Analysis.PDE.Schauder.Calculus.Schauder.SolutionCauchy","OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformLimit","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderSolution","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonInverse","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonSharp","OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonHolder","OAI.Analysis.PDE.Schauder.Calculus.Schauder.LowerHolder","OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderBound","OAI.Analysis.PDE.Dirichlet.HolderCompactness","OAI.Analysis.Calculus.Quaternion.Algebra","OAI.Analysis.PDE.Dirichlet.Maximum","OAI.Analysis.PDE.Dirichlet.Hessian","OAI.LinearAlgebra.Moore.Basic","OAI.Analysis.PDE.Energy.Algebra","OAI.LinearAlgebra.Moore.Rank.One","OAI.LinearAlgebra.Moore.Derivative","OAI.LinearAlgebra.Moore.Normalize","OAI.LinearAlgebra.Moore.Inverse","OAI.LinearAlgebra.Moore.Elliptic","OAI.Analysis.PDE.Dirichlet.Quaternion","OAI.LinearAlgebra.Moore.Form","OAI.LinearAlgebra.Moore.PositiveInverse","OAI.LinearAlgebra.Moore.ODE","OAI.LinearAlgebra.Moore.Positive","OAI.LinearAlgebra.Moore.Monotone","OAI.LinearAlgebra.Moore.Boundary","OAI.Analysis.PDE.Dirichlet.Continuity","OAI.Analysis.PDE.Dirichlet.DerivativeLimit","OAI.Analysis.PDE.Dirichlet.JetCompactness","OAI.Analysis.PDE.Dirichlet.Linearized","OAI.Analysis.PDE.Dirichlet.Comparison","OAI.Analysis.PDE.Dirichlet.Barriers","OAI.Analysis.PDE.Dirichlet.Estimates","OAI.Analysis.PDE.Dirichlet.Derivative","OAI.Analysis.PDE.Dirichlet.MatrixBounds","OAI.Analysis.PDE.Dirichlet.Gradient","OAI.LinearAlgebra.Moore.Square","OAI.Analysis.PDE.Dirichlet.CoerciveData","OAI.LinearAlgebra.Moore.Concavity","OAI.Analysis.PDE.Dirichlet.SecondDerivative","OAI.Analysis.PDE.Dirichlet.HessianBounds","OAI.Analysis.PDE.Dirichlet.RigidMotion","OAI.Analysis.PDE.Dirichlet.AffineField","OAI.Analysis.PDE.Dirichlet.Covariance","OAI.Analysis.PDE.Dirichlet.Symbol","OAI.Analysis.PDE.Dirichlet.QuaternionCoordinates","OAI.Analysis.PDE.Dirichlet.NormalRemainder","OAI.Analysis.PDE.Dirichlet.HessianMapNorm","OAI.Analysis.PDE.Dirichlet.RigidEquation","OAI.Analysis.PDE.Dirichlet.LocalBarrier","OAI.Analysis.PDE.Dirichlet.RigidBounds","OAI.Analysis.PDE.Dirichlet.FixedData","OAI.Analysis.PDE.Dirichlet.PositiveDeterminant","OAI.Analysis.PDE.Dirichlet.EquationLimit","OAI.Analysis.PDE.Dirichlet.CompactLimit","OAI.Analysis.Normed.Function.Holder.DerivativeBanach","OAI.Analysis.Normed.Function.Holder.C2HolderBanach","OAI.Analysis.Normed.Function.Holder.C2HolderRegularity","OAI.Analysis.Normed.Function.Holder.C2HolderConstruct","OAI.Analysis.Normed.Function.Holder.C2HolderNorm","OAI.Analysis.Normed.Function.Holder.C2HolderExt","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachData","OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachInverse","OAI.Analysis.Normed.Function.Holder.C2HolderDirichlet","OAI.Analysis.Normed.Function.Holder.Banach.Operator","OAI.Analysis.Normed.Function.Holder.C2HolderOperator","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Representation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Compact","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interpolation","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Perturbation","OAI.Analysis.Normed.Function.Holder.Banach.Linear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Neumann","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decay","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MaximumInfinity","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Linear","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Constant","OAI.Analysis.PDE.Schauder.Calculus.Schauder.Normalization","OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixMaximum","OAI.Analysis.Normed.Function.Holder.Banach.Bilinear","OAI.Analysis.Normed.Function.Holder.Banach.Polynomial","OAI.Analysis.PDE.Dirichlet.CoordinateTransport","OAI.Analysis.Normed.Function.Holder.C2HolderIsometry","OAI.Analysis.PDE.Dirichlet.Boundary.Gradient","OAI.Analysis.PDE.Dirichlet.Boundary.Normal","OAI.Analysis.PDE.Dirichlet.LevelSet","OAI.Analysis.PDE.Elliptic.Boundary.Flattening","OAI.Analysis.PDE.Elliptic.Boundary.Chart.Bounds","OAI.Analysis.PDE.Elliptic.Boundary.PullbackEllipticity","OAI.Analysis.PDE.Elliptic.Boundary.ChainRule","OAI.Analysis.PDE.Elliptic.Contact","OAI.Analysis.PDE.Elliptic.ContactMeasure","OAI.Analysis.PDE.Elliptic.Determinant","OAI.Analysis.PDE.Elliptic.HessianTrace","OAI.Analysis.PDE.Elliptic.TraceCoercivity","OAI.Analysis.PDE.Elliptic.LinearCalculus","OAI.Analysis.PDE.Elliptic.Boundary.Pullback","OAI.Analysis.PDE.Elliptic.Boundary.PullbackBounds","OAI.Analysis.PDE.Elliptic.Boundary.InversePullback","OAI.Analysis.PDE.Green.LocalExtension","OAI.Analysis.PDE.Elliptic.Scaling","OAI.Analysis.PDE.Elliptic.Quadratic","OAI.Analysis.PDE.Elliptic.Boundary.Comparison","OAI.Analysis.PDE.Elliptic.Gaussian","OAI.Analysis.PDE.Elliptic.GaussianBarrier","OAI.Analysis.PDE.Elliptic.Boundary.GaussianHopf","OAI.Analysis.PDE.Elliptic.Boundary.HalfBall","OAI.Analysis.PDE.Elliptic.ABP","OAI.Analysis.PDE.Elliptic.NegativeABP","OAI.Analysis.PDE.Elliptic.LocalizedABP","OAI.Analysis.PDE.Elliptic.Growth","OAI.Analysis.PDE.Elliptic.GrowthFraction","OAI.Analysis.PDE.Elliptic.RescaleMeasure","OAI.Analysis.PDE.Elliptic.GrowthBalls","OAI.Analysis.PDE.Elliptic.LaminarCover","OAI.Analysis.PDE.Elliptic.DyadicBoxes","OAI.Analysis.PDE.Elliptic.DyadicNeighborhoods","OAI.Analysis.PDE.Elliptic.DyadicCover","OAI.Analysis.PDE.Elliptic.CubeGeometry","OAI.Analysis.PDE.Elliptic.CubeParents","OAI.Analysis.PDE.Elliptic.EuclideanCover","OAI.Analysis.PDE.Elliptic.CubeMeasure","OAI.Analysis.PDE.Elliptic.Superlevel","OAI.Analysis.PDE.Elliptic.LevelMeasure","OAI.Analysis.PDE.Elliptic.CubeGrowth","OAI.Analysis.PDE.Elliptic.CubeDomains","OAI.Analysis.PDE.Elliptic.MeasureDecay","OAI.Analysis.PDE.Elliptic.GeometricTail","OAI.Analysis.PDE.Elliptic.TailPointwise","OAI.Analysis.PDE.Elliptic.TailIntegral","OAI.Analysis.PDE.Elliptic.TailMoment","OAI.Analysis.PDE.Elliptic.WeakHarnack","OAI.Analysis.PDE.Elliptic.HarnackScaling","OAI.Analysis.PDE.Elliptic.HarnackSource","OAI.Analysis.PDE.Elliptic.Evans.CommonPoint","OAI.Analysis.PDE.Elliptic.Evans.MomentPoint","OAI.Analysis.PDE.Elliptic.Boundary.HarnackPair","OAI.Analysis.PDE.Elliptic.Evans.OscillationMoment","OAI.Analysis.PDE.Elliptic.RankOneFrame","OAI.Analysis.PDE.Elliptic.FrameCompletion","OAI.Analysis.PDE.Elliptic.Evans.DeficitComparison","OAI.Analysis.PDE.Elliptic.Evans.CubeOscillation","OAI.Analysis.PDE.Elliptic.Evans.BallExtrema","OAI.Analysis.PDE.Elliptic.Evans.CenteredCube","OAI.Analysis.PDE.Elliptic.Boundary.HalfBallPair","OAI.Analysis.PDE.Elliptic.Boundary.Slope","OAI.Analysis.PDE.Elliptic.Boundary.SlopeScaling","OAI.Analysis.PDE.Elliptic.Boundary.Quotient","OAI.Analysis.PDE.Elliptic.Evans.GeometricIteration","OAI.Analysis.PDE.Elliptic.Evans.HolderDecay","OAI.Analysis.PDE.Elliptic.Boundary.HolderOscillation","OAI.Analysis.PDE.Elliptic.Boundary.Holder","OAI.Analysis.PDE.Elliptic.Boundary.Translate","OAI.Analysis.PDE.Elliptic.Boundary.CenteredHolder","OAI.Analysis.PDE.Elliptic.Boundary.NormalHolder","OAI.Analysis.PDE.Elliptic.Boundary.LocalExtension","OAI.Analysis.PDE.Elliptic.Boundary.SlopeFromGradient","OAI.Analysis.PDE.Elliptic.Boundary.CurvedHolder","OAI.Analysis.PDE.Elliptic.Boundary.FieldCalculus","OAI.Analysis.PDE.Elliptic.TraceDual","OAI.LinearAlgebra.Moore.Cofactor","OAI.LinearAlgebra.Moore.Kernel","OAI.LinearAlgebra.Moore.Adjugate","OAI.LinearAlgebra.Moore.Corank","OAI.LinearAlgebra.Moore.Outer","OAI.Analysis.PDE.Dirichlet.AdaptedBasis","OAI.LinearAlgebra.Moore.Blocks","OAI.LinearAlgebra.Moore.Schur","OAI.Analysis.PDE.Dirichlet.NormalEntry","OAI.Analysis.PDE.Dirichlet.Coercivity","OAI.Analysis.PDE.Elliptic.HessianNorm","OAI.Analysis.PDE.Elliptic.Boundary.Normal","OAI.Analysis.PDE.Elliptic.Boundary.NormalizedChart","OAI.Analysis.PDE.Elliptic.Boundary.Interpolation","OAI.Analysis.PDE.Elliptic.Boundary.ScaledInterpolation","OAI.Analysis.PDE.Elliptic.Boundary.RestrictedInterpolation","OAI.Analysis.PDE.Elliptic.Boundary.GradientRestricted"] : Array String) do
    IO.println s!"KERNEL_OK {mod}"
#eval replayOAIBatch

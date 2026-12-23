# Module index

Choose a file below or import the whole library with `import Econometrics`. Example modules are separate. For task-oriented proofs see the [workflows](../README.md#worked-proofs).

## Econometrics · Causal

| Import | Topic |
|---|---|
| [`Econometrics.Causal.AdjustedMarginals`](../Econometrics/Causal/AdjustedMarginals.lean) | Distributional adjustment under selection on observables |
| [`Econometrics.Causal.Adjustment`](../Econometrics/Causal/Adjustment.lean) | Covariate adjustment from a finite observed law |
| [`Econometrics.Causal.Attrition`](../Econometrics/Causal/Attrition.lean) | Attrition with explicitly missing outcomes |
| [`Econometrics.Causal.BinaryIVBounds`](../Econometrics/Causal/BinaryIVBounds.lean) | Sharp binary IV bounds from a finite linear program |
| [`Econometrics.Causal.BinaryLATE`](../Econometrics/Causal/BinaryLATE.lean) | Binary local average treatment effects |
| [`Econometrics.Causal.BinaryTrial`](../Econometrics/Causal/BinaryTrial.lean) | Exact sharpness in an unrestricted randomized binary trial |
| [`Econometrics.Causal.ComplierCouplings`](../Econometrics/Causal/ComplierCouplings.lean) | Sharp identified sets for complier dependence |
| [`Econometrics.Causal.DistributionalEffects`](../Econometrics/Causal/DistributionalEffects.lean) | Distributional treatment effects |
| [`Econometrics.Causal.DistributionalIV`](../Econometrics/Causal/DistributionalIV.lean) | Binary encouragement with distribution-valued observations |
| [`Econometrics.Causal.DistributionalWald`](../Econometrics/Causal/DistributionalWald.lean) | The Wald identity from distributional IV cells |
| [`Econometrics.Causal.DoublyRobust`](../Econometrics/Causal/DoublyRobust.lean) | Inverse weighting and doubly robust population scores |
| [`Econometrics.Causal.FinitePolicy`](../Econometrics/Causal/FinitePolicy.lean) | Finite treatment policies |
| [`Econometrics.Causal.FuzzyRegressionDiscontinuity`](../Econometrics/Causal/FuzzyRegressionDiscontinuity.lean) | Population fuzzy regression discontinuity |
| [`Econometrics.Causal.IVResponses`](../Econometrics/Causal/IVResponses.lean) | From potential responses to the binary encouragement experiment |
| [`Econometrics.Causal.InterventionalMediation`](../Econometrics/Causal/InterventionalMediation.lean) | Stochastic mediator interventions |
| [`Econometrics.Causal.KernelMediation`](../Econometrics/Causal/KernelMediation.lean) | Stochastic mediation with general mediator spaces |
| [`Econometrics.Causal.LongitudinalPolicy`](../Econometrics/Causal/LongitudinalPolicy.lean) | Finite longitudinal policy values |
| [`Econometrics.Causal.MarginalLaws`](../Econometrics/Causal/MarginalLaws.lean) | Laws of potential outcomes |
| [`Econometrics.Causal.MatchedPairSensitivity`](../Econometrics/Causal/MatchedPairSensitivity.lean) | Finite matched-pair sensitivity analysis |
| [`Econometrics.Causal.MeanAdjustment`](../Econometrics/Causal/MeanAdjustment.lean) | Conditional means carried on the covariate law |
| [`Econometrics.Causal.MeanAdjustmentFinite`](../Econometrics/Causal/MeanAdjustmentFinite.lean) | Finite adjustment as the singleton case of conditional-mean adjustment |
| [`Econometrics.Causal.MeanIdentification`](../Econometrics/Causal/MeanIdentification.lean) | Identification of average treatment contrasts by observed-law adjustment |
| [`Econometrics.Causal.MeanSelection`](../Econometrics/Causal/MeanSelection.lean) | Mean exchangeability and conditional response functions |
| [`Econometrics.Causal.MeanWeighting`](../Econometrics/Causal/MeanWeighting.lean) | Inverse weighting under mean exchangeability |
| [`Econometrics.Causal.MultipleCutoffs`](../Econometrics/Causal/MultipleCutoffs.lean) | Identification and pooling with one cutoff per observed group |
| [`Econometrics.Causal.NaturalMediation`](../Econometrics/Causal/NaturalMediation.lean) | Three mediator interventions in a finite response model |
| [`Econometrics.Causal.NoisyAdjustment`](../Econometrics/Causal/NoisyAdjustment.lean) | Identification and the influence function with noisy responses |
| [`Econometrics.Causal.NoisyDesign`](../Econometrics/Causal/NoisyDesign.lean) | A noisy finite adjustment experiment |
| [`Econometrics.Causal.ObservedConditional`](../Econometrics/Causal/ObservedConditional.lean) | Observed-law versions of conditional means |
| [`Econometrics.Causal.PeerEffects`](../Econometrics/Causal/PeerEffects.lean) | Peer effects from a population reduced mean operator |
| [`Econometrics.Causal.PotentialOutcomes`](../Econometrics/Causal/PotentialOutcomes.lean) | Profile-indexed potential outcomes |
| [`Econometrics.Causal.PrincipalStrata`](../Econometrics/Causal/PrincipalStrata.lean) | Principal strata for outcomes observed after selection |
| [`Econometrics.Causal.ProxyBridge`](../Econometrics/Causal/ProxyBridge.lean) | Identification by a finite proxy bridge |
| [`Econometrics.Causal.RandomizedMarginals`](../Econometrics/Causal/RandomizedMarginals.lean) | Recovering a marginal law in a randomized treatment arm |
| [`Econometrics.Causal.RegressionDiscontinuity`](../Econometrics/Causal/RegressionDiscontinuity.lean) | Population sharp regression discontinuity |
| [`Econometrics.Causal.StaggeredDiD`](../Econometrics/Causal/StaggeredDiD.lean) | Staggered-adoption cohort-time effects |
| [`Econometrics.Causal.StaggeredDiDAggregation`](../Econometrics/Causal/StaggeredDiDAggregation.lean) | Observable event-time aggregation |
| [`Econometrics.Causal.SyntheticControl`](../Econometrics/Causal/SyntheticControl.lean) | Synthetic controls in a finite factor model |
| [`Econometrics.Causal.ThresholdSwitch`](../Econometrics/Causal/ThresholdSwitch.lean) | Local regime switches on one running variable |
| [`Econometrics.Causal.TrialTransport`](../Econometrics/Causal/TrialTransport.lean) | Trial transport and counterfactual distributions |
| [`Econometrics.Causal.TripleDifference`](../Econometrics/Causal/TripleDifference.lean) | Triple differences with a potentially affected reference group |
| [`Econometrics.Causal.WeakOverlap`](../Econometrics/Causal/WeakOverlap.lean) | Integrability of weighted outcomes with weak overlap |

## Econometrics · Causal · Randomization

| Import | Topic |
|---|---|
| [`Econometrics.Causal.Randomization.Basic`](../Econometrics/Causal/Randomization/Basic.lean) | Finite-population exposure means |
| [`Econometrics.Causal.Randomization.CompleteDesign`](../Econometrics/Causal/Randomization/CompleteDesign.lean) | Completely randomized designs |
| [`Econometrics.Causal.Randomization.DifferenceInMeans`](../Econometrics/Causal/Randomization/DifferenceInMeans.lean) | Difference in means under complete randomization |
| [`Econometrics.Causal.Randomization.ExposureContrastVariance`](../Econometrics/Causal/Randomization/ExposureContrastVariance.lean) | Design variance of a signed exposure contrast |
| [`Econometrics.Causal.Randomization.ExposureVariance`](../Econometrics/Causal/Randomization/ExposureVariance.lean) | Design variance of a signed Horvitz–Thompson exposure sum |
| [`Econometrics.Causal.Randomization.HorvitzThompson`](../Econometrics/Causal/Randomization/HorvitzThompson.lean) | Design-unbiased estimation of exposure means |
| [`Econometrics.Causal.Randomization.SaturationDesign`](../Econometrics/Causal/Randomization/SaturationDesign.lean) | Two-stage randomized saturation designs |
| [`Econometrics.Causal.Randomization.SaturationSpillover`](../Econometrics/Causal/Randomization/SaturationSpillover.lean) | Untreated spillovers under randomized saturation |
| [`Econometrics.Causal.Randomization.SharpNull`](../Econometrics/Causal/Randomization/SharpNull.lean) | Inference for a sharp constant assignment effect |

## Econometrics · Estimation

| Import | Topic |
|---|---|
| [`Econometrics.Estimation.AdjustmentBias`](../Econometrics/Estimation/AdjustmentBias.lean) | Population bias on a fresh observation |
| [`Econometrics.Estimation.ApproximateRoot`](../Econometrics/Estimation/ApproximateRoot.lean) | Approximate estimators and inversion of estimating equations |
| [`Econometrics.Estimation.BinaryLogit`](../Econometrics/Estimation/BinaryLogit.lean) | Binary logit with finite covariate support |
| [`Econometrics.Estimation.CrossFitRates`](../Econometrics/Estimation/CrossFitRates.lean) | Augmented treatment-score product rates |
| [`Econometrics.Estimation.CrossFittedATE`](../Econometrics/Estimation/CrossFittedATE.lean) | Cross-fitted augmented treatment scores |
| [`Econometrics.Estimation.Extremum`](../Econometrics/Estimation/Extremum.lean) | Consistency of approximate extremum estimators |
| [`Econometrics.Estimation.FiniteCrossFittedPLR`](../Econometrics/Estimation/FiniteCrossFittedPLR.lean) | A finite cross-fitted partially linear example |
| [`Econometrics.Estimation.FiniteFoldLearners`](../Econometrics/Estimation/FiniteFoldLearners.lean) | Two complementary training folds and witness-based nuisance estimation |
| [`Econometrics.Estimation.FiniteMaximum`](../Econometrics/Estimation/FiniteMaximum.lean) | Directional derivative of a finite value function |
| [`Econometrics.Estimation.FrischWaughLovell`](../Econometrics/Estimation/FrischWaughLovell.lean) | Block Frisch–Waugh–Lovell theorem |
| [`Econometrics.Estimation.GMM`](../Econometrics/Estimation/GMM.lean) | Local GMM expansion and distributional transfer |
| [`Econometrics.Estimation.GMMEfficiency`](../Econometrics/Estimation/GMMEfficiency.lean) | GMM covariance and efficient weighting |
| [`Econometrics.Estimation.GMMInterval`](../Econometrics/Estimation/GMMInterval.lean) | Feasible normal intervals for linear GMM coordinates |
| [`Econometrics.Estimation.GMMWeights`](../Econometrics/Estimation/GMMWeights.lean) | Measurability and feasibility of two-step GMM weights |
| [`Econometrics.Estimation.KernelDensity`](../Econometrics/Estimation/KernelDensity.lean) | Pointwise box-kernel density estimation |
| [`Econometrics.Estimation.LinearGMM`](../Econometrics/Estimation/LinearGMM.lean) | Linear GMM with random weights |
| [`Econometrics.Estimation.LinearGMMCriterion`](../Econometrics/Estimation/LinearGMMCriterion.lean) | Unique minimization of the linear GMM criterion |
| [`Econometrics.Estimation.LinearIV`](../Econometrics/Estimation/LinearIV.lean) | Two-stage least squares |
| [`Econometrics.Estimation.LocalLinear`](../Econometrics/Estimation/LocalLinear.lean) | Local linear estimation on a fixed design |
| [`Econometrics.Estimation.ManyShock`](../Econometrics/Estimation/ManyShock.lean) | Many-shock dispersion and probability limits |
| [`Econometrics.Estimation.MeasurementError`](../Econometrics/Estimation/MeasurementError.lean) | Population slopes with measurement error |
| [`Econometrics.Estimation.MinimizerSet`](../Econometrics/Estimation/MinimizerSet.lean) | Distance consistency under separation |
| [`Econometrics.Estimation.Misspecified`](../Econometrics/Estimation/Misspecified.lean) | Score inference under misspecification |
| [`Econometrics.Estimation.NoisyClusters`](../Econometrics/Estimation/NoisyClusters.lean) | Noisy adjustment by independent cluster |
| [`Econometrics.Estimation.NoisyLearners`](../Econometrics/Estimation/NoisyLearners.lean) | Noisy adjustment with two estimated binary risk curves |
| [`Econometrics.Estimation.OptimalSet`](../Econometrics/Estimation/OptimalSet.lean) | All optimal alternatives in a finite comparison |
| [`Econometrics.Estimation.PanelConsistency`](../Econometrics/Estimation/PanelConsistency.lean) | Consistency of the balanced-panel within estimator |
| [`Econometrics.Estimation.PanelWithin`](../Econometrics/Estimation/PanelWithin.lean) | The balanced-panel within transformation |
| [`Econometrics.Estimation.PartiallyLinear`](../Econometrics/Estimation/PartiallyLinear.lean) | Population partialling-out scores |
| [`Econometrics.Estimation.PartiallyLinearRates`](../Econometrics/Estimation/PartiallyLinearRates.lean) | Score-specific product rates for fixed folds |
| [`Econometrics.Estimation.Profile`](../Econometrics/Estimation/Profile.lean) | Comparing approximate profile minimizers |
| [`Econometrics.Estimation.ProfileEstimation`](../Econometrics/Estimation/ProfileEstimation.lean) | Profile estimation |
| [`Econometrics.Estimation.QuadraticProfile`](../Econometrics/Estimation/QuadraticProfile.lean) | Dual representation of a weighted GMM criterion |
| [`Econometrics.Estimation.QuasiLikelihood`](../Econometrics/Estimation/QuasiLikelihood.lean) | Gaussian location quasi-likelihood |
| [`Econometrics.Estimation.ScalarIVExample`](../Econometrics/Estimation/ScalarIVExample.lean) | An i.i.d. scalar IV model |
| [`Econometrics.Estimation.ShiftShareIV`](../Econometrics/Estimation/ShiftShareIV.lean) | Weighted shift-share IV and its shock regression |
| [`Econometrics.Estimation.TwoStep`](../Econometrics/Estimation/TwoStep.lean) | Two-step estimating equations |
| [`Econometrics.Estimation.TwoStepCoverage`](../Econometrics/Estimation/TwoStepCoverage.lean) | Pointwise coverage of feasible two-step GMM from an i.i.d. law |
| [`Econometrics.Estimation.TwoStepEfficiency`](../Econometrics/Estimation/TwoStepEfficiency.lean) | A two-instrument heteroskedastic model |
| [`Econometrics.Estimation.TwoStepFeasible`](../Econometrics/Estimation/TwoStepFeasible.lean) | Estimated weights and the feasible GMM variance |
| [`Econometrics.Estimation.TwoStepFit`](../Econometrics/Estimation/TwoStepFit.lean) | Observable linear fits and consistency in the two-instrument experiment |
| [`Econometrics.Estimation.TwoStepLimits`](../Econometrics/Estimation/TwoStepLimits.lean) | Structural-score limits for the two-instrument design |
| [`Econometrics.Estimation.TwoStepObservable`](../Econometrics/Estimation/TwoStepObservable.lean) | Feasible two-step GMM as a function of observed data |
| [`Econometrics.Estimation.TwoStepSample`](../Econometrics/Estimation/TwoStepSample.lean) | An endogenous-regressor IV model with heteroskedastic disturbances |
| [`Econometrics.Estimation.TwoStepSampleCLT`](../Econometrics/Estimation/TwoStepSampleCLT.lean) | Joint score CLT for the overidentified IV model |
| [`Econometrics.Estimation.TwoStepWeightsSample`](../Econometrics/Estimation/TwoStepWeightsSample.lean) | Observable residual covariance for the two-instrument experiment |

## Econometrics · Identification

| Import | Topic |
|---|---|
| [`Econometrics.Identification.Composition`](../Econometrics/Identification/Composition.lean) | Transfer between observational models with a common target type |
| [`Econometrics.Identification.ConditionalMoments`](../Econometrics/Identification/ConditionalMoments.lean) | Finite conditional moments |
| [`Econometrics.Identification.Couplings`](../Econometrics/Identification/Couplings.lean) | Identification with fixed marginal laws and unrestricted dependence |
| [`Econometrics.Identification.IdentifiedSet`](../Econometrics/Identification/IdentifiedSet.lean) | Identified sets |
| [`Econometrics.Identification.JointResponse`](../Econometrics/Identification/JointResponse.lean) | Joint identification of ATE and never-taker successes |
| [`Econometrics.Identification.LinearMoments`](../Econometrics/Identification/LinearMoments.lean) | Linear moment identification |
| [`Econometrics.Identification.ResponseTransport`](../Econometrics/Identification/ResponseTransport.lean) | Binary IV transport with one unobserved share |
| [`Econometrics.Identification.SharpBounds`](../Econometrics/Identification/SharpBounds.lean) | Attainment and approximation for scalar identified sets |
| [`Econometrics.Identification.ShockAssignment`](../Econometrics/Identification/ShockAssignment.lean) | Common conditional shock means and population orthogonality |
| [`Econometrics.Identification.TwoSampleMoments`](../Econometrics/Identification/TwoSampleMoments.lean) | Identification from two samples |

## Econometrics · Inference

| Import | Topic |
|---|---|
| [`Econometrics.Inference.AdaptiveTwoArm`](../Econometrics/Inference/AdaptiveTwoArm.lean) | Adaptive two-arm inverse-propensity scores |
| [`Econometrics.Inference.AndersonRubin`](../Econometrics/Inference/AndersonRubin.lean) | Exact confidence sets by Anderson–Rubin inversion |
| [`Econometrics.Inference.AndersonRubinGeometry`](../Econometrics/Inference/AndersonRubinGeometry.lean) | Fixed-design geometry for the Anderson–Rubin statistic |
| [`Econometrics.Inference.AndersonRubinLaw`](../Econometrics/Inference/AndersonRubinLaw.lean) | The Gaussian null law of the Anderson–Rubin statistic |
| [`Econometrics.Inference.BayesUpdate`](../Econometrics/Inference/BayesUpdate.lean) | Bayesian updating from a dominated experiment |
| [`Econometrics.Inference.BinaryLogit`](../Econometrics/Inference/BinaryLogit.lean) | Exact fitted likelihood and inference in the two-group logit experiment |
| [`Econometrics.Inference.BinaryReceipt`](../Econometrics/Inference/BinaryReceipt.lean) | Binary receipt and a Gaussian paired outcome |
| [`Econometrics.Inference.CanonicalGradient`](../Econometrics/Inference/CanonicalGradient.lean) | Canonical gradients on a closed tangent span |
| [`Econometrics.Inference.CrossFittedScore`](../Econometrics/Inference/CrossFittedScore.lean) | Inference after cross-fitted score replacement |
| [`Econometrics.Inference.EfficientScore`](../Econometrics/Inference/EfficientScore.lean) | Efficient scores and nuisance projection |
| [`Econometrics.Inference.ExactScoreRecovery`](../Econometrics/Inference/ExactScoreRecovery.lean) | Feasible inference when learned scores recover their oracle scores |
| [`Econometrics.Inference.FiniteLogit`](../Econometrics/Inference/FiniteLogit.lean) | Finite-support logit information and fitted coefficient limits |
| [`Econometrics.Inference.FiniteMisspecifiedBayes`](../Econometrics/Inference/FiniteMisspecifiedBayes.lean) | Finite misspecified posterior concentration |
| [`Econometrics.Inference.FoldProduct`](../Econometrics/Inference/FoldProduct.lean) | Cross-fitted replacement from conditional risk and product rates |
| [`Econometrics.Inference.GMMOveridentification`](../Econometrics/Inference/GMMOveridentification.lean) | GMMOveridentification |
| [`Econometrics.Inference.GaussianTiltMean`](../Econometrics/Inference/GaussianTiltMean.lean) | Mean under a Gaussian likelihood tilt |
| [`Econometrics.Inference.GeneratedMean`](../Econometrics/Inference/GeneratedMean.lean) | A generated-mean example |
| [`Econometrics.Inference.HiddenParameter`](../Econometrics/Inference/HiddenParameter.lean) | A finite structural parameter indexing a hidden Markov model |
| [`Econometrics.Inference.InnovationLikelihood`](../Econometrics/Inference/InnovationLikelihood.lean) | Likelihood of two serial Gaussian measurements |
| [`Econometrics.Inference.JumpRatio`](../Econometrics/Inference/JumpRatio.lean) | Inference from an outcome jump and a receipt jump |
| [`Econometrics.Inference.KinkBootstrap`](../Econometrics/Inference/KinkBootstrap.lean) | Parametric resampling at the absolute-value kink |
| [`Econometrics.Inference.LinearIV`](../Econometrics/Inference/LinearIV.lean) | Inference for regular 2SLS contrasts |
| [`Econometrics.Inference.LocalPosterior`](../Econometrics/Inference/LocalPosterior.lean) | Local posterior shape from unnormalized approximations |
| [`Econometrics.Inference.LogitEfficientScore`](../Econometrics/Inference/LogitEfficientScore.lean) | Efficient slope score in the symmetric two-group logit experiment |
| [`Econometrics.Inference.LogitLikelihoodRatio`](../Econometrics/Inference/LogitLikelihoodRatio.lean) | The likelihood ratio for a zero slope in the two-group logit experiment |
| [`Econometrics.Inference.MeasurableLearners`](../Econometrics/Inference/MeasurableLearners.lean) | Feasible inference on an independent evaluation sample |
| [`Econometrics.Inference.ModelCalibration`](../Econometrics/Inference/ModelCalibration.lean) | Calibration with an estimated quantile |
| [`Econometrics.Inference.ModelComparison`](../Econometrics/Inference/ModelComparison.lean) | Studentized comparisons for a fixed model set |
| [`Econometrics.Inference.ModelConfidenceSet`](../Econometrics/Inference/ModelConfidenceSet.lean) | From subset-wise studentization to model confidence sets |
| [`Econometrics.Inference.NoisyEfficiency`](../Econometrics/Inference/NoisyEfficiency.lean) | A variance bound and attainment along an observed likelihood path |
| [`Econometrics.Inference.NoisyLikelihood`](../Econometrics/Inference/NoisyLikelihood.lean) | Local likelihood for noisy adjustment |
| [`Econometrics.Inference.NoisyTilt`](../Econometrics/Inference/NoisyTilt.lean) | Exponential tilt through the noisy experiment |
| [`Econometrics.Inference.Overidentification`](../Econometrics/Inference/Overidentification.lean) | Overidentification |
| [`Econometrics.Inference.PosteriorContraction`](../Econometrics/Inference/PosteriorContraction.lean) | Testing and prior mass for a posterior bound |
| [`Econometrics.Inference.QuasiLikelihood`](../Econometrics/Inference/QuasiLikelihood.lean) | Inference for misspecified Gaussian location |
| [`Econometrics.Inference.QuasiPosterior`](../Econometrics/Inference/QuasiPosterior.lean) | Normalized exponential weights |
| [`Econometrics.Inference.ReceiptRatio`](../Econometrics/Inference/ReceiptRatio.lean) | Ratio intervals with binary take-up |
| [`Econometrics.Inference.RegularGradient`](../Econometrics/Inference/RegularGradient.lean) | Local shift restrictions for an influence representation |
| [`Econometrics.Inference.RegularVariance`](../Econometrics/Inference/RegularVariance.lean) | A regular-estimator bound on a Gaussian path |
| [`Econometrics.Inference.ReversalPolicy`](../Econometrics/Inference/ReversalPolicy.lean) | Reversal assignment with two possible propensities |

## Econometrics · Inference · PartialIdentification

| Import | Topic |
|---|---|
| [`Econometrics.Inference.PartialIdentification.Calibration`](../Econometrics/Inference/PartialIdentification/Calibration.lean) | Calibration |
| [`Econometrics.Inference.PartialIdentification.Experiments`](../Econometrics/Inference/PartialIdentification/Experiments.lean) | Sampling assumptions for interval inference |
| [`Econometrics.Inference.PartialIdentification.Interval`](../Econometrics/Inference/PartialIdentification/Interval.lean) | The Imbens–Manski interval with a signed sample width |
| [`Econometrics.Inference.PartialIdentification.Uniform`](../Econometrics/Inference/PartialIdentification/Uniform.lean) | Uniform inference for interval bounds |
| [`Econometrics.Inference.PartialIdentification.Width`](../Econometrics/Inference/PartialIdentification/Width.lean) | Width |

## Econometrics · Statistics · Prediction

| Import | Topic |
|---|---|
| [`Econometrics.Statistics.Prediction.ExchangeableRanks`](../Econometrics/Statistics/Prediction/ExchangeableRanks.lean) | Exchangeable ranks with conservative ties |
| [`Econometrics.Statistics.Prediction.SplitConformal`](../Econometrics/Statistics/Prediction/SplitConformal.lean) | Split-conformal prediction under independent training |

## Econometrics · Statistics · Sampling

| Import | Topic |
|---|---|
| [`Econometrics.Statistics.Sampling.Bartlett`](../Econometrics/Statistics/Sampling/Bartlett.lean) | Bartlett long-run covariance and zero-padded windows |
| [`Econometrics.Statistics.Sampling.BartlettCovariance`](../Econometrics/Statistics/Sampling/BartlettCovariance.lean) | Bartlett covariance from scalar score projections |
| [`Econometrics.Statistics.Sampling.BartlettMovingAverage`](../Econometrics/Statistics/Sampling/BartlettMovingAverage.lean) | Bartlett long-run variance for an equally weighted MA(1) |
| [`Econometrics.Statistics.Sampling.ClusterVariance`](../Econometrics/Statistics/Sampling/ClusterVariance.lean) | Cluster sums with negligible maximal size |
| [`Econometrics.Statistics.Sampling.Coboundary`](../Econometrics/Statistics/Sampling/Coboundary.lean) | Terminal limits under a coboundary approximation |
| [`Econometrics.Statistics.Sampling.Contiguity`](../Econometrics/Statistics/Sampling/Contiguity.lean) | Contiguity from preservation of likelihood mass |
| [`Econometrics.Statistics.Sampling.CovarianceDecay`](../Econometrics/Statistics/Sampling/CovarianceDecay.lean) | Weak laws from covariance row bounds |
| [`Econometrics.Statistics.Sampling.CovarianceRange`](../Econometrics/Statistics/Sampling/CovarianceRange.lean) | Sample averages with finite covariance range |
| [`Econometrics.Statistics.Sampling.DeltaMethod`](../Econometrics/Statistics/Sampling/DeltaMethod.lean) | First-order delta method for measurable statistics |
| [`Econometrics.Statistics.Sampling.DiscreteSurvival`](../Econometrics/Statistics/Sampling/DiscreteSurvival.lean) | Product-limit survival with discrete right censoring |
| [`Econometrics.Statistics.Sampling.ExperimentLimits`](../Econometrics/Statistics/Sampling/ExperimentLimits.lean) | Distributional limits with row-specific experiments |
| [`Econometrics.Statistics.Sampling.ExponentLimit`](../Econometrics/Statistics/Sampling/ExponentLimit.lean) | Characteristic exponents of normalized independent sums |
| [`Econometrics.Statistics.Sampling.FDistribution`](../Econometrics/Statistics/Sampling/FDistribution.lean) | Exact calibration of the finite-dimensional central F law |
| [`Econometrics.Statistics.Sampling.FDistributionDefs`](../Econometrics/Statistics/Sampling/FDistributionDefs.lean) | Central chi-square and F distributions |
| [`Econometrics.Statistics.Sampling.FiniteFilterMean`](../Econometrics/Statistics/Sampling/FiniteFilterMean.lean) | Terminal limits for a finite moving average |
| [`Econometrics.Statistics.Sampling.FiniteLinearFilter`](../Econometrics/Statistics/Sampling/FiniteLinearFilter.lean) | Finite linear filters |
| [`Econometrics.Statistics.Sampling.FiniteSufficiency`](../Econometrics/Statistics/Sampling/FiniteSufficiency.lean) | Rao–Blackwell and Lehmann–Scheffé for finite experiments |
| [`Econometrics.Statistics.Sampling.GaussianProjection`](../Econometrics/Statistics/Sampling/GaussianProjection.lean) | Gaussian Projection |
| [`Econometrics.Statistics.Sampling.HeldOutScores`](../Econometrics/Statistics/Sampling/HeldOutScores.lean) | Score replacement on a held-out fold |
| [`Econometrics.Statistics.Sampling.HeldOutTransport`](../Econometrics/Statistics/Sampling/HeldOutTransport.lean) | Held-out scores on a common sample space |
| [`Econometrics.Statistics.Sampling.HiddenMarkov`](../Econometrics/Statistics/Sampling/HiddenMarkov.lean) | Hidden Markov |
| [`Econometrics.Statistics.Sampling.IndependentClusters`](../Econometrics/Statistics/Sampling/IndependentClusters.lean) | Independent clusters of unequal sizes |
| [`Econometrics.Statistics.Sampling.IndependentFourthMoments`](../Econometrics/Statistics/Sampling/IndependentFourthMoments.lean) | Moment bounds for sums of independent centered random variables |
| [`Econometrics.Statistics.Sampling.InverseProbability`](../Econometrics/Statistics/Sampling/InverseProbability.lean) | Inverse inclusion probabilities |
| [`Econometrics.Statistics.Sampling.Kalman`](../Econometrics/Statistics/Sampling/Kalman.lean) | Kalman |
| [`Econometrics.Statistics.Sampling.LikelihoodGaussian`](../Econometrics/Statistics/Sampling/LikelihoodGaussian.lean) | Joint Gaussian limit of the likelihood central sequence |
| [`Econometrics.Statistics.Sampling.LikelihoodScore`](../Econometrics/Statistics/Sampling/LikelihoodScore.lean) | The likelihood central sequence and its one-dimensional projections |
| [`Econometrics.Statistics.Sampling.LikelihoodTransfer`](../Econometrics/Statistics/Sampling/LikelihoodTransfer.lean) | Transfer of a statistic under likelihood weighting |
| [`Econometrics.Statistics.Sampling.LinearFilterSpectrum`](../Econometrics/Statistics/Sampling/LinearFilterSpectrum.lean) | The spectrum of a finite linear filter |
| [`Econometrics.Statistics.Sampling.LocalLikelihood`](../Econometrics/Statistics/Sampling/LocalLikelihood.lean) | Local likelihood ratios along fixed directions |
| [`Econometrics.Statistics.Sampling.LocalProjection`](../Econometrics/Statistics/Sampling/LocalProjection.lean) | Residualized population local projections |
| [`Econometrics.Statistics.Sampling.MAOne`](../Econometrics/Statistics/Sampling/MAOne.lean) | A moving average with unequal coefficients |
| [`Econometrics.Statistics.Sampling.MAOneLag`](../Econometrics/Statistics/Sampling/MAOneLag.lean) | Sample centering at a fixed lag |
| [`Econometrics.Statistics.Sampling.MAOneRaw`](../Econometrics/Statistics/Sampling/MAOneRaw.lean) | Moment laws for an MA(1) |
| [`Econometrics.Statistics.Sampling.MartingaleArray`](../Econometrics/Statistics/Sampling/MartingaleArray.lean) | Predictable quadratic variation for martingale-difference arrays |
| [`Econometrics.Statistics.Sampling.MovingAverage`](../Econometrics/Statistics/Sampling/MovingAverage.lean) | A first-order moving-average score |
| [`Econometrics.Statistics.Sampling.MovingAverageVariance`](../Econometrics/Statistics/Sampling/MovingAverageVariance.lean) | Observable long-run variance for a moving-average score |
| [`Econometrics.Statistics.Sampling.Network`](../Econometrics/Statistics/Sampling/Network.lean) | Exchangeable dyads and sampled motifs |
| [`Econometrics.Statistics.Sampling.PowerTails`](../Econometrics/Statistics/Sampling/PowerTails.lean) | Power Tails |
| [`Econometrics.Statistics.Sampling.ProbabilityLimits`](../Econometrics/Statistics/Sampling/ProbabilityLimits.lean) | Convergence in probability to deterministic limits |
| [`Econometrics.Statistics.Sampling.ProductExperiment`](../Econometrics/Statistics/Sampling/ProductExperiment.lean) | Observed experiments and finite product likelihoods |
| [`Econometrics.Statistics.Sampling.QuadraticMean`](../Econometrics/Statistics/Sampling/QuadraticMean.lean) | Quadratic-mean differentiability for dominated experiments |
| [`Econometrics.Statistics.Sampling.SkewLimit`](../Econometrics/Statistics/Sampling/SkewLimit.lean) | Skew characteristic exponents and centering |
| [`Econometrics.Statistics.Sampling.StableAR1`](../Econometrics/Statistics/Sampling/StableAR1.lean) | Stable scalar autoregression |
| [`Econometrics.Statistics.Sampling.StableEstimator`](../Econometrics/Statistics/Sampling/StableEstimator.lean) | Shrinking central intervals under nonstandard normalizations |
| [`Econometrics.Statistics.Sampling.StochasticOrder`](../Econometrics/Statistics/Sampling/StochasticOrder.lean) | Boundedness in probability |
| [`Econometrics.Statistics.Sampling.SurveyTotal`](../Econometrics/Statistics/Sampling/SurveyTotal.lean) | Survey totals under unequal-probability subset sampling |
| [`Econometrics.Statistics.Sampling.SymmetricPower`](../Econometrics/Statistics/Sampling/SymmetricPower.lean) | A symmetric power expansion at the origin |
| [`Econometrics.Statistics.Sampling.TrainingCells`](../Econometrics/Statistics/Sampling/TrainingCells.lean) | Observing training cells under i.i.d. sampling |
| [`Econometrics.Statistics.Sampling.TwoWayVariance`](../Econometrics/Statistics/Sampling/TwoWayVariance.lean) | Crossed clusters |
| [`Econometrics.Statistics.Sampling.UStatistics`](../Econometrics/Statistics/Sampling/UStatistics.lean) | Fixed-order U-statistics over injective ordered tuples |
| [`Econometrics.Statistics.Sampling.VaryingOrder`](../Econometrics/Statistics/Sampling/VaryingOrder.lean) | Stochastic order for a sequence of experiments |
| [`Econometrics.Statistics.Sampling.VectorAutoregression`](../Econometrics/Statistics/Sampling/VectorAutoregression.lean) | Finite-horizon vector autoregression |

## Econometrics · Statistics · Testing

| Import | Topic |
|---|---|
| [`Econometrics.Statistics.Testing.AsymptoticCoverage`](../Econometrics/Statistics/Testing/AsymptoticCoverage.lean) | Coverage from a distributional limit |
| [`Econometrics.Statistics.Testing.BernoulliMixture`](../Econometrics/Statistics/Testing/BernoulliMixture.lean) | Finite Bernoulli likelihood-ratio mixtures |
| [`Econometrics.Statistics.Testing.BoundedMartingale`](../Econometrics/Statistics/Testing/BoundedMartingale.lean) | Bounded martingale differences and feasible inference |
| [`Econometrics.Statistics.Testing.Elimination`](../Econometrics/Statistics/Testing/Elimination.lean) | Sequential elimination on a finite family |
| [`Econometrics.Statistics.Testing.EliminationCoverage`](../Econometrics/Statistics/Testing/EliminationCoverage.lean) | Simultaneous protection of the optimal set |
| [`Econometrics.Statistics.Testing.EliminationPValue`](../Econometrics/Statistics/Testing/EliminationPValue.lean) | MCS p-values |
| [`Econometrics.Statistics.Testing.Family`](../Econometrics/Statistics/Testing/Family.lean) | Finite families of tests and projection |
| [`Econometrics.Statistics.Testing.FeasibleMovingAverage`](../Econometrics/Statistics/Testing/FeasibleMovingAverage.lean) | A feasible confidence interval for a moving-average mean |
| [`Econometrics.Statistics.Testing.FiniteRandomization`](../Econometrics/Statistics/Testing/FiniteRandomization.lean) | Finite randomization p-values |
| [`Econometrics.Statistics.Testing.Inversion`](../Econometrics/Statistics/Testing/Inversion.lean) | Confidence sets by test inversion |
| [`Econometrics.Statistics.Testing.LikelihoodRatio`](../Econometrics/Statistics/Testing/LikelihoodRatio.lean) | Optimized local likelihood ratios |
| [`Econometrics.Statistics.Testing.MAOneInterval`](../Econometrics/Statistics/Testing/MAOneInterval.lean) | Feasible intervals for the mean of a first-order moving average |
| [`Econometrics.Statistics.Testing.MartingaleMoments`](../Econometrics/Statistics/Testing/MartingaleMoments.lean) | Feasible terminal inference under a uniform fourth-moment bound |
| [`Econometrics.Statistics.Testing.Maximum`](../Econometrics/Statistics/Testing/Maximum.lean) | Exact calibration of a finite maximum |
| [`Econometrics.Statistics.Testing.MovingAverageInference`](../Econometrics/Statistics/Testing/MovingAverageInference.lean) | Confidence intervals for the mean of a dependent score |
| [`Econometrics.Statistics.Testing.NormalInterval`](../Econometrics/Statistics/Testing/NormalInterval.lean) | Feasible normal contrast intervals |
| [`Econometrics.Statistics.Testing.PredictiveAccuracy`](../Econometrics/Statistics/Testing/PredictiveAccuracy.lean) | Equal predictive accuracy under serial dependence |
| [`Econometrics.Statistics.Testing.SequentialInversion`](../Econometrics/Statistics/Testing/SequentialInversion.lean) | Anytime-valid inversion of nonnegative supermartingales |
| [`Econometrics.Statistics.Testing.UniformCoverage`](../Econometrics/Statistics/Testing/UniformCoverage.lean) | Uniform lower coverage |

## Examples

| Import | Topic |
|---|---|
| [`EconometricsExamples.AdaptiveBernoulliExperiment`](../EconometricsExamples/AdaptiveBernoulliExperiment.lean) | A realized adaptive two-arm experiment |
| [`EconometricsExamples.AdaptiveTwoArm`](../EconometricsExamples/AdaptiveTwoArm.lean) | A two-arm policy that reacts to the previous assignment |
| [`EconometricsExamples.Adjustment`](../EconometricsExamples/Adjustment.lean) | Finite adjustment with and without overlap |
| [`EconometricsExamples.AndersonRubin`](../EconometricsExamples/AndersonRubin.lean) | Exact Anderson–Rubin coverage in a small fixed design |
| [`EconometricsExamples.ApproximateDistance`](../EconometricsExamples/ApproximateDistance.lean) | Minimum distance for a fold of the population mean |
| [`EconometricsExamples.ApproximateSinh`](../EconometricsExamples/ApproximateSinh.lean) | A nonlinear approximate estimating equation under a fair-sign sample law |
| [`EconometricsExamples.Attrition`](../EconometricsExamples/Attrition.lean) | Attrition |
| [`EconometricsExamples.BartlettPredictiveAccuracy`](../EconometricsExamples/BartlettPredictiveAccuracy.lean) | Forecast comparison with serially correlated losses |
| [`EconometricsExamples.BernoulliMixture`](../EconometricsExamples/BernoulliMixture.lean) | A two-component mixture along two successes |
| [`EconometricsExamples.BinaryIVBounds`](../EconometricsExamples/BinaryIVBounds.lean) | A sharp nontrivial binary-IV interval |
| [`EconometricsExamples.BinaryLATE`](../EconometricsExamples/BinaryLATE.lean) | Random encouragement with noncompliance |
| [`EconometricsExamples.BinaryLogit`](../EconometricsExamples/BinaryLogit.lean) | Binary Logit |
| [`EconometricsExamples.BoundedMartingale`](../EconometricsExamples/BoundedMartingale.lean) | Zero-variance boundary and checks for the reversal policy |
| [`EconometricsExamples.CausalDesigns`](../EconometricsExamples/CausalDesigns.lean) | Three designs using profile-indexed potential outcomes |
| [`EconometricsExamples.ChangingExperiments`](../EconometricsExamples/ChangingExperiments.lean) | A boundary transformation on increasing samples |
| [`EconometricsExamples.CompleteRandomization`](../EconometricsExamples/CompleteRandomization.lean) | Completely randomized trials |
| [`EconometricsExamples.Compliers`](../EconometricsExamples/Compliers.lean) | Noncompliance with the same data and different individual gains |
| [`EconometricsExamples.ConditionalMoments`](../EconometricsExamples/ConditionalMoments.lean) | Conditional averaging and bridge identification |
| [`EconometricsExamples.ContinuousATE`](../EconometricsExamples/ContinuousATE.lean) | Standardization and weighting in the continuous design |
| [`EconometricsExamples.ContinuousAdjustment`](../EconometricsExamples/ContinuousAdjustment.lean) | Conditional treatment probability in the continuous design |
| [`EconometricsExamples.ContinuousAdjustmentFailure`](../EconometricsExamples/ContinuousAdjustmentFailure.lean) | Failure of positivity with a continuous covariate |
| [`EconometricsExamples.ContinuousAdjustmentLaw`](../EconometricsExamples/ContinuousAdjustmentLaw.lean) | Selection on a continuous covariate in a product of two uniform laws |
| [`EconometricsExamples.CovarianceRange`](../EconometricsExamples/CovarianceRange.lean) | The diagonal bound and a persistent common shock |
| [`EconometricsExamples.CrossFitted`](../EconometricsExamples/CrossFitted.lean) | Cross Fitted |
| [`EconometricsExamples.CrossFittedPLR`](../EconometricsExamples/CrossFittedPLR.lean) | Cross Fitted PLR |
| [`EconometricsExamples.DependentScores`](../EconometricsExamples/DependentScores.lean) | A mean interval for serially dependent scores |
| [`EconometricsExamples.DiscreteSurvival`](../EconometricsExamples/DiscreteSurvival.lean) | Discrete Survival |
| [`EconometricsExamples.DistributionalEffects`](../EconometricsExamples/DistributionalEffects.lean) | A population with the same two marginals and different winner shares |
| [`EconometricsExamples.DoublyRobust`](../EconometricsExamples/DoublyRobust.lean) | Weighting and augmentation with fallible nuisance functions |
| [`EconometricsExamples.ExchangeableRanks`](../EconometricsExamples/ExchangeableRanks.lean) | Four exchangeable scores |
| [`EconometricsExamples.ExposureVariance`](../EconometricsExamples/ExposureVariance.lean) | Signed exposure variance with and without joint exposure |
| [`EconometricsExamples.Extremum`](../EconometricsExamples/Extremum.lean) | Approximate extremum estimation on a two-point grid |
| [`EconometricsExamples.FeasibleMovingAverage`](../EconometricsExamples/FeasibleMovingAverage.lean) | Feasible coverage with innovation variance four |
| [`EconometricsExamples.Filtering`](../EconometricsExamples/Filtering.lean) | Filtering |
| [`EconometricsExamples.FiniteMeanBridge`](../EconometricsExamples/FiniteMeanBridge.lean) | Checking the observed-law standardization interface on finite response tables |
| [`EconometricsExamples.FinitePolicy`](../EconometricsExamples/FinitePolicy.lean) | Finite Policy |
| [`EconometricsExamples.FiniteSufficiency`](../EconometricsExamples/FiniteSufficiency.lean) | Finite Sufficiency |
| [`EconometricsExamples.FrischWaughLovell`](../EconometricsExamples/FrischWaughLovell.lean) | Partialling out an intercept |
| [`EconometricsExamples.GMM`](../EconometricsExamples/GMM.lean) | GMM |
| [`EconometricsExamples.HeldOutScores`](../EconometricsExamples/HeldOutScores.lean) | A held-out fold from one i.i.d. sequence |
| [`EconometricsExamples.IdentifiedSet`](../EconometricsExamples/IdentifiedSet.lean) | Identification with a deterministic treated outcome |
| [`EconometricsExamples.InterventionalMediation`](../EconometricsExamples/InterventionalMediation.lean) | Interventional Mediation |
| [`EconometricsExamples.LinearMoments`](../EconometricsExamples/LinearMoments.lean) | Identification in a rank-deficient linear moment model |
| [`EconometricsExamples.LinearTimeSeries`](../EconometricsExamples/LinearTimeSeries.lean) | Linear time-series examples |
| [`EconometricsExamples.LocalEstimation`](../EconometricsExamples/LocalEstimation.lean) | Consistency without a global uniform law |
| [`EconometricsExamples.LocalOverlap`](../EconometricsExamples/LocalOverlap.lean) | Standardizing on the supported part of a deterministic policy |
| [`EconometricsExamples.LogitEfficientScore`](../EconometricsExamples/LogitEfficientScore.lean) | Logit Efficient Score |
| [`EconometricsExamples.LogitLikelihoodRatio`](../EconometricsExamples/LogitLikelihoodRatio.lean) | Logit Likelihood Ratio |
| [`EconometricsExamples.LongitudinalPolicy`](../EconometricsExamples/LongitudinalPolicy.lean) | Longitudinal Policy |
| [`EconometricsExamples.MAOne`](../EconometricsExamples/MAOne.lean) | An unequal-weight moving average and the zero-sum boundary |
| [`EconometricsExamples.ManyShock`](../EconometricsExamples/ManyShock.lean) | A triangular shift-share design with unequal exposure |
| [`EconometricsExamples.MarginalIdentification`](../EconometricsExamples/MarginalIdentification.lean) | Missing support can destroy identification under randomization |
| [`EconometricsExamples.MartingaleArray`](../EconometricsExamples/MartingaleArray.lean) | A serially dependent martingale difference with predictable scale |
| [`EconometricsExamples.MatchedPairSensitivity`](../EconometricsExamples/MatchedPairSensitivity.lean) | Matched Pair Sensitivity |
| [`EconometricsExamples.MeasurementError`](../EconometricsExamples/MeasurementError.lean) | Measurement Error |
| [`EconometricsExamples.Network`](../EconometricsExamples/Network.lean) | Network |
| [`EconometricsExamples.Normalization`](../EconometricsExamples/Normalization.lean) | Rescaling on feasible and impossible fibers |
| [`EconometricsExamples.Overidentification`](../EconometricsExamples/Overidentification.lean) | Overidentification |
| [`EconometricsExamples.PanelConsistency`](../EconometricsExamples/PanelConsistency.lean) | Consistency with dependence within a two-date panel |
| [`EconometricsExamples.PanelWithin`](../EconometricsExamples/PanelWithin.lean) | A balanced panel with one unit and two dates |
| [`EconometricsExamples.PartiallyLinear`](../EconometricsExamples/PartiallyLinear.lean) | Partially Linear |
| [`EconometricsExamples.PeerEffects`](../EconometricsExamples/PeerEffects.lean) | Peer Effects |
| [`EconometricsExamples.ProductExperiment`](../EconometricsExamples/ProductExperiment.lean) | Product Experiment |
| [`EconometricsExamples.ProxyBridge`](../EconometricsExamples/ProxyBridge.lean) | A proxy bridge with binary latent confounding |
| [`EconometricsExamples.QuadraticMean`](../EconometricsExamples/QuadraticMean.lean) | Quadratic Mean |
| [`EconometricsExamples.QuasiLikelihood`](../EconometricsExamples/QuasiLikelihood.lean) | An explicit product-law client for misspecified Gaussian location |
| [`EconometricsExamples.RegressionDiscontinuity`](../EconometricsExamples/RegressionDiscontinuity.lean) | Regression Discontinuity |
| [`EconometricsExamples.RegularIV`](../EconometricsExamples/RegularIV.lean) | Regular IV confidence intervals |
| [`EconometricsExamples.ReversalDesign`](../EconometricsExamples/ReversalDesign.lean) | Realizing the reversal experiment with independent biased coins |
| [`EconometricsExamples.SaturationSpillover`](../EconometricsExamples/SaturationSpillover.lean) | Saturation Spillover |
| [`EconometricsExamples.SequentialInversion`](../EconometricsExamples/SequentialInversion.lean) | Retention up to the first rejected time |
| [`EconometricsExamples.SharpBounds`](../EconometricsExamples/SharpBounds.lean) | Sharpness regression tests and the cost of dropping a restriction |
| [`EconometricsExamples.SharpNull`](../EconometricsExamples/SharpNull.lean) | Sharp Null |
| [`EconometricsExamples.ShiftShareIV`](../EconometricsExamples/ShiftShareIV.lean) | Weighted shift-share IV and correlated shock assignment |
| [`EconometricsExamples.SplitConformal`](../EconometricsExamples/SplitConformal.lean) | Absolute residuals from a fitted intercept |
| [`EconometricsExamples.StaggeredDiD`](../EconometricsExamples/StaggeredDiD.lean) | Two adoption cohorts and a never-treated cohort |
| [`EconometricsExamples.StaggeredDiDAggregation`](../EconometricsExamples/StaggeredDiDAggregation.lean) | Event-time aggregation with a changing cohort set |
| [`EconometricsExamples.SurveyTotal`](../EconometricsExamples/SurveyTotal.lean) | A two-of-three unequal-probability survey |
| [`EconometricsExamples.SyntheticControl`](../EconometricsExamples/SyntheticControl.lean) | Synthetic Control |
| [`EconometricsExamples.TrialTransport`](../EconometricsExamples/TrialTransport.lean) | Trial Transport |
| [`EconometricsExamples.TwoSampleMoments`](../EconometricsExamples/TwoSampleMoments.lean) | Two Sample Moments |
| [`EconometricsExamples.TwoStep`](../EconometricsExamples/TwoStep.lean) | Two Step |
| [`EconometricsExamples.UStatistics`](../EconometricsExamples/UStatistics.lean) | The sample variance kernel for binary observations |
| [`EconometricsExamples.WeakOverlap`](../EconometricsExamples/WeakOverlap.lean) | A propensity that approaches zero |

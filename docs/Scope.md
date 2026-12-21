# Reading a result

Start with a theorem's type. A theorem that transfers an assumed limit to coverage can be used with several sampling designs. A theorem deriving that limit from a specific model has a different scope.

## Identification and causal designs

[Identified sets](../Econometrics/Identification/IdentifiedSet.lean) collect **attained** values over admissible models that reproduce the observation. A singleton establishes point identification. An empty set means that no admissible model produces the observation. [Linear contrasts](../Econometrics/Identification/LinearMoments.lean) require a feasible solution for the kernel criterion.

In the [binary trial](../Workflows/BinaryEncouragement.lean), the same observed cells yield the closed average treatment effect interval [1/2, 1] and an always-taker share of zero. [Response transport](../Econometrics/Identification/ResponseTransport.lean) studies a different restriction. It retains an unobserved share as a completion variable. Strict positivity can make the upper endpoint unattainable.

The [joint target](../Workflows/JointIdentification.lean) pairs the average treatment effect with the population share q of never-receivers who would have outcome one if treated. Without that extra restriction, the attainable pairs are (1/2 + q, q) for 0 ≤ q ≤ 1/2. Both marginal sets contain 1/2, but no single compatible law attains the pair (1/2, 1/2).

The causal modules keep assignment, treatment receipt, and outcome distinct. [Finite randomization](../Workflows/Randomization.lean) illustrates why knowing an average treatment effect need not determine every missing potential outcome. [Mean weighting](../Econometrics/Causal/MeanWeighting.lean) separates mean exchangeability, support, and integrability.

## Estimation and feasible inference

[Profile estimation](../Econometrics/Estimation/ProfileEstimation.lean) separates approximation, sampling, and optimization errors. [Two-step GMM](../Workflows/TwoStepGMM.lean) checks pointwise coverage for a specified instrument law. Its treatment of weak identification differs from [paired Gaussian inversion](../Econometrics/Inference/BinaryReceipt.lean), which assumes a constant effect, independent binary receipt, and unit Gaussian noise.

[Split-sample inference](../Econometrics/Inference/MeasurableLearners.lean) assumes a training and evaluation product law, conditional error rates, and oracle limit laws. It derives score replacement, fitted variance consistency, and coverage. The [concrete two-fold estimator](../Workflows/LearnedAdjustment.lean) uses separated probability values of 1/4 and 3/4. The [cluster example](../Workflows/ClusterWeighting.lean) has identical observations within each cluster and a known mean cluster size.

The [efficiency example](../Econometrics/Inference/NoisyEfficiency.lean) proves attainment along a particular likelihood path. Competing procedures must satisfy a joint limit and regular shifts along that path.

## Model comparison

[Model confidence sets](../Econometrics/Inference/ModelConfidenceSet.lean) aim to retain every minimizer of expected loss in a fixed finite family. Test size is needed at the optimal set. On strict supersets, the proof uses power and control of incorrect eliminations. The conclusions are pointwise. Where event measurability is absent, read the measure bounds as outer-measure statements.

[Sequential elimination](../Econometrics/Statistics/Testing/EliminationCoverage.lean) gives a finite-sample guarantee using one exceptional event protecting all relevant stages. A separate marginal bound at each fixed set alone does not establish that guarantee. The [policy example](../Workflows/PolicyChoice.lean) uses simultaneous bands. [Adjusted p-values](../Econometrics/Statistics/Testing/EliminationPValue.lean) describe membership for a fixed elimination order.

[Random critical values](../Econometrics/Inference/ModelCalibration.lean) require conditional distribution convergence and a strict quantile crossing. The [forecasting example](../Workflows/ForecastComparison.lean) separately checks a moving-average law with Bartlett studentization. It does not derive validity of a general block bootstrap.

## Further topics

The [module index](Modules.md) includes results on time series, finite samples, posterior updating, partial identification, and nonregular limits. For example, [finite misspecified Bayes](../Econometrics/Inference/FiniteMisspecifiedBayes.lean) treats a finite family, and [bootstrap behavior at a kink](../Econometrics/Inference/KinkBootstrap.lean) is studied in an explicit experiment. Use the module statements to check which conditions must be supplied in a new application.

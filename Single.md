# One optimal opening for TREE(3)

**Lean proves a longest legal game can start this way.** Colour names are arbitrary. Every drawing in this table uses its full allowance.

| Turn | Tree | Effect on every later move |
|---|---|---|
| 1 | A single red vertex | Only blue and green can be used. |
| 2 | A blue vertex with one blue child | No blue vertex can have a blue descendant. |
| 3 | A blue vertex with two green children | Each blue vertex has at most one child. Two distinct children would both be green, giving the forbidden fork. |

Write blue as 0, green as 1, paths from top to bottom, and branches in parentheses. Call the pair of moves on turns 2 and 3 **D**. The exact remaining problem starts on turn 4, using trees satisfying the table and avoiding every earlier tree in the continuation. In particular the uppermost green part can still branch arbitrarily. A blue vertex can have a whole green tree hanging from its one allowed child.

[OpeningOne.tree](TreeThree/OpeningOne.lean) gives the equality

$$
\mathrm{TREE}(3)=3+\operatorname{score}(\mathrm{anyTree},D).
$$

The right side still involves an unknown maximum. This theorem gives existence. The later [forced opening proof](Forced.md) rules out every different opening through turn 3. We have no independent human review or priority determination.

## Why it suffices to compare two openings in a simpler game

Start with the [18 possible pairs](TreeThree/Pairs.lean). Only consider plays in which **every tree contains a blue vertex**. Let $L(Q)$ be the maximum number of moves from turn 4 in this smaller game after the pair $Q$. The first unused turn of the best such play is $W$. [OpeningTwo.wPair](TreeThree/OpeningTwo.lean) proves

$$
W=4+\max\{L(D),L(E)\},\qquad E=(01,000).
$$

The [earlier phase argument](TreeThree/OpeningLift.lean) shows why winning this comparison suffices. A longest colour play can be followed by the one-colour phase. A tree with blue cannot embed in a wholly green tree. The separate upper argument for the phase split rules out a longer total by interleaving. [OpeningOne.joint](TreeThree/OpeningOne.lean) uses a common D opening for $W,v,u,h$ and the whole game.

## The 14 inequalities

After E, no blue has a green descendant, and there is no chain of three blues. Thus each blue part is a blue centre with zero or more blue leaf children. [OpeningFour.cover](TreeThree/OpeningFour.lean) enlarges any fourth tree after E to one of 14 listed trees. This can only enlarge the set of allowable later trees. For a listed $X$, let $r_X$ be the maximum number of moves from turn 5 avoiding E and $X$, still requiring blue.

The proof discards $X$ and builds a longer play following D. Each input from the turn-5 suffix gives several outputs in decreasing size order. Within each block this forbids forward embeddings. Across blocks, any forward embedding of two outputs would imply a forward embedding of the two original inputs. The initial moves in D both pay for the first block and avoid embedding in any of the later outputs. [ECopies.replay](TreeThree/ECopies.lean) formalizes this rule. [EReplay.replay](TreeThree/EReplay.lean) handles a variable number of copies.

| Fourth moves in the [table](TreeThree/OpeningTable.lean) | Number | Proved lower bound for $L(D)$ | Evidence |
|---|---:|---:|---|
| First eight rows | 8 | $9+3r_X$ | [ESix.discard](TreeThree/ESix.lean) |
| J₁, J₂ and L₂ | 3 | $26+5r_X$ | [EThree.discard](TreeThree/EThree.lean) |
| K₁, K₂ and L₁ | 3 | $361+61r_X$ | [OpeningOne.lastThree](TreeThree/OpeningOne.lean) |

In all cases $L(D)\ge 9+3r_X$. By [OpeningFour.split](TreeThree/OpeningFour.lean), $L(E)$ is the maximum of $1+r_X$. Therefore

$$
\boxed{L(D)\ge 6+3L(E)>L(E).}
$$

[OpeningOne.gap](TreeThree/OpeningOne.lean) proves this directly. This factor of three compares **colour-game continuations after two prescribed openings**. It says nothing quantitative about the ratio of their unrestricted continuations or the ratio to an older lower bound.

## What each construction preserves

- **First eight.** [EChain](TreeThree/EChainCore.lean) replaces blue stars by paths, protecting the old green leaves to distinguish them from interior vertices of a new path. [The fifteen preliminary moves](TreeThree/EPrelude.lean) reach turn 19. In one case up to three short all-blue inputs have just one copy. That loses at most six moves and explains the constant nine.
- **J₁, J₂ and L₂.** [Grouped branches](TreeThree/EJShape.lean) put immediate blue components in a single list, with a separate blue leaf. Additional leaves distinguish certain unary and terminal vertices. A local restriction on which branches can occur together makes [reflection](TreeThree/EJReflect.lean) possible. [The common preliminary sequence](TreeThree/EJPrelude.lean) reaches turn 30.
- **K₁.** Avoiding $1(1,00)$ forces mixed inputs with a nontrivial blue star onto a single chain of green vertices. The [chain proof](TreeThree/EKOneModel.lean) and [fork encoding](TreeThree/EKOneFork.lean) separate these inputs from the ones with only terminal blues.
- **L₁.** Avoiding $11(0,1)$ forces each root branch into a [short list of forms](TreeThree/ELOneModel.lean). The [code](TreeThree/ELOneShape.lean) records a green-only subtree, a blue star, or a green chain ending in blue stars. At least four extra blue leaves distinguish the root from internal records. [Reflection](TreeThree/ELOneReflect.lean) includes embeddings that move the root.
- **K₂.** Avoidance of $1(0,11)$ implies avoidance of $1(0,1(0,1))$. If a child contains $1(0,1)$, all its siblings must be free of blue. Retain those siblings unchanged and continue into the selected child. Where no child contains that pattern, reuse the L₁ records. [EKTwo.reflect](TreeThree/EKTwoReflect.lean) forces the unique blue-bearing continuation to match when both steps meet at their roots. A terminal package has multiple blue-bearing branches, so it cannot be mistaken for an earlier step. [EKTwoRun](TreeThree/EKTwoRun.lean) also handles an all-blue input.

The last three cases use [361 preliminary moves containing the path 101](TreeThree/CapacityPrefix.lean). All later codes avoid it. The first 61-copy block starts on turn 365, exactly $61\cdot 5+60$. The general [transfer proof](TreeThree/EFunded.lean) checks the turn budget for every block.

## What to try next

The proof fixes the first three moves. The [next comparison](AfterD.md) is between 15 possible fourth moves **after D**. [DFour.joint](TreeThree/DFourLift.lean) verifies that a common winner exists for the five objectives. [DTwo.gap](TreeThree/DTwo.lean) reduces the 15 to two. The remaining path and fork have different embedding relations even at small sizes. The 14-row calculation concerned E and cannot be reused as a list of D moves. The [upper calculation](Joint.md#keeping-successful-comparisons) can already omit the alternate opening. Earlier proposals in [WCompare](WCompare.md), [ResearchChains](ResearchChains.md) and [ResearchPackages](ResearchPackages.md) remain useful for design history. Their particular schedules and encodings differ from the formal proof.

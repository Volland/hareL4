## ADDED Requirements

### Requirement: Ended Sessions Send Nothing
When a session leaves the tree (finished or cancelled), the system layer SHALL drop the delayed sends it made that are still pending.

#### Scenario: Child ends before its delayed send
- **WHEN** an invoked child sends `childToParent` to its parent with a delay and finishes before the delay
- **THEN** the parent never receives `childToParent`

## MODIFIED Requirements

### Requirement: Document Normalisation Tested
Importing a document, exporting it and importing again SHALL give the same chart for every document of the W3C IRP suite that imports with the Native or Null datamodel, which every document of an applicable test SHALL, and for every SCXML file of the project's example corpus. This direction is tested, not proven, because export normalises whitespace, attribute order, defaults and comments.

#### Scenario: IRP corpus
- **WHEN** each IRP chart is imported, exported and imported again
- **THEN** both imports give equal charts

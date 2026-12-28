package lsp

import "encoding/json"

// The names and meaning of these types are those of the specification, version
// 3.17.
type (
	Position struct {
		Line      uint32 `json:"line"`
		Character uint32 `json:"character"`
	}
	Range struct {
		Start Position `json:"start"`
		End   Position `json:"end"`
	}
	Location struct {
		URI   string `json:"uri"`
		Range Range  `json:"range"`
	}
	TextEdit struct {
		Range   Range  `json:"range"`
		NewText string `json:"newText"`
	}
	TextDocumentIdentifier struct {
		URI string `json:"uri"`
	}
	TextDocumentPositionParams struct {
		TextDocument TextDocumentIdentifier `json:"textDocument"`
		Position     Position               `json:"position"`
	}
	WorkspaceFolder struct {
		URI  string `json:"uri"`
		Name string `json:"name"`
	}

	InitializeParams struct {
		ProcessID             *int              `json:"processId"`
		RootPath              string            `json:"rootPath"`
		RootURI               string            `json:"rootUri"`
		WorkspaceFolders      []WorkspaceFolder `json:"workspaceFolders"`
		InitializationOptions json.RawMessage   `json:"initializationOptions"`
		Capabilities          struct {
			Workspace struct {
				DidChangeWatchedFiles struct {
					DynamicRegistration    bool `json:"dynamicRegistration"`
					RelativePatternSupport bool `json:"relativePatternSupport"`
				} `json:"didChangeWatchedFiles"`
				WorkspaceEdit struct {
					DocumentChanges bool `json:"documentChanges"`
				} `json:"workspaceEdit"`
			} `json:"workspace"`
			TextDocument struct {
				CodeAction struct {
					CodeActionLiteralSupport *struct{} `json:"codeActionLiteralSupport"`
				} `json:"codeAction"`
				Completion struct {
					CompletionItem struct {
						SnippetSupport bool `json:"snippetSupport"`
					} `json:"completionItem"`
				} `json:"completion"`
				DocumentSymbol struct {
					HierarchicalDocumentSymbolSupport bool `json:"hierarchicalDocumentSymbolSupport"`
				} `json:"documentSymbol"`
				Hover struct {
					ContentFormat []string `json:"contentFormat"`
				} `json:"hover"`
			} `json:"textDocument"`
		} `json:"capabilities"`
	}

	DidOpenParams struct {
		TextDocument struct {
			URI     string `json:"uri"`
			Version int32  `json:"version"`
			Text    string `json:"text"`
		} `json:"textDocument"`
	}
	ContentChange struct {
		Range *Range `json:"range"` // nil replaces the whole text
		Text  string `json:"text"`
	}
	DidChangeParams struct {
		TextDocument struct {
			URI     string `json:"uri"`
			Version int32  `json:"version"`
		} `json:"textDocument"`
		ContentChanges []ContentChange `json:"contentChanges"`
	}
	DocumentParams struct {
		TextDocument TextDocumentIdentifier `json:"textDocument"`
	}
	WatchedFilesParams struct {
		Changes []struct {
			URI  string `json:"uri"`
			Type int    `json:"type"`
		} `json:"changes"`
	}
	// FilesParams is sent after the user renames or deletes files in the editor.
	FilesParams struct {
		Files []struct {
			URI    string `json:"uri"`
			OldURI string `json:"oldUri"`
			NewURI string `json:"newUri"`
		} `json:"files"`
	}
	WorkspaceFoldersParams struct {
		Event struct {
			Added   []WorkspaceFolder `json:"added"`
			Removed []WorkspaceFolder `json:"removed"`
		} `json:"event"`
	}
	CancelParams struct {
		ID json.RawMessage `json:"id"`
	}

	Diagnostic struct {
		Range    Range  `json:"range"`
		Severity int    `json:"severity"`
		Code     string `json:"code,omitempty"`
		Source   string `json:"source"`
		Message  string `json:"message"`
		Tags     []int  `json:"tags,omitempty"`
	}
	PublishDiagnosticsParams struct {
		URI         string       `json:"uri"`
		Version     *int32       `json:"version,omitempty"`
		Diagnostics []Diagnostic `json:"diagnostics"`
	}

	MarkupContent struct {
		Kind  string `json:"kind"`
		Value string `json:"value"`
	}
	Hover struct {
		Contents MarkupContent `json:"contents"`
		Range    Range         `json:"range"`
	}

	CompletionItem struct {
		Label               string         `json:"label"`
		Kind                int            `json:"kind,omitempty"`
		Detail              string         `json:"detail,omitempty"`
		Documentation       *MarkupContent `json:"documentation,omitempty"`
		SortText            string         `json:"sortText,omitempty"`
		InsertTextFormat    int            `json:"insertTextFormat,omitempty"`
		TextEdit            *TextEdit      `json:"textEdit,omitempty"`
		AdditionalTextEdits []TextEdit     `json:"additionalTextEdits,omitempty"`
		Data                *ItemData      `json:"data,omitempty"`
	}
	// ItemData finds an item again when the editor asks for its documentation.
	ItemData struct {
		List uint64 `json:"list"`
		Item int    `json:"item"`
	}
	CompletionList struct {
		IsIncomplete bool             `json:"isIncomplete"`
		Items        []CompletionItem `json:"items"`
	}

	ParameterInformation struct {
		Label [2]int `json:"label"`
	}
	SignatureInformation struct {
		Label         string                 `json:"label"`
		Documentation *MarkupContent         `json:"documentation,omitempty"`
		Parameters    []ParameterInformation `json:"parameters"`
	}
	SignatureHelp struct {
		Signatures      []SignatureInformation `json:"signatures"`
		ActiveSignature int                    `json:"activeSignature"`
		ActiveParameter int                    `json:"activeParameter"`
	}

	DocumentSymbol struct {
		Name           string           `json:"name"`
		Detail         string           `json:"detail,omitempty"`
		Kind           int              `json:"kind"`
		Range          Range            `json:"range"`
		SelectionRange Range            `json:"selectionRange"`
		Children       []DocumentSymbol `json:"children,omitempty"`
	}
	SymbolInformation struct {
		Name          string   `json:"name"`
		Kind          int      `json:"kind"`
		Location      Location `json:"location"`
		ContainerName string   `json:"containerName,omitempty"`
	}
	WorkspaceSymbolParams struct {
		Query string `json:"query"`
	}

	ReferenceParams struct {
		TextDocumentPositionParams
		Context struct {
			IncludeDeclaration bool `json:"includeDeclaration"`
		} `json:"context"`
	}
	DocumentHighlight struct {
		Range Range `json:"range"`
		Kind  int   `json:"kind"`
	}
	RenameParams struct {
		TextDocumentPositionParams
		NewName string `json:"newName"`
	}
	PrepareRenameResult struct {
		Range       Range  `json:"range"`
		Placeholder string `json:"placeholder"`
	}
	// WorkspaceEdit has either Changes, by URI, or DocumentChanges, which editors
	// refuse when they are for another version of a file.
	WorkspaceEdit struct {
		Changes         map[string][]TextEdit `json:"changes,omitempty"`
		DocumentChanges []TextDocumentEdit    `json:"documentChanges,omitempty"`
	}
	TextDocumentEdit struct {
		TextDocument struct {
			URI     string `json:"uri"`
			Version *int32 `json:"version"` // null for a file that is not open
		} `json:"textDocument"`
		Edits []TextEdit `json:"edits"`
	}

	CodeActionParams struct {
		TextDocument TextDocumentIdentifier `json:"textDocument"`
		Range        Range                  `json:"range"`
		Context      struct {
			Only        []string `json:"only"`
			TriggerKind int      `json:"triggerKind"` // 1 when asked for, 2 when the cursor moves
		} `json:"context"`
	}
	CodeAction struct {
		Title       string         `json:"title"`
		Kind        string         `json:"kind"`
		Diagnostics []Diagnostic   `json:"diagnostics,omitempty"`
		IsPreferred bool           `json:"isPreferred,omitempty"`
		Edit        *WorkspaceEdit `json:"edit"`
	}

	FoldingRange struct {
		StartLine uint32 `json:"startLine"`
		EndLine   uint32 `json:"endLine"`
		Kind      string `json:"kind,omitempty"`
	}
	SemanticTokens struct {
		Data []uint32 `json:"data"`
	}
	InlayHintParams struct {
		TextDocument TextDocumentIdentifier `json:"textDocument"`
		Range        Range                  `json:"range"`
	}
	InlayHint struct {
		Position    Position `json:"position"`
		Label       string   `json:"label"`
		Kind        int      `json:"kind"`
		PaddingLeft bool     `json:"paddingLeft"`
	}
	ShowMessageParams struct {
		Type    int    `json:"type"`
		Message string `json:"message"`
	}
)

import { existsSync } from 'node:fs';
import { createInterface } from 'node:readline';
import type { Readable } from 'node:stream';
import * as vscode from 'vscode';
import {
	CloseAction,
	ErrorAction,
	LanguageClient,
	type ProvideDocumentFormattingEditsSignature,
	State,
} from 'vscode-languageclient/node';

// The extension of the V project, which starts a server of its own.
const official = 'vlanguage.vscode-vlang';
const keepBoth = 'keepBothServers';

// V compiles its formatter after each update, which can take a minute. Nobody waits that long to
// save: the server goes on with it, and tells when it is ready.
const patience = 4000;

let client: LanguageClient | undefined;
let last: Promise<void> = Promise.resolve();

export function activate(context: vscode.ExtensionContext): void {
	const log = vscode.window.createOutputChannel('vlupus', { log: true });
	const restart = () => {
		// One at a time, so that no server is left behind.
		last = last.then(async () => {
			await stop();
			await start(context, log);
		});
		return last;
	};
	context.subscriptions.push(
		log,
		vscode.commands.registerCommand('vlupus.log', () => log.show()),
		vscode.commands.registerCommand('vlupus.restart', restart),
		vscode.workspace.onDidGrantWorkspaceTrust(restart),
		vscode.workspace.onDidChangeConfiguration((e) => {
			if (['path', 'vroot', 'inlayHints', 'placeholders'].some((name) => e.affectsConfiguration(`vlupus.${name}`))) {
				void restart();
			}
		}),
	);
	void restart();
	void avoidTwoServers(context);
}

export async function deactivate(): Promise<void> {
	await last;
	await stop();
}

async function start(context: vscode.ExtensionContext, log: vscode.LogOutputChannel): Promise<void> {
	if (!vscode.workspace.isTrusted) {
		return;
	}
	const settings = vscode.workspace.getConfiguration('vlupus');
	const own = context.asAbsolutePath(process.platform === 'win32' ? 'bin/vlupus.exe' : 'bin/vlupus');
	const command = settings.get('path', '').trim() || own;
	if (!existsSync(command)) {
		void explain(`vlupus did not find its server: ${command}`, log);
		return;
	}
	let started = false;
	const next: LanguageClient = new LanguageClient(
		'vlupus',
		'vlupus',
		{ command },
		{
			documentSelector: [{ scheme: 'file', language: 'v' }],
			initializationOptions: {
				vroot: settings.get('vroot', '').trim(),
				inlayHints: settings.get('inlayHints', false),
				placeholders: settings.get('placeholders', false),
			},
			middleware: { provideDocumentFormattingEdits: format },
			errorHandler: {
				// Writing fails when the server is gone, which `closed` takes care of.
				error: () => ({ action: ErrorAction.Continue, handled: true }),
				// One that cannot even start would only fail again.
				closed: () => (started ? usual.closed() : { action: CloseAction.DoNotRestart, handled: true }),
			},
			outputChannel: log,
			stdioOptions: { stdout: logLines, stderr: logLines },
		},
	);
	const usual = next.createDefaultErrorHandler();
	client = next;
	try {
		await next.start();
		started = true;
	} catch (e) {
		client = undefined;
		void explain(`vlupus could not start its server: ${e instanceof Error ? e.message : e}`, log);
	}
}

// The server writes its log there, not only errors.
function logLines(input: Readable, log: vscode.LogOutputChannel): void {
	createInterface({ input }).on('line', (line) => log.info(line));
}

async function format(
	document: vscode.TextDocument,
	options: vscode.FormattingOptions,
	token: vscode.CancellationToken,
	next: ProvideDocumentFormattingEditsSignature,
): Promise<vscode.TextEdit[] | null | undefined> {
	const source = new vscode.CancellationTokenSource();
	const cancel = () => source.cancel();
	const timer = setTimeout(cancel, patience);
	const listener = token.onCancellationRequested(cancel);
	try {
		return await next(document, options, source.token);
	} finally {
		clearTimeout(timer);
		listener.dispose();
		source.dispose();
	}
}

async function stop(): Promise<void> {
	const old = client;
	client = undefined;
	try {
		if (old?.state === State.Starting) {
			await old.start(); // again, after a crash: it cannot be stopped before it is done
		}
		await old?.dispose();
	} catch {
		// It had stopped by itself.
	}
}

async function explain(message: string, log: vscode.LogOutputChannel): Promise<void> {
	log.error(message);
	const settings = 'Open settings';
	const choice = await vscode.window.showErrorMessage(message, settings, 'Show log');
	if (choice === settings) {
		await vscode.commands.executeCommand('workbench.action.openSettings', 'vlupus.path');
	} else if (choice) {
		log.show();
	}
}

// Two servers would report each error twice.
async function avoidTwoServers(context: vscode.ExtensionContext): Promise<void> {
	const other = vscode.workspace.getConfiguration('v.vls');
	if (!vscode.extensions.getExtension(official) || !other.get('enable', true) || context.globalState.get(keepBoth)) {
		return;
	}
	const off = 'Turn off the other';
	const keep = 'Keep both';
	const choice = await vscode.window.showInformationMessage(
		'The extension “V” starts a language server too, so errors and suggestions would appear twice. Its other features do not need it.',
		off,
		keep,
	);
	if (choice === off) {
		await other.update('enable', false, vscode.ConfigurationTarget.Global);
	} else if (choice === keep) {
		await context.globalState.update(keepBoth, true);
	}
}

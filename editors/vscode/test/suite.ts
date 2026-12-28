import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import path from 'node:path';
import * as vscode from 'vscode';

export async function run(): Promise<void> {
	const [folder] = vscode.workspace.workspaceFolders ?? [];
	assert(folder);
	const uri = vscode.Uri.joinPath(folder.uri, 'main.v');
	const document = await vscode.workspace.openTextDocument(uri);
	const editor = await vscode.window.showTextDocument(document);
	assert.equal(document.languageId, 'v');
	assert.equal(editor.options.insertSpaces, false);

	const problems = () => vscode.languages.getDiagnostics(uri).map((d) => d.message);
	const undefinedOs = ['undefined name `os`'];
	await until('the error', () => assert.deepEqual(problems(), undefinedOs));

	const at = (text: string) => document.positionAt(document.getText().indexOf(text));
	const hovers = await vscode.commands.executeCommand<vscode.Hover[]>('vscode.executeHoverProvider', uri, at('p.x'));
	const shown = hovers.flatMap((hover) => hover.contents).map((c) => (typeof c === 'string' ? c : c.value));
	assert.match(shown.join(), /Point/);
	const list = await vscode.commands.executeCommand<vscode.CompletionList>(
		'vscode.executeCompletionItemProvider',
		uri,
		at('p.x').translate(0, 2),
	);
	assert(list.items.some((item) => item.label === 'x'));

	const hints = () =>
		vscode.commands.executeCommand<vscode.InlayHint[]>(
			'vscode.executeInlayHintProvider',
			uri,
			new vscode.Range(0, 0, document.lineCount, 0),
		);
	assert.equal((await hints()).length, 0);
	const settings = vscode.workspace.getConfiguration('vlupus');
	await settings.update('inlayHints', true);
	await until('the hints', async () => assert.equal((await hints()).length, 1));
	await vscode.commands.executeCommand('vlupus.restart');
	await until('the error after a restart', () => assert.deepEqual(problems(), undefinedOs));

	// A server that is not there leaves nothing behind, and the right one comes back.
	await settings.update('path', '/there/is/no/server');
	await until('no errors without a server', () => assert.deepEqual(problems(), []));

	// Nor is one that ends at once, as Go does without arguments, started again and again.
	await settings.update('path', process.env.GO);
	const logs = process.env.LOGS ?? '';
	const ends = () => {
		const log = readdirSync(logs, { recursive: true, encoding: 'utf8' }).find((file) => file.endsWith('vlupus.log'));
		assert(log);
		return readFileSync(path.join(logs, log), 'utf8').match(/Server process exited with code/g)?.length;
	};
	await until('the server that ends', () => assert(ends()));
	await new Promise((done) => setTimeout(done, 1000));
	assert.equal(ends(), 1);
	await settings.update('path', undefined);
	await until('the error of the new server', () => assert.deepEqual(problems(), undefinedOs));

	const os = at('os.args');
	let edit: vscode.WorkspaceEdit | undefined;
	// VS Code drops the answer if another extension offers its own actions meanwhile, and asks again.
	await until('the fix', async () => {
		const actions = await vscode.commands.executeCommand<vscode.CodeAction[]>(
			'vscode.executeCodeActionProvider',
			uri,
			new vscode.Range(os, os.translate(0, 2)),
		);
		edit = actions.find((action) => action.title === 'Import `os`')?.edit;
		assert(edit, actions.map((action) => action.title).join());
	});
	assert(edit);
	await vscode.workspace.applyEdit(edit);
	assert.match(document.getText(), /^import os$/m);
	await until('no errors after the fix', () => assert.deepEqual(problems(), []));

	// The first time V needs ten seconds to format, and nobody should wait that long to save.
	let slowest = 0;
	await until('the formatter', async () => {
		const start = Date.now();
		await vscode.commands.executeCommand('workbench.action.files.save');
		slowest = Math.max(slowest, Date.now() - start);
		assert.match(Buffer.from(await vscode.workspace.fs.readFile(uri)).toString(), /import os[^]*x: 1/);
	});
	assert(slowest > 3000 && slowest < 8000, `the slowest took ${slowest} ms`);
}

async function until(what: string, check: () => void | Promise<void>): Promise<void> {
	const end = Date.now() + 20_000;
	for (;;) {
		try {
			await check();
			return;
		} catch (e) {
			if (Date.now() > end) {
				throw new Error(`waited in vain for ${what}: ${e}`);
			}
		}
		await new Promise((done) => setTimeout(done, 50));
	}
}

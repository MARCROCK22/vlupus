// Tests the extension inside VS Code: the newest one, or the version given.
import { execFileSync } from 'node:child_process';
import { cpSync, mkdirSync, mkdtempSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { runTests } from '@vscode/test-electron';
import { bundle } from '../build.js';

const root = process.cwd();
const temp = mkdtempSync(path.join(tmpdir(), 'vlupus-'));
const vroot = path.join(temp, 'v');
cpSync('../../internal/vtest/testdata/vroot', vroot, { recursive: true });
/** @param {string} out @param {string} what */
const compile = (out, what) => execFileSync('go', ['build', '-C', '../..', '-o', out, what], { stdio: 'inherit' });
compile('editors/vscode/bin/', '.');
compile(vroot + path.sep, './editors/vscode/test/v');
await bundle('test/suite.ts', path.join(temp, 'suite.cjs'));

const folder = path.join(temp, 'project');
mkdirSync(path.join(folder, '.vscode'), { recursive: true });
cpSync('test/main.v', path.join(folder, 'main.v'));
const settings = { 'vlupus.vroot': vroot };
writeFileSync(path.join(folder, '.vscode/settings.json'), JSON.stringify(settings));

const user = path.join(temp, 'user');
const go = execFileSync('go', ['env', 'GOROOT'], { encoding: 'utf8' }).trim();
await runTests({
	version: process.argv[2] ?? 'stable',
	extensionDevelopmentPath: root,
	extensionTestsPath: path.join(temp, 'suite.cjs'),
	extensionTestsEnv: {
		GO: path.join(go, 'bin', process.platform === 'win32' ? 'go.exe' : 'go'),
		LOGS: path.join(user, 'logs'),
	},
	launchArgs: [folder, '--disable-extensions', '--disable-workspace-trust', `--user-data-dir=${user}`],
});

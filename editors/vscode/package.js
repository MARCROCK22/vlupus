// Builds dist/vlupus-<platform>.vsix, with the server inside, for each platform given or for
// this computer. VERSION is the version it gets.
import { execFileSync } from 'node:child_process';
import { rmSync } from 'node:fs';

/** @type {Record<string, [string, string]>} */
const platforms = {
	'win32-x64': ['windows', 'amd64'],
	'win32-arm64': ['windows', 'arm64'],
	'linux-x64': ['linux', 'amd64'],
	'linux-arm64': ['linux', 'arm64'],
	'alpine-x64': ['linux', 'amd64'],
	'alpine-arm64': ['linux', 'arm64'],
	'darwin-x64': ['darwin', 'amd64'],
	'darwin-arm64': ['darwin', 'arm64'],
};

process.chdir(import.meta.dirname);
await import('./build.js');
const asked = process.argv.slice(2);
const targets = asked[0] === 'all' ? Object.keys(platforms) : asked.length ? asked : [`${process.platform}-${process.arch}`];
for (const target of targets) {
	const platform = platforms[target];
	if (!platform) {
		throw new Error(`there is no server for ${target}`);
	}
	const [GOOS, GOARCH] = platform;
	rmSync('bin', { recursive: true, force: true });
	execFileSync('go', ['build', '-C', '../..', '-trimpath', '-ldflags=-s -w', '-o', 'editors/vscode/bin/', '.'], {
		stdio: 'inherit',
		env: { ...process.env, GOOS, GOARCH, CGO_ENABLED: '0' },
	});
	execFileSync(
		'bunx',
		['vsce', 'package', process.env.VERSION || '0.0.0', '--no-git-tag-version', '--no-update-package-json']
			.concat('--no-dependencies', '--target', target, '--out', `dist/vlupus-${target}.vsix`),
		{ stdio: 'inherit' },
	);
}

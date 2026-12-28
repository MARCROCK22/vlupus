{
  description = "vlupus, a language server for V";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs =
    { self, nixpkgs }:
    let
      inherit (nixpkgs) lib;
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
    in
    {
      packages = lib.genAttrs systems (system: {
        default = nixpkgs.legacyPackages.${system}.buildGoModule (final: {
          pname = "vlupus";
          version = self.shortRev or self.dirtyShortRev or "devel";
          src = lib.fileset.toSource {
            root = ./.;
            fileset = lib.fileset.unions [
              ./go.mod
              ./main.go
              ./internal
            ];
          };
          vendorHash = null; # it needs no other modules
          env.CGO_ENABLED = 0;
          ldflags = [
            "-s"
            "-w"
            "-X main.release=${final.version}"
          ];
          meta = {
            description = "Language server for V";
            homepage = "https://github.com/MARCROCK22/vlupus";
            license = lib.licenses.mit;
            mainProgram = "vlupus";
          };
        });
      });

      checks = self.packages;
    };
}

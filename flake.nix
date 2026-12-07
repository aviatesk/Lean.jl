{
  description = "Julia Lean kernel development environment";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  outputs = { nixpkgs, ... }:
    let
      systems = [ "aarch64-linux" "x86_64-linux" ];
      # The official Julia 1.14 binaries, packaged the way nixpkgs packages released ones.
      julia = pkgs:
        (pkgs.callPackage (import "${nixpkgs}/pkgs/development/compilers/julia/generic-bin.nix" {
          version = "1.14.0-beta2";
          sha256 = {
            aarch64-linux = "sha256-B+QX8UyEssMn6zk+MsfxF6mBFj2vhsjZQgYOZaCjD+I=";
            x86_64-linux = "sha256-b5LCluH1V0X9qtuvWTIGrj05z5hoQ6cVOjFEmCV/zEo=";
          };
        }) { }).overrideAttrs { doInstallCheck = false; };
      forSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in {
      packages = forSystems (pkgs: { julia = julia pkgs; default = julia pkgs; });
      devShells = forSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [ (julia pkgs) pkgs.elan pkgs.perf ];
        };
      });
    };
}

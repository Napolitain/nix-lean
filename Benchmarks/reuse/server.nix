{ config, lib, pkgs, ... }:
{
  boot.loader.systemd-boot.enable = true;
  fileSystems."/" = { device = "/dev/sda1"; fsType = "ext4"; };
  networking.hostName = "demo";
  services.openssh.enable = true;
  services.nginx.enable = true;
  users.users.alice = { isNormalUser = true; extraGroups = [ "wheel" ]; };
  environment.systemPackages = [ pkgs.hello pkgs.git ];
  system.stateVersion = "25.11";
}

use std::process::Command;

#[test]
fn root_installs_vulkan_with_noninteractive_environment() {
    for script in [
        include_str!("../../../burnin/run_bigbox.sh"),
        include_str!("../../../burnin/install_extra.sh"),
    ] {
        let invocation = script
            .lines()
            .find(|line| line.contains("apt-get install -y -qq mesa-vulkan-drivers"))
            .expect("Vulkan package installation command");
        let check = invocation.trim_end_matches(" || true").replace(
            "apt-get",
            r#"bash -c '[[ "$DEBIAN_FRONTEND" == noninteractive ]]' --"#,
        );
        let output = Command::new("bash")
            .env("SUDO", "")
            .env_remove("DEBIAN_FRONTEND")
            .args(["-e", "-c", &check])
            .output()
            .expect("dry-run Vulkan installation");
        assert!(
            output.status.success(),
            "{}: {}",
            invocation.trim(),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

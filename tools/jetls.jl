using JETLS: JETLS

# Report JETLS diagnostics for the repository; extra arguments go to `jetls check`.
root = normpath(joinpath(@__DIR__, ".."))
exit(JETLS.main(String["check", ARGS..., root]))

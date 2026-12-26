"""Build upper31, check its statement and axioms and replay its proof closure."""
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor

TARGET = "LeapsInBounds.Proofs.ThreeColorUpper31"


def replay(module):
    subprocess.run(["lean", "--run", "Replay31.lean", module], check=True)
    print("Replayed", module, flush=True)


if __name__ == "__main__":
    subprocess.run(["lake", "build", TARGET], check=True)
    os.environ["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True
    ).strip()
    modules = subprocess.check_output(["lean", "--run", "Replay31.lean"], text=True).splitlines()
    assert TARGET in modules
    with ThreadPoolExecutor(int(os.getenv("REPLAY_JOBS", "4"))) as pool:
        list(pool.map(replay, modules))
    print(f"Verified UpperBound 3 3 4 31 and replayed {len(modules)} proof modules")

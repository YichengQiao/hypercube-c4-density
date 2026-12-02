"""Rebuild the phase-59 Lean modules from locked Lean 4.19.0 inputs in a new directory."""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
parent = HERE.parent / "phase58/replay_lean.py"
spec = importlib.util.spec_from_file_location("clean58", parent)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
driver.HERE = HERE
driver.SOURCES = (HERE / "formal", HERE / "global", *driver.SOURCES)
driver.MODULES = ("AdjacentRouting", "Triad59", "Unique59")
if __name__ == "__main__":
    driver.run()


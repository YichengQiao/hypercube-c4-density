"""Compile the price theorem, the coordinate transport and the finite shore lemmas from pinned sources."""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
previous = HERE.parent / "phase58/replay_lean.py"
spec = importlib.util.spec_from_file_location("cold_replay", previous)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
driver.HERE = HERE
driver.SOURCES = (HERE / "monotone", HERE / "shore", HERE / "regular",
                  HERE.parent / "phase59/formal", HERE.parent / "phase59/global",
                  *driver.SOURCES)
driver.MODULES = ("DirectionProfile", "Monotone61", "Chart61", "Shore19", "Boundary61", "Rank61")

if __name__ == "__main__":
    driver.run()


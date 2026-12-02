"""Rebuild the physical 682 control, direction trichotomy and stage-62 structural proofs in an empty directory."""
import importlib.util
from pathlib import Path
HERE=Path(__file__).resolve().parent
path=HERE.parent/"phase58/replay_lean.py"
spec=importlib.util.spec_from_file_location("cold",path)
driver=importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
driver.HERE=HERE
driver.SOURCES=(HERE/"envelope",HERE/"global",HERE.parent/"phase61/monotone",
                HERE.parent/"phase59/global",*driver.SOURCES)
driver.MODULES=("DirectionProfile","Radius62","Quad62","Leaf62","Farkas62")
if __name__=="__main__":driver.run()

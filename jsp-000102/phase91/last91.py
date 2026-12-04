"""Finish a clean Phase 91 modular build."""
from bundle91 import D,build76,MAIN,MORE
if __name__=='__main__':
    old=build76.prev.clean74.last73
    old.D=D
    old.EXTRA=MAIN+MORE
    old.finish()

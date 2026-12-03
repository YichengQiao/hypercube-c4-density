"""Finish a clean Phase 76 modular build."""
from bundle77 import D,build76,MAIN,MORE
if __name__=='__main__':
    old=build76.prev.clean74.last73
    old.D=D
    old.EXTRA=MAIN+MORE
    old.finish()

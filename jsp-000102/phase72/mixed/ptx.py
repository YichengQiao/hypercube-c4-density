"""Compile the single matching kernel to PTX using Windows NVRTC."""
from pathlib import Path
import ctypes as c, sys,os,hashlib
D=Path(__file__).resolve().parent
def run(output,src):
    loc=Path(os.environ['CUDA_PATH'])/'bin'
    with os.add_dll_directory(str(loc)):
        lib=c.WinDLL(str(next(loc.glob('nvrtc64_*.dll'))))
        prog=c.c_void_p()
        assert not lib.nvrtcCreateProgram(c.byref(prog),src.read_bytes(),b'filter.cu',0,None,None)
        opts=(c.c_char_p*2)(b'--std=c++17',b'--gpu-architecture=compute_86')
        code=lib.nvrtcCompileProgram(prog,len(opts),opts)
        def data(name):
            length=c.c_size_t()
            assert not getattr(lib,'nvrtcGet'+name+'Size')(prog,c.byref(length))
            buf=c.create_string_buffer(length.value)
            assert not getattr(lib,'nvrtcGet'+name)(prog,buf)
            return buf.value
        if code:raise RuntimeError(data('ProgramLog'))
        ptx=data('PTX')
        output.write_bytes(ptx)
        assert not lib.nvrtcDestroyProgram(c.byref(prog))
    print(len(ptx),hashlib.sha256(ptx).hexdigest())
if __name__=='__main__':
    run(Path(sys.argv[1]),D/(sys.argv[2]if len(sys.argv)>2 else 'filter.cu'))

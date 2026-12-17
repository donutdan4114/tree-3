if [ -x "$PWD/work/toolchain/bin/lean" ]; then
  export PATH="$PWD/work/toolchain/bin:$PATH"
fi
export MATHLIB_CACHE_DIR="$PWD/work/mathlib-cache"

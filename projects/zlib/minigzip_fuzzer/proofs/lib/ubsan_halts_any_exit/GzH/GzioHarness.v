(** * GzH.GzioHarness — the gzio_fuzzer harness and its OSS-Fuzz adapter, over the gz-layer model.

    The program the halts proof has to follow, above the gz layer: the adapter's 1-4 calls of
    [LLVMFuzzerTestOneInput] (src/ossfuzz_adapter.h), and in each call

    - the sealed mkstemp (src/wrap_mkstemp.c: the template becomes "           ", opened
      O_WRONLY|O_CREAT|O_TRUNC 0600, musl adding O_LARGEFILE) and its [close], whatever it returned;
    - the mode cell, [gzopen], up to two decoded operations ([GzioDecode]), where the eight operations
      whose result is tested [< 0] (or [<= 0] for gzfwrite) end the call early ([goto exit]);
    - [gzclose] (of NULL after case 21), then musl's [remove]: [unlinkat(AT_FDCWD, path, 0)] and, on
      -EISDIR only, [unlinkat(AT_FDCWD, path, AT_REMOVEDIR)].

    The gz calls are pc-deflate's reference model ([Gz.GzLib], [Gz.GzWrite], [Gz.GzRead], [Gz.GzClose]),
    generic over its effect record [gz_ops] (monad, allocator, raw syscalls, zlib calls).  What the gz
    layer does not cover is the small record [h_ops] below, in the same monad: the adapter's output
    line, unlinkat, and the stack cells.  The harness's own open and close go through [gz_ops]'s raw
    syscalls by musl's wrappers ([c_open], [c_close]).  zlibVersion, zlibCompileFlags, get_crc_table and
    zError (cases 22-25) only return pointers to static data and have no effect.

    STACK CELLS.  The harness has eight VLA sites (the mode, cases 1, 2, 3, 8, 11/3, 11/4, 19).
    [h_vla_open] allocates one and returns its bytes ([v_copy], then whatever the stack held, then the
    harness's NUL; zeros for 11/4); [h_vla_close] ends its scope.  A plain instance makes both pure; the
    ASan instance puts [__asan_alloca_poison] / [__asan_allocas_unpoison] there.  The bytes past the
    copied prefix are the instance's: halts must hold for every value, which is why the model never
    pins them. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode.
Import ListNotations.
Local Open Scope Z_scope.

(** "           ": the template "gzio.XXXXXX" after the sealed mkstemp. *)
Definition GZIO_NAME : list Z := [103; 122; 105; 111; 46; 97; 101; 102; 48; 48; 48].

Definition AT_REMOVEDIR : Z := 512.
Definition EISDIR_N : Z := 21.
(** The sealed mkstemp's open: O_WRONLY|O_CREAT|O_TRUNC, plus musl's O_LARGEFILE; mode 0600. *)
Definition MKSTEMP_FLAGS : Z := Z.lor O_LARGEFILE (Z.lor O_WRONLY (Z.lor O_CREAT O_TRUNC)).
Definition MKSTEMP_MODE : Z := 384.

(** How a cell's bytes are made: copied input then stack junk (every site but 11/4), or zero-initialized
    then copied (11/4), or never written (cases 3, 8, 19, whose cells only receive data). *)
Inductive vla_init : Type := VCopy (v : vla) | VZero (v : vla) | VNone (sz : Z).

(** What the harness needs beyond [gz_ops]. *)
Record h_ops (M : Type -> Type) : Type := mkHOps {
  h_stdout : list Z -> M unit;          (* the adapter's emit_printf("%d\n", rc) *)
  h_unlinkat : list Z -> Z -> M Z;      (* raw unlinkat(AT_FDCWD, path, flags): 0 or -errno *)
  h_vla_open : vla_init -> M (list Z);
  h_vla_close : M unit
}.
Arguments h_stdout {M}.
Arguments h_unlinkat {M}.
Arguments h_vla_open {M}.
Arguments h_vla_close {M}.

(** gzprintf's "%f" gets the float widened to double: RISC-V fcvt.d.s, exact, with NaN made canonical. *)
Definition f32_to_f64 (b : Z) : Z :=
  let s := Z.shiftr b 31 mod 2 in
  let e := Z.shiftr b 23 mod 256 in
  let m := b mod 8388608 in
  let sign := Z.shiftl s 63 in
  if e =? 255 then
    (if m =? 0 then sign + Z.shiftl 2047 52 else 9221120237041090560)   (* inf; canonical NaN 0x7ff8... *)
  else if e =? 0 then
    (if m =? 0 then sign
     else (* subnormal float: m * 2^-149, normal as a double *)
       let k := Z.log2 m in
       sign + Z.shiftl (k - 149 + 1023) 52 + Z.shiftl (m - Z.shiftl 1 k) (52 - k))
  else sign + Z.shiftl (e - 127 + 1023) 52 + Z.shiftl m 29.

Definition FMT_D : list Z := [37; 100].
Definition FMT_F : list Z := [37; 102].
Definition FMT_C : list Z := [37; 99].
Definition FMT_S : list Z := [37; 115].

Section Harness.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable hops : h_ops M.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).

Local Notation "x <- m ;; k" := (gbind ops m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (gbind ops m (fun _ => k)) (at level 61, right associativity).

(** One operation on [file]: the handle after it ([None] after case 21), and whether the call ends now
    ([goto exit]).  gzgets' pointer and gzfread's [z_size_t] are compared [< 0] in the C, which is
    never true; gzfwrite's [<= 0] is [= 0]. *)
Definition run_op (file : option G) (o : gop) : M (option G * bool)%type :=
  let cell := fun (i : vla_init) => h_vla_open hops i in
  let close := h_vla_close hops in
  match o with
  | GPutc c => '(f, r) <- gzputc ops gfuel file c ;; ret (f, r <? 0)
  | GPuts v => s <- cell (VCopy v) ;; '(f, r) <- gzputs ops gfuel file (upto_nul s) ;; close ;;; ret (f, r <? 0)
  | GFwrite sz n v =>
      s <- cell (VCopy v) ;; '(f, r) <- gzfwrite ops gfuel s sz n file ;; close ;;; ret (f, r =? 0)
  | GRead sz => _ <- cell (VNone sz) ;; '(f, r, _) <- gzread ops gfuel file sz ;; close ;;; ret (f, r <? 0)
  | GSeek off w => '(f, r) <- gzseek ops file off w ;; ret (f, r <? 0)
  | GTell => ret (file, false)                       (* gztell is pure *)
  | GGetc | GGetc_ => '(f, _) <- gzgetc ops gfuel file ;; ret (f, false)
  | GUngetc c => '(f, r) <- gzungetc ops gfuel c file ;; ret (f, r <? 0)
  | GGets sz => _ <- cell (VNone sz) ;; '(f, _) <- gzgets ops gfuel file sz ;; close ;;; ret (f, false)
  | GSetparams l s => '(f, r) <- gzsetparams ops gfuel file l s ;; ret (f, r <? 0)
  | GFlush fl => '(f, _) <- gzflush ops gfuel file fl ;; ret (f, false)
  | GPrintfD v => '(f, _) <- gzprintf ops gfuel file FMT_D [GaInt v] ;; ret (f, false)
  | GPrintfF b => '(f, _) <- gzprintf ops gfuel file FMT_F [GaDouble (f32_to_f64 b)] ;; ret (f, false)
  | GPrintfC c => '(f, _) <- gzprintf ops gfuel file FMT_C [GaInt c] ;; ret (f, false)
  | GPrintfS v =>
      s <- cell (VCopy v) ;; '(f, _) <- gzprintf ops gfuel file FMT_S [GaStr (upto_nul s)] ;; close ;;; ret (f, false)
  | GPrintfFmt v =>
      s <- cell (VZero v) ;; '(f, _) <- gzprintf ops gfuel file (upto_nul (no_percent s)) [] ;; close ;;;
      ret (f, false)
  | GOffset => _ <- gzoffset ops file ;; ret (file, false)
  | GRewind => '(f, _) <- gzrewind ops file ;; ret (f, false)
  | GEof => ret (file, false)                        (* gzeof is pure *)
  | GDirect => '(f, _) <- gzdirect ops gfuel file ;; ret (f, false)
  | GBuffer sz => '(f, r) <- gzbuffer ops file sz ;; ret (f, r <? 0)
  | GError => ret (file, false)                      (* gzerror is pure *)
  | GClearerr => f <- gzclearerr ops file ;; ret (f, false)
  | GFread sz n =>
      _ <- cell (VNone (sz * n)) ;; '(f, _, _) <- gzfread ops gfuel sz n file ;; close ;;; ret (f, false)
  | GClose => '(_, _) <- gzclose ops gfuel file ;; ret (None, false)
  | GVersion | GCompileFlags | GCrcTable | GZError _ => ret (file, false)
  end.

(** At most two operations, the second only if the first did not end the call. *)
Fixpoint run_ops (file : option G) (os : list gop) : M (option G * bool)%type :=
  match os with
  | [] => ret (file, false)
  | o :: os' =>
      '(file', stop) <- run_op file o ;;
      if stop then ret (file', true) else run_ops file' os'
  end.

(** musl's remove (src/stdio/remove.c, no SYS_unlink / SYS_rmdir on riscv64): the raw result. *)
Definition remove_path (path : list Z) : M Z :=
  r <- h_unlinkat hops path 0 ;;
  if r =? - EISDIR_N then h_unlinkat hops path AT_REMOVEDIR else ret r.

(** One [LLVMFuzzerTestOneInput]: 0, or -1 after a [goto exit].  The mode cell lives to the return. *)
Definition fuzz_one (d : list Z) : M Z :=
  rfd <- c_open ops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE ;;
  _ <- c_close ops (match rfd with inl fd => fd | inr _ => -1 end) ;;
  let pl := dec_plan d in
  m <- h_vla_open hops (VCopy (p_mode pl)) ;;
  file <- gzopen ops GZIO_NAME (upto_nul m) ;;
  '(file', stop) <- run_ops file (p_ops pl) ;;
  _ <- gzclose ops gfuel file' ;;
  _ <- remove_path GZIO_NAME ;;
  h_vla_close hops ;;;
  ret (if stop then -1 else 0).

(** "%d\n" of the adapter's [emit_printf]. *)
Fixpoint digits (fuel : nat) (n : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => acc
  | S f => if n <? 10 then (48 + n) :: acc else digits f (n / 10) ((48 + n mod 10) :: acc)
  end.
Definition dec_line (rc : Z) : list Z :=
  (if rc <? 0 then 45 :: digits 12 (- rc) [] else digits 12 rc []) ++ [10].

(** The calls, each judged: [bad] once a call returned anything but 0 or -1 (libFuzzer's contract). *)
Fixpoint run_calls (d : list Z) (n : nat) (bad : bool) : M bool :=
  match n with
  | O => ret bad
  | S n' =>
      rc' <- fuzz_one d ;; h_stdout hops (dec_line rc') ;;;
      run_calls d n' (bad || negb ((rc' =? 0) || (rc' =? -1)))
  end.

(** The adapter's [target_run] (src/ossfuzz_adapter.h, the build with the exit guard, as gzio_fuzzer's image
    has it at 0x163d4): [1 + (config[0] & 3)] calls over an aligned copy of the payload; 78
    (                      ) if a call returned anything but 0 or -1, else 0; 2 if the copy's malloc fails.
    The first call's atexit(              ) cannot fail (musl keeps its first 32 handlers in static storage),
    the guard acts only on an exit() inside a call, and gzio_fuzzer defines no LLVMFuzzerInitialize, so none of
    them is in the model. *)
Definition target_run (d : list Z) (cfg : list Z) : M Z :=
  let c := match cfg with [] => 0 | b :: _ => b end in
  let calls := Z.to_nat (Z.land c 3 + 1) in
  a <- (if zlen d =? 0 then ret (Some None)
        else p <- gmalloc ops (zlen d) ;; ret (match p with None => None | Some q => Some (Some q) end)) ;;
  match a with
  | None => ret 2
  | Some owned =>
      bad <- run_calls d calls false ;;
      gfree ops owned ;;;
      ret (if bad then 78 else 0)
  end.

End Harness.

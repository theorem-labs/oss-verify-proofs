(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation z64 := (Z_to_bv 64 0) (only parsing).
Notation RTP := (addr! (AddrU.d_builtin_tls + 0xc8))%Z (only parsing).           (* thread pointer (builtin_tls td         + 200) *)
Definition GLOBALS_TOP : Z := AddrU.img_hi.               (* every static datum lies below; the stack above *)

(* ================================================================= *)
(** ** musl's [struct _IO_FILE] (232 bytes) for the two static FILEs *)
(* ================================================================= *)
(** Offsets: flags 0 (u32), rpos 8, rend 16, close 24, wend 32, wpos 40,
    mustbezero_1 48, wbase 56, read 64, write 72, seek 80, buf 88, buf_size 96,
    prev 104, next 112, fd 120 (int), pipe_pid 124, lockcount 128, mode 136
    (int), lock 140 (int), lbf 144 (int), (pad 148), cookie 152, off 160,
    getln_buf 168, mustbezero_2 176, shend 184, shlim 192, shcnt 200,
    prev_locked 208, next_locked 216, locale 224.  The fields this program
    never changes are fixed to their image values (close = __stdio_close
           , seek = __stdio_seek        , rpos = rend = read = prev = next =
    pipe_pid = lockcount = 0, lock = -1); [tail] = the 80 bytes from [cookie]. *)
Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 AddrU.f___stdio_close);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 z64; C8 (Z_to_bv 64 wbase); C8 z64;
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 AddrU.f___stdio_seek); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 z64; C8 z64; C4 (Z_to_bv 64 fd); C4 z64; C8 z64; C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 z64;
   CB 80 tail].

Notation RSTDOUT := AddrU.d___stdout_FILE%Z (only parsing).       (* __stdout_FILE *)
Notation RSTDOUT_BUF := (addr! (AddrU.d_stdout__buf + 0x8))%Z (only parsing).   (* its buffer (buf+UNGET), 1024 bytes; end         *)
Notation RSTDERR := AddrU.d___stderr_FILE%Z (only parsing).       (* __stderr_FILE *)
Notation RSTDERR_BUF := AddrU.d_stdout__buf%Z (only parsing).   (* stderr's (zero-size) buf pointer = its UNGET area + 8 *)
Notation F_STDOUT_WRITE := AddrU.f___stdout_write%Z (only parsing).
Notation F_STDIO_WRITE := AddrU.f___stdio_write%Z (only parsing).

(** [__stdout_FILE] and its buffer as Spec/Stdio's [stdout_st] abstracts them:
    write mode active <-> wend = buf+1024, wbase = buf, wpos = buf + |so_buf|
    (else all three 0); [so_buf] = the bytes from wbase; lbf = '\n' or -1;
    write = __stdout_write until the first call, then __stdio_write;
    flags: F_NOWR (8) and F_SVB (64) clear. *)
Definition stdout_file (m : word -> option byte) (so : stdout_st) : Prop :=
  exists (flags mode : word) (tail bufbytes : list byte),
    rw_cells psegs m RSTDOUT
      (file_cells flags
         (if so_active so then RSTDOUT_BUF + 1024 else 0)%Z
         (if so_active so then RSTDOUT_BUF + zlength (so_buf so) else 0)%Z
         (if so_active so then RSTDOUT_BUF else 0)%Z
         (if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE)
         RSTDOUT_BUF 1024 1 mode
         (if so_lbf_nl so then 10 else 0xffffffff)%Z tail)
    /\ Z.land (bv_unsigned flags) 72 = 0%Z
    /\ rw_cells psegs m RSTDOUT_BUF [CB 1024 bufbytes]
    /\ firstn (length (so_buf so)) bufbytes = to_bytes (so_buf so)
    /\ (zlength (so_buf so) <= 1024)%Z
    /\ (so_active so = false -> so_buf so = []).

(** [__stderr_FILE]: unbuffered (buf_size 0, lbf -1, write = __stdio_write);
    between stdio calls wpos = wbase (0 before first use, the buffer address after). *)
Definition stderr_file (m : word -> option byte) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells psegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail).

(** stack-protector cells: the GOT slot holding &__stack_chk_guard, and the guard
    (Plain/F_syscalls.got_ssp =        , ssp_guard =        ) *)
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].

(* ================================================================= *)
(** ** __stdio_exit (       ): the statement assumed by Exit.v's [exit_spec],
    proved in Plain/F_stdio_exit.v *)
(* ================================================================= *)
(** Called from [exit] with the open-file list empty (ofl_head         = 0;
    [__ofl_lock] -> [__lock] returns at once since libc.need_locks = 0),
    __stdin_used = the weak dummy 0 (       ), __stdout_used (       ) ->
    __stdout_FILE, __stderr_used (       ) -> __stderr_FILE; both have
    lock = -1 (no __lockfile) and rpos = rend (no seek); stderr has
    wpos = wbase; stdout is flushed through f->write(f,0,0) iff wpos != wbase,
    which is Spec/Stdio's [stdout_exit_flush] (ioctl TIOCGWINSZ on the first
    write, then the writev retry loop of [__stdio_write]).  Stack:
    __stdio_exit 16 + __stdout_write 32 + __stdio_write 112.  The
    canary-protected callees read __stack_chk_guard through GOT        . *)
Section StdioExitStatement.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Definition stdio_exit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (guard : word) (m : word -> option byte) (s : St) : unit -> St -> machine_state -> Prop :=
    fun _ s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 so' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, AddrU.d___stdout_used); (RSTDOUT_BUF, (addr! (AddrU.d_stdout__buf + AddrU.dz_stdout__buf)))]%Z m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ s' = set_so so' s
      /\ stdout_file m' so' /\ so_buf so' = []
      /\ stderr_file m'
      /\ rw_cells psegs m' got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m' ssp_guard [C8 guard].

  Definition stdio_exit_spec_stmt : Prop :=
    forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (s : St) (guard : word)
           (cdt thr sec : byte) (tm1 : word),
      stk psegs m lo (bv_unsigned sp) ->
      rw_cells psegs m AddrU.d___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->   (* libc: need_locks = 0 *)
      rw_cells psegs m AddrU.d_ofl_head [C8 z64] ->                                            (* ofl_head = 0 *)
      rw_cells psegs m AddrU.d_dummy_file [C8 z64] ->                                            (* __stdin_used (dummy) = 0 *)
      rw_cells psegs m AddrU.d___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] ->                          (* __stdout_used *)
      rw_cells psegs m AddrU.d___stderr_used [C8 (Z_to_bv 64 RSTDERR)] ->                          (* __stderr_used *)
      stdout_file m (get_so s) -> stderr_file m ->
      rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells psegs m ssp_guard [C8 guard] ->   (* canary *)
      mem_inv psegs m ->
      tp = Z_to_bv 64 RTP ->
      (lo <= bv_unsigned sp - 160)%Z -> (GLOBALS_TOP <= lo)%Z ->
      (bv_unsigned sp < 2^47)%Z ->                      (* spec 2026-09: writev's access_ok (TASK_SIZE) *)
      implM psegs (stdout_exit_flush get_so set_so) s
            (stdio_exit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo guard m s)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f___stdio_exit_needed) fc None m (seg_rom psegs)).
End StdioExitStatement.

(*                           (              M2,                   ): D17b/DUAU/Tr2/Sp/A_mnDiagA.v = the M2 route port of the
   11-15 Both text D17b/Both/DUA/Sp/A_mnDiagA.v (unreplayed       copy, md5                                 ; replay 0):
              +                 (                ) for the module paths;                +                 changed nothing and
   printed no REVIEW line (no image literal). Statements unchanged. The format / message addresses A_FMT_* / A_MSG_* are
   AddrAU.a_main_2 .. a_main_8, checked BY CONTENT in the AU ELF (                  , as for the AU StderrW0A): each holds the
   string its comment names, with the lengths the fwrite rows use (19 / 31 / 31 without the NUL). The 11-15 comment's two raw
   trampoline addresses are written by symbol. Its AU import                         is placed (l0bu). *)
(* reloc14 634cb5c3cf4c68c800157b681043c021 *)
(*        (J2-F, main() on ASan, statements r0,           ): main's seven diagnostics on stderr, through ASan's
   interceptors, as two call contracts in the footprint form over the driver's io (Spec/Driver.io_S psa_so set_so_psa):
   - afprintf_diag_stmtA: fprintf(stderr, fmt, arg) at __interceptor_trampoline_fprintf + 0 for the usage,
     cannot-open, read-error and too-big messages (Driver.s_diag's stderr_fprintf);
   - afwrite_diag_stmtA: fwrite(msg, len, 1, stderr) at __interceptor_trampoline_fwrite + 0 for the
     out-of-memory, short-header and config-overrun messages (s_diag's stderr_fwrite).
   The twins of U's DU/Pf/F_printf_iface.fprintf_diag_stmt / fwrite_diag_stmt. The J2 walk takes both as hypotheses;
   discharging them is J2-F. Statements only. The posts free every register but the frame ones and leave the
   memory changed only in the stack window, stderr's FILE and errno.
           (B7,           item 2,           ): afdiag_pre takes stderr_wfile0A (DUA/StderrW0A, U's stderr_wfile0) for
   stderr_file and the stack-protector cells; afdiag_post returns stderr_wfile0A. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

(** the formats and the literal messages (.rodata) *)
Definition A_FMT_USAGE : Z := AddrAU.a_main_2.   (* "usage: %s INPUT\n" *)
Definition A_FMT_OPEN : Z := AddrAU.a_main_8.    (* "cli: cannot open %s\n" *)
Definition A_FMT_READ : Z := AddrAU.a_main_5.    (* "cli: read error on %s\n" *)
Definition A_FMT_BIG : Z := AddrAU.a_main_6.     (* "cli: input >= %u bytes, refused\n" (AU ELF by content; the 11-15 comment said %d) *)
Definition A_MSG_OOM : Z := AddrAU.a_main_7.     (* "cli: out of memory\n", 19 bytes *)
Definition A_MSG_SHORT : Z := AddrAU.a_main_3.   (* "cli: input shorter than header\n", 31 bytes *)
Definition A_MSG_OVER : Z := AddrAU.a_main_4.    (* "cli: config_len overruns input\n", 31 bytes *)

(** the stack below the call's sp either call may use (an upper bound: the interceptor's frame, musl's vfprintf /
    fwrite and printf_core, the write path) *)
Definition AFDIAG_STK : Z := 16384.

(** a %s argument: a NUL-free string in the stack or a heap block, addressable, apart from the stack window *)
Definition afdiag_str (RNG : footprint) (m : word -> option byte) (p : Z) (s : list Z) (lo sp : Z) : Prop :=
  bytes_at psegs m p (map (Z_to_bv 8) s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ zlength s < 2 ^ 30
  /\ shz psegs m p (zlength s + 1)
  /\ rng RNG p (zlength s + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG p (zlength s + 1)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (zlength s + 1)   (*         B7 gap 3 (b) *)
  /\ str_slackA RNG m p (p + zlength s + 1)   (*         B7 gap 4: the bytes strnlen reads past the NUL *)
  /\ sp <= p   (*         B7 gap 4: above the caller's frame (argv), where printf_common's HighMem case reads it *)
  /\ AddrAU.img_hi <= p /\ p + zlength s + 1 <= 2 ^ 47.

(** fprintf's arguments per message: a1 = the format, a2 = the argument *)
Definition afprintf_args (RNG : footprint) (d : Driver.diag_msg) (m : word -> option byte) (a1 a2 : word)
    (lo sp : Z) : Prop :=
  match d with
  | Driver.DUsage s => a1 = wz A_FMT_USAGE /\ afdiag_str RNG m (bv_unsigned a2) s lo sp
  | Driver.DCannotOpen s => a1 = wz A_FMT_OPEN /\ afdiag_str RNG m (bv_unsigned a2) s lo sp
  | Driver.DReadError s => a1 = wz A_FMT_READ /\ afdiag_str RNG m (bv_unsigned a2) s lo sp
  | Driver.DTooBig => a1 = wz A_FMT_BIG /\ a2 = wz 67108864
  | _ => False
  end.

(** fwrite's arguments per message: a0 = the message, a1 = its length, a2 = 1 *)
Definition afwrite_args (d : Driver.diag_msg) (a0 a1 a2 : word) : Prop :=
  a2 = wz 1
  /\ match d with
     | Driver.DOom => a0 = wz A_MSG_OOM /\ a1 = wz 19
     | Driver.DShortHdr => a0 = wz A_MSG_SHORT /\ a1 = wz 31
     | Driver.DCfgOverrun => a0 = wz A_MSG_OVER /\ a1 = wz 31
     | _ => False
     end.

Section MnDiag. Context {rc : runConstT}.

  (** back at ra with the frame registers; the memory changed only in the stack window, stderr's FILE and errno;
      stderr's FILE still stderr_wfile0A (        B7: both calls leave it so, and a later diagnostic needs it), the
      stack window's shadow still zero *)
  Definition afdiag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
      (m : word -> option byte) (s : PStateA) (RNG : footprint)
      (_u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    s' = s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
    /\ exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
              (m' : word -> option byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232); (RERRNO_A, RERRNO_A + 4)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0A m' /\ (exists errv, rw_cells psegs m' RERRNO_A [C4 errv])
      /\ stk_shz0 psegs m' (bv_unsigned sp) AFDIAG_STK.

  (** what either call finds: stderr's FILE (        B7: stderr_wfile0A, U's stderr_wfile0: with stderr_file only, a
      FILE with F_NOWR, or with room in its write window, gets no write while io_diag writes), errno, the
      stack-protector cells (musl's vfprintf / __stdio_write read the guard through the GOT), the runtime cells, a
      HighMem stack with AFDIAG_STK bytes below sp whose shadow is zero and writable, and the footprint of the stack
      window, its shadow and the image *)
  Definition afdiag_pre (RNG : footprint) (sp tp : word) (lo : Z) (m : word -> option byte) : Prop :=
    stderr_wfile0A m /\ (exists errv, rw_cells psegs m RERRNO_A [C4 errv])
    /\ (exists canary, ssp_cells m canary)
    /\ cli_strs_okA m   (*         B7 gap 3: the formats' and messages' shadow, which the interceptors read-check *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - AFDIAG_STK /\ HIGHMEM_LO <= lo
    /\ bv_unsigned sp <= 2 ^ 47
    /\ stk_shz0 psegs m (bv_unsigned sp) AFDIAG_STK /\ stk_shw psegs m (bv_unsigned sp) AFDIAG_STK
    /\ tp = wz RATP_A
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG (shadow_of lo) (shadow_of (bv_unsigned sp) - shadow_of lo)
    /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
    /\ rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).

  (** fprintf(stderr, fmt, arg) against the io's diagnostic *)
  Definition afprintf_diag_stmtA : Prop :=
    forall (d : Driver.diag_msg) (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
      afdiag_pre RNG sp tp lo m -> a0 = wz RSTDERR -> afprintf_args RNG d m a1 a2 lo (bv_unsigned sp) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->   (*         B7 gap 6: printf_core asks the rounding mode *)
      implMDA RNG (Driver.io_diag (Driver.io_S psa_so set_so_psa) d) s
        (afdiag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m s RNG)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAU.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegs)).

  (** fwrite(msg, len, 1, stderr) against the io's diagnostic *)
  Definition afwrite_diag_stmtA : Prop :=
    forall (d : Driver.diag_msg) (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
      afdiag_pre RNG sp tp lo m -> a3 = wz RSTDERR -> afwrite_args d a0 a1 a2 ->
      implMDA RNG (Driver.io_diag (Driver.io_S psa_so set_so_psa) d) s
        (afdiag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m s RNG)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAU.f___interceptor_trampoline_fwrite) fc None m (seg_rom psegs)).
End MnDiag.

(*                        (              ,                    /       ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/D6A/CalleeFw6a.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/D6A/CalleeFw6a.v (            unreplayed edition, md5
   cde234caa11844218e0bfb6c98774f8b) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* reloc14 fd1a43cd67cc6c59b95631ebc2b39e68 *)
(* mmap-port (A-RT fwrite, the start of (d),           ;          's              , option (a), and the footprint rule
         ): the call contract of the program's fwrite(p, 1, n, stdout) through ASan's interceptor
   (__interceptor_trampoline_fwrite, one `j` into ___interceptor_fwrite), over the set-16 dsl ASan image, in the
   footprint form over the stdio model: implAM RNG (Spec/Stdio.stdout_fwritex get_so set_so bs) st Q, for any program
   state St that carries stdout_st (with St := DUA/ModelA.PStateA this is D6A/ImplA.implMDA up to the footprint
   argument of Q). The interceptor calls REAL(fwrite) = musl's fwrite, then checks the read of [p, p + n) (its
   shadow must be clean, which the premises give). stdout's FILE may be in either state (the first output of the
   program finds write mode off). Statements only: the proof is D6A/AsanFwrite6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Abbreviation A6A_FWRITE_TR := AddrAU.f___interceptor_trampoline_fwrite%Z.

(** the stack below the call's sp that the call may use: the interceptor's frame 2128 + musl's fwrite 64 +
    __fwritex's OUT_DEPTH 2368 = 4560, rounded up *)
Definition FW_STK : Z := 4608.

Section FW. Context {rc : runConstT}.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

(** returns n; the frame registers kept; the memory changes only in the stack window, stdout's FILE and its buffer;
    stdout's FILE is stdout_file of the new state *)
Definition fwrite6a_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n lo : Z) (canary : word) (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ stdout_file m' (get_so st')
    /\ ssp_cells m' canary.

(** fwrite(p, 1, n, stdout), 1 <= n < 2^31, from a HighMem stack with FW_STK bytes below sp. Premises:
    - the runtime cells the interceptor and musl read (AsanW/Stdio_kit.ashenv: the .got slots, asan_inited, the shadow
      base, REAL(fwrite) = musl's fwrite, ...), the stack-protector cells, stdout's FILE;
    - the             bytes, its shadow zero (shz) with an addressable shadow window (Callee6a.asan_win), apart from
      the stack window, the FILE and the buffer;
    - stdout's buffer region clean (Stdio_kit.rclean RBstdout: shadow zero over [        ,         ) and its
      64-aligned window writable): __fwritex copies into it through ASan's memcpy interceptor;
    - the footprint: the stack window, the image (the FILE, the buffer and the runtime cells lie there), the source
      and its shadow window, the buffer's shadow window *)
Definition fwrite_run6a : Prop :=
  (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (bs : list Z) (p lo : Z) (canary : word),
    stdout_file m (get_so st) ->
    bytes_at asegs m p (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs < 2^31 ->
    a0 = Z_to_bv 64 p -> a1 = Z_to_bv 64 1 -> a2 = Z_to_bv 64 (zlength bs) -> a3 = Z_to_bv 64 RSTDOUT ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FW_STK -> KHIGH <= lo -> bv_unsigned sp < 2^47 ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m ->
    (p + zlength bs <= lo \/ bv_unsigned sp <= p) ->
    (p + zlength bs <= RSTDOUT \/ RSTDOUT + 232 <= p) ->
    (p + zlength bs <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= p) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz Segs6a.s6a_segs m p (zlength bs) -> Callee6a.asan_win m p (zlength bs) ->
    rclean m RBstdout ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG p (zlength bs) ->
    CalleeF6a.win_shad_rng RNG p (zlength bs) -> rrng RNG RBstdout ->
    implAM RNG (stdout_fwritex get_so set_so bs) st
      (fwrite6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (zlength bs) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_FWRITE_TR) fc None m (seg_rom asegs)).

End FW.

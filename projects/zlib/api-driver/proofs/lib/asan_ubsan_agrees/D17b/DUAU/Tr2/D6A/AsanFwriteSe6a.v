(*            (shared C5               , rules               ):                                  ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier; AUTO AddrAU.f____interceptor_fwrite (line 106); REVIEW line 136 -> (AddrAU.f____interceptor_fwrite + 0x5c) in a ret_pc_even rewrite (the placed twin AsanFwrite6a's form: this walk keeps the return pc as that sum). Code offsets are kept because             marks the function equal (api-driver.asan vs 17b); data values by the       lemma / definition they meet (Stdio_kit.ashsafe_cons_high,                  got_ssp / ssp_guard). (Line numbers as in the retarget_r5 report.) Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 b8e438cb09ee262b3ca44f3e8b2dc9b6 *)
(*         (B7 AFWR,           , DEV): the call contract of main's fwrite(msg, len, 1, stderr) through ASan's interceptor
   (__interceptor_trampoline_fwrite, one `j` into ___interceptor_fwrite), over the set-16 dsl ASan image, in the
   footprint form over the stdio model: implAM RNG (Spec/Stdio.stdio_write 2 [] bs) st, which is Driver.s_diag's
   stderr_fwrite bs for 0 < |bs|. The twin of                             +                  (stdout): the trampoline's
   `j`; the interceptor's prologue to REAL(fwrite) (AsanW/I_fwrite.fwrite_i_pre); musl's fwrite on stderr
   (D6A/AFwriteSeA.fwrite_seA, stderr in either state of DUA/StderrW0A.stderr_wfile0A); the interceptor's read check
   of [msg, msg + len) (size = len, the count 1: I_fwrite.fwrite_i_post with res = 1, N = len) and its epilogue. The
   message's region for the kit is its 64-aligned hull, from shz / asan_win (AsanFwrite6a.rclean_of_shz_win). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_stdio_write. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_gen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_stdout_write. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require I_fwrite.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanFwrite6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwxSeA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwriteSeA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).
Module IF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_fwrite.
Module FW6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanFwrite6a.

Abbreviation A6A_FWRITE_TR_SE := AddrAU.f___interceptor_trampoline_fwrite%Z.

(** the stack below the call's sp that the call may use: the interceptor's frame 2128 + musl's fwrite 64 +
    __fwritex's OUT_DEPTH 2368 = 4560, rounded up (CalleeFw6a.FW_STK's) *)
Definition FW_STK_SE : Z := 4608.

Section CANSEC1. Context {rc : runConstT}.

Section FWSE.
  Context {St : Type}.

  (** returns 1; the frame registers kept; the memory changes only in the stack window and stderr's FILE; the FILE
      at its zero-size buffer *)
  Definition fwrite_se6a_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (flags : word) (tail : list byte) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mode : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' RSTDERR (file_cells flags RSTDERR_BUF RSTDERR_BUF RSTDERR_BUF F_STDIO_WRITE RSTDERR_BUF 0 2 mode
                                      0xffffffff tail)
      /\ ssp_cells m' canary /\ st' = st.

  Theorem fwrite_run_seA :
    forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (p lo : Z) (canary : word)
           (flags mode : word) (e wend : Z) (tail : list byte),
      rw_cells asegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail) ->
      Z.land (bv_unsigned flags) 40 = 0 -> (wend = 0 \/ (wend = RSTDERR_BUF /\ e = RSTDERR_BUF)) -> 0 <= e < 2^63 ->
      bytes_at asegs m p (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs < 2^31 ->
      a0 = Z_to_bv 64 p -> a1 = Z_to_bv 64 (zlength bs) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 RSTDERR ->
      stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FW_STK_SE -> KHIGH <= lo -> bv_unsigned sp <= 2^47 ->
      ssp_cells m canary -> mem_inv asegs m -> ashenv m ->
      (p + zlength bs <= lo \/ bv_unsigned sp <= p) ->
      (p + zlength bs <= RSTDERR \/ RSTDERR + 232 <= p) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz Segs6a.s6a_segs m p (zlength bs) -> Callee6a.asan_win m p (zlength bs) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG p (zlength bs) ->
      CalleeF6a.win_shad_rng RNG p (zlength bs) ->
      implAM RNG (stdio_write (St:=St) 2 [] bs) st
        (fwrite_se6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags tail lo canary m st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A6A_FWRITE_TR_SE) fc None m (seg_rom asegs)).
  Proof.
    intros until tail.
    intros FC FL40 WST E63 SRC BYT LS A0 A1 A2 A3 ST LO KH SP47 SSP MI ENV SEPS1 SEPS2 SHZ AWIN
      RSTK RIMG RSRC RWIN.
    unfold FW_STK_SE in LO.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (P0 : 0 <= p) by (destruct SRC as [? _]; lia).
    destruct (FW6.rclean_of_shz_win m p (zlength bs) P0 ltac:(lia) SHZ AWIN) as (RS1 & P47).
    set (rs := mkRegion p (p + zlength bs) (64 * (p / 64)) (64 * ((p + zlength bs + 63) / 64))) in *.
    assert (IN1 : inreg rs p (zlength bs)) by (unfold inreg, rs; cbn; lia).
    assert (RSH1 : rrng RNG rs) by (unfold rrng, rs; cbn [r_rlo r_rhi]; exact RWIN).
    assert (BP : bv_unsigned a0 = p) by (subst a0; apply MState.unsigned_lit; lia).
    assert (ENV0 := ENV). destruct ENV0 as (GOT0 & _ & SHB0 & INI0 & LAY0 & _ & _ & _ & _ & RFW0 & _).
    pose proof (rw_cells_bound _ _ _ _ FC) as BF. cbn [cells_size file_cells csize Nat.add] in BF.
    (* the trampoline's j, then the interceptor's prologue to REAL(fwrite) *)
    eapply implAM_evt with (P := IF.fwrite_i_mid ra sp gp tp s0 s1 a0 a1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).
    { eapply evtF_cut with
        (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 AddrAU.f____interceptor_fwrite) fc None m (seg_rom asegs)).
      { zstep. apply evtF_done. reflexivity. }
      intros ms' ->.
      eapply IF.fwrite_i_pre; [exact MI | exact ST | lia | exact KH | exact INI0 | exact RFW0 | exact RIMG | exact RSTK]. }
    intros ms1 (t0' & t1' & t2' & x14 & x15 & x16 & x17 & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1 & STM1 & FR1 & INI1).
    (* musl's fwrite on stderr *)
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 2128)) = bv_unsigned sp - 2128)
      by (apply MState.unsigned_lit; unfold KHIGH in KH; lia).
    assert (FC1 : rw_cells asegs m1 RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail))
      by (eapply rw_cells_transport; [exact FC | exact MU1 | exact WM1 | cbn [cells_size file_cells csize Nat.add disjoint_from];
          unfold KHIGH in KH; lia]).
    pose proof (FW6.ssp_cells_transport _ _ _ _ SSP MU1 WM1 ltac:(cbn; unfold KHIGH in KH; lia) ltac:(cbn; unfold KHIGH in KH; lia)) as SSP1.
    assert (SRC1 : bytes_at asegs m1 p (zb bs))
      by (eapply bytes_at_transport; [exact SRC | exact MU1 | cbn; rewrite zb_length; unfold zlength in *; unfold KHIGH in KH; lia]).
    xport_env ENV MU1 WM1 as ENV1. xport_reg RS1 MU1 WM1 as RS11.
    eapply implAM_post_evt''.
    { eapply (fwrite_seA RNG) with (lo := lo) (canary := canary) (flags := flags) (mode := mode) (e := e) (wend := wend) (tail := tail);
        [ exact FC1 | exact FL40 | exact WST | exact E63
        | rewrite BP; exact SRC1 | exact BYT | exact LS
        | exact A1 | exact A2 | exact A3
        | rewrite ESP; exact ST1 | rewrite ESP; unfold FWRITE_SE_DEPTHA, OUT_DEPTH; lia | unfold GLOBALS_TOP, KHIGH in *; lia
        | rewrite ESP; lia
        | exact SSP1 | exact MI1
        | rewrite BP, ESP; lia | rewrite BP; exact SEPS2
        | rewrite ESP; eapply rng_sub; [exact RSTK | lia | lia] | exact RIMG | rewrite BP; exact RSRC
        | rewrite BP; lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & md2 & m2 & -> & MU2 & WM2
                     & MI2 & ST2 & FC2 & SSP2 & ->).
    rewrite ESP in MU2, ST2.
    rewrite (ret_pc_even (AddrAU.f____interceptor_fwrite + 0x5c)) by (cbn; lia).
    (* the interceptor's read check of [p, p + len) and its epilogue *)
    assert (W2 : disjoint_from [(lo, bv_unsigned sp - 2128); (RSTDERR, RSTDERR + 232)]
                   (bv_unsigned sp - 2128) (bv_unsigned sp - 56 - (bv_unsigned sp - 2128))) by (cbn; unfold KHIGH in KH; lia).
    pose proof (stk_transport_disjoint asegs _ _ _ _ _ STM1 MU2 WM2 W2) as STM2.
    assert (FR2 : rw_cells asegs m2 (bv_unsigned sp - 56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      by (eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 | cbn; unfold KHIGH in KH; lia]).
    xport_env ENV1 MU2 WM2 as ENV2. xport_reg RS11 MU2 WM2 as RS12.
    destruct ENV2 as (GOT2 & _ & SHB2 & _ & LAY2 & _).
    destruct RS12 as [(UNP2 & HULL2 & WR2 & APP2) _]. unfold rs in UNP2, HULL2, WR2, APP2. cbn [r_lo r_hi r_rlo r_rhi] in *.
    subst a0 a1 a2 a3.
    eapply evtF_mono.
    { eapply (IF.fwrite_i_post RNG) with (size := zlength bs) (N := zlength bs) (RLO := 64 * (p / 64)) (RHI := 64 * ((p + zlength bs + 63) / 64));
        first [ exact MI2 | exact ST2 | exact STM2 | exact FR2 | lia | exact KH | exact GOT2 | exact SHB2 | exact LAY2 | reflexivity
              | rewrite MState.unsigned_lit by lia; first [exact APP2 | exact UNP2 | exact WR2 | unfold hull64 in HULL2; lia]
              | exact APP2 | exact UNP2 | exact WR2 | unfold hull64 in HULL2; lia
              | exact RIMG | exact RSTK | exact RSH1 | unfold rrng, rs in RSH1; cbn [r_rlo r_rhi] in RSH1; exact RSH1 ]. }
    cbv beta. intros ms3 PO3.
    destruct PO3 as (t0x & t1x & t2x & a1x & a2x & a3x & a4x & a5x & a6x & a7x & t3x & t4x & t5x & t6x & m3 & -> & MU3 & WM3 & MI3 & ST3).
    unfold fwrite_se6a_post. exists t0x, t1x, t2x, a1x, a2x, a3x, a4x, a5x, a6x, a7x, t3x, t4x, t5x, t6x, md2, m3.
    split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m3); [| apply (munch_trans _ m1 m2 m3)].
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    split.
    { eapply rw_cells_transport; [exact FC2 | exact MU3 | exact WM3 | cbn [cells_size file_cells csize Nat.add disjoint_from];
        unfold KHIGH in KH; lia]. }
    split; [| reflexivity].
    eapply FW6.ssp_cells_transport; [exact SSP2 | exact MU3 | exact WM3 | cbn; unfold KHIGH in KH; lia | cbn; unfold KHIGH in KH; lia].
  Qed.
End FWSE.
End CANSEC1.

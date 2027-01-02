(*                      (                     ,                   ; api r2         , ASan+UBSan pin         , lps         ):
                                    =               r9 (                        , TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay
   lines): module paths D17b.DUA -> D17b.DUAU, AddrA -> AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked
   against the AU image. The ASan headers follow. *)
(*                         (claim              , FWR; RULING     names kept): r2 port of the 11-15        
   D17b/D6A/AsanFwrite6a.v (replay-free) to D17b/DUA/Tr2/D6A/AsanFwrite6a.v = relabel_a1 + repath_a1 (2 symbol + offset
   relabels, __interceptor_fwrite) and, by meaning, ssp_cells_transport's two cells: the .got slot of __stack_chk_guard
   (addr! got_ssp) and the guard (AddrAU.d___stack_chk_guard), F_syscalls' got_ssp / ssp_guard (the proof unfolds both).
   Lib/AddrEval imported for addr!. fwrite_run6a_ok : CalleeFw6a.fwrite_run6a ... is the census's FWR. *)
(* reloc14 d7d2ef7e49dc90a4b242fd0a9eb440d6 *)
(* mmap-port (A-RT fwrite, the start of (d),           ): D6A/CalleeFw6a.fwrite_run6a. The trampoline's `j`; the
   interceptor's prologue to REAL(fwrite) (AsanW/I_fwrite.fwrite_i_pre, the u2 walk relocated to s16); musl's fwrite
   (D6A/AFwriteSoA.fwrite_soA, stdout in either state); the interceptor's read check of [p, p + n) and epilogue
   (I_fwrite.fwrite_i_post). The source's region for the kit is its 64-aligned hull, built from shz / asan_win as in
   D6A/AsanMemset6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls F_printf_iface F_stdio_write F_fwritex_gen F_stdout_write StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require I_fwrite.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a Callee6a CalleeF6a AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwxSoA AFwriteSoA CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).
Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemset6a.
Module IF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_fwrite.

Section CANSEC1. Context {rc : runConstT}.

Lemma stdout_file_transport : forall W m m' so, stdout_file m so -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W RSTDOUT 232 -> disjoint_from W RSTDOUT_BUF 1024 -> stdout_file m' so.
Proof.
  intros W m m' so (fl & md & tl & bb & FC & FL & BUF & BP & BL & IN) MU WM D1 D2.
  exists fl, md, tl, bb. split; [|split; [exact FL|split; [|split; [exact BP| split; [exact BL| exact IN]]]]].
  - eapply rw_cells_transport; [exact FC | exact MU | exact WM | cbn [cells_size file_cells csize Nat.add]; exact D1].
  - eapply rw_cells_transport; [exact BUF | exact MU | exact WM | cbn [cells_size csize Nat.add]; exact D2].
Qed.

Lemma ssp_cells_transport : forall W m m' c, ssp_cells m c -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (addr! got_ssp) 8 -> disjoint_from W AddrAU.d___stack_chk_guard 8 -> ssp_cells m' c.
Proof.
  intros W m m' c [G1 G2] MU WM D1 D2. unfold got_ssp, ssp_guard in *. split.
  - eapply rw_cells_transport; [exact G1 | exact MU | exact WM | exact D1].
  - eapply rw_cells_transport; [exact G2 | exact MU | exact WM | exact D2].
Qed.

(* the source's region for the kit: the 64-aligned hull of [P, P + n), clean by shz / asan_win *)
Lemma rclean_of_shz_win : forall m P n, 0 <= P -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz Segs6a.s6a_segs m P n -> Callee6a.asan_win m P n ->
  rclean m (mkRegion P (P + n) (64 * (P / 64)) (64 * ((P + n + 63) / 64))) /\ P + n + 8 <= 2 ^ 47.
Proof.
  intros m P n H0 Hn SHZ (AMR & NSZ & WIN).
  pose proof AMR as AMR'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AMR'.
  destruct (MS6.am_win m P n H0 Hn ltac:(lia) WIN) as (HULL & WR).
  split; [|lia].
  unfold rclean. cbn [r_lo r_hi r_rlo r_rhi]. split; [|lia].
  unfold shclean. split; [|split; [exact HULL|split; [exact WR|]]].
  - apply MS6.am_unpoisoned_of_shz; [lia | lia | lia | exact SHZ].
  - apply MS6.am_app_blk; [lia | exact AMR].
Qed.

Section FW.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Theorem fwrite_run6a_ok : fwrite_run6a get_so set_so.
  Proof.
    intros GS SS. intros until canary.
    intros SOF SRC BYT LS A0 A1 A2 A3 ST LO KH SP47 SSP MI ENV SEPS1 SEPS2 SEPS3 SHZ AWIN RB1
      RSTK RIMG RSRC RWIN RBUF.
    unfold FW_STK in LO.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (P0 : 0 <= p) by (destruct SRC as [? _]; lia).
    destruct (rclean_of_shz_win m p (zlength bs) P0 ltac:(lia) SHZ AWIN) as (RS1 & P47).
    set (rs := mkRegion p (p + zlength bs) (64 * (p / 64)) (64 * ((p + zlength bs + 63) / 64))) in *.
    assert (IN1 : inreg rs p (zlength bs)) by (unfold inreg, rs; cbn; lia).
    assert (RSH1 : rrng RNG rs) by (unfold rrng, rs; cbn [r_rlo r_rhi]; exact RWIN).
    assert (BP : bv_unsigned a0 = p) by (subst a0; apply MState.unsigned_lit; lia).
    assert (ENV0 := ENV). destruct ENV0 as (GOT0 & _ & SHB0 & INI0 & LAY0 & _ & _ & _ & _ & RFW0 & _).
    (* the trampoline's j, then the interceptor's prologue to REAL(fwrite) *)
    eapply implAM_evt with (P := IF.fwrite_i_mid ra sp gp tp s0 s1 a0 a1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).
    { eapply evtF_cut with
        (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 AddrAU.f____interceptor_fwrite) fc None m (seg_rom asegs)).
      { zstep. apply evtF_done. reflexivity. }
      intros ms' ->.
      eapply IF.fwrite_i_pre; [exact MI | exact ST | lia | exact KH | exact INI0 | exact RFW0 | exact RIMG | exact RSTK]. }
    intros ms1 (t0' & t1' & t2' & x14 & x15 & x16 & x17 & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1 & STM1 & FR1 & INI1).
    (* musl's fwrite *)
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 2128)) = bv_unsigned sp - 2128)
      by (apply MState.unsigned_lit; unfold KHIGH in KH; lia).
    assert (D1 : disjoint_from [(bv_unsigned sp - 2144, bv_unsigned sp)] RSTDOUT 232) by (cbn; unfold KHIGH in KH; lia).
    assert (D2 : disjoint_from [(bv_unsigned sp - 2144, bv_unsigned sp)] RSTDOUT_BUF 1024) by (cbn; unfold KHIGH in KH; lia).
    pose proof (stdout_file_transport _ _ _ _ SOF MU1 WM1 D1 D2) as SOF1.
    pose proof (ssp_cells_transport _ _ _ _ SSP MU1 WM1 ltac:(cbn; unfold KHIGH in KH; lia) ltac:(cbn; unfold KHIGH in KH; lia)) as SSP1.
    assert (SRC1 : bytes_at asegs m1 p (zb bs))
      by (eapply bytes_at_transport; [exact SRC | exact MU1 | cbn; rewrite zb_length; unfold zlength in *; unfold KHIGH in KH; lia]).
    xport_env ENV MU1 WM1 as ENV1. xport_reg RS1 MU1 WM1 as RS11. xport_reg RB1 MU1 WM1 as RB11.
    eapply implAM_post_evt''.
    { eapply (fwrite_soA get_so set_so GS SS RNG rs) with (lo := lo) (canary := canary);
        [ exact SOF1 | rewrite BP; exact SRC1 | exact BYT | exact LS
        | exact A1 | exact A2 | exact A3
        | rewrite ESP; exact ST1 | rewrite ESP; unfold FWRITE_SO_DEPTHA, OUT_DEPTH; lia | unfold GLOBALS_TOP, KHIGH in *; lia
        | rewrite ESP; lia
        | exact SSP1 | exact MI1
        | rewrite BP, ESP; lia | rewrite BP; exact SEPS2 | rewrite BP; exact SEPS3
        | exact KH | exact ENV1 | exact RS11 | rewrite BP; exact IN1 | exact RB11
        | rewrite ESP; eapply rng_sub; [exact RSTK | lia | lia] | exact RIMG | rewrite BP; exact RSRC
        | eapply rng_sub; [exact RIMG | cbn; lia | cbn; lia] | eapply rng_sub; [exact RIMG | cbn; lia | cbn; lia]
        | exact RSH1 | exact RBUF
        | rewrite BP; lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & SOF2 & SSP2 & SRC2).
    rewrite ESP in MU2, ST2.
    rewrite (ret_pc_even (AddrAU.f____interceptor_fwrite + 0x5c)) by (cbn; lia).
    (* the interceptor's read check of [p, p + n) and its epilogue *)
    assert (W2 : disjoint_from [(lo, bv_unsigned sp - 2128); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]
                   (bv_unsigned sp - 2128) (bv_unsigned sp - 56 - (bv_unsigned sp - 2128))) by (cbn; unfold KHIGH in KH; lia).
    pose proof (stk_transport_disjoint asegs _ _ _ _ _ STM1 MU2 WM2 W2) as STM2.
    assert (FR2 : rw_cells asegs m2 (bv_unsigned sp - 56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      by (eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 | cbn; unfold KHIGH in KH; lia]).
    xport_env ENV1 MU2 WM2 as ENV2. xport_reg RS11 MU2 WM2 as RS12.
    destruct ENV2 as (GOT2 & _ & SHB2 & _ & LAY2 & _).
    destruct RS12 as [(UNP2 & HULL2 & WR2 & APP2) _]. unfold rs in UNP2, HULL2, WR2, APP2. cbn [r_lo r_hi r_rlo r_rhi] in *.
    subst a0 a1 a2 a3.
    eapply evtF_mono.
    { eapply (IF.fwrite_i_post RNG) with (size := 1) (N := zlength bs) (RLO := 64 * (p / 64)) (RHI := 64 * ((p + zlength bs + 63) / 64));
        first [ exact MI2 | exact ST2 | exact STM2 | exact FR2 | lia | exact KH | exact GOT2 | exact SHB2 | exact LAY2 | reflexivity
              | rewrite MState.unsigned_lit by lia; first [exact APP2 | exact UNP2 | exact WR2 | unfold hull64 in HULL2; lia]
              | exact APP2 | exact UNP2 | exact WR2 | unfold hull64 in HULL2; lia
              | exact RIMG | exact RSTK | exact RSH1 | unfold rrng, rs in RSH1; cbn [r_rlo r_rhi] in RSH1; exact RSH1 ]. }
    cbv beta. intros ms3 PO3.
    destruct PO3 as (t0x & t1x & t2x & a1x & a2x & a3x & a4x & a5x & a6x & a7x & t3x & t4x & t5x & t6x & m3 & -> & MU3 & WM3 & MI3 & ST3).
    unfold fwrite6a_post. exists t0x, t1x, t2x, a1x, a2x, a3x, a4x, a5x, a6x, a7x, t3x, t4x, t5x, t6x, m3.
    split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m3); [| apply (munch_trans _ m1 m2 m3)].
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    split.
    { eapply stdout_file_transport; [exact SOF2 | exact MU3 | exact WM3 | cbn; unfold KHIGH in KH; lia | cbn; unfold KHIGH in KH; lia]. }
    eapply ssp_cells_transport; [exact SSP2 | exact MU3 | exact WM3 | cbn; unfold KHIGH in KH; lia | cbn; unfold KHIGH in KH; lia].
  Qed.
End FW.
End CANSEC1.

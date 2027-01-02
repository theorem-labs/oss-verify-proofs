(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressBuffersAU DriverAstrUncompressPreAU DriverAstrUncompressSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem MState Cells Step FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame RTlsA StackA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmLocalKitSA LibRepA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require UncompressArmAU UncompressWalkAU DriverAstrUncompressPreAU DriverAstrUncompressBuffersAU DriverAstrUncompressSlotAU UncompressDriverLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE UncompressClientSigAU UncompressImageA SysfailUncompressA.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressWalkAU.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.SysfailUncompressA.
Module U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientSigAU.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.

Section Call.
  Context {rc : runConstT}.
  Variable reservations : list (Z * Z).
  Variables (F : actxA) (fb : Z) (R : footprint) (m : word -> option byte).
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables t0 t1 t2 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variables (two : bool) (cap src dst : Z) (input : list Z).
  #[local] Abbreviation len := (zlength input).
  #[local] Abbreviation ret := (if two then Walk.SA2_RET_UNC2 else Walk.SA2_J).
  #[local] Abbreviation lenptr := (if two then fb+384 else 0).
  #[local] Abbreviation native := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressDriverLiftA.computation cap input).
  #[local] Abbreviation entry := (MS (arm_regsSAU F fb (wz (fb+352)) (wz ret) (wz (ac_gp F)) (wz RATP_A)
    t0 t1 t2 (wz dst) (wz (fb+352)) (wz src) (wz (if two then fb+384 else len))
    a4 a5 a6 a7 (wz (fb+384)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
    FR (wz (if two then AddrAUS.f_uncompress2 else AddrAUS.f_uncompress)) fc None m (seg_rom segs)).

  Definition returned d s la lbl err r s' R' ms' :=
    let '(value, ticked) := r in let '(rcv,out,written,used) := value in
      U.zc_postuA_e AI (wz ret) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
        (wz fb) (wz (shadow_of fb)) (wz fb) (wz (fb+352)) (wz (fb+384)) s7 s8 s9 s10 s11
        (ac_L F) R d s (ac_lb F++la) lbl (ac_fk (arm_ctxA F fb)) m err
        (ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 native d)) (ac_lo F) dst cap (fb+352) lenptr
        rcv out written used ticked s' R' ms'.

  Lemma at_entry d0 d s sv c la lbl err cl sbs :
    Arm.ctx02 reservations F fb sv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
    LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl sbs -> length sbs = 5%nat ->
    Arm.cells02 F fb R m src dst (wz cap) (wz len) (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    Arm.room02 d0 8 d -> frm0 fc -> 0<=cap<=16384 ->
    bytes_at segs m src (to_bytes input) -> Forall (fun b => 0<=b<256) input -> len<=8192 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Arm.mZC02 reservations cap input d) s
      (fun r s' R' ms' => exists ticked,
        snd r = ZHooksSFacts.zc_errno_fix (ZHooksSFacts.zlog req_zc G0 native d) ticked /\
        returned d s la lbl err (fst r,ticked) s' R' ms') entry.
  Proof.
    intros (ctx & top & block & saves & reserved) free opened slot count
      (inv & ns & nd & ps & pd & image_rng & fbrange & align & _ & _ & dlcell & slcell & _ & _ & sd & ss & _)
      (room & gz_room & advance & valid) rounding cap_bound input_bytes input_range input_len.
    pose proof slot as (fp & _).
    pose proof ctx as (as32 & lower & depth & limit & upper & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & zero & _ & traces).
    pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & global & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressImageA.globals m global) as image.
    assert (ticks : d_alloc_n d + C.ZC_TICKS_A < 2^31).
    { destruct room as [[r1 [r2 r3]] _]. pose proof (mf_alloc_nA _ _ _ advance).
      unfold ARM_TICKS_MAX, C.ZC_TICKS_A in *. lia. }
    assert (even : bv_unsigned (wz ret) mod 2 = 0) by (destruct two;vm_compute;reflexivity).
    pose proof (DriverAstrUncompressPreAU.from_frame reservations F fb R d s m c la lbl err (wz ret) fc
      ctx top fp opened reserved free ticks valid even rounding) as pre.
    assert (input_bounds : 0<=len<=8192) by (unfold zlength in *;lia).
    destruct (DriverAstrUncompressBuffersAU.from_frame F fb R d s m c la lbl err src dst len cap opened block ns nd
      ps pd input_bounds cap_bound) as (junk & prefix & output & src_client & dst_client & slot_client &
      src_block & dst_block & slot_block & apart & apart_s & apart_d & s_lo & d_lo & f_lo & s_hi & d_hi & f_hi &
      src_slice & dst_slice).
    destruct (DriverAstrUncompressSlotAU.both F fb R d s m c sv cl sbs block slot sd ss count) as [dl_slice sl_slice].
    assert (free0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F)
      (map to_ablock ((ac_lb F++la)++lbl)++ac_fk (arm_ctxA F fb)) 0).
    { rewrite <- app_assoc. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.sm_free_LBa (arm_ctxA F fb) la lbl 0).
      apply (push_sm_free_neqA F fb 0 SAU_DS_FKC); [unfold SAU_DS_FKC;lia|exact zero]. }
    unfold SAU_DS_FRAME in top.
    pose proof (@ATOP_range rc) as height. unfold ATOP_MIN, ATOP_MAX, ARM_STACK_A in *.
    assert (sp : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply unsigned_lit;lia).
    assert (dl_align : (fb+352) mod 8=0) by (clear - align; Z.div_mod_to_equations;lia).
    assert (sl_align : (fb+384) mod 8=0) by (clear - align; Z.div_mod_to_equations;lia).
    pose proof (DriverAstrUncompressPreAU.window_trace two (ac_L F) traces) as window.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressDriverLiftA.run reservations cap input).
    unfold returned. destruct two; cbn beta iota in pre, window |- *; unfold arm_regsSAU.
    - eapply (Native.uncompress2 reservations (ac_L F) R d s (ac_lb F++la) lbl (ac_fk (arm_ctxA F fb)) m _ _ _ _ t0 t1 t2
        _ _ a4 a5 a6 a7 _ _ _ _ _ s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (ac_lo F) dst (fb+352) src (fb+384) cap input junk err);
        first [assumption | rewrite sp; first [assumption|apply slot_client;lia] |apply slot_block;lia|
          left;exact dst_block | eapply window; left; reflexivity |lia].
    - eapply (Native.uncompress reservations (ac_L F) R d s (ac_lb F++la) lbl (ac_fk (arm_ctxA F fb)) m _ _ _ _ t0 t1 t2
        _ _ a4 a5 a6 a7 _ _ _ _ _ s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (ac_lo F) dst (fb+352) src cap input junk err);
        first [assumption | rewrite sp; first [assumption|apply slot_client;lia] |apply slot_block;lia|
          left;exact dst_block | eapply window; left; reflexivity |lia].
  Qed.
End Call.

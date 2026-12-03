(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressBuffersAU DriverAstrCompressPreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells AddrEval Step MState FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA LayoutA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA A_minvA GlobTabsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressPreAU DriverAstrCompressBuffersAU CompressBranchAU CompressCallerAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Branch := CompressBranchAU.
Module Caller := CompressCallerAU.
Module Arm := UncompressArmAU.
Module C := CompressClientStmtAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.

Section Call.
Context {rc:runConstT}.
Variable reservations : list (Z*Z).
Variables (F:actxA) (fb:Z) (R:footprint) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32).
Variables ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 prior_status s10 s11 t3 t4 t5 t6 : word.
Variables (two:bool) (operand cap src:Z) (input:list Z).
#[local] Abbreviation level := (operand mod 11-1).
#[local] Abbreviation native := (Branch.selected cap input operand two).
#[local] Abbreviation status := (wz operand).
#[local] Abbreviation entry_s8 := (wz (addr! (AddrAUS.d_sc_in - 1260))).
#[local] Abbreviation out_s8 := (if two then wz level else entry_s8).
#[local] Abbreviation ret := (if two then Caller.returned_level else Caller.returned_default).

Definition entry :=
  MS (arm_regsSAU F fb (wz (fb+320)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z two))
        a1 a2 a3 a4 a5 a6 a7 (wz (zlength input)) status entry_s8 (wz Caller.output_base) s10 s11 t3 t4 t5 t6)
    FR (wz (addr! (AddrAUS.f_dsl_step + 0x3680))) fc None m (seg_rom segs).

Definition returned d s la lbl err dst ticked r s' R' ms' :=
  let '(rcv,out,written) := r in
    C.zc_postA_e AI (wz ret) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz fb) (wz (shadow_of fb)) (wz fb) (wz (fb+320)) (wz (zlength input)) status out_s8 (wz Caller.output_base) s10 s11
      (ac_L F) R d s (ac_lb F++la) lbl (ac_fk (arm_ctxA F fb)) m err
      (ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 native d)) (ac_lo F) dst cap (fb+320) 0 rcv out written 0 ticked s' R' ms'.

Lemma at_flag d0 d s c sv la lbl err :
  0 <= operand < 256 ->
  Arm.ctx02 reservations F fb sv -> Arm.room02 d0 8 d -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
  Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 [C8 (wz cap)] [Z_to_bv 8 0] ->
  0<src<2^64 -> rw_cells segs m AddrAUS.d_sc_in [C8 (wz src)] -> bytes_at segs m src (to_bytes input) ->
  Forall (fun b => 0<=b<256) input -> 0<=zlength input<=8192 -> 0<=cap<=16384 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (ZHooksS.zliftZC (amallocD reservations) afreeD req_zc G0 native d) s
    (fun r s' R' ms' => exists dst ticked, 0<dst<2^64 /\ rw_cells segs m AddrAUS.d_sc_out [C8 (wz dst)] /\
        snd r = ZHooksSFacts.zc_errno_fix (ZHooksSFacts.zlog req_zc G0 native d) ticked /\
        returned d s la lbl err dst ticked (fst r) s' R' ms') entry.
Proof.
  intros side (ctx & top & block & saves & reserved) (room & gz & advance & valid) rounding free opened slot range scell bytes bounded size capacity.
  pose proof slot as (fp & _). pose proof fp as (_ & _ & image & _).
  pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    inv & _ & _ & _ & _ & _ & _ & globals & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GlobTabsSAU.glob_tabsSAU AI _ _ _ _ _ heap globals) as (trees & cfg & checks).
  assert (ticks : d_alloc_n d + C.ZC_TICKS_A < 2^31).
  { destruct room as [[_ [bound _]] _]. pose proof (mf_alloc_nA _ _ _ advance). unfold ARM_TICKS_MAX,C.ZC_TICKS_A in *;lia. }
  pose proof (DriverAstrCompressPreAU.from_frame reservations F fb R d s m c la lbl err (wz ret) fc
    ctx top fp opened reserved free ticks valid ltac:(destruct two;vm_compute;reflexivity) rounding) as pre.
  destruct (DriverAstrCompressBuffersAU.from_frame F fb R d s m c sv la lbl err src cap input ctx top block opened slot
     range scell bytes bounded size capacity) as (dst & junk & drange & dcell & buffers).
  unfold entry, arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply Branch.from_flag with (src:=src) (dst:=dst) (junk:=junk) (LB:=ac_lb F++la) (LBL:=lbl) (FK:=ac_fk (arm_ctxA F fb)) (errv:=err) (lo:=ac_lo F) (L:=ac_L F); eassumption.
  - intros r s' R' ms' (ticked & model & post). exists dst,ticked. exact (conj drange (conj dcell (conj model post))).
Qed.
End Call.

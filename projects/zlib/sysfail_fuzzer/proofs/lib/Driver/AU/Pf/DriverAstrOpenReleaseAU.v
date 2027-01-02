(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOpenFrameAU DriverAstrPrintfAU DriverAstrRepAU GzipOpenReleaseAU GzipPrintfPreservationAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes Frame FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GzipFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Definition index (fd:bool) : Z := if fd then 100 else 96.
Definition site (fd:bool) := AddrAUS.f_dsl_step+(if fd then 0x3a3c else 0x3208).
Definition pair (z:Z) := [Z_to_bv 8 z; Z_to_bv 8 z].
Section Release.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (fd:bool) (F:actxA) (fb:Z) (R:footprint).
#[local] Abbreviation j := (index fd).
#[local] Abbreviation sh := (shadow_of fb).
Lemma exit_arm R0 d0 m0 d s m c sv cl ticks code ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) -> fb mod 64=0 -> length sv=13%nat ->
  cells_size cl=16%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA LR HP AI F fb R d s m c sv (8*j) j cl (pair 0) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m -> ArmKitPA.mfSA ticks d0 d -> 0<=ticks<=64 -> 0<=code<=2 -> frm0 fc ->
  evtF psegsAUS R (fun ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F fb
    (if fd then 36%N else 35%N) d0 m0 sv gp tp (code,d) s R ms)
    (MS (arm_regsSAU F fb (wz code) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz (site fd)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ok top fake align saves sz slot grow pres model ticks_ok code_ok frm.
  apply DriverAstrRepAU.slot in slot as [slot buffer].
  eapply evtF_mono.
  - eapply (GzipOpenReleaseAU.exit_with_writes fd F fb R R0 d0 m0 d s m c sv cl ticks code); eassumption.
  - intros ms [[ranges result] [writes mono]]. split; [exact ranges|].
    apply DriverAstrPrintfAU.returned; [exact result|].
    eapply GzipPrintfPreservationAU.outside_writes; [exact writes|exact mono| |exact buffer].
    pose proof (GzipPrintfPreservationAU.slot_bounds fb fake) as [_ bound].
    destruct fd; cbn [disjoint_from fst snd GzipOpenReleaseAU.index].
    all: split; [left; unfold GzipPrintfPreservationAU.end_address in bound; lia|exact I].
Qed.
End Release.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamReadResultAU DriverAstrStreamReadRunAU DriverAstrWantAfterInitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA StreamChoiceStateA StreamInitRunA A_wdsegA A_wdwalkA A_sitesA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamReadRunA StreamNoteA StreamInitOutcomeA PendingStreamA
  CallerFramesA ASpPresSAU StreamOriginA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamReadResultA WantNoteExitA WantNoteRunA WantModelA
  WantResultA DriverCloseSiteA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantAfterInitA DeflateChoicesA StreamChoiceBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
Section Read.
Context {rc : runConstT}.
Variable out:bool.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (p:aptrA) (A:Z) (LA LBL:list ablk3) (er:word) (HA:Z->option Z).
Variables (ra t0 t1 t2 s1 s3 s4 s5 s6 s7 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR:bvmap 5 word) (fc:bv 32) (hn:Z).
Variables (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation arg := (DriverAstrWantSlotAU.address F out).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation data := (to_bytes (d_prog d)).
#[local] Abbreviation lv := (A_wdwalkA.wdA_lv c data).
#[local] Abbreviation wb := (A_wdwalkA.wdA_wb c data).
#[local] Abbreviation ml := (A_wdwalkA.wdA_ml c data).
#[local] Abbreviation st := (A_wdwalkA.wdA_st c data).
#[local] Abbreviation c5 := (A_wdwalkA.wdA_v5 c).
#[local] Abbreviation d5 := (sd_pc d (mv_pc c5)).
Variables (before:DS) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 nw:word).
#[local] Abbreviation save m_ := (A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m_ nw).
#[local] Abbreviation done := (DriverAstrWantResultAU.post_at F FB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 lo mid sv out 21 R d m).
#[local] Abbreviation post := (DriverAstrStreamReadResultAU.returned F FB R d m c p A LA LBL er HA s7 s9 s10 s11 arg lo mid sv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 nw).
Theorem run (native:DriverCloseSiteA.close_spec resv) :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  MemInvAo fixed hp AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
  d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> save m -> dframeA F FB lo mid sv m -> dfkA FB m -> ArmSpecSA.dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d + 20 < 2^31 -> d_out_bytes d+239*6<2^63 -> frm0 fc ->
  rw_cells psegsAUS m q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.fresh_zstreamA ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (WantModelA.choices resv d) s done
     (DriverAstrStreamReadRunAU.entry F m A ra t0 t1 t2 s1 s3 s4 s5 s6 s7 s9 s10 s11 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc arg).
Proof.
  intros ctx top fake len fp reserve opened origin grow dh dt db kit saved driver fk di prog ticks space f0 fresh.
  pose proof opened as (_ & rel & wf & _ & _ & heap & _).
  pose proof (proj1 (DeflateChoicesA.five hp (ac_pay G) (ac_cfg G) d c rel wf)) as choices.
  pose proof (StreamAreaA.geometry G R s m p A LA LBL heap) as (_ & ptr & _).
  unfold WantModelA.choices. eapply (StreamChoiceBindA.run (WantModelA.initialize resv) R d s done _ lv wb ml st d5);[exact choices|].
  unfold WantModelA.initialize,bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind with (Q1:=post).
  - eapply (DriverAstrStreamReadRunAU.call resv F FB R d s m c p A LA LBL er HA);first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|
      exact opened|exact driver|exact fk|exact di|exact prog|exact f0|exact fresh|solve [apply DriverAstrWantSlotAU.range;assumption]|solve [lia]|idtac].
    intros m5 ready r s' R' ms' result.
    eapply (DriverAstrStreamReadResultAU.collect F FB R d s m c p A LA LBL er HA s7 s9 s10 s11 arg lo mid sv before x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 nw m5 r s' R' ms');
      first [exact ctx|exact top|exact fake|exact len|exact fp|exact opened|exact origin|exact grow|exact dh|exact dt|exact db|exact saved|exact ready|exact result|lia].
  - intros [[os zr] dt'] s' R' ms' returned;cbn [fst snd].
    eapply DriverAstrWantAfterInitAU.after_init;first [exact native|exact ctx|exact top|exact fake|exact len|exact reserve|exact kit|exact ptr|exact prog|exact ticks|exact space|exact returned].
Qed.
End Read.

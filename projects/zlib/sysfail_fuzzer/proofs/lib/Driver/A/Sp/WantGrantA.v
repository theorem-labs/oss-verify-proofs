(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WantSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA StreamChoiceStateA StreamInitRunA A_wdsegA AcquireWalkA A_zsiteSA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation AI := AInstanceFSA.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamReadRunA StreamNoteA StreamInitOutcomeA PendingStreamA
  CallerFramesA ASpPresSA StreamOriginA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamReadResultA WantNoteExitA WantNoteRunA WantModelA
  WantResultA DriverCloseSiteA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WantAfterInitA DeflateChoicesA StreamChoiceBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WantReadBindA StreamHookRunA.
Section Read.
Context {rc : runConstT}.
Variable out:bool.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (p:aptrA) (A:Z) (LA LBL:list ablk3) (er:word) (HA:Z->option Z).
Variables (ra t0 t1 t2 s1 s3 s4 s5 s6 s7 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR:bvmap 5 word) (fc:bv 32) (hn:Z).
Variables (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation arg := (WantSlotA.address F out).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullAH HA).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation data := (to_bytes (d_prog d)).
#[local] Abbreviation lv := (AcquireWalkA.wdA_lv c data).
#[local] Abbreviation wb := (AcquireWalkA.wdA_wb c data).
#[local] Abbreviation ml := (AcquireWalkA.wdA_ml c data).
#[local] Abbreviation st := (AcquireWalkA.wdA_st c data).
#[local] Abbreviation c5 := (AcquireWalkA.wdA_v5 c).
#[local] Abbreviation d5 := (sd_pc d (mv_pc c5)).
Variables (before:DS) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 nw:word).
#[local] Abbreviation save m_ := (AcquireWalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m_ nw).
#[local] Abbreviation done := (WantResultA.post_at F FB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 lo mid sv out 21 R d m).
#[local] Abbreviation post := (StreamReadResultA.returned F FB R d m c p A LA LBL er HA s7 s9 s10 s11 arg lo mid sv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 nw).
#[local] Abbreviation ret := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_wdsegA.A_WD_RET_ZA).
Definition entry := MS (mkR ret (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz arg) s1 (wz q) a1 a2 a3 a4 a5 a6 a7
  (wz V) s3 s4 s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6) FR (ret_pc ret) fc None m (seg_rom psegsAS).
Theorem run (native:DriverCloseSiteA.close_spec resv) :
  actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  MemInvAo fixed hp AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
  d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
  DriverRuntimeKitA.kit m -> save m -> dframeA F FB lo mid sv m -> dfkA FB m -> ArmSpecSA.dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d+20<2^31 -> d_out_bytes d+239*6<2^63 -> frm0 fc ->
  rw_cells psegsAS m q [CB 112 (repeat (Z_to_bv 8 0) 112)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (WantModelA.choices resv d) s done entry.
Proof.
  intros ctx top fake len fp reserve inv origin grow dh dt db kit saved driver fk di prog ticks space f0 raw.
  unfold entry. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
  eapply (StreamHookRunA.run F FB R d before s m c p A LA LBL er HA);first [exact ctx|exact top|exact fake|exact fp|exact inv|exact origin|exact grow|exact dh|exact dt|exact db|exact raw|solve [apply WantSlotA.range;assumption]|solve [unfold zu64;lia]|idtac].
  intros m' z10 z11 z12 (orig' & inv' & fresh & empty & mu & mono).
  pose proof ctx as (_ & low & depth & height & high & _). pose proof inv as (_ & _ & wf & _ & _ & heap & _).
  pose proof (StreamAreaA.geometry G R s m p A LA LBL heap) as (_ & _ & _ & _ & _ & bound & _).
  assert (above:CallerFramesA.above F m m').
  { eapply CallerFramesA.of_munch;[exact mu|exact mono|]. intros B cs floor ceil. cbn [disjoint_from];split;[|exact I].
    unfold ARM_STACK_A in depth. unfold SA_DS_FRAME in top;lia. }
  assert (pV:presFA AI G (winVA G) m m') by (eapply ASpPresSA.presFA_weaken;[exact empty|intros x h;contradiction]).
  destruct (CallerFramesA.keep F FB R d s m m' c head LBL er x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 nw lo mid sv fixed ctx top fake len inv above
    pV saved driver fk) as (save' & frame' & fk' & keep).
  assert (kit':DriverRuntimeKitA.kit m').
  { eapply DriverDispatchA.exit_kit_keep;[exact kit|exact keep|]. clear - inv'.
    destruct inv' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & gl & _);exact gl. }
  apply ExecF.evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (WantReadBindA.run out resv F FB R d s m' c p A LA LBL er HA);first [exact native|exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact inv'|exact orig'|exact grow|exact dh|exact dt|exact db|exact kit'|exact save'|exact frame'|exact fk'|exact di|exact prog|exact ticks|exact space|exact f0|exact fresh].
  - intros val s' R' ms result. eapply (WantResultA.extend_at F FB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 lo mid sv out 0 21 21);
      first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|exact keep|exact result|solve [apply mf_reflA;[lia|pose proof (vw_cur _ wf);lia]]|lia].
Qed.
End Read.

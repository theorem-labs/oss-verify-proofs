(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamChoiceStateAU DriverAstrStreamNoteAU DriverAstrStreamReadResultAU DriverAstrWantNoteExitAU.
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
Variable initial_s7 : word.
#[local] Abbreviation done := (DriverAstrWantResultAU.post_at F FB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 lo mid sv out 21 R d m).
Theorem after_init (native:DriverCloseSiteA.close_spec resv) os zr dt s' R' ms' :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> 0<q<2^64 -> 0<zlength (d_prog d) -> d_alloc_n d+20<2^31 -> d_out_bytes d+239*6<2^63 ->
  DriverAstrStreamReadResultAU.returned F FB R d m c p A LA LBL er HA initial_s7 s9 s10 s11 arg lo mid sv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 nw ((os,zr),dt) s' R' ms' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' (WantModelA.after_init resv lv wb ml st (os,zr) dt) s' done ms'.
Proof.
  intros ctx top fake len reserve kit ptr prog ticks space
     (y5 & y6 & y7 & a1' & a2' & a3' & a4' & a5' & a6' & a7' & y28 & y29 & y30 & y31 & fr & fc' & m' & -> & f0 &
      grown & fp & di & mf & saved & frame & fk & pres & ret_range & ends).
  destruct (DriverAstrStreamChoiceStateAU.signed c data) as (lrange & wrange & mrange & srange).
  pose proof (mf_out_bytesA _ _ _ mf) as output. pose proof (mf_alloc_nA _ _ _ mf) as alloc.
  assert (available:d_out_bytes dt+239<2^63) by lia. assert (limit:d_alloc_n dt+15<2^31) by lia.
  assert (prog':0<zlength (d_prog dt)) by (rewrite (mf_progA _ _ _ mf);exact prog).
  assert (number:0<=wb+64<2^64).
  { unfold A_wdwalkA.wdA_wb,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wdsegA.wbA. repeat match goal with |- context [if ?b then _ else _] => destruct b end;Z.div_mod_to_equations;lia. }
  assert (runtime:forall (P:mem->DS->list Z->list ablk3->list ablk3->Prop),
    MemInvAc P hp AI G R' dt s' m' c5 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
  { intros P closed. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact pres|]. clear - closed.
    destruct closed as (la & lb & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & gl & _);exact gl. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono with
    (Q := DriverAstrWantResultAU.post_at F FB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 lo mid sv out 16 R' dt m').
  2: { intros r s2 rng ms result. eapply (DriverAstrWantResultAU.extend_at F FB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 lo mid sv out 5 16 21);
       first [exact grown|exact pres|exact mf|exact result|lia]. }
  unfold WantModelA.after_init. destruct os as [ds|].
  - destruct ends as (ok & nb & NL & opened).
    set (P:=DriverAstrStreamLawsAU.pending (ZO_def (zr_strm zr) ds) q (wb+64) nb).
    assert (closed:MemInvAc P hp AI G R' dt s' m' c5) by (apply MemInvAc_iff;now exists head,(NL++LBL),er).
    change (zr_rc zr=0) in ok. rewrite ok.
    eapply (WantNoteRunA.run P F FB R' dt s' m' c5 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 nw lo mid sv arg q lv wb ml st 0 (WantModelA.after_print resv wb (Some ds) zr) _ (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wdsegA.A_WD_RET_DI) y5 y6 y7 a1' a2' a3' a4' a5' a6' a7' initial_s7 y28 y29 y30 y31 fr fc' (DriverAstrStreamNoteAU.note_pending (ZO_def (zr_strm zr) ds) q (wb+64) nb) ctx top fake len fp closed di available f0 lrange wrange mrange srange ltac:(lia) saved frame fk (runtime P closed)).
    intros s2 rng m2 t0' t1' t2' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3' t4' t5' t6' fr' fc'' f0' ready.
    unfold WantModelA.after_print. rewrite ok. change (0 =? Z_OK) with true. cbn iota.
    eapply (DriverAstrWantNoteExitAU.file out F FB R' dt m' c5 s2 rng m2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 nw lo mid sv q lv wb ml st
         t0' t1' t2' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3' t4' t5' t6' fr' fc'' ctx top f0' resv native (zr_strm zr) ds nb);
         first [exact ready|exact fake|exact len|exact reserve|exact ptr|exact number|exact prog'|exact limit].
  - destruct ends as (bad & opened).
    assert (closed:MemInvAc fixed hp AI G R' dt s' m' c5) by (apply MemInvAc_iff;now exists head,LBL,er).
    eapply (WantNoteRunA.run fixed F FB R' dt s' m' c5 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 nw lo mid sv arg q lv wb ml st (zr_rc zr) (WantModelA.after_print resv wb None zr) _ (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wdsegA.A_WD_RET_DI) y5 y6 y7 a1' a2' a3' a4' a5' a6' a7' initial_s7 y28 y29 y30 y31 fr fc' (DriverAstrStreamNoteAU.note_fixed HA) ctx top fake len fp closed di available f0 lrange wrange mrange srange ret_range saved frame fk (runtime fixed closed)).
    intros s2 rng m2 t0' t1' t2' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3' t4' t5' t6' fr' fc'' f0' ready.
    eapply (DriverAstrWantNoteExitAU.failed out F FB R' dt m' c5 s2 rng m2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 nw lo mid sv q lv wb ml st
         t0' t1' t2' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3' t4' t5' t6' fr' fc'' ctx top f0' HA (zr_rc zr));assumption.
Qed.
End Read.

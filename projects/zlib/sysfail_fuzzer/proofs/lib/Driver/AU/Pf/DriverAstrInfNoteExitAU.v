(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfFileEndAU DriverAstrInfFilingAU DriverAstrInfResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfFilingA InfResultA InfSavedA A_hsiteS A_hinsPfA
  A_wantinfWA SpillFrameAU AFpZoneSAU PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfNoteReturnA InfFileEndA InfNoteA DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Finish.
Context {rc:runConstT}.
Variable out:bool.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (m:mem) (c:vmc) (s':PStateA) (R':ExecF.footprint) (m':mem).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 nw:word) (lo mid:list BvBase.byte) (sv:list word).
Variables (q wb:Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation arg := (DriverAstrWantSlotAU.address F out).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation n := (wb+64).
#[local] Abbreviation dnext ret := (InfNoteReturnA.Note.vnote_dA true (InfNoteReturnA.Words.wi_lineO wb ret) d).
#[local] Abbreviation cnext ret := (U_vnote.vnote_vmc 1 c (InfNoteReturnA.Words.wi_lineO wb ret) (U_vnote.vnote_emitted c (zlength (InfNoteReturnA.Words.wi_lineO wb ret)))).
#[local] Abbreviation returned ret := (InfNoteReturnA.returned F s6 s7 s8 s9 s10 s11 arg q wb ret m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
#[local] Abbreviation ready rep ret := (InfNoteReturnA.ready rep F FB R d m c ra s0 s1 s2 s3 s4 s5 nw lo mid sv wb ret s' R' m').
#[local] Abbreviation finished := (DriverAstrInfResultAU.post_at F FB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid sv out 16 R d m).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=sp+SAU_DS_FRAME) (f0:frm0 fc).
Lemma failed HA ret : ready (DriverAstrStreamLawsAU.fixed HA) ret -> -2^31<=ret<2^31 -> ret<>0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' (mret (None,dnext ret)) s' finished (returned ret).
Proof.
  intros (grown & fp & opened & saved & frame & fk & pres & di & mf & kit) signed bad.
  assert (closed:MemInvAc LR HP AI G R' (dnext ret) s' m' (cnext ret)).
  { destruct opened as (la & lb & er & vat & rel & wf & chain & scratch & heap & [fixed valid] & other);
     exists la,lb,er;repeat first [assumption|split;[assumption|]|split;[split;[exists HA;exact fixed|exact valid]|]]. }
  pose proof closed as (la & lb & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
  pose proof ctx as (_ & floor & depth & high & ceiling & _ & _ & limit & _ & _ & _ & _ & _ & _ & vrng & vimg & _).
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). pose proof fp as (stkr & _).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. unfold InfNoteReturnA.returned.
  replace (ret_pc (wz A_wantinfWA.A_WI_RET_NOTE)) with (wz A_wantinfWA.A_WI_RET_NOTE) by (apply bv_eq;vm_compute;reflexivity).
  eapply (A_wantinfWA.wi_rcbadA R' ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc sp (V_A F) arg (ac_lo F));
    first [exact mi|exact saved|solve [lia]|solve [apply DriverAstrWantSlotAU.range;assumption]|solve [unfold zu64;lia]|solve [eapply ExecF.rng_sub';[exact stkr|lia]]|idtac].
  - change (ret mod (2^64)<>0). Z.div_mod_to_equations;lia.
  - apply (proj1 (stk_split psegsAUS m' (ac_lo F) (sp + -64) (ac_sp F) stack ltac:(lia))).
  - intros _. unfold DriverAstrInfResultAU.post_at;split;[exact grown|]. exists 0,(cnext ret),m',fc. split;[do 15 eexists;reflexivity|].
    cbn [fst snd DriverAstrInfResultAU.handle DriverAstrInfResultAU.number]. assert (df:DriverAstrWantSlotAU.frame F FB lo mid sv out None m') by (destruct out;exact frame). repeat first [assumption|reflexivity|split;[assumption|]|split;[eapply mf_monoA;[exact mf|lia]|]].
Qed.
Variables (resv:list (Z*Z)) (native:DriverCloseSiteA.close_spec resv) (z:ZIface.zstrm) (ds:InflateState.inflate_state) (nb:list (N*(AsanCtrl.aptr*Z))).
#[local] Abbreviation o := (ZO_inf z ds).
#[local] Abbreviation rep := (DriverAstrStreamLawsAU.pending o q n nb).
#[local] Abbreviation killD := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition file_model := bindD (DslPrimD.dsl_hput DslZlib.Lz killD 4 (Some o) n) (fun slot => retD (Some (slot,n,z,ds))) (dnext 0).
Lemma file : ready rep 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  0<q<2^64 -> 0<=n<2^64 -> 0<zlength (d_prog d) -> d_alloc_n d+15<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' file_model s' finished (returned 0).
Proof.
  intros (grown & fp & opened & saved & driver & fk & pres & di & mf & kit) fake len reserve ptr number prog ticks.
  destruct opened as (LA & LBL & er & inv).
  pose proof (proj2 (InfSavedA.cells F FB ra s0 s1 s2 s3 s4 s5 nw lo mid sv m') (conj saved driver)) as cells.
  pose proof (InfSavedA.full_size F FB ra s0 s1 s2 s3 s4 s5 nw lo mid sv len top) as size.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ kit) as [[_ [_ locale]] _].
  assert (ticks':d_alloc_n (dnext 0)+15<2^31).
  { unfold InfNoteReturnA.Note.vnote_dA. destruct (d_terse d);[exact ticks|]. destruct (_ <? _);exact ticks. }
  assert (prog':0<zlength (d_prog (dnext 0))) by (rewrite (mf_progA _ _ _ mf);exact prog).
  unfold file_model,bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - eapply (DriverAstrInfFilingAU.call resv F FB R' s' (dnext 0) m' _ LA LBL er _ z ds nb arg q wb);first
       [exact native|exact ctx|exact top|exact fake|exact fp|exact inv|exact di|exact prog'|exact cells|exact size|exact ptr|exact number|exact locale|exact kit|exact reserve|exact ticks'|exact f0].
  - intros [slot after] s2' rng2 ms2 post;cbn [fst snd]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + eapply (DriverAstrInfFileEndAU.return_slot out F FB R' (dnext 0) s' m' _ LA LBL er nb z ds q wb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 nw lo mid sv slot after s2' rng2 ms2);
        first [exact ctx|exact top|exact fake|exact len|exact fp|exact inv|exact fk|exact ptr|exact number|exact post].
    + intros r2 s3' rng3 ms3 final. eapply (DriverAstrInfResultAU.extend_at F FB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid sv out 1 15 16);
         first [exact grown|exact pres|exact mf|exact final|lia].
Qed.
End Finish.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfFastAU DriverAstrInfLookupAU DriverAstrInfLookupFrameAU DriverAstrInfMissAU DriverAstrInfResultAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA A_zallocA A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFpZoneSAU InfLookupA InfLookupFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfModelA InfFastA InfMissA InfResultA
  DriverRuntimeKitA DriverCloseSiteA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
Section Inflate.
Context {rc : runConstT}.
Variable out:bool.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc).
Variables (ra t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32).
Variables (lo mid : list BvBase.byte) (sv : list word).
#[local] Abbreviation arg := (DriverAstrWantSlotAU.address F out).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation next := (DriverAstrInfLookupFrameAU.cursor d).
#[local] Abbreviation save mem_ w := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 sp mem_ w).
Variables (resv:list (Z*Z)) (native:DriverCloseSiteA.close_spec resv).
#[local] Abbreviation done := (DriverAstrInfResultAU.post_at F FB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid sv out 21 R d m).
Theorem call_at a2 a3 a4 a5 a6 a7 :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> dinv d -> 0<zlength (d_prog d) -> d_alloc_n d+20<2^31 -> d_out_bytes d+239*6<2^63 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf (amallocD resv) afreeD psa_so set_so_psa d) s done
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) (wz arg) a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx top fake len fp reserve closed driver fk kit di prog ticks space f0.
  pose proof (vw_cur _ (di_wf _ di)) as bounds. assert (pc:d_pc d<=d_fe d) by lia.
  rewrite (InfModelA.program resv d). unfold bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - eapply (DriverAstrInfLookupAU.lookup F FB R d s m c arg);first [exact ctx|exact top|exact fake|exact len|exact fp|exact closed|exact driver|exact fk|exact pc|exact prog|apply DriverAstrWantSlotAU.range;assumption].
  - intros val s' R' ms found. rewrite (InfModelA.fast resv val).
    eapply (DriverAstrInfFastAU.run F FB R d s m c ra t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo mid sv out
      (InfModelA.miss resv) done val s' R' ms ctx top fake len fp closed driver fk di pc);[| |exact found].
    + intros R2 m2 i n z ds y11 y12 y13 y14 y15 y16 y17 (grown & fp2 & inv & drv2 & fk2 & keep & good & mf) small number ptr old.
      unfold DriverAstrInfResultAU.post_at;split;[exact grown|]. exists (nthN i (pws c) 0),(set_pc c next),m2,fc.
      split;[do 15 eexists;reflexivity|]. cbn [fst snd DriverAstrInfResultAU.number].
      repeat first [assumption|split;[assumption|]|split;[eapply mf_monoA;[exact mf|lia]|]].
      cbn [DriverAstrInfResultAU.handle]. repeat first [assumption|reflexivity|split;[assumption|]].
    + intros R2 m2 y11 y12 y13 y14 y15 y16 y17 (grown & fp2 & inv & drv2 & fk2 & keep & saved2 & good & mf).
      assert (kit2:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m2).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact keep|]. clear - inv.
        destruct inv as (la & lb & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & glob & _);exact glob. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
      * eapply (DriverAstrInfMissAU.run out resv F FB R2 (sd_pc d next) s m2 (set_pc c next) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo mid sv (wz 0) native
          t0 t1 t2 y11 y12 y13 y14 y15 y16 y17 t3 t4 t5 t6);
          first [exact ctx|exact top|exact fake|exact len|exact fp2|exact reserve|exact inv|exact good|exact saved2|exact drv2|exact fk2|exact kit2|exact f0|exact prog|exact ticks|exact space].
      * intros val2 state2 rng2 ms2 final. eapply (DriverAstrInfResultAU.extend_at F FB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid sv out 0 21 21);
          first [exact grown|exact keep|exact mf|exact final|lia].
Qed.
End Inflate.

Definition call {rc:runConstT} := @call_at rc false.

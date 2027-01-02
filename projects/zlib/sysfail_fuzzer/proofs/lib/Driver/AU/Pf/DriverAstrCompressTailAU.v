(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressKeepAU DriverAstrCompressLiveAU DriverAstrCompressPrintAU DriverAstrCompressScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Frame FP MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CompressCallerAU DriverAstrCompressScopeAU DriverAstrCompressLiveAU DriverAstrCompressPrintAU DriverAstrCompressKeepAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
Module Live := DriverAstrCompressLiveAU.
Module Print := DriverAstrCompressPrintAU.
Module Keep := DriverAstrCompressKeepAU.
Module Scope := DriverAstrCompressScopeAU.
Module Caller := CompressCallerAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Section Finish.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (F:actxA) (fb:Z) (sv:list word)
  (d0:DS) (R0:footprint) (m0:word->option byte).
Definition final r sx Rx ms :=
  fpk (ac_L F) R0 Rx /\ arm_postSAU LR HP AI F fb 1%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms.
Definition outcome (rcv:Z) (out:list Z) (written:Z) :=
  bindD (if ((rcv=?ZIface.Z_OK) && (written<=?Z.of_N DslZlib.SC_OUT))%bool
    then bindD (Arm.mRP02 rcv out) (fun _ => ZArmsD.keepD (amallocD resv) afreeD DslZlib.K_ZBUF out)
    else znote psa_so set_so_psa (A1_modelA.a1A_line2 rcv written))
    (fun _ => retD (ZArmsD.rc_okZ rcv)).

Lemma memory F0 fb0 R d s m c sv0 written :
  Arm.ctx02 resv F0 fb0 sv0 ->
  LK.arm_slotA LR HP AI F0 fb0 R d s m c sv0 320 40 [C8 (wz written)] [Z_to_bv 8 0] ->
  0<=fb0+320 /\ fb0+320+8<=2^64 /\ mem_inv segs m /\ rw_cells segs m (fb0+320) [C8 (wz written)] /\
  rng R (fb0+320) 8 /\ rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo).
Proof.
  intros (_ & _ & fake & _) slot.
  destruct (LK.arm_slot_cellsA LR HP AI F0 fb0 R d s m c sv0 _ _ _ _ slot) as (fp & inv & mi & _ & cell & _).
  destruct (LK.arm_slot_numA fb0 fake) as (lo & hi & _).
  destruct (LK.arm_slot_rngA LR HP AI F0 fb0 R d s m c 320 8 40 1 ltac:(vm_compute;intuition congruence) fp inv) as (rg & _).
  pose proof fp as (_ & _ & image & _). repeat first [assumption|split;[assumption|]|split;[lia|]].
Qed.

Lemma from_note R d s m rcv out written ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 n level s10 s11 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Live.output F fb R d s m sv written out -> Arm.room02 d0 33 d -> -2^31<=rcv<2^31 -> frm0 fc ->
  s11=wz (V_A F) ->
  impl R (outcome rcv out written d) s final
    (MS (arm_regsSAU F fb (wz (fb+320)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      n (wz rcv) level (wz Caller.output_base) s10 s11 t3 t4 t5 t6) fr (wz Caller.returned_note) fc None m (seg_rom segs)).
Proof.
  intros context grow0 pres0 output room signed round vm. try subst s11.
  pose proof output as ((_ & _ & c & slot) & dst & dr & cout & payload & typed & used & bound).
  destruct (memory F fb R d s m c sv written context slot) as (low & high & mi & cell & access & image).
  unfold outcome. eapply Arm.implMDA_bindD02 with (Q1:=fun (r:unit*DS) sx Rx ms => exists (kept:bool) k v, 0<=k<=64 /\
    Live.resume F fb d0 R m k (if kept then Caller.returned_keep else Caller.result_test) v n (wz rcv) level (wz Caller.output_base) s10 (wz (V_A F))
      (fun R' d' s' m' => Live.live F fb R' d' s' m' sv [C8 (wz written)]) (snd r) sx Rx ms).
  - apply Arm.implMDA_prefix02. unfold arm_regsSAU.
    eapply Caller.report_or_error with (ret:=rcv) (len:=written) (dst:=dst);
      [exact signed|lia|exact low|exact high|exact mi|exact cell|exact access|exact cout|exact image| |].
    + intros b0 b4 fail. rewrite fail. eapply Caller.describe_error with (len:=written);
        [exact low|exact high|exact mi|exact cell|exact access|]. apply evtF_done.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
      * eapply (Print.note resv F fb R d0 d s m sv out written 33 true rcv written);
          first [eassumption|lia].
      * intros r sx Rx ms (v & grow & fx & mx & ret & rounding & local & pres & rm).
        exists false,34,v. split;[lia|]. split;[exact grow|]. exists fx,mx.
        exact (conj ret (conj rounding (conj (proj1 local) (conj pres rm)))).
    + intro pass. rewrite pass. pose proof (proj1 (Bool.andb_true_iff _ _) pass) as [zero _].
      apply Z.eqb_eq in zero. change (rcv=0) in zero;subst rcv. apply evtF_done.
      eapply Arm.implMDA_bindD02.
      * eapply (Print.report resv F fb R d0 d s m sv out written dst);eassumption.
      * intros u dx sx Rx ms (v & grow & fx & mx & ret & rounding & next & pres & rm).
        destruct ret as (rx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & ->).
        pose proof next as ((_ & _ & cx & slx) & p & pr & cp & _).
        destruct (memory F fb Rx dx sx mx cx sv written context slx) as (lx & hx & mix & cxv & ax & ix).
        eapply Arm.implMDA_prefix02. unfold arm_regsSAU. eapply Caller.keep_after_report with (len:=written) (dst:=p);
          [exact lx|exact hx|exact mix|exact cxv|exact ax|exact cp|exact ix|]. apply evtF_done.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
        -- eapply (Keep.keep resv close F fb Rx d0 dx sx mx sv out written p);eassumption.
        -- intros r sy Ry ms' (grow' & b & fy & my & ret' & round' & live' & pres' & room').
           exists true,64,b. split;[lia|]. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption|].
           exists fy,my. split;[exact ret'|]. split;[exact round'|]. split;[exact live'|].
           split;[eapply Arm.presFA_trans02;eassumption|exact room'].
  - intros u dx sx Rx ms (kept & k & v & ticks & grow & fx & mx & ret & roundx & (_ & _ & cx & slotx) & pres & rm).
    destruct ret as (rx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & ->).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
    eapply (Scope.exit_arm resv F fb R0 Rx d0 dx sx m0 mx cx sv [C8 (wz written)] rcv _ kept);
      first [eassumption|reflexivity|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption|
        eapply Arm.presFA_trans02;eassumption].
Qed.
End Finish.

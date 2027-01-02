(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDirect Require QueryAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS ArmKit25SA AFpZoneSA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A54_cl SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzEntA LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GetGzipA GzipNoteA GzipFinishA DirectCallA DirectBindingA SA_A55_walk GzipLocaleA GzSlotUpdatesA EofCallA ErrnoSlotA GzErrorCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A55_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A37_proof.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module W := SA_A55_walk.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
Local Ltac ret_to n := replace (ret_pc (wz n)) with (wz n) by (apply bv_eq;vm_compute;reflexivity).
Lemma direct_format : GzipNoteA.format_ok W.SA55_FMT SU_A55_note.ZF_gz_direct55.
Proof. vm_compute;reflexivity. Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
Section Direct.
 Context {rc:runConstT}.
 Variable resv : list (Z*Z).
 Definition needs_look (d:DS) : bool :=
   match fst (ArmKitM1SA.hgetDA K_GZ d) with
   | Some (_, e) => match h_p e with Some (ZO_gz g) => GzqS.gzdirect_looks g | _ => false end
   | None => false
   end.

 Definition on_input (d:DS) : Prop :=
   ltac:(let T:=eval hnf in (DriverOperationsA.operation resv 55%N) in
     lazymatch T with forall F FB R dx,@?rest F FB R dx => exact (forall F FB R,rest F FB R d) end).

 Local Lemma handle_result R (d:DS) s Q ms :
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (SA_A37_proof.mHG37 d) s Q ms ->
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (SA_A37_proof.mHG37 d) s
     (fun r sx Rx mx => fst r=fst (ArmKitM1SA.hgetDA K_GZ d) /\ Q r sx Rx mx) ms.
 Proof.
   intro H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA,SA_A37_proof.mHG37 in *. rewrite ArmKitM1SA.dsl_hget_runA in *.
   eapply EF.evtF_mono;[exact H|]. intros;split;[reflexivity|assumption].
 Qed.

 Definition selected_read (d:DS) : Prop :=
   forall F FB R dx s m c i e g p,
     dx=sd_pc d (if d_pc d <? d_fe d then d_pc d+1 else d_pc d) ->
     fst (ArmKitM1SA.hgetDA K_GZ d)=Some (i,e) ->
     MemInvAc librep hp AI (arm_ctxA F FB) R dx s m c -> ShadowGzipHandle.source dx c i e g p ->
     GzqS.gzdirect_looks g=true -> DirectBindingA.look_at resv DirectCallA.look_depth p g dx s.

 Lemma on_reached_input d (look:selected_read d) : on_input d.
 Proof.
    intros F FB RNG s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
      OK ESP BK FP MI LEN DF DK DI ROOM NB RSV -> -> FC CAP GZR EK.
    destruct EK as [EK live]. destruct (CAP ltac:(lia)) as [FILE ABS].
    eapply (B.implMDA_ext37 RNG _ (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 55%N d));[intros s0;apply GzipModel.capped_step;[lia|exact FILE]|].
    assert (MODEL : ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 55%N = @ArmsGzqS.op_gz_direct PStateA aptrA (amallocD resv) afreeD psa_so set_so_psa) by reflexivity.
    rewrite MODEL,W.sa55_entry_arm. unfold ArmsGzqS.op_gz_direct.
    destruct MI as (c & MC). pose proof ROOM as ((PC & AC & OB) & PL).
    pose proof (FrameAlignment.A.arm_frame_aligned librep hp F FB RNG d s m c MC) as F64.
    apply B.implMDA_prefix37. unfold arm_regsSA. eapply W.sa55_s0. apply EF.evtF_done.
    eapply B.implMDA_bindD37.
    { apply GetGzipA.query. eapply handle_result. eapply (GetGzipA.get F FB RNG d s m c sv W.SA55_RET_HGET);
        [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC|exists lo,mid;exact DF|exact DK|exact DI|exact PC|exact PL|exact FC]. }
    cbv beta. intros h d2 s2 RNG2 ms2 (w & HRES & picked & POST). cbn [fst snd] in HRES,picked,POST. subst h.
    unfold GetGzipA.post in POST. cbn [fst snd] in POST. cbv zeta in POST.
    destruct POST as (FK2 & -> & D2 & pv & fc2 & m2 & RT2 & FC2 & FP2 & MC2 & DF2 & DK2 & PR2 & MF2 & DI2 & PVR & SRC).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    set (c2:=set_pc c (if d_pc d <? d_fe d then d_pc d+1 else d_pc d)) in *.
    apply B.implMDA_prefix37. unfold arm_regsSA. eapply (W.sa55_s1 _ RNG2 pv FB);[exact PVR| |].
    - intros PZ. destruct w as [[i e]|];[destruct SRC as (g & (PVP & _));exfalso;lia|].
      apply EF.evtF_done. cbv beta iota zeta delta [GetGzipA.query_payload].
      apply (B.implMDA_run37 RNG2 _ (fun dx:DS=>(DSL_SKIP,dx)));[intros;reflexivity|].
      apply EF.evtF_done. eapply (GzipFinishA.post 56%N F FB RNG RNG2 d d2 s m m2 sv 0 _ _ DSL_SKIP);
       [exact FK2|exact FC2|unfold DSL_SKIP;lia|exists c2;exact MC2|exact DF2|exact DK2|exact PR2|exact MF2|lia].
    - intros NZ. destruct w as [[i e]|];[|exfalso;exact (NZ SRC)]. destruct SRC as (g & SRC).
      pose proof SRC as (PVP & IS & HN & HK & HP0 & NTH & PWS).
      assert (HP2 : h_p (nthN i (d_h d2) h_empty)=Some (ZO_gz g)) by (rewrite NTH;exact HP0).
      apply EF.evtF_done. cbv beta iota zeta delta [GetGzipA.query_payload]. rewrite HP0. cbv beta iota zeta.
      eapply B.implMDA_bindD37.
      { eapply (DirectCallA.call_at resv F FB RNG2 d2 s m2 c2 sv i e g pv);
        [apply QueryAsan.verified;
          [unfold DirectCallA.look_depth,ARM_STACK_A,SA_DS_FRAME;lia|];intro reads;eapply look;[exact D2|symmetry;exact picked|exact MC2|exact SRC|exact reads]|eapply DriverRuntimeKitA.arm_keep;[exact PR2|exact live]|rewrite D2;exact FILE|rewrite D2;exact ABS
          |rewrite D2;exact (proj1 GZR)|rewrite D2;eapply (proj2 GZR i g IS);rewrite D2 in HP2;exact HP2
          |rewrite D2;cbn;unfold ARM_TICKS_MAX in AC;lia|exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MC2|exact DF2|exact DK2
          |exact DI2|exact SRC|exact RSV|vm_compute;reflexivity|exact FC2|eapply GzipLocaleA.pin_after;[exact PR2|exact EK]]. }
      cbv beta. intros [v g3] dx s3 RNG3 ms3 (m3 & FR3 & fc3 & z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & -> & FC3 & VV & DH & FK23 & FP3 & MC3 & DF3 & DK3 & PR23 & DI3 & MF23 & HG3).
      ret_to W.SA55_RET_GZD.
      set (d3:=GzSlotUpdatesA.store dx i g3) in *.
      eapply (B.implMDA_run_bind37 RNG3 _ _ dx (tt,d3)).
      { intros sx. unfold d3,GzSlotUpdatesA.store,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.gz_refile_h.
        rewrite DH,NTH,<-DH. reflexivity. }
      cbn [fst snd].
      pose proof (ArmKitPA.mf_transA 0 4 _ _ _ MF2 MF23 ltac:(lia) ltac:(lia)) as MF3.
      destruct (GzErrorCallA.handle_cells F FB RNG3 d3 s3 m3 c2 i g3 pv BK MC3 DI3 (proj1 PVP) IS HG3 PWS)
        as (_ & _ & _ & _ & _ & GV & _).
      apply B.implMDA_prefix37.
      assert (SL : LK.slot_okA 48 4 (48/8) 1) by (change (LK.slot_okA 48 4 6 1);unfold LK.slot_okA,SA_DS_LOC,SA_DS_FKN;lia).
      destruct (LK.arm_slot_numA FB BK) as (FB0 & FB1 & SH0 & SH1).
      assert (IMG0 : 0<=AddrAS.img_hi) by (vm_compute;congruence).
      assert (FB8 : FB mod 8=0) by (clear - F64;Z.div_mod_to_equations;lia).
      destruct (ErrnoSlotA.open_slot F FB RNG3 d3 s3 c2 sv 48 SL m3 FP3 MC3 DF3 DK3) as (sb & wold & E3).
      pose proof (ErrnoSlotA.cells F FB RNG3 d3 s3 c2 sv 48 SL _ _ _ E3) as (MI3 & CS3 & CE3 & RS3 & RE3).
      eapply (W.sa55_err1 _ RNG3 (shadow_of FB) sb);[lia|lia|exact MI3|exact CS3|exact RS3|].
      intros m4 MU4 WM4 MI4 CS4.
      replace (shadow_of FB+7) with (shadow_of FB+6+1) in MU4 by lia.
      destruct (ErrnoSlotA.shadow F FB RNG3 d3 s3 c2 sv 48 OK ESP BK F64 LEN SL _ _ _ _ _ E3 MU4 WM4 MI4 CS4) as (E4 & PR34).
      pose proof (ErrnoSlotA.cells F FB RNG3 d3 s3 c2 sv 48 SL _ _ _ E4) as (_ & _ & CE4 & _).
      eapply (W.sa55_err2 _ RNG3 FB wold);[lia|lia|exact FB8|exact MI4|exact CE4|exact RE3|].
      intros m5 MU5 WM5 MI5 CE5. replace (FB+52) with (FB+48+4) in MU5 by lia.
      destruct (ErrnoSlotA.store_preserves_frame F FB RNG3 d3 s3 c2 sv 48 OK ESP BK F64 LEN SL _ _ _ _ _ E4 MU5 WM5 MI5 CE5) as (E5 & PR45).
      eapply (GzErrorCallA.gzerror_call F FB RNG3 d3 s3 m5 c2 sv i g3 pv 48);
        [exact OK|exact ESP|exact BK|exact F64|exact LEN|exact DI3|exact (proj1 PVP)|exact IS|exact HG3|exact PWS|reflexivity|exact SL|exact E5|].
      intros m6 v6 j11 j12 j13 j14 j15 j16 ER E6 PR56. ret_to W.SA55_RET_GZERR.
      pose proof (ErrnoSlotA.cells F FB RNG3 d3 s3 c2 sv 48 SL m6 (Z_to_bv 8 4) (wz (GzStateS.gz_err g3)) E6) as (MI6 & CS6 & CE6 & _).
      eapply (W.sa55_note _ RNG3 (V_A F) FB (shadow_of FB) (GzStateS.gz_err g3) (Z_to_bv 8 4));
        [exact ER|lia|lia|exact FB8|lia|lia|exact MI6|exact CE6|exact CS6|exact RE3|exact RS3|].
      intros m7 MU7 WM7 MI7 CS7. replace (shadow_of FB+7) with (shadow_of FB+6+1) in MU7 by lia.
      destruct (ErrnoSlotA.shadow F FB RNG3 d3 s3 c2 sv 48 OK ESP BK F64 LEN SL _ _ _ _ _ E6 MU7 WM7 MI7 CS7) as (E7 & PR67).
      destruct (ErrnoSlotA.close_slot F FB RNG3 d3 s3 c2 sv 48 SL _ _ eq_refl E7) as (FP7 & MC7 & DF7 & DK7).
      assert (PR07 : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m7).
      { eapply B.presFA_trans37;[exact PR2|]. eapply B.presFA_trans37;[exact PR23|]. eapply B.presFA_trans37;[exact PR34|].
        eapply B.presFA_trans37;[exact PR45|]. eapply B.presFA_trans37;[exact PR56|]. exact PR67. }
      apply EF.evtF_done. cbv beta. unfold GzqS.gz_errnum. rewrite GV. cbn [fst snd].
      eapply B.implMDA_bindD37.
      { eapply (GzipNoteA.note F FB RNG3 d3 s3 m7 c2 sv W.SA55_RET_NOTE W.SA55_FMT SU_A55_note.ZF_gz_direct55
                  (SU_A55_note.gd55_line v (GzStateS.gz_err g3)) (SU_A55_note.gd55_args v (GzStateS.gz_err g3)));
          [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|exact FP7|exact MC7|exact DF7|exact DK7|exact DI3
          |destruct MF3;lia|destruct MF3;unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;lia|exact FC3|exact direct_format
          |apply SU_A55_note.gd55_args_static;assumption|apply SU_A55_note.gd55_renders_args;assumption|apply SU_A55_note.gd55_fp_calls_args
          |apply SU_A55_note.gd55_line_len|apply SU_A55_note.gd55_line_bytes]. }
      cbv beta. intros [] d8 s8' RNG8 ms8 POST8. cbn [fst snd] in POST8.
      destruct POST8 as (FK8 & a8 & fc8 & m8 & c8 & RT8 & FC8 & FP8 & MC8 & DF8 & DK8 & PR78 & MF8 & DI8).
      destruct RT8 as (ra8 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR8 & ->).
      apply (B.implMDA_run37 RNG8 _ (fun dx:DS=>(DSL_OK,dx)));[intros;reflexivity|].
      unfold arm_regsSA. eapply (W.sa55_tail _ RNG8). apply EF.evtF_done.
      eapply (GzipFinishA.post 55%N F FB RNG RNG8 d d8 s8' m m8 sv 5 _ _ DSL_OK);
        [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans;[exact FK2|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans;[exact FK23|exact FK8]]|exact FC8|unfold DSL_OK;lia
        |exists c8;exact MC8|exact DF8|exact DK8|eapply B.presFA_trans37;[exact PR07|exact PR78]
        |exact (ArmKitPA.mf_transA 4 1 d d3 d8 MF3 MF8 ltac:(lia) ltac:(lia))|lia].
 Qed.

 Theorem from_reached (look:forall d,selected_read d) : DriverOperationsA.operation resv 55%N.
 Proof. intros F FB R d;exact (on_reached_input d (look d) F FB R). Qed.

 Lemma on_selected_input d (look : needs_look d = true -> DirectBindingA.look resv DirectCallA.look_depth) : on_input d.
 Proof.
   apply on_reached_input. intros F FB R dx s m c i e g p entered picked mem src needs.
   apply DirectBindingA.look_at_of,look. unfold needs_look;rewrite picked.
   destruct src as (_ & _ & _ & _ & payload & _);now rewrite payload.
 Qed.

 Theorem direct_operation (look:DirectBindingA.look resv DirectCallA.look_depth) : DriverOperationsA.operation resv 55%N.
 Proof. intros F FB R d. exact (on_selected_input d (fun _=>look) F FB R). Qed.

 Theorem remaining (reads:forall d,needs_look d=true -> on_input d) : DriverOperationsA.operation resv 55%N.
 Proof.
   intros F FB R d. destruct (needs_look d) eqn:requested.
   - exact (reads d requested F FB R).
   - apply on_selected_input. congruence.
 Qed.
End Direct.

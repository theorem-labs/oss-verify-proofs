(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmKitM1SA ArmKit25SA A_vop_libA ProgramInputA LocalCursorA A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A42_walk SA_A05_proof_2 SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module K := ArmKitM1SA.
Module W := SA_A42_walk.

Section Input.
Context {rc:runConstT}.
Theorem read F FB R (d:DS) s m c (sv:list word) p Q
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  0<zlength (d_prog d) -> 0<=p<2^64 ->
  (forall u pc mm, K.boundedDA 257 d=(Z.to_N (u mod 258),sd_pc d pc) ->
     0<=u<65536 -> d_pc d<=pc<=d_fe d -> dinv (sd_pc d pc) -> ArmKitPA.mfSA 0 d (sd_pc d pc) ->
     MemInvAc lr hp AI (arm_ctxA F FB) R (sd_pc d pc) s mm (set_pc c pc) ->
     (exists lo mid,dframeA F FB lo mid sv mm) -> dfkA FB mm -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mm ->
     forall link y1 y2 y3 y4 y5 y6 y7,
     (p=0 -> ExecF.evtF psegsAS R Q
        (MS (arm_regsSA F FB (wz 2) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz u) y1 y2 y3 y4 y5 y6 y7
          (wz p) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz SA_DEPI) fc None mm (seg_rom psegsAS))) /\
     (p<>0 -> forall scratch, ExecF.evtF psegsAS R Q
        (MS (arm_regsSA F FB (wz (FB+224)) (wz W.SA42_RET_UNG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
            (wz (u mod 258-1)) (wz p) scratch y3 y4 y5 y6 y7 (wz p) (wz (u mod 258-1)) s8 s9 s10 s11 t3 t4 t5 t6)
           fr (wz AddrAS.f_gzungetc) fc None mm (seg_rom psegsAS)))) ->
  ExecF.evtF psegsAS R Q
     (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
           s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         fr (wz W.SA42_RET_HGET) fc None m (seg_rom psegsAS)).
Proof.
  intros ok sp block len fp mem (lo & mid & frame) fake inv cursor prog prange next.
  destruct (ProgramInputA.available lr hp AI F FB R d s m c ok sp block fp mem prog)
    as (v & payload & mi & pre & stk & h16 & atop & sep & ends & pl & shb & shv & shp & rv & rp & vi & rs & ri & rvc & rvs & rpc & rps & rel & wf).
  set (bs:=to_bytes (d_prog d)) in *. set (pc:=H_u16.u16_pc c bs). set (u:=H_u16.u16_val c bs).
  destruct (SA_A05_proof_2.cursor16_model05 hp _ _ d c rel wf) as (model & pc_range & urange).
  fold bs pc u in model,pc_range,urange.
  assert (bounded:K.boundedDA 257 d=(Z.to_N (u mod 258),sd_pc d pc)).
  { unfold K.boundedDA. change (K.u16DA d) with (A_vop_libA.u16DSA d). rewrite model.
    change ((Z.to_N u mod 258)%N,sd_pc d pc) with ((Z.to_N u mod Z.to_N 258)%N,sd_pc d pc).
    rewrite Z2N.inj_mod by lia. reflexivity. }
  assert (inv':dinv (sd_pc d pc)).
  { pose proof (K.boundedD_prstep 257 d) as step. rewrite bounded in step.
    eapply ArmKit25SA.prstep_dinv;[exact step|exact cursor|exact inv]. }
  unfold arm_regsSA. apply W.sa42_s1. eapply ExecF.evtF_cut.
  { eapply (A_u16f.dsl_u16_specA R (ac_s1 F) (V_A F) c bs (ac_lo F) m fr fc);assumption. }
  intros ms (link & y1 & y2 & y3 & y4 & y5 & y6 & y7 & mm & -> & changed & written & mem' & vm' & _).
  fold pc u in vm' |- *. replace (ret_pc (wz W.SA42_RET_U16)) with (wz W.SA42_RET_U16) by (apply bv_eq;vm_compute;reflexivity).
  destruct (LocalCursorA.advance lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    ltac:(operation_frame) ltac:(operation_frame) F FB R d s m mm c sv lo mid pc 16 ok sp block len mem frame fake
    ltac:(lia) pc_range vm' changed written mem') as (memx & framex & fakex & kept).
  destruct (next u pc mm bounded urange pc_range inv' (SA_A29_proof.mf_sd_pc29 0 d pc ltac:(lia) pc_range)
    memx (ex_intro _ lo (ex_intro _ mid framex)) fakex kept link y1 y2 y3 y4 y5 y6 y7) as [miss live].
  eapply (W.sa42_s2 _ R p u FB);[exact prange|exact urange|exact miss|exact live].
Qed.
End Input.

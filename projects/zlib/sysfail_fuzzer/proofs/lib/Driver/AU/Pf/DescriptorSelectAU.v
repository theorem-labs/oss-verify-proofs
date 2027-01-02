(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk RunConst Arr Cells Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA DriverRuntimeKitA DriverCallerFrameA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorMemoryAU DescriptorModeEntryAU DescriptorEndsAU DescriptorLookupAU DescriptorChoiceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorByteCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Mem:=DescriptorMemoryAU.
Module HP:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Module E:=DescriptorEndsAU.
Module Lookup:=DescriptorLookupAU.
Section Select.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (lo mid:list BvBase.byte) (sv:list word) (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
Context (ctx:E.context resv F fb R d s m c lo mid sv la lbl err)
  (goal:machine_state -> Prop) (exits:E.routes resv F fb R d m c goal).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation regs := (arm_regsSAU F fb).
#[local] Abbreviation live := (E.live F fb d m c).
#[local] Abbreviation command := (E.action resv d).
#[local] Abbreviation capture := (E.capture resv F fb R d s m c lo mid sv la lbl err ctx).
#[local] Abbreviation reader := (E.reader resv F fb R d s m c lo mid sv la lbl err ctx).
#[local] Abbreviation join := (proj1 exits).
#[local] Abbreviation skip := (proj2 exits).
#[local] Abbreviation cc q := (set_pc c q).
#[local] Abbreviation dd q := (sd_pc d q).
#[local] Abbreviation vm := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation saved11 := (wz vm).
#[local] Abbreviation handle_src x := (wz 0).
Local Notation pc off := (wz (addr! (AddrAUS.f_dsl_step+off))).
Lemma advance W mx q my r : live mx q -> sub_fp W (Mem.operands F) -> q<=r<=d_fe d ->
  munch W mx my -> wmono segs mx my -> mem_inv segs my -> VAT segs my vm (cc r) -> live my r.
Proof.
  intros (bound & prev & shadow) subset limit writes mono valid cursor.
  pose proof ctx as [ok stack fake _ _ inv _ _ _ _ _ _ _ _ _ _ _ _].
  destruct (Mem.operand_step F fb R d s m c la lbl err ok stack fake inv W mx q my r prev subset
    writes mono valid cursor) as [tracked shade]. split;[lia|split;[exact tracked|apply shade;exact shadow]].
Qed.
Lemma read_bound mx q : live mx q -> q<=u8_pc (cc q)<=d_fe d.
Proof.
  intros [bound _]. pose proof ctx as [_ _ _ _ _ (_ & (_ & _ & _ & _ & finish & _) & _) _ _ _ _ _ _ _ _ _ _ _ _].
  change (mv_frame_end c=d_fe d) in finish. rewrite <-finish. apply (u8_pc_mono (cc q));cbn [set_pc mv_frame_end mv_pc];lia.
Qed.
Lemma handle mx q (rcw:word) t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  live mx q -> rw_cells segs mx (sp+112) [C8 (wz 0)] -> frm0 fc ->
  command=DescriptorModel.after_source resv 0 (dd q) ->
  evtF segs R goal (MS (regs (handle_src rcw) (pc 0x800) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
    (wz vm) (wz K_FD) (wz (sp+112)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 saved11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_dsl_hget) fc None mx (seg_rom segs)).
Proof.
  intros state cleared frm chosen.
  pose proof ctx as [ok stack fake align fp _ saves _ _ _ room _ _ _ _ _ _ _].
  destruct (capture mx q state) as (buf & named & slot & _).
  pose proof slot as (_ & current & saved & _). pose proof named as (_ & rel & wf & _).
  pose proof (DescriptorModel.scan HP.hpA (dd q) (cc q) (ac_pay G) (ac_cfg G) rel wf) as scan.
  pose proof (DescriptorModel.handle resv (dd q) _ _ scan) as result.
  pose proof (read_bound mx q state) as limit.
  unfold arm_regsSAU. eapply (Lookup.route F fb R (dd q) s mx (cc q)) with (x21:=rcw);[exact ok|exact stack|exact fake|exact fp|exact current|exact (proj2 room)| |].
  - eapply (Lookup.cell F fb R (dd q) s mx (cc q) ok stack fp current sv saved cleared).
  - intros my cursor valid writes mono ra a1 a2 a3' a4' a5' a6' a7'.
    assert (subset:sub_fp (Lookup.changes F) (Mem.operands F)).
    { intros addr off. cbn [Lookup.changes Mem.operands outside] in *;intuition lia. }
    assert (now:live my (u8_pc (cc q))) by (eapply advance;[exact state|exact subset|exact limit|exact writes|exact mono|exact valid|exact cursor]).
    split.
    + intros missing. eapply skip;[exact now|exact frm|]. rewrite chosen,result,missing. reflexivity.
    + intros fd ptr present signed range. eapply (join 0%N fd);[exact now|lia|exact signed|exact frm|].
      rewrite chosen,result,present. reflexivity.
Qed.
#[local] Abbreviation source3 third := (if (third:bool) then 3%N else 1%N).
#[local] Abbreviation val3 third := (if (third:bool) then SU_A36_walk.fd_src3 else SU_A36_walk.fd_src1).
#[local] Abbreviation operand q := (u8_val (cc q) (to_bytes (d_prog d))).
Lemma decode_byte third mx q : live mx q -> command=DescriptorModel.after_source resv (source3 third) (dd q) ->
  command=DescriptorModel.after_fd resv (source3 third) (Some ((val3 third) (operand q))) (dd (u8_pc (cc q))).
Proof.
  intros state chosen. destruct (capture mx q state) as (buf & (_ & rel & wf & _) & _).
  pose proof (u8_val_range (cc q) (to_bytes (d_prog d))). rewrite chosen.
  destruct third;[apply (DescriptorModel.three resv HP.hpA (dd q) (cc q) (ac_pay G) (ac_cfg G))|
    apply (DescriptorModel.one resv HP.hpA (dd q) (cc q) (ac_pay G) (ac_cfg G))];first [exact rel|exact wf|exact (proj1 (u8_val_range (cc q) (to_bytes (d_prog d))))].
Qed.
Lemma signed_byte third b : -2^31<=(val3 third) b<2^31.
Proof.
  destruct third;unfold SU_A36_walk.fd_src1,SU_A36_walk.fd_src3.
  - pose proof (Z.mod_pos_bound b 64 ltac:(lia));lia.
  - pose proof (Z.mod_pos_bound b 16 ltac:(lia)). destruct (b mod 16 <? 3);lia.
Qed.
Lemma bytes third mx q t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  live mx q -> frm0 fc -> command=DescriptorModel.after_source resv (source3 third) (dd q) ->
  evtF segs R goal (MS (regs (wz (Z.of_N (source3 third))) (if third then pc 0x3188 else pc 0x3168)
    (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz vm) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 saved11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_dsl_u8) fc None mx (seg_rom segs)).
Proof.
  intros state frm chosen. pose proof (decode_byte third mx q state chosen) as decoded.
  pose proof (reader mx q state) as input. pose proof ctx as [_ _ _ _ fp _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof (proj1 (proj2 (proj2 fp))) as img. pose proof (u8_val_range (cc q) (to_bytes (d_prog d))) as range.
  unfold arm_regsSAU. eapply (DescriptorByteCallAU.read F R (dd q) (cc q) mx);[exact input|destruct third;apply bv_eq;vm_compute;reflexivity|].
  intros my ra b1 b2 b3 b4 b5 cursor valid written mono.
  assert (now:live my (u8_pc (cc q))).
  { eapply advance;[exact state| |exact (read_bound mx q state)|exact written|exact mono|exact valid|exact cursor].
    intros addr off;cbn [Mem.operands outside] in *;intuition lia. }
  destruct third;cbn beta iota in decoded |- *.
  - eapply DescriptorChoiceAU.source_three;[exact range|exact img|].
    intros fd ->. eapply (join 3%N);first [exact now|lia|apply (signed_byte true)|exact frm|exact decoded].
  - eapply DescriptorChoiceAU.source_one;[exact range|exact img|].
    intros a0x a1x fd ->. eapply (join 1%N);first [exact now|lia|apply (signed_byte false)|exact frm|exact decoded].
Qed.
End Select.

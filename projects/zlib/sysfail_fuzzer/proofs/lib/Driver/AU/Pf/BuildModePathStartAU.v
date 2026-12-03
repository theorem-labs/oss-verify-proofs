(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Cells Frame Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipPathModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA ShadowA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA AFpZoneSAU ArmFrameKitSA ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModePathAU GzipOpenPathAU SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.CurrentStringSiteA.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Import ListNotations.
Local Open Scope Z_scope.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModePathAU.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Section Path.
  Context {rc:runConstT}.
  Variable library : (word->option BvBase.byte) -> DS -> list Z ->
    list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Variables (F:actxA) (fb:Z) (R R':footprint) (d dx:DS) (s sx:PStateA) (m:word->option BvBase.byte)
    (c:vmc) (la lb:list (AsanCtrl.aptr*Z*Z)) (err:word) (lo mid:list BvBase.byte) (sv:list word).
  Variables s7 s8 s9 s10:word.
  Variable raw:list Z.
  #[local] Abbreviation addr := (AddrAUS.f_dsl_step).
  #[local] Abbreviation call_pc := GzipOpenPathAU.call_pc.
  #[local] Abbreviation pair z := [C1 (Z_to_bv 8 z);C1 (Z_to_bv 8 z)].
  #[local] Abbreviation inv F' R0 d0 s0 m0 c0 l := (Inv.MemInvAo library hp AI F' R0 d0 s0 m0 c0 l lb err).
  #[local] Abbreviation ctx := (arm_ctxA F fb).
  #[local] Abbreviation frame := (CB 96 lo::C8 (wz fb)::CB 16 mid::map C8 sv).
  #[local] Abbreviation post := (Site.cstrSA_post library hp AI ctx 255%N d c m la lb err (ac_s1 F) frame
    call_pc (wz (ac_sp F)) (wz (ac_s1 F)) (wz fb) (wz (shadow_of fb)) (wz fb) (wz 2) s7 s8 s9 s10 (wz SHB) (wz (V_A F))).
  #[local] Abbreviation regs ptr := (fun t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 =>
    arm_regsSAU F fb (wz 2) (wz (addr+0x754)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
      (wz (fb+768)) (wz (ac_s1 F+112)) a3 a4 a5 a6 a7 (wz ptr) (wz (fb+768)) s9 s10 (wz SHB) (wz (V_A F)) t3 t4 t5 t6).

  Definition entered_for (ms:machine_state) := exists pid A c' m0 mx fr fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=MS (regs (A+16) t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz AddrAUS.f_build_mode) fc None mx (seg_rom segs) /\
    frm0 fc /\ inv ctx R' dx sx m0 c' ((pid,A,16+zlength raw)::la) /\
    dframeA F fb lo mid sv m0 /\ dfkA fb m0 /\ fpA F R' /\ dinv dx /\ mfSA 0 d dx /\ presFA AI ctx (winVA ctx) m m0 /\
    0<A+16<2^47 /\ bytes_at segs m0 (A+16) (map (Z_to_bv 8) (GzipPathModel.path raw)++[Z_to_bv 8 0]) /\
    Forall (fun b=>0<b<256) (GzipPathModel.path raw) /\ zlength (GzipPathModel.path raw)+1<=zlength raw /\ zlength raw<=256 /\
    rw_cells segs mx (shadow_of fb+96) (pair 0) /\ munch [(shadow_of fb+96,shadow_of fb+98)] m0 mx /\ wmono segs m0 mx /\ mem_inv segs mx.

  Lemma start_for ms :
    actx_okA F -> Region.ablk fb (fb+1024) -> fpA F R -> MemInvAc library hp AI ctx R d s m c -> dfkA fb m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' -> post (Some raw,dx) sx R' ms -> evtF segs R' entered_for ms.
  Proof.
    intros ok block fp old fk grown P.
    unfold Site.cstrSA_post in P. cbv beta iota zeta in P.
    destruct P as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
      fr & fc & m0 & c' & la' & -> & frm & current & df & keep & di & model & _ & _ & _ & _ & _ &
      pid & A & -> & -> & _ & cell & values & nul & len).
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F fb ok block)) as site.
    pose proof (AFpZoneSAU.fpA_fpk_minvc AI library hp ctx R R' R d s m c site old grown fp) as fp'.
    pose proof (SAU_A54_cl.dfk_client54 library hp AI F fb R d s m m0 c ok block old fk keep) as fk'.
    assert (closed:MemInvAc library hp AI ctx R' dx sx m0 c') by (apply Inv.MemInvAc_iff;exists ((pid,A,16+zlength raw)::la),lb,err;exact current).
    pose proof current as (_ & _ & _ & _ & _ & heap & _).
    assert (hit:In (Region.HB pid A (16+zlength raw)) (Inv.LBa ctx ((pid,A,16+zlength raw)::la) lb)).
    { apply in_or_app;left;apply in_map_iff. exists (pid,A,16+zlength raw). split;[reflexivity|apply in_or_app;right;now left]. }
    destruct (Kind.AI_block AI _ _ _ _ m0 pid A (16+zlength raw) heap hit) as (_ & (allocated & _) & _).
    pose proof (Region.ablk_lin _ _ allocated) as limits.
    assert (ptr:0<A+16<2^47) by (clear - limits len;lia).
    destruct (GzipPathModel.prefix segs raw m0 (A+16) nul values len cell) as (bytes & chars & plen).
    pose proof (ArmLocalKitSA.arm_slot_numA fb block) as (fblo & top & img & sh).
    assert (shigh:shadow_of fb+98<2^47) by
      (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;clear - top;Z.div_mod_to_equations;lia).
    pose proof (proj2 (ArmLocalKitSA.arm_slot_rngA library hp AI F fb R' dx sx m0 c' 768 16 96 2
      ltac:(unfold ArmLocalKitSA.slot_okA,SAU_DS_LOC,SAU_DS_FKN;lia) fp' closed)) as sr.
    pose proof (GzipOpenPathAU.mode_shadow _ _ (proj2 (proj2 fk'))) as before.
    pose proof current as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & inv0 & _).
    assert (pc:ret_pc call_pc=call_pc) by (apply bv_eq;vm_compute;reflexivity). rewrite pc.
    eapply Walk.call;try eassumption;[assert (0<=AddrAUS.img_hi) by lia;clear - img H;lia|exact (proj1 (proj2 (proj2 fp')))|].
    intros mx red delta mono memory. apply evtF_done.
    exists pid,A,c',m0,mx,fr,fc,t0,t1,t2,a3,a4,a5,a6,a7,t3,t4,t5,t6.
    repeat first [split;[reflexivity|]|split;[assumption|]|split;[lia|]|assumption].
  Qed.
End Path.

Definition entered {rc:runConstT} := @entered_for rc lr.
Definition start {rc:runConstT} := @start_for rc lr.

Definition at_call_for {rc:runConstT} library F fb R d dx sx m la lb err lo mid sv (s7 s8 s9 s10:word) raw ms :=
  @entered_for rc library F fb R d dx sx m la lb err lo mid sv s9 s10 raw ms.

Definition at_call {rc:runConstT} := @at_call_for rc lr.

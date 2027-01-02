(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Image Walk Frame RunConst Arr Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RealOutFrameAU RealHandleAU DescriptorHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SharedCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdCloseWalkAU.
Module Native:=SharedCallsAU.
#[local] Abbreviation low_word := FdCloseWalkAU.fd_cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hgetN_siteSA.
Module L:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module FRep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module Inv:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module AK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Section Lookup.
  Context {rc:runConstT} (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
  #[local] Abbreviation G := (arm_ctxA F fb).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation sp := (ac_s1 F).
  #[local] Abbreviation q := (U_u8.u8_pc c).
  #[local] Abbreviation b := (U_u8.u8_val c (to_bytes (d_prog d))).
  #[local] Abbreviation result := (DescriptorModel.lookup (sd_pc d q) (DescriptorModel.number b 16)).
  #[local] Abbreviation site := (wz (addr! (AddrAUS.f_dsl_step+0x800))).
  Context (ok:actx_okA F) (stack:ac_sp F=sp+SAU_DS_FRAME) (fake:ABase.ablk fb (fb+1024))
    (fp:fpA F R) (inv:MemInvAc FRep.librepFullA L.hpA AI G R d s m c).
  Lemma cell sv : (exists lo mid,dframeA F fb lo mid sv m) -> rw_cells segs m (sp+112) [C8 (wz 0)] ->
    H.hgetN_cellSA G R m sp (sp+112) (wz 0).
  Proof.
    intros frame zero. destruct (RealOutFrameAU.open_frame F fb sv m frame) as [w slot].
    pose proof (RealHandleAU.cell F fb R d s m c sv w ok stack fp inv slot) as [_ address].
    exact (conj zero address).
  Qed.
  Lemma read (Q:machine_state->Prop) (x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) fr fc :
    0<zlength (d_prog d) -> H.hgetN_cellSA G R m sp (sp+112) (wz 0) ->
    (forall ms, H.hgetN_postSA FRep.librepFullA L.hpA AI G sp K_FD d s c m (sp+112) (wz 0)
      site x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 fr fc
      (result,sd_pc d q) s R ms -> evtF segs R Q ms) ->
    evtF segs R Q (MS (mkR site (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) (wz K_FD) (wz (sp+112))
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      fr (wz AddrAUS.f_dsl_hget) fc None m (seg_rom segs)).
  Proof.
    intros prog out next. pose proof (proj1 (AK.arm_site_ofSA F fb ok fake)) as ctx.
    destruct (proj1 (Inv.MemInvAc_iff FRep.librepFullA L.hpA AI _ _ _ _ _ _) inv)
      as (la & lbl & err & named). pose proof named as (_ & rel & wf & _).
    pose proof (Native.hgetN_call G R d s m c K_FD sp (sp+112) (wz 0) site x3 x4 x5 x6 x7 x8 x9
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 fr fc ctx fp inv prog
      ltac:(cbn;tauto) ltac:(change (ac_sp G) with (ac_sp F);unfold ARM_STACK_A,H.HGETN_DEPTH_SA,SAU_DS_FRAME in *;lia)
      ltac:(change (ac_sp G) with (ac_sp F);lia) out) as native.
    unfold I.implMDA in native. rewrite (DescriptorModel.scan L.hpA d c (ac_pay G) (ac_cfg G) rel wf) in native.
    eapply evtF_cut;[exact native|]. intros ms [_ post]. apply next. exact post.
  Qed.
  Lemma signed_slot i e : (i<16)%N -> e=nthN i (d_h d) h_empty -> h_kind e=K_FD ->
    exists fd,h_p e=Some (ZO_fd fd) /\ h_n e=fd /\ -2^31<=fd<2^31.
  Proof.
    intros small -> kind. destruct (proj1 (Inv.MemInvAc_iff FRep.librepFullA L.hpA AI _ _ _ _ _ _) inv)
      as (la & lbl & err & vat & rel & wf & arena & blocks & heap & lib & rest).
    assert (member:In (nthN i (d_h d) h_empty) (d_h d)).
    { rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ wf). lia. }
    destruct (L.ll_kindsA _ _ FRep.lib_lawsA_full _ _ _ _ _ _ lib member) as (_ & _ & _ & _ & _ & _ & _ & typed).
    destruct (proj1 typed kind) as [fd found]. exists fd. split;[exact found|].
    destruct lib as (arena_objects & state & (tree & slots) & others). rewrite !nthN_nth in *.
    destruct (slots (N.to_nat i) ltac:(lia)) as (_ & _ & shape). rewrite found in shape.
    destruct shape as (_ & value & bound). split;[exact value|unfold FD_BASE,NFD in bound;lia].
  Qed.
  Definition changes := [(V_A F+16,V_A F+24);(sp+112,sp+120);(sp-64,sp)].
  Lemma route (Q:machine_state->Prop) (x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) fr fc :
    0<zlength (d_prog d) -> H.hgetN_cellSA G R m sp (sp+112) (wz 0) ->
    let regs ra a0 a1 a2 a3 a4 a5 a6 a7 src fd :=
      mkR ra (wz sp) x3 x4 x5 x6 x7 x8 (wz sp) a0 a1 a2 a3 a4 a5 a6 a7
        x18 (wz (shadow_of fb)) x20 src fd x23 x24 x25 x26 x27 x28 x29 x30 x31 in
    (forall mx, VAT segs mx (V_A F) (set_pc c q) -> mem_inv segs mx -> munch changes m mx -> wmono segs m mx ->
      forall ra a1 a2 a3 a4 a5 a6 a7,
      (DescriptorModel.stored result=None ->
        evtF segs R Q (MS (regs ra (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz 2) x22)
          fr (wz (addr! (AddrAUS.f_dsl_step+0x3a3c))) fc None mx (seg_rom segs))) /\
      (forall fd ptr,DescriptorModel.stored result=Some fd -> -2^31<=fd<2^31 -> 0<ptr<2^64 ->
        evtF segs R Q (MS (regs ra (wz ptr) a1 a2 a3 a4 a5 a6 a7 (wz 0) (wz fd))
          fr (wz (addr! (AddrAUS.f_dsl_step+0x3190))) fc None mx (seg_rom segs)))) ->
    evtF segs R Q (MS (regs site (wz (V_A F)) (wz K_FD) (wz (sp+112)) x13 x14 x15 x16 x17 (wz 0) x22)
      fr (wz AddrAUS.f_dsl_hget) fc None m (seg_rom segs)).
  Proof.
    intros prog out regs next. unfold regs. eapply read;[exact prog|exact out|].
    intros ms (ra & a1 & a2 & a3 & a4 & a5 & a6 & a7 & mx & -> & _ & _ & mc & range & found & writes & mono & _).
    cbn [fst snd] in mc,range,found. pose proof (proj1 (Inv.MemInvAc_iff FRep.librepFullA L.hpA AI _ _ _ _ _ _) inv)
      as (la & lbl & er & _ & (_ & _ & cursor & _ & finish & _) & _).
    rewrite <-cursor,<-finish in mc. change (MemInvAc FRep.librepFullA L.hpA AI G R (sd_pc d q) s mx (set_pc c q)) in mc.
    destruct (proj1 (Inv.MemInvAc_iff FRep.librepFullA L.hpA AI _ _ _ _ _ _) mc)
      as (la' & lbl' & er' & vm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & good & _).
    replace (sp+112+8) with (sp+120) in writes by lia.
    destruct (next mx vm good writes mono ra a1 a2 a3 a4 a5 a6 a7) as [absent opened].
    assert (ret:ret_pc site=site) by (apply bv_eq;vm_compute;reflexivity). rewrite ret. cbn [fst].
    destruct out as (_ & _ & _ & _ & word_range & _).
    assert (rl:rng R (sp+112) 4) by (eapply rng_sub';[exact word_range|lia]).
    pose proof ok as (_ & low & room & upper & top & _). pose proof (@ATOP_lo rc).
    assert (bounds:0<=sp /\ sp+120<2^47) by (unfold ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *;lia).
    pose proof (proj1 (proj2 (proj2 fp))) as image.
    destruct result as [[i e]|] eqn:selected.
    - destruct found as (small & index & kind & nonnull & points & positive & word).
      destruct (signed_slot i e small index kind) as (fd & points_fd & value & signed).
      rewrite value in word. unfold DescriptorModel.stored in opened. rewrite points_fd,value in opened.
      eapply DescriptorHandleAU.returned with (fd:=fd);
        first [exact range|exact signed|exact (proj1 bounds)|exact (proj2 bounds)|exact image|
          exact (low_word _ _ _ word)|exact rl|intros;lia|intros;eapply opened;[reflexivity|exact signed|lia]].
    - eapply DescriptorHandleAU.returned with (fd:=0);
        first [exact range|lia|exact (proj1 bounds)|exact (proj2 bounds)|exact image|
          exact (low_word _ _ _ found)|exact rl|intros;apply absent;reflexivity|intros;contradiction].
  Qed.
End Lookup.

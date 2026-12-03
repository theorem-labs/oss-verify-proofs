(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfInnerSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzEntryKitAU GzVprintfSAU
  GzDpostSeqAU GzRepsCAU GzRepsCKeepAU GzStateAU GzLeafKeepAU GzOpenSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfEntryWalkAU FwPf1U GzipParamsGuardAU GzipPrintfHeadFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module E := GzipPrintfHeadFrameAU.
Local Notation wz := (Z_to_bv 64).
Local Notation depth := E.depth.
Local Notation caller_pc := (wz (AddrAUS.f_gzvprintf+0xcc)).
Local Notation err_depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation ticks := GzVprintfSAU.GZVPRINTF_TICKS_A.
Local Notation GD := GzRepsCAU.gz_defrepCA.
Local Notation GI := GzRepsCAU.gz_infrepCA.
Local Notation table d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).

Section Entry.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation reserve resv := (fun L => AMalloc_iface.aresv_ok L resv).
Definition post := @GzipPrintfInnerSpecAU.post rc.
Definition error_pre resv := GzOpenSAU.cpreA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
  C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv) err_depth GzOpenS.GZERROR_TICKS.

Theorem route resv FOK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary (Q : machine_state -> Prop) :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary ->
  (forall ms, (gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0)) ->
    post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d ((-2,g),d) st R ms -> Q ms) ->
  (forall m', gz_mode g = GZ_WRITE -> (gz_err g = 0 \/ gz_again g <> 0) ->
    E.state resv (fun _ => True) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
      fmt slots args r ticks m' st d bs g fc R ->
    error_pre resv L R m' st d LB bs FK caller_pc (wz (bv_unsigned sp-128)) tp fc lo B ->
    evtF psegsAUS R Q
      (MS (mkR caller_pc (wz (bv_unsigned sp-128)) gp tp t0 t1 t2 (wz (shadow_of (p+120))) a0 a0 (wz 0) (wz 0)
        a3 a4 a5 a6 a7 a2 a1 s4 s5 s6 s7 (wz (p+120)) (wz SHB) s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_error) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    F (wz AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
Proof.
  intros input refuse accept. pose proof input as (_ & pointer & positive & _ & _ & ((rep & reader & writer) & owned) & _ & _ & before & _).
  pose proof (GzEntryKitAU.gz_entryA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
    C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv)
    GD GI C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA
    depth ticks 128 L R m st d LB bs FK ra sp tp fc lo B p g ltac:(split; apply Z.leb_le; reflexivity) before rep owned)
    as (inv & stack & room & floor & avail & stack_rng & img & base & fp & separate & [p0 ptop] & listed).
  pose proof (GzipParamsGuardAU.handle_fields_after [] R m m GD GI (table d bs) p g rep fp
    (munch_refl _ _) (wmono_refl _ _) I ltac:(intros; exact I))
    as ((mode32 & _ & _ & _ & mode) & (err32 & _ & _ & _ & err) & (again32 & _ & _ & _ & again) & _).
  pose proof (GzSlotLeafSA.gzrepA_blkA GD GI m _ p g rep) as block.
  pose proof before as [(_ & _ & _ & _ & sp_bound & _) (_ & _ & _ & _ & top & _)].
  pose proof (proj2 (@ATOP_range rc)) as hi.
  assert (p64 : p+248 <= 2^64) by (unfold ATOP_MAX in hi; lia).
  assert (test : (gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0)) \/
    (gz_mode g = GZ_WRITE /\ (gz_err g = 0 \/ gz_again g <> 0))).
  { destruct (Z.eq_dec (gz_mode g) GZ_WRITE), (Z.eq_dec (gz_err g) 0), (Z.eq_dec (gz_again g) 0); tauto. }
  destruct test as [bad|[write valid]].
  -
    eapply (GzipPrintfEntryWalkAU.gzv_refuse_walkA R _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p (gz_mode g) (gz_err g) (gz_again g));
      first [exact bad|eassumption|idtac].
    intros v0 v1 result b1 b2 v2 v3 v8 v9 j m' code mu wm inv' local frame;
    eapply (GzipPrintfEntryWalkAU.gzv_epilogue_walkA R _ ra sp gp tp t0 t1 t2 v0 v1 result b1 b2 a3 a4 a5 a6 a7 v2 v3 s4 s5
      s6 s7 v8 v9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F fc m' lo);
      first [eassumption|lia|idtac].
    intro full; apply evtF_done; apply refuse; [exact bad|];
    assert (chg := GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) 128 ltac:(lia) ltac:(lia) mu wm);
    assert (value : result = wz (-2)) by (apply bv_eq; rewrite unsigned_lit_wrap; exact code);
    subst result; unfold post,GzipPrintfInnerSpecAU.post,GzVprintfSAU.gzv_postA;
    exists t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6,F,fc,m',bs; split; [reflexivity|];
    split; [eapply GzDpostSeqAU.gz_call_post_frameA; first [eassumption|apply C.gzc_pre_frameA|apply C.gzc_sys_pre_lawA|
      apply C.gzc_errno_cell_lawA|apply C.gzc_aheap_below_lawA|apply C.gzc_apres_stk_lawA]|];
    split; [intros x e old; now left|]; split; [intros x e k _ _ found; exact (LibBlkMapA.bmapA_In _ _ _ _ found)|];
    split; [|exact owned]; split;
    [eapply GzLeafStateAU.gzrepA_stk_chg with (LB:=LB++bs) (lo:=lo) (sp:=bv_unsigned sp);
      first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA
        |apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA
        |apply GzEntryKitAU.gz_in_heap_appA; exact owned|exact (proj2 chg)]|];
    split; [exact reader|]; intros mode_write; destruct (writer mode_write) as [empty valid]; split; [exact empty|];
    eapply FwPf1U.gzf_whinv_chgA with (lo:=lo) (sp:=bv_unsigned sp); eassumption.
  -
    eapply (GzipPrintfEntryWalkAU.gzv_to_error_walkA R _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p (gz_mode g) (gz_err g) (gz_again g));
      first [exact valid|exact write|eassumption|idtac].
    intros v0 v1 x0 x1 x2 v8 v9 j m' k0 k1 val zero1 zero2 k8 k9 mu wm inv' local frame;
    assert (v0=wz (shadow_of (p+120))) by (rewrite <- k0; symmetry; apply Z_to_bv_bv_unsigned);
    assert (v1=a0) by (apply bv_eq; now rewrite k1,pointer);
    assert (x0=a0) by (apply bv_eq; now rewrite val,pointer);
    assert (x1=wz 0) by (rewrite <- zero1; symmetry; apply Z_to_bv_bv_unsigned);
    assert (x2=wz 0) by (rewrite <- zero2; symmetry; apply Z_to_bv_bv_unsigned);
    assert (v8=wz (p+120)) by (rewrite <- k8; symmetry; apply Z_to_bv_bv_unsigned);
    assert (v9=wz SHB) by (rewrite <- k9; symmetry; apply Z_to_bv_bv_unsigned);
    subst v0 v1 x0 x1 x2 v8 v9; apply accept; [exact write|exact valid|eapply E.entered; eassumption|].
    eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
    C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA
    C.gzc_errno_pushA depth ticks err_depth GzOpenS.GZERROR_TICKS L R m m' st d LB bs FK ra caller_pc sp tp fc
    (bv_unsigned sp-128) lo B before);
    first [exact inv'|exact local|exact (GzEntryKitAU.gz_chg_of_munchA m m' (bv_unsigned sp-128) (bv_unsigned sp) 128 ltac:(lia) ltac:(lia) mu wm)
     |apply Z.leb_le; reflexivity|apply Z.ltb_lt; reflexivity|reflexivity|replace (bv_unsigned sp-(bv_unsigned sp-128)) with 128 by lia; reflexivity
     |assert (128+err_depth<=depth) by (apply Z.leb_le; reflexivity); lia|lia].
Qed.
End Entry.

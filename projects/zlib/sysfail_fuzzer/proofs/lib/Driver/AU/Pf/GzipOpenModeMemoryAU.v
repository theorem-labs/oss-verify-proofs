(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step RunConst Arr Cells Mem Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA OpenFrameAU ArmLocalKitSA ArmFrameKitSA SAU_s0win ASpKitSAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.
Module Pres := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.
Module IO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.
Module Stack := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_s0win.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Definition window F fb (iv:Z*Z) :=
  (V_A F<=fst iv /\ snd iv<=V_A F+SAU_V_SIZE) \/
  (ac_lo F+4096<=fst iv /\ snd iv<=ac_sp F) \/ LK.slot_winA fb (fst iv) (snd iv).
Section ModeMemory.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m mx:mem) (c:vmc) (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word)
  (ok:actx_okA F) (fake:B.ablk fb (fb+1024)) (align:fb mod 64=0)
  (inv:Inv.MemInvAo Full.librepFullA HP AI (arm_ctxA F fb) R d s m c la lbl err).
Context (W:list (Z*Z)) (writes:Forall (window F fb) W) (changes:munch W m mx) (mono:wmono psegsAUS m mx).
Lemma warm : Inv.warmLA (arm_ctxA F fb) fb W [].
Proof.
  clear changes. induction writes as [|[lo hi] rest loc tail IH];[apply Inv.warmLA_nil|]. destruct loc as [a|[b|[f|sh]]];cbn [fst snd] in *.
  - apply Inv.warmLA_cons_V;[exact (proj1 a)|exact (proj2 a)|exact (IH tail)].
  - apply Inv.warmLA_cons_stk;[exact (proj1 b)|exact (proj2 b)|exact (IH tail)].
  - apply Inv.warmLA_cons_loc;[exact (proj1 f)|exact (proj2 (proj2 f))|exact (IH tail)].
  - apply Inv.warmLA_cons_locsh;[exact (proj1 sh)|exact (proj2 (proj2 sh))|exact (IH tail)].
Qed.
Lemma image A k : A+k<=B.AIMG_HI -> disjoint_from W A k.
Proof.
  intros limit. pose proof ok as (_ & floor & _). assert (img:AddrAUS.img_hi<=V_A F) by (unfold actx_okA in ok;tauto).
  pose proof (LK.arm_slot_numA fb fake) as (base & _ & shade & _). pose proof (LK.slot_bandsA fb fake) as bands. pose proof (@ATOP_lo rc).
  eapply LK.disj_of_forallLK;[exact writes|]. intros [l h] [at_vm|[at_stack|local]];cbn [fst snd] in *;unfold LK.slot_winA,SAU_DS_LOC,SAU_DS_FKN in local || idtac.
  all: unfold B.AIMG_HI,ATOP_MIN in *;lia.
Qed.
Lemma arena b : In b la -> disjoint_from W (ab3_addr b) (ab3_size b).
Proof.
  intros member. pose proof inv as (_ & _ & _ & _ & _ & heap & _).
  assert (present:In b (ac_lb (arm_ctxA F fb)++la++lbl)) by (apply in_or_app;right;apply in_or_app;now left).
  destruct (Frame.arm_site_ofSA F fb ok fake) as (site & _).
  pose proof (Inv.VL_apart_blk AI (arm_ctxA F fb) fb R s la lbl m heap site b present) as vm.
  pose proof (Inv.blkA_range AI _ _ _ _ _ _ _ _ heap present) as (valid & positive & top).
  pose proof ok as (_ & floor & _). eapply LK.disj_of_forallLK;[exact writes|].
  intros [l h] [at_vm|[at_stack|local]];cbn [fst snd] in *.
  - change (ab3_addr b+ab3_size b<=V_A F \/ V_A F+SAU_V_SIZE<=ab3_addr b) in vm;lia.
  - lia.
  - destruct (LK.slot_blk_apartA AI F fb R (psa_m s) la lbl m b l h heap present fake local);tauto.
Qed.
Lemma stack_shadow :
  disjoint_from W (shadow_of (ac_sp F-ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F-ARM_STACK_A) ARM_STACK_A)).
Proof.
  pose proof ok as (_ & floor & depth & bound & high & _). assert (vm:amem_rng (V_A F) SAU_V_SIZE) by (unfold actx_okA in ok;tauto).
  pose proof (@ATOP_lo rc). eapply LK.disj_of_forallLK;[exact writes|].
  intros [l h] [at_vm|[at_stack|local]];cbn [fst snd] in *.
  3: destruct (LK.slot_stksh_apartA F fb l h ok fake local);lia.
  all: rewrite nshz_val by (unfold ARM_STACK_A,ATOP_MIN in *;lia);rewrite shadow_of_div;
      unfold amem_rng,HIGHMEM_LO,SHB,ARM_STACK_A,ATOP_MIN in *;Z.div_mod_to_equations;lia.
Qed.
Lemma close q : d_pc d<=q<=d_fe d -> dinv d -> mem_inv psegsAUS mx ->
  VAT psegsAUS mx (V_A F) (set_pc c q) ->
  Inv.MemInvAo Full.librepFullA HP AI (arm_ctxA F fb) R (sd_pc d q) s mx (set_pc c q) la lbl err /\
  presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx /\ dinv (sd_pc d q) /\ mfSA 0 d (sd_pc d q).
Proof.
  intros pc di mi cur. pose proof inv as (old & rel & wf & chain & scratch & heap & lib & sched & stdout & pay & cfg & _ & _ & _ & _ & _ & _ &
    stk0 & _ & _ & sh & _ & _ & _ & _ & _ & _ & sys & sbufs & gz).
  pose proof (Frame.arm_site_ofSA F fb ok fake) as (site & _ & _ & member).
  pose proof (proj1 (Frame.arm_fb_apartSA Full.librepFullA HP AI F fb R d s m c la lbl err ok inv)) as separate.
  assert (alg:fb mod 32=0) by (Z.div_mod_to_equations;lia).
  assert (si:Inv.scr_ivsA la []) by (intros iv []).
  assert (fpc:d_op_off d<=q<=d_fe d) by (pose proof (vw_cur _ (di_wf _ di));lia).
  pose proof (SA_A28_proof.vm_rel_sd_pc28A _ _ _ _ _ q rel) as rel'.
  pose proof (SA_A28_proof.vm_wf_sd_pc28A _ q wf fpc) as wf'.
  pose proof (SA_A28_proof.dinv_sd_pc28A _ q di fpc) as di'.
  assert (scratch':scratch_okA mx (sd_pc d q) la).
  { eapply Kit.scratch_okA_munchD;[exact scratch|reflexivity|exact changes| | | | |exact arena].
    all: apply image;unfold B.AIMG_HI;apply Z.leb_le;vm_compute;reflexivity. }
  assert (out':IO.stdout_file mx (psa_so s)).
  { eapply Pres.stdout_file_munchA;[exact stdout|exact changes| |];
      apply image;unfold B.AIMG_HI;apply Z.leb_le;vm_compute;reflexivity. }
  assert (high:AddrAUS.img_hi<=ac_lo F) by (pose proof ok as (_ & floor & _);pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
  pose proof (Stack.stk_wmono_hiS m mx (ac_lo F) (ac_sp F) stk0 mono high) as stk'.
  assert (sh':stk_shz0 psegsAUS mx (ac_sp F) ARM_STACK_A) by (eapply Pres.shz0_munchA;[exact sh|exact changes|exact stack_shadow]).
  destruct (Frame.statics_keepSA m mx W _ changes mono ltac:(intros x hx;eapply disjoint_outside;[apply (image x 1);lia|lia]) sys sbufs) as (sys' & bufs').
  split.
  - eapply (OpenFrameAU.minvo_close_armGA Full.librepFullA HP AI ltac:(CoreCallsAU.operation_frame) ltac:(CoreCallsAU.operation_frame)
      ltac:(CoreCallsAU.operation_frame) ltac:(first [CoreCallsAU.operation_frame|CoreCallsAU.operation_cell])
      ltac:(first [CoreCallsAU.operation_frame|CoreCallsAU.operation_cell]) true (arm_ctxA F fb) fb R d (sd_pc d q) s s m mx W [] c (set_pc c q) la lbl err).
    all: first [eassumption|exact warm|reflexivity|intros _;exact (conj member (conj alg separate))].
  - split;[exact (Inv.presF_armLA AI (arm_ctxA F fb) fb R s la lbl m mx W [] heap site member alg separate changes mono warm si)|]. split;[exact di'|].
    destruct d;constructor;cbn in *;first [reflexivity|lia|exists [];reflexivity].
Qed.
End ModeMemory.

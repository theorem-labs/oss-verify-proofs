(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells FP MState RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA ShadowA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require stage_siteSA_stmt LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverDispatchA ArmLocalKitSA ArmFrameEntSA ArmFrameKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require UncompressCalleeA UncompressNativePostA UncompressStagingA SA_A16_sites SA_A02_proof SA_A02_walk.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A02_proof.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A02_walk.
Module Stage := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.UncompressStagingA.
Module Callee := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.UncompressCalleeA.
Module Driver := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.UncompressNativePostA.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation segs := psegsAS.
#[local] Abbreviation wz := (Z_to_bv 64).
Section StageReturn.
Context {rc:runConstT}.
Lemma after resv F fb R d0 d s sv m src dst bs d' s' R' ms' fr fc s7 s9 :
  Arm.ctx02 resv F fb sv -> Arm.room02 d0 0 d -> frm0 fc -> DriverRuntimeKitA.kit m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
  Stage.stage_post R fr fc (wz (ac_gp F)) (wz RATP_A) s7 s9 F fb d s sv m src dst (bs,d') s' R' ms' ->
  Arm.live_post02 AI F fb d0 R m 8 Walk.SA2_RET_STAGE (wz (fb+352)) (wz (fb+384))
    s7 (wz Walk.SA2_AUI8) s9 (wz Walk.SA2_AUI10) (wz SHB) src dst
    (fun R1 d1 s1 m1 => Driver.input F fb R1 d1 s1 m1 sv bs) (fun n _ _ => n=zlength bs) d' s' R' ms'.
Proof.
  intros context room rounding kit free (m1 & bytes & c & la & lbl & err & changes & setup & src_ok & dst_ok & img_src & src_top &
    cin & cout & slot & post).
  destruct post as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & c' &
    machine & st & le & opened' & handles & arena & state_pc & pc_ok & dinv' & size & bounded & staged & writes & mono & pres).
  change (zlength bs<=8192) in size.
  pose proof context as (ok & top & fake & count & _).
  pose proof ok as (sp32 & floor & depth & ceiling & high & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vimg & _).
  pose proof (SA_A16_sites.v_below16 F (actx_okA_site F ok)) as vm_top.
  pose proof slot as (fp & inv & (lo & mid & frame) & _).
  pose proof (ArmFrameEntSA.fpA_mono F R R' le fp) as fp'.
  assert (inv' : MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' m' c') by (exists la,lbl,err;exact opened').
  unfold Site.stageWA,Site.STAGE_DEPTH_A in writes. change (V_A (arm_ctxA F fb)) with (V_A F) in writes.
  change (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_IN) with 8192 in writes.
  unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth. unfold SA_V_SIZE in vm_top.
  pose proof (@ATOP_lo rc) as atop. unfold ATOP_MIN in atop.
  assert (frame' : dframeA F fb lo mid sv m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dframeA_keepSA;[exact count|exact frame|exact writes|exact mono|].
    cbn [disjoint_from]. repeat split; first [exact I | left;lia | right;lia]. }
  assert (static : forall addr v, addr=AddrAS.d_sc_in \/ addr=AddrAS.d_sc_out ->
    rw_cells segs m1 addr [C8 v] -> rw_cells segs m' addr [C8 v]).
  { intros addr v [at_in|at_out] h;subst addr; eapply rw_cells_transport;[exact h|exact writes|exact mono| |exact h|exact writes|exact mono|];
      cbn [disjoint_from cells_size csize];repeat split;first [exact I|left;lia|right;lia]. }
  pose proof (static _ _ (or_introl eq_refl) cin) as cin'. pose proof (static _ _ (or_intror eq_refl) cout) as cout'.
  pose proof (Callee.vm_frame resv F fb R R' d d' s s' m1 m' c c' sv [CB 40 bytes] (Z_to_bv 8 0)
    context eq_refl slot fp' inv' (ex_intro _ lo (ex_intro _ mid frame')) pres) as slot'.
  pose proof slot' as (_ & _ & _ & _ & vals & _).
  destruct (Callee.words m' fb [CB 40 bytes] eq_refl vals) as (wd & ws & cd & cs).
  pose proof (Callee.cells resv F fb R' d' s' m' c' sv _ _ src dst wd ws context slot' src_ok dst_ok cin' cout' cd cs) as current.
  assert (keep : presFA AI (arm_ctxA F fb) (winArmSA F fb) m m').
  { eapply (Arm.presFA_trans02 AI);[exact setup|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_weaken;[exact pres|].
    intros x h;right;exact h. }
  assert (kit' : DriverRuntimeKitA.kit m').
  { eapply (DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSA F fb));[exact kit|exact keep|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened';tauto. }
  unfold Arm.live_post02. split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ le)|].
  exists (zlength bs),fc,m',wd,ws. split.
  - unfold Arm.ret02. exists (wz Walk.SA2_RET_STAGE),t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr.
    unfold arm_regsSA. rewrite ret_pc_even in machine by (vm_compute;intuition congruence). exact machine.
  - split;[exact rounding|]. split;[unfold zlength in *;lia|]. split.
    + split;[split;[exact kit'|split;[exact free|exists c',[CB 40 bytes];split;[reflexivity|exact slot']]]|].
      exists src;exact (conj src_ok (conj cin' (conj staged (conj bounded size)))).
    + split;[exact current|]. split;[exact keep|]. split;[|reflexivity].
      destruct room as (ar & gz & advance & _). split;[exact ar|]. split;[exact gz|]. split;[|exact dinv'].
      rewrite state_pc. eapply SA_A16_sites.mf_stage16;[|exact pc_ok]. destruct advance;constructor;first [assumption|lia].
Qed.
End StageReturn.

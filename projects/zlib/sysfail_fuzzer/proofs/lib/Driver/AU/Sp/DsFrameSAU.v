(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DispatchSAU.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
Local Notation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
Local Notation fk_fsize := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize.

Section DsFrameSAU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).

   
  Lemma ds_frame_rngSAU : forall (F : actxA) (RNG : footprint),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F RNG -> ac_sp F <= al_top (ac_L F) ->
    rng RNG (ac_s1 F) SAU_DS_FRAME.
  Proof using Type.
    intros F RNG OK E FP TOP. destruct FP as (R1 & _). destruct OK as (_ & _ & LO & _).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R1| |];
      unfold ARM_STACK_A, SAU_DS_FRAME in *; lia.
  Qed.

   
  Lemma rw_cells_presFA : forall (F : actxA) (W : Z -> Prop) (m m' : mem) (A : Z) (cs : list cell),
    presFA AI F W m m' -> rw_cells psegsAUS m A cs ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> aclientA AI F W a) -> rw_cells psegsAUS m' A cs.
  Proof using Type.
    intros F W m m' A cs HP [[Hwf (Ha & Hl & Hb)] (Wa & Wn & Hw)] HC.
    pose proof (cells_bytes_length _ Hwf) as LB.
    split; [split; [exact Hwf|]|].
    - split; [lia|]. split; [lia|]. intros i Hi.
      destruct (HP (A + Z.of_nat i) ltac:(lia) (HC (A + Z.of_nat i) ltac:(lia))) as [E _].
      unfold mrd. rewrite E. apply Hb. exact Hi.
    - split; [lia|]. split; [lia|]. intros i Hi.
      destruct (HP (A + i) ltac:(lia) (HC (A + i) ltac:(lia))) as [_ E]. apply E. apply Hw. exact Hi.
  Qed.

  Lemma ds_fk_fsizeSAU : fk_fsize SAU_DS_FKC = 1024.
  Proof using Type. reflexivity. Qed.

   
  Lemma ds_fk_apartSAU : forall (F : actxA) (FB : Z) (RNG : footprint) st (LB : list ablock) (m : mem),
    AHEAPa (ac_L F) RNG st (LB ++ ac_fk (arm_ctxA F FB)) m -> actx_okA F ->
    FB + fk_fsize SAU_DS_FKC <= ac_sp F
    /\ (forall b, In b (ac_fk F) -> ab_addr b + ab_size b <= FB \/ FB + fk_fsize SAU_DS_FKC <= ab_addr b).
  Proof using Type.
    intros F FB RNG st LB m HA AOK.
    assert (INF : In (ds_fkblkA FB) (LB ++ ac_fk (arm_ctxA F FB))).
    { apply in_or_app. right. unfold arm_ctxA, push_fkA. cbn [ac_fk]. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INF)
      as (_ & _ & BT).
    unfold ds_fkblkA in BT. cbn [ab_addr ab_size] in BT.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    apply NoDup_app_remove_l in ND. unfold arm_ctxA, push_fkA in ND. cbn [ac_fk] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [NI _].
    destruct AOK as (_ & A2 & A3 & _).
    split.
    - unfold ARM_STACK_A in A3. lia.
    - intros b Hb.
      assert (NE : b <> ds_fkblkA FB) by (intros E; subst b; exact (NI Hb)).
      assert (Hb2 : In b (LB ++ ac_fk (arm_ctxA F FB))).
      { apply in_or_app. right. unfold arm_ctxA, push_fkA. cbn [ac_fk]. right. exact Hb. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _
                    HA Hb2 INF NE) as D.
      unfold ds_fkblkA in D. cbn [ab_addr ab_size] in D. exact D.
  Qed.

   
  Lemma aclientA_arm_callerSAU : forall (F : actxA) (FB : Z) (RNG : footprint) st (LB : list ablock) (m : mem) (a : Z),
    actx_okA F -> AHEAPa (ac_L F) RNG st (LB ++ ac_fk (arm_ctxA F FB)) m ->
    aclientA AI F (winVA F) a -> aclientA AI F (winArmSAU F FB) a.
  Proof using Type.
    intros F FB RNG st LB m a AOK HA C.
    destruct (ds_fk_apartSAU F FB RNG st LB m HA AOK) as (ST & DJ).
    pose proof ds_fk_fsizeSAU as FS.
    unfold aclientA in *.
    destruct C as [[C NW]|[C|[(b & Hb & C & NW)|[C|(a' & C & NW & E)]]]].
    - left. split; [exact C|]. intros [WA|WV]; [|exact (NW WV)].
      unfold SAU_DS_LOC, SAU_DS_FKN in WA. lia.
    - right; left; exact C.
    - right; right; left. exists b. split; [exact Hb|]. split; [exact C|]. intros [WA|WV]; [|exact (NW WV)].
      unfold SAU_DS_LOC, SAU_DS_FKN in WA. destruct (DJ b Hb); lia.
    - right; right; right; left; exact C.
    - right; right; right; right. exists a'. split; [exact C|]. split; [|exact E]. intros [WA|WV]; [|exact (NW WV)].
      unfold SAU_DS_LOC, SAU_DS_FKN in WA.
      destruct C as [C|(b & Hb & C)]; [lia| destruct (DJ b Hb); lia].
  Qed.

   
  Lemma presFA_arm_callerSAU : forall (F : actxA) (FB : Z) (RNG : footprint) st (LB : list ablock) (m0 m m' : mem),
    actx_okA F -> AHEAPa (ac_L F) RNG st (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' -> presFA AI F (winVA F) m m'.
  Proof using Type.
    intros F FB RNG st LB m0 m m' AOK HA H.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_pop_fkA AI F (ds_fkblkA FB)
                  (winArmSAU F FB) m m' H) as H1.
    intros a Ha C. apply H1; [exact Ha|]. exact (aclientA_arm_callerSAU F FB RNG st LB m0 a AOK HA C).
  Qed.

   
  Lemma dfk_tail_keepSAU : forall (F : actxA) (FB : Z) (RNG : footprint) st (LB : list ablock) (m0 m m' : mem),
    actx_okA F -> AHEAPa (ac_L F) RNG st (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' -> dfk_tailA F FB m -> dfk_tailA F FB m'.
  Proof using Type.
    intros F FB RNG st LB m0 m m' AOK HA H T. unfold dfk_tailA in *.
    eapply rw_cells_presFA; [exact H| exact T|].
    intros a Ha.
    match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 8) by reflexivity; rewrite SZ in Ha; clear SZ end.
    destruct (ds_fk_apartSAU F FB RNG st LB m0 HA AOK) as (ST & DJ).
    pose proof ds_fk_fsizeSAU as FS.
    destruct AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (c & INc & VS) & _).
    unfold aclientA. right; right; left. exists (ds_fkblkA FB).
    split; [unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity|].
    unfold ds_fkblkA. cbn [ab_addr ab_size].
    split; [lia|].
    intros [WA|WV].
    - unfold SAU_DS_LOC, SAU_DS_FKN in WA. lia.
    - unfold winVA, V_A, SAU_V_OFF in WV. unfold SAU_V_OFF in VS.
      destruct (DJ _ INc) as [D|D]; cbn [ab_addr ab_size] in D; lia.
  Qed.
End DsFrameSAU.

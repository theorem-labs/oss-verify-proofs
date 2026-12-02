(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpPresSA DsFrameSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section Lib27A.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma mf_arm_frame27A : forall d0 d0' : DS, ArmKitPA.mfSA 0 d0 d0' -> arm_frame d0 d0'.
  Proof.
    intros d0 d0' M. destruct M.
    constructor; first [ assumption | (unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia) ].
  Qed.

   
  Lemma cs_map_C8_27A : forall sv0 : list word, cells_size (map C8 sv0) = (8 * length sv0)%nat.
  Proof.
    intros sv0. induction sv0 as [|w sv0 IH]; cbn [map cells_size length]; [reflexivity|].
    first [ (rewrite IH; cbn [csize]; lia) | (rewrite IH; simpl; lia) ].
  Qed.

   
  Lemma exit27A : forall F FB (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) s' RNG' (rcv : Z) (lo' mid' : list byte)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvA librep hp AI (arm_ctxA F FB) RNG' d' s' m' ->
    dframeA F FB lo' mid' sv m' -> dfkA FB m' -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' -> arm_frame d d' ->
    arm_postSA librep hp AI F FB 27%N d m sv gp tp (rcv, d') s' RNG'
      (MS (arm_regsSA F FB (wz rcv) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR' (wz SA_DEPI) fc' None m' (seg_rom psegsAS)).
  Proof.
    intros. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', lo', mid'.
    split; [reflexivity|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [assumption|]. split; assumption.
  Qed.

  

  Lemma dfk_presVA27A : forall (F : actxA) FB RNG st LB (m0 m m' : mem),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.
  Proof.
    intros F FB RNG st LB m0 m m' AOK HA PR DK.
    destruct (DsFrameSA.ds_fk_apartSA AI F FB RNG st LB m0 HA AOK) as (STK & DJ).
    pose proof DsFrameSA.ds_fk_fsizeSA as FS.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INF2 & VSZc) & _).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    assert (NV : forall a, FB <= a < FB + 1024 -> ~ winVA (arm_ctxA F FB) a).
    { first [ (intros a Ha WV; destruct (DJ _ INF2) as [D|D];
               cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D;
               rewrite ?FS in D;
               unfold winVA, V_A, arm_ctxA, push_fkA in *; cbn [ac_fr ac_sp] in *; unfold SA_V_OFF, SA_V_SIZE in *; lia) ]. }
    unfold dfkA in *. destruct DK as (K1 & (bs & K2) & K3).
    split; [| split].
    - first [ solve [ eapply (ASpPresSA.rw_cells_presFA AI); [exact PR| exact K1|];
                      intros a Ha; cbn [cells_size csize Nat.add] in Ha;
                      unfold aclientA; right; right; left; exists (ds_fkblkA FB); split; [exact INB|];
                      unfold ds_fkblkA; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size];
                      rewrite FS; split; [lia| apply NV; lia] ] ].
    - first [ solve [ exists bs; eapply (ASpPresSA.rw_cells_presFA AI); [exact PR| exact K2|];
                      intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold SA_DS_LOC, SA_DS_LOCSZ in *;
                      unfold aclientA; right; right; left; exists (ds_fkblkA FB); split; [exact INB|];
                      unfold ds_fkblkA; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size];
                      rewrite FS; split; [lia| apply NV; lia] ] ].
    - first [ solve [ eapply (ASpPresSA.rw_cells_presFA AI); [exact PR| exact K3|];
                      intros x Hx;
                      (let n := eval vm_compute in (cells_size sa_ds_shcells) in change (cells_size sa_ds_shcells) with n in Hx);
                      unfold aclientA; right; right; right; right;
                      exists (FB + 8 * (x - shadow_of FB));
                      unfold shadow_of in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
                      split;
                      [ right; exists (ds_fkblkA FB); split; [exact INB|];
                        unfold ds_fkblkA; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size];
                        rewrite FS; Z.div_mod_to_equations; lia
                      | split; [apply NV; Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia] ] ] ].
  Qed.
End Lib27A.

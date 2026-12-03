(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation ctx45 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ctx45.
#[local] Abbreviation st45 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45.
#[local] Abbreviation st45c := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c.
#[local] Abbreviation flag_lo45 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_frame.flag_lo45.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbg45o" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

Lemma fb_num45 {rc : runConstT} : forall FB,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
    (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
  0 <= FB /\ FB + 1024 + 8 <= 2^47.
Proof.
  intros FB BK. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ BK) as (_ & A2 & _ & A4).
  replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in A4
    by (vm_compute; reflexivity).
  lia.
Qed.

Lemma mod64_mod8_45 : forall x : Z, x mod 64 = 0 -> x mod 8 = 0.
Proof.
  intros x H.
  first [ (Z.div_mod_to_equations; lia)
        | (rewrite (Z.div_mod x 64) by lia; rewrite H, Z.add_0_r;
           replace (64 * (x / 64)) with ((8 * (x / 64)) * 8) by ring; apply Z.mod_mul; lia) ].
Qed.

Section Arm45ClOut.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Variable IO45 : actxA -> footprint -> mem -> list Z -> Prop.

  Theorem OUT45_cl : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx45 RESV F FB sv -> FB mod 64 = 0 -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
    dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word, st45 librep hp AI F FB RNG d s m sv w0.
  Proof using Type.
    intros F FB RNG d s m lo mid sv CTX FB64 FPA (c & MC) DF DK.
    pose proof MC as MC2.
    destruct MC2 as (LA & LBL & errv & V0 & REL0 & WF0 & CH0 & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                     & SPC & MI0 & STK0 & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exists (le_bytes_to_word (firstn 8 (skipn 80 lo))).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45.
    exists c.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45.
    split; [exact FPA|]. split; [exact MC|].
    split; [split; [exists lo, mid; exact DF
                   | first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_frame.flag_cell45 F FB lo mid sv m DF) ]]|].
    split; [exact DK|]. split; [exact MI0| first [ exact GLOB ]].
  Qed.

  Theorem FB45_cl : forall (F : actxA) (FB : Z) (sv : list word), ctx45 RESV F FB sv -> FB mod 64 = 0 ->
    0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.
  Proof using Type.
    intros F FB sv CTX FB64.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    pose proof (fb_num45 FB BK) as (F0 & F1).
    split; [lia|].
    split; [exact (mod64_mod8_45 FB FB64)|].
    unfold shadow_of, SHB.
    try (rewrite Z.shiftr_div_pow2 by lia).
    try change (2 ^ 3) with 8.
    split;
    first [ (Z.div_mod_to_equations; lia)
          | (pose proof (Z.div_pos FB 8 F0 ltac:(lia)); pose proof (Z.div_le_upper_bound FB 8 (2^47) ltac:(lia) ltac:(lia)); lia) ].
  Qed.

  Hypothesis KEEPZ45 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc)
      (sv : list word),
    ctx45 RESV F FB sv ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m1 c /\ dfkA FB m1
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

  Hypothesis IOKZ45 : forall (F : actxA) (FB : Z) (RNG : footprint) (m m1 : mem) (sv : list word) (bs : list Z),
    ctx45 RESV F FB sv -> IO45 F RNG m bs ->
    munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> IO45 F RNG m1 bs.

  Theorem ZF45_cl : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc)
      (sv : list word) (zw zw' : word) (bs : list Z),
    ctx45 RESV F FB sv -> st45c librep hp AI F FB RNG d s m c sv zw -> IO45 F RNG m bs ->
    munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (ac_s1 F + 80) [C8 zw'] ->
    st45c librep hp AI F FB RNG d s m1 c sv zw' /\ IO45 F RNG m1 bs /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
  Proof using KEEPZ45 IOKZ45.
    intros F FB RNG d s m m1 c sv zw zw' bs CTX ST IO MU WM MI1 C1.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45 in ST.
    destruct ST as (FP & MC & ((lo & mid & DFR) & ZC) & DFK & MI0 & GLB).
    destruct (KEEPZ45 F FB RNG d s m m1 c sv CTX FP MC DFK MU WM MI1) as (MC1 & DK1 & PR1).
    assert (DF1 : dframeA F FB (flag_lo45 lo zw') mid sv m1).
    { first [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_frame.flag_frame45 F FB lo mid sv m m1 _ zw' LSV DFR MU WM) ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; lia)
              | (cbn [disjoint_from fst snd]; dbg45o "ZF_FRAME_L") ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; lia)
              | (cbn [disjoint_from fst snd]; dbg45o "ZF_FRAME_M") ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; lia)
              | (cbn [disjoint_from fst snd]; dbg45o "ZF_FRAME_R") ].
      - exact C1. }
    pose proof MC1 as MC3.
    destruct MC3 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                     & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45.
      split; [exact FP|]. split; [exact MC1|].
      split; [split; [exists (flag_lo45 lo zw'), mid; exact DF1| exact C1]|].
      split; [exact DK1|]. split; [exact MI1| first [ exact GLOB' ]]. }
    split; [exact (IOKZ45 F FB RNG m m1 sv bs CTX IO MU)| exact PR1].
  Qed.
End Arm45ClOut.

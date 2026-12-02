(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState PropExec FP Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA StdioFilesA ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA ShadowKitA A_u32 ASpKitSA ASpPresSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdStmtA ZdStmt2A.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require Import deflatePending_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ.



Lemma cell_sliceSA : forall RNG (m : mem) (al FB p : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG al FAKESZ ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad al)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen FAKESZ) ->
  0 <= al -> al <= FB -> FB + 1024 <= al + FAKESZ -> FB mod 32 = 0 ->
  ((0 <= FB /\ FB + 1024 <= SHB) \/ (HIGHMEM_LO <= FB /\ FB + 1024 <= 2 ^ 47)) ->
  FB + SA_DS_LOC <= p -> p + 4 <= FB + SA_DS_FKN - 32 -> p mod 4 = 0 ->
  shz psegsAS m p 4 -> shw psegsAS m FB SA_DS_FKN ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA RNG m p 4.
Proof.
  intros RNG m al FB p RF RFS A0 AL AH F32 AM L1 L2 P4 SZ SHW.
  unfold SA_DS_LOC, SA_DS_FKN, FAKESZ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *.
  destruct SZ as (r & RL & RB).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
  assert (SP : shadow_of P = shadow_of p)
    by (rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div; clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
  assert (N1 : nshz P n = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
    rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
  assert (N2 : nshz p 4 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (E8 : (p + 4 - 1) / 8 = p / 8) by (clear - P4; Z.div_mod_to_equations; lia).
    rewrite E8. replace (p / 8 - p / 8 + 1) with 1 by lia. reflexivity. }
  assert (WL : FB <= 64 * (P / 64) /\ 64 * (P / 64) + 64 <= FB + 864)
    by (clear - H1 H2 H3 F32 L1 L2 P4; Z.div_mod_to_equations; lia).
  split; [| split; [| split]].
  - exists r. split.
    + unfold shz_last_ok in RL |- *. destruct RL as [R0|(R1 & R2)]; [left; exact R0|].
      right. split; [exact R1|]. clear - H1 H2 H3 P4 R2. Z.div_mod_to_equations. lia.
    + unfold shz_bytes in RB |- *. rewrite N1, SP. rewrite N2 in RB. exact RB.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win.
    split; [unfold amem_rng; clear - H1 H2 H3 L1 L2 AM; unfold SHB, HIGHMEM_LO in *; lia|]. split; [lia|].
    exists (64 * (P / 64)), (64 * (P / 64) + 64).
    split; [rewrite Z.mul_comm; apply Z_mod_mult|].
    split; [replace (64 * (P / 64) + 64) with ((P / 64 + 1) * 64) by ring; apply Z_mod_mult|].
    split; [clear - H1 H2 H3; Z.div_mod_to_equations; lia|].
    split; [clear - H1 H2 H3 P4 L1 L2; Z.div_mod_to_equations; lia|].
    replace (64 * (P / 64) + 64 - 64 * (P / 64)) with 64 by ring.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub; [| | | | | exact SHW];
      clear - WL AM; unfold SHB, HIGHMEM_LO in AM; lia.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF| |]; clear - H1 H2 H3 AL AH L1 L2; lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RFS| |];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
      rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      clear - H1 H2 H3 A0 AL AH F32 L1 L2 P4 WL; Z.div_mod_to_equations; lia.
Qed.

Section Frames.
Context {rc:runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
#[local] Abbreviation LBa := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa.
  Lemma fbk_apartSA : forall L RNG st F LA LBL m FB b,
    AHEAPa L RNG st (LBa F LA LBL) m -> In (ds_fkblkA FB) (ac_fk F) -> In b (ac_lb F ++ LA ++ LBL) ->
    ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b.
  Proof.
    intros L RNG st F LA LBL m FB b HP INF Hb.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_l _ _ _ _ Hb)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_fk F LA LBL _ INF)
                ltac:(unfold to_ablock, ds_fkblkA; discriminate)) as [D|D];
      unfold to_ablock, ds_fkblkA in D;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D;
      unfold ab3_addr, ab3_size; change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in D; lia.
  Qed.

  

  Lemma fb_factsSA : forall F RNG st LA LBL m FB,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F -> In (ds_fkblkA FB) (ac_fk F) -> FB <> ac_fr F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F) <= FB
    /\ FB + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F) + FAKESZ
    /\ AddrAS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F)
    /\ FB + 1024 <= ATOP
    /\ ((0 <= FB /\ FB + 1024 <= SHB) \/ (HIGHMEM_LO <= FB /\ FB + 1024 <= 2 ^ 47))
    /\ (V_A F + SA_V_SIZE <= FB \/ FB + 1024 <= V_A F).
  Proof.
    intros F RNG st LA LBL m FB HP AOK INF NE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INC & VS) & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_fk F LA LBL _ INF) as INL.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZN).
    pose proof (ZN _ _ _ INL) as (Z1 & Z2 & Z3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & LY1 & LY2).
    pose proof (FKA _ INF) as FK. unfold ds_fkblkA in FK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in Z2, FK.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (DV : V_A F + SA_V_SIZE <= FB \/ FB + 1024 <= V_A F).
    { assert (NEB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf) (ac_fr F)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf) <> ds_fkblkA FB)
        by (unfold ds_fkblkA; intros E; injection E; intros; apply NE; symmetry; assumption).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_fk F LA LBL _ INC) INL NEB) as [D|D];
        unfold ds_fkblkA in D;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D;
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in D;
        unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK, LY1.
    unfold FAKESZ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *.
    unfold SHB, HIGHMEM_LO.
    refine (conj Z1 (conj Z2 (conj LY1 (conj _ (conj _ DV))))); lia.
  Qed.

   
End Frames.

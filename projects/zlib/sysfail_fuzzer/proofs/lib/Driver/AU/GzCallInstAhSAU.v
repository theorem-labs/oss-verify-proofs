(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg TrampSysStmtSAU RTlsA SchedRepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation gzc_psegsA := GzCallInstSAU.gzc_psegsA.
#[local] Abbreviation gzc_AHEAPA I := (GzCallInstSAU.gzc_AHEAPA I).

Section GzCallInstAhSAU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  

  Lemma gzc_aheap_envA : GzCallAU.GZA_AHEAP_ENV (gzc_AHEAPA AI).
  Proof.
    unfold GzCallAU.GZA_AHEAP_ENV. intros L RNG st LB m H.
    pose proof (AMalloc_iface.AI_rtcells AI _ _ _ _ _ H) as AC.
    unfold ABase.artcells in AC. unfold Stdio_kit.ashenv.
    repeat match type of AC with _ /\ _ => let C := fresh "C" in destruct AC as [C AC] end.
    repeat (match goal with |- _ /\ _ => split end); assumption.
  Qed.

   
  

  Lemma gzc_aheap_blk_shA : GzCallAU.GZA_AHEAP_BLK_SH gzc_psegsA (gzc_AHEAPA AI).
  Proof.
    unfold GzCallAU.GZA_AHEAP_BLK_SH.
    intros L RNG s LBs m [[p A] n] P len H Hk H1 H2 H3.
    change (In (ABase.mkABlock (ABase.ABHeap p) A n) LBs) in Hk.
    change (LibBlkMapA.ab3_addr (p, A, n)) with A in H1, H2.
    change (LibBlkMapA.ab3_size (p, A, n)) with n in H2.
    destruct (AMalloc_iface.AI_block AI L RNG s LBs m p A n H Hk) as (N1 & RG & _ & _ & SH & _).
    destruct RG as (_ & N0 & NT & AL).
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m _ H Hk) as (B1 & _ & _). cbn in B1.
    pose proof GzCallInstSAU.gzc_img_pos as I0. pose proof (@ATOP_range rc) as AR.
    assert (TM : ATOP_MAX + SHB + 1 <= 2 ^ 64) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (A8 : A mod 8 = 0) by (clear -AL; Z.div_mod_to_equations; lia).
    set (gl := (P + len - 1) / 8 - A / 8).
    assert (Q : (P + len - 1) mod 8 = P + len - 1 - A - 8 * gl /\ 0 <= P + len - 1 - A - 8 * gl < 8).
    { subst gl. clear -A8. Z.div_mod_to_equations. lia. }
    exists (if 8 * gl + 8 <=? n then 0 else n - 8 * gl).
    split.
    - unfold shz_last_ok. destruct (Z.leb_spec (8 * gl + 8) n) as [LE|GT]; [left; reflexivity|].
      right. clear -Q H2 GT. lia.
    - unfold u8ro, Mem.bytes_at, shz_bytes.
      assert (LN : forall (x y : byte) (k : nat), length (repeat x k ++ [y]) = S k).
      { intros x y k. induction k as [|k IH]; [reflexivity| cbn; f_equal; exact IH]. }
      assert (NE : forall (x y : byte) (k j : nat), (j <= k)%nat ->
                     nth_error (repeat x k ++ [y]) j = if Nat.eqb j k then Some y else Some x).
      { intros x y k. induction k as [|k IH]; intros j Hj.
        - destruct j; [reflexivity| lia].
        - destruct j as [|j]; [reflexivity|]. cbn [repeat app nth_error]. rewrite IH by lia. reflexivity. }
      assert (NZ : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id; [reflexivity|]. clear -H3. Z.div_mod_to_equations. lia. }
      pose proof (nshz_pos P len ltac:(lia) ltac:(lia)) as NP.
      rewrite LN. replace (S (Nat.pred (nshz P len))) with (nshz P len) by lia.
      split; [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear -H1 B1 I0; Z.div_mod_to_equations; lia|].
      split.
      { rewrite NZ. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (S0 : 0 <= SHB) by (unfold SHB; lia).
        clear -H1 H2 H3 NT AR TM B1 I0 S0. Z.div_mod_to_equations. lia. }
      intros i Hi. rewrite NE by lia.
      assert (G0 : 0 <= P / 8 - A / 8 + Z.of_nat i) by (clear -H1; Z.div_mod_to_equations; lia).
      assert (G1 : 8 * (P / 8 - A / 8 + Z.of_nat i) < n).
      { assert (Ii : Z.of_nat i <= (P + len - 1) / 8 - P / 8) by lia.
        clear -Ii H2 H3 A8. Z.div_mod_to_equations. lia. }
      replace (shadow_of P + Z.of_nat i) with (AsanEmbed.shad A + (P / 8 - A / 8 + Z.of_nat i)).
      2: { rewrite Shadow.shad_div. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
           assert (E : AsanEmbed.ASHOFF = SHB) by reflexivity. clear -E A8. Z.div_mod_to_equations. lia. }
      unfold Mem.mrd. rewrite (SH _ G0 G1).
      destruct (Nat.eqb i (Nat.pred (nshz P len))) eqn:E.
      + apply Nat.eqb_eq in E.
        assert (GL : P / 8 - A / 8 + Z.of_nat i = gl) by (subst gl; lia).
        rewrite GL. reflexivity.
      + apply Nat.eqb_neq in E.
        assert (LT : 8 * (P / 8 - A / 8 + Z.of_nat i) + 8 <= n).
        { assert (Ii : Z.of_nat i < (P + len - 1) / 8 - P / 8) by lia.
          clear -Ii H2 H3 A8. Z.div_mod_to_equations. lia. }
        apply Z.leb_le in LT. rewrite LT. reflexivity.
  Qed.
End GzCallInstAhSAU.

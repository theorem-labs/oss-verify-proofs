(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_S08_TD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

Local Ltac unf := unfold lregsSAU, SAU_TD_HEAD, SAU_TD_OHEAD, SAU_TD_ISTEP, SAU_TD_ITAIL, SAU_TD_OTAIL, SAU_TD2_STEP,
  SAU_TD2_TAIL, SAU_E0 in *.

Local Ltac swrap := repeat match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia end.

Lemma land_ones64S : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

 
Local Ltac lfB :=
  first [ lia
        | match goal with H : context [Z.land _ 18446744073709551615] |- _ =>
            rewrite !land_ones64S in H end; Z.div_mod_to_equations; lia
        | Z.div_mod_to_equations; lia ].

 
Lemma sau_TD_head : frag_TD_head_stmtSAU.
Proof.
  unfold frag_TD_head_stmtSAU. intros. unf.
  zstep. zstep. zstep. zstep. apply evtF_done. reflexivity.
Qed.

 
Lemma sau_TD_ohead : frag_TD_ohead_stmtSAU.
Proof.
  unfold frag_TD_ohead_stmtSAU. intros. unf.
  zstep. zstep. zstep. apply evtF_done. reflexivity.
Qed.

 
Lemma sau_TD_itail : frag_TD_itail_stmtSAU.
Proof.
  unfold frag_TD_itail_stmtSAU.
  intros F SPE RNG k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc V0 VB IR. unf.
  unfold SAU_V_SIZE in VB.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - brF_f_by Br lfB. clear Br. swrap.
    replace (V_A F + 192 + 24 * i + 24) with (V_A F + 192 + 24 * (i + 1)) by lia.
    apply evtF_done.
    rewrite E16. replace (16 <? 16) with false by reflexivity. cbv beta iota. rewrite <- E16. reflexivity.
  - brF_t_by Br lfB. clear Br. swrap.
    replace (V_A F + 192 + 24 * i + 24) with (V_A F + 192 + 24 * (i + 1)) by lia.
    apply evtF_done.
    rewrite (proj2 (Z.ltb_lt (i + 1) 16) ltac:(lia)). reflexivity.
Qed.

 
Lemma sau_TD_otail : frag_TD_otail_stmtSAU.
Proof.
  unfold frag_TD_otail_stmtSAU.
  intros F SPE RNG k m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 FR fc KR. unf.
  zstep. swrap. replace (k + -1) with (k - 1) by lia || idtac.
  zstep. destruct (Z.eq_dec k 1) as [E1|N1].
  - brF_f_by Br lfB. clear Br. zstep. apply evtF_done.
    subst k. replace (1 <? 1) with false by reflexivity. cbv beta iota. reflexivity.
  - brF_t_by Br lfB. clear Br. apply evtF_done.
    rewrite (proj2 (Z.ltb_lt 1 k) ltac:(lia)). reflexivity.
Qed.

 
Lemma sau_TD2_tail : frag_TD2_tail_stmtSAU.
Proof.
  unfold frag_TD2_tail_stmtSAU.
  intros F SPE RNG i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 FR fc IR. unf.
  zstep. swrap. zstep. destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - brF_f_by Br lfB. clear Br. apply evtF_done.
    rewrite E16. replace (16 <? 16) with false by reflexivity. cbv beta iota. reflexivity.
  - brF_t_by Br lfB. clear Br. apply evtF_done.
    rewrite (proj2 (Z.ltb_lt (i + 1) 16) ltac:(lia)). reflexivity.
Qed.

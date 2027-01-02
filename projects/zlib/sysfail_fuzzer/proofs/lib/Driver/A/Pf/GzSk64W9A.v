(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSkArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSk64WalkLibA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSk64WalkStmtA.

 
Section GzSk64W9A.
  Context {rc : runConstT}.

  Lemma gzsk_copy_retA : GzSk64WalkStmtA.gzsk_copy_retA_stmt.
  Proof.
    unfold GzSk64WalkStmtA.gzsk_copy_retA_stmt.
    intros until zr2. intros Es0 Es2 Ea0 Es7 Es3 Es4 Es5 Es1 Es6 Hp Hp2 Hm Hhow Hr Hc MI AL SZ RV (FP & FPS)
      FR ST LO LOA SPHI FSTK FIMG SEP KF KO.
    subst a0. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
     
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [R1 | R1].
    { brF_t_by B0 ltac:(clear - B0 R1 Hr; Z.div_mod_to_equations; lia). clear B0. apply KF. exact R1. }
    brF_f_by B0 ltac:(clear - B0 R1 Hr; Z.div_mod_to_equations; lia). clear B0.
    subst s2 s3 s7.
    pose proof (munch_refl [(p, p + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite Hm; apply Z.eqb_refl).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
    replace (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) with 1 in Hc
      by (unfold GzStateP.pick; rewrite HRd, Hhow; reflexivity).
    sk64_split_groups Hc SK64_GROUPS.
     
    zstep. replace (Z_to_bv 64 SV) with (Z_to_bv 64 (SV + 0)) by (f_equal; lia).
    sk64_shz_rd SZ 0. zstep. zstep. if_false. zstep.
    try replace (SV + 0) with SV by lia.
     
    zstep. zstep. zstep. sk64_vsh p 88 SV ESV. sk64_shz_rd SZ 11. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. sk64_vsh p 92 SV ESV. sk64_shz_rd SZ 11. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. sk64_vsh p 112 SV ESV. sk64_shz_rd SZ 14. zstep. zstep. if_false. zstep.
     
    unfold id in ESV. subst SV.
    eapply (KO R1 _ (Z_to_bv 64 (p + 112))); [exact MU | exact WM | exact MI | exact ST | exact FR | | exact SZ].
    unfold sk64_c1_cells.
    sk64_split_goal_at 12%nat; [ sk64_join_groups [1; 2; 1; 1; 7]%nat | ].
    sk64_split_goal_at 10%nat; [ sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.
End GzSk64W9A.

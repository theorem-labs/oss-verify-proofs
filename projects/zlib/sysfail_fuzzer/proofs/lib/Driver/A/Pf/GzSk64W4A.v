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

Section GzSk64W4A.
  Context {rc : runConstT}.

  Lemma gzsk_dispatchA : GzSk64WalkStmtA.gzsk_dispatchA_stmt.
  Proof.
    unfold GzSk64WalkStmtA.gzsk_dispatchA_stmt.
    intros until zr2. intros Es0 Es1 Ea0 Ea2 Ea3 Ea5 Es3 Es4 Es6 Es7 Hp Hp2 HM Hpos Hxp Hhr Hc MI AL SZ RV (FP & FPS)
      KW KT KB KC.
    subst s0 s2 a0 a5 a3 a4 s3 s4 s5 s7.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    assert (CMP : bv_lts (Z_to_bv 64 pos) (Z_to_bv 64 (gz_pos g)) = (pos <? gz_pos g)).
    { rewrite sk64_bv_lts_s64, (GzSeekM.s64_id pos), (GzSeekM.s64_id (gz_pos g)) by lia. reflexivity. }
    destruct HM as [MR | MW].
    - 
      assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite MR; apply Z.eqb_refl).
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc. rewrite HRd in Hc.
      cbv beta iota delta [GzStateP.pick] in Hc.
      sk64_split_groups Hc SK64_GROUPS.
      assert (MR' : gz_mode g = 7247) by (rewrite MR; reflexivity).
      zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. zstep. sk64_vsh p 72 SV ESV. sk64_shz_rd SZ 9. zstep. zstep. if_false.
      zstep. rewrite (sx32_small (gz_how g)) by lia. zstep. zstep.
      destruct (Z.eq_dec (gz_how g) COPY) as [HC | HC]; unfold COPY in HC.
      + brF_f B0. clear B0. unfold id in ESV. subst SV. apply KC; [exact MR | unfold COPY; exact HC].
      + brF_t B0. clear B0.
        zstep.
        destruct (Z.ltb_spec pos (gz_pos g)) as [LT | GE].
        * sk64_br_by false ltac:(rewrite CMP; reflexivity).
          zstep. zstep.
          unfold id in ESV. subst SV. apply KB; [exact MR | unfold COPY; exact HC | exact LT].
        * sk64_br_by true ltac:(rewrite CMP; reflexivity).
          unfold id in ESV. subst SV. apply KT; [right; split; [exact MR | unfold COPY; exact HC] | exact GE].
    - 
      assert (MW' : gz_mode g = 31153) by (rewrite MW; reflexivity).
      zstep. zstep. zstep. brF_t B0. clear B0.
      zstep.
      destruct (Z.ltb_spec pos (gz_pos g)) as [LT | GE].
      + sk64_br_by false ltac:(rewrite CMP; reflexivity).
        zstep. unfold id in ESV. subst SV. apply KW; [exact MW | exact LT].
      + sk64_br_by true ltac:(rewrite CMP; reflexivity).
        unfold id in ESV. subst SV. apply KT; [left; exact MW | exact GE].
  Qed.
End GzSk64W4A.

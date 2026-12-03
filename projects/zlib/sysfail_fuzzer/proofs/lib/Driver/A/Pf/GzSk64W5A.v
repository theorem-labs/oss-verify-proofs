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

Section GzSk64W5A.
  Context {rc : runConstT}.

  Lemma gzsk_tail_writeA : GzSk64WalkStmtA.gzsk_tail_writeA_stmt.
  Proof.
    unfold GzSk64WalkStmtA.gzsk_tail_writeA_stmt.
    intros until zr2. intros Es0 Es2 Ea0 Es3 Es4 Es5 Es7 Hp Hp2 Hm Hpos Hxp Hoff Hc MI AL SZ RV (FP & FPS) FR ST LO LOA SPHI
      FSTK FIMG SEP K.
    subst s0 s2 a0 s3 s4 s5 s7. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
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
    assert (MW' : -2^31 <= gz_mode g < 2^31) by (rewrite Hm; unfold GZ_WRITE; lia).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
     
    sk64_shz_rd SZ 2. zstep. zstep. if_false.
    sk64_shz_rd SZ 3. zstep. zstep. zstep. if_false.
    zstep. rewrite (sx32_small (gz_mode g)) by lia.
    zstep. zstep. zstep. zstep.
    unfold GZ_WRITE in Hm. brF_t B0. clear B0.
     
    zstep. zstep. zstep. sk64_vsh p 112 SV ESV.
    sk64_shz_rd SZ 14. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned spe). zstep. zstep.
    unfold id in ESV. subst SV.
    eapply (K _ _ _ _ _ _ _ _ _ nx); [exact MU | exact WM | exact MI | exact ST | | exact SZ].
    rewrite (sk64_seek_tail_write_eq g pos Hm). cbn [snd].
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_next_live, GzStateP.gz_rd,
      GzStateP.gz_has_def in *.
    cbn [gz_set_skip gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
         gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in
         gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk GzStateP.gz_bufs].
    rewrite sk64_gz_bufs_set_skip. rewrite Hm in Hc |- *. unfold GZ_WRITE in Hc |- *.
    rewrite (sk64_Z_to_bv_cong (SysState.s64 (pos - gz_pos g)) (pos + - (gz_pos g mod (2^64))))
      by (rewrite sk64_s64_mod64; apply sk64_sub_mod_r).
    exact Hc.
  Qed.
End GzSk64W5A.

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

 
Section GzSk64W8A.
  Context {rc : runConstT}.

  Lemma gzsk_copy_callA : GzSk64WalkStmtA.gzsk_copy_callA_stmt.
  Proof.
    unfold GzSk64WalkStmtA.gzsk_copy_callA_stmt. intro LSEEK.
    unfold TrampSysStmtSA.tramp_sys_lseekSA_stmt, TrampSysStmtF.tramp_sys_lseek_stmtF in LSEEK.
    intros until errv. intros Es0 Ea0 Ea5 Es3 Es4 Es5 Es6 Hp Hp2 Hm Hpos Hxp Hd Hhv Hdh HfR Hc MI AL SZ RV (FP & FPS)
      FR ST LO LOA SPHI FSTK FIMG SC ER FERR RERR TP S1 S2 S3 S4a S4b S4c K.
    subst s0 a0 a5 s3 s4 s5 s6. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned spe - 96).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SVS : TrampSysStmt.SYS_END AddrAS.d_fabsent <= Z.shiftr p 3 + SHB).
    { unfold TrampSysStmt.SYS_END, SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    assert (SVE : Z.shiftr p 3 + SHB + 31 <= errno_addr tp \/ errno_addr tp + 4 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite Hm; apply Z.eqb_refl).
    pose proof Hc as Hc0.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc. rewrite HRd in Hc.
    cbv beta iota delta [GzStateP.pick] in Hc.
     
    zstep. zstep. zstep. sk64_vsh p 28 SV ESV. sk64_shz_rd SZ 3. zstep. zstep. if_false.
    zstep. zstep. replace (Z.shiftr p 3 + SHB) with (SV + 0) by (unfold id in ESV; lia).
    sk64_shz_rd SZ 0. zstep. zstep. rewrite (sx32_small (gz_fd g)) by lia. zstep. if_false.
     
    zstep. rewrite (sk64_zx32_small (gz_have g) Hhv). zstep. zstep.
    zstep. zstep. zstep. zstep.
    replace (SV + 0) with SV by lia.
    destruct (SysState.sys_lseek s (bv_unsigned errv) (gz_fd g) (pos - gz_pos g - gz_have g) SysState.SEEK_CUR)
      as [[r e'] s'] eqn:LS.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 _ ?mc _) =>
        epose proof (LSEEK RNG _ (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                       F0 fc0 mc s errv (gz_fd g) (pos - gz_pos g - gz_have g) SysState.SEEK_CUR lo) as L1
    end.
    rewrite LS in L1. cbv beta iota in L1.
    rewrite (unsigned_lit (bv_unsigned spe + -80)) in L1 by lia.
    unfold TrampSysStmt.LSEEK_DEPTH in L1.
    eapply evtF_cut.
    { apply L1.
      - exact SC.
      - exact ER.
      - exact ST.
      - lia.
      - reflexivity.
      - exact HfR.
      - apply sk64_Z_to_bv_cong. let modulus := eval vm_compute in (2 ^ 64)%Z in change (2 ^ 64) with modulus.
        Z.div_mod_to_equations. lia.
      - lia.
      - reflexivity.
      - unfold SysState.SEEK_CUR; lia.
      - exact MI.
      - lia.
      - lia.
      - lia.
      - exact TP.
      - exact FIMG.
      - eapply rng_sub; [exact FSTK | lia | lia].
      - exact FERR. }
    intros ms' POST. unfold TrampSysStmt.tramp_sys_lseek_post in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
                      & WM2 & MI2 & ST2 & SC' & ER').
    rewrite (unsigned_lit (bv_unsigned spe + -80)) in MU2, ST2 by lia.
    try (rewrite (ret_pc_even (addr! (AddrAS.f_gzseek64 + 436))) by lia).
    replace (bv_unsigned spe + -80 - 16) with (bv_unsigned spe - 96) in MU2 by lia.
    replace (bv_unsigned spe + -80) with (bv_unsigned spe - 80) in MU2 by lia.
    assert (FR2 : rw_cells psegsAS m2 (bv_unsigned spe + -80)
                    [C8 s8; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao])
      by (eapply rw_cells_transport; [exact FR | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize]; lia).
    assert (Hc2 : rw_cells psegsAS m2 p
                    (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply rw_cells_transport; [exact Hc0 | exact MU2 | exact WM2 |].
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8.
      cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (SZ2 : u8ro psegsAS m2 SV (repeat (Z_to_bv 8 0) 31)).
    { eapply bytes_at_munch_out; [exact SZ | exact MU2 |].
      intros i Hi. rewrite repeat_length in Hi. cbn [outside]. lia. }
    unfold id in ESV. subst SV.
    eapply K; [reflexivity | exact MU2 | exact WM2 | exact MI2 | exact ST2 | exact FR2 | exact Hc2 | exact SZ2 | exact SC'
               | exact ER'].
  Qed.
End GzSk64W8A.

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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSk64WalkLibA.

#[local] Abbreviation mem := (word -> option byte).

#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSk64ErrStmtA.
Section ErrorPaths.
  Context {rc : runConstT}.

  Lemma gzsk_err_nomsgA : @GzSk64ErrStmtA.gzsk_err_nomsgA_stmt rc.
  Proof.
    unfold GzSk64ErrStmtA.gzsk_err_nomsgA_stmt.
    intros until zr2. intros Hp Hp2 HE HM Hc MI ST FR LO LOA SPHI FSTK FIMG AL SZ RV (FP & FPS) SEP K.
    subst ma. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p + 120, p + 124)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold sk64_c1_cells in Hc. sk64_split_groups Hc SK64_GROUPS.
    zstep. zstep. zstep. sk64_vsh p 128 SV ESV. sk64_shz_rd SZ 16. zstep. zstep. if_false.
    zstep. zstep. if_true.
    sk64_shz_rd SZ 15. zstep. zstep. if_false. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | | exact SZ].
    unfold sk64_c2_cells.
    sk64_split_goal_at 12%nat; [ sk64_join_groups [1; 2; 1; 1; 7]%nat | ].
    sk64_split_goal_at 10%nat; [ sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.

  Lemma gzsk_err_to_freeA : @GzSk64ErrStmtA.gzsk_err_to_freeA_stmt rc.
  Proof.
    unfold GzSk64ErrStmtA.gzsk_err_to_freeA_stmt.
    intros until zr2. intros Hp Hp2 HE HM Hc MI ST FR LO LOA SPHI FSTK FIMG AL SZ RV (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold sk64_c1_cells in Hc. sk64_split_groups Hc SK64_GROUPS.
    zstep. zstep. zstep. sk64_vsh p 128 SV ESV. sk64_shz_rd SZ 16. zstep. zstep. if_false.
    zstep. zstep. brF_f B0. clear B0.
    sk64_shz_rd SZ 15. zstep. zstep. if_false. zstep.
    rewrite (sx32_small (gz_err g)) by lia || idtac. zstep. zstep.
    brF_f_by B0 ltac:(clear - B0 HE; destruct HE as [H|H]; rewrite H in B0; vm_compute in B0; congruence).
    clear B0. zstep. zstep. exact K.
  Qed.

  Lemma gzsk_err_from_freeA : @GzSk64ErrStmtA.gzsk_err_from_freeA_stmt rc.
  Proof.
    unfold GzSk64ErrStmtA.gzsk_err_from_freeA_stmt.
    intros until zr2. intros Hp Hp2 HE Hc MI ST FR LO LOA SPHI FSTK FIMG AL SZ RV (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p + 120, p + 136)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold sk64_c1_cells in Hc. sk64_split_groups Hc SK64_GROUPS.
    zstep. sk64_shz_rd SZ 16. zstep. zstep. if_false. zstep.
    sk64_shz_rd SZ 15. zstep. zstep. if_false. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | | exact SZ].
    unfold sk64_c2_cells.
    sk64_split_goal_at 12%nat; [ sk64_join_groups [1; 2; 1; 1; 7]%nat | ].
    sk64_split_goal_at 10%nat; [ sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.
End ErrorPaths.

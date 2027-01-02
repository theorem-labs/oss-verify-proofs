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

Section GzSk64W2A.
  Context {rc : runConstT}.

  Lemma gzsk_checks_okA : GzSk64WalkStmtA.gzsk_checks_okA_stmt.
  Proof.
    unfold GzSk64WalkStmtA.gzsk_checks_okA_stmt.
    intros until zr2. intros Ha0 Hp Hp2 HM HE Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
     
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    brF_f B0. clear B0.
    sk64_split_groups Hc SK64_GROUPS.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. sk64_vsh p 24 SV ESV. sk64_shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small (gz_mode g)) by (destruct HM as [HM|HM]; rewrite HM; unfold GZ_READ, GZ_WRITE; lia).
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J : forall y5 y6 : word, evtF psegsAS RNG Q
          (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0
             (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p)) a1 a2 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) y5 y6 a7
             (Z_to_bv 64 (p + 24)) (Z_to_bv 64 (SHB)) s4 s5 (Z_to_bv 64 (SV + 15)) (Z_to_bv 64 (SV + 3)) s8 s9
             s10 s11 t3 t4 t5 t6)
              F0 (Z_to_bv 64 (addr! (AddrAS.f_gzseek64 + 148))) fc0 rv0 mf ro0))
    end.
    { intros y5 y6.
      unfold id in ESV. subst SV.
      eapply K; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                 | exact MU | exact WM | exact MI | exact ST | exact FR | | exact SZ].
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8.
      sk64_split_goal_at 12%nat; [ sk64_join_groups [1; 2; 1; 1; 7]%nat | ].
      sk64_split_goal_at 10%nat; [ sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
      sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat. }
     
    zstep. zstep. zstep.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (E : forall y5 : word, evtF psegsAS RNG Q
          (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0
             s1 (Z_to_bv 64 (p)) a1 a2 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) y5 a6 a7
             (Z_to_bv 64 (p + 24)) (Z_to_bv 64 (SHB)) s4 s5 s6 (Z_to_bv 64 (SV + 3)) s8 s9
             s10 s11 t3 t4 t5 t6)
              F0 (Z_to_bv 64 (addr! (AddrAS.f_gzseek64 + 112))) fc0 rv0 mf ro0))
    end.
    { intros y5.
       
      zstep. zstep. zstep. sk64_vsh p 120 SV ESV. sk64_shz_rd SZ 15. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_err g)) by (destruct HE as [HE|HE]; rewrite HE; lia).
      zstep.
      destruct HE as [E0|E5].
      - brF_t B0. clear B0. apply J.
      - brF_f B0. clear B0.
         
        zstep. zstep. brF_f B0. clear B0. apply J. }
    destruct HM as [MR|MW]; unfold GZ_READ, GZ_WRITE in *.
      brF_f B0. clear B0. zstep. zstep. zstep. brF_f B0. clear B0. apply E.
      brF_t B0. clear B0. apply E.
  Qed.
End GzSk64W2A.

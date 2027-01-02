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

Section GzSk64W3A.
  Context {rc : runConstT}.

  Lemma gzsk_planA : GzSk64WalkStmtA.gzsk_planA_stmt.
  Proof.
    unfold GzSk64WalkStmtA.gzsk_planA_stmt.
    intros until zr2. intros Es2 Ea0 Ea1 Ea2 Ea3 Es3 Es7 Hp Hp2 HW Ho HPa Hxp Hsk Hsum Hc MI AL SZ RV (FP & FPS) KR KG.
    subst s2 a0 a1 a2 a3 s3 s7.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB).
    { clear - Hp. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *.
    assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
     
    sk64_split_groups Hc ([3;1]%nat).
    match goal with H : rw_cells _ _ (p + 16) _ |- _ => sk64_split_groups H ([1;1]%nat) end.
    match goal with H : rw_cells _ _ (p + 24) _ |- _ => sk64_split_groups H ([13;1]%nat) end.
    match goal with H : rw_cells _ _ (p + 92) _ |- _ => sk64_split_groups H ([1;1]%nat) end.
    match goal with H : rw_cells _ _ (p + 96) _ |- _ => sk64_split_groups H ([4;1]%nat) end.
    match goal with H : rw_cells _ _ (p + 112) _ |- _ => sk64_split_groups H ([1;1]%nat) end.
    assert (Hxp' : - 2 ^ 63 <= gz_pos g < 2 ^ 63) by (clear - Hxp; lia).

     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J : forall (X : Z) (y5 y7 : word),
          SysState.s64 X = sk64_pos0 g whence ->
          ((0 <? SysState.s64 X) && (GzSeekM.GZ_OFF_MAX - SysState.s64 X <? offset))%bool = false ->
          evtF psegsAS RNG Q
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 X)
                     (Z_to_bv 64 (-1)) a4 y5 (Z_to_bv 64 GzSeekM.GZ_OFF_MAX) y7 (Z_to_bv 64 (p + 24))
                     (Z_to_bv 64 SHB) s4 s5 s6 (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAS.f_gzseek64 + 276))) fc0 rv0 mf ro0))
    end.
    { intros X y5 y7 EX F1. unfold GzSeekM.GZ_OFF_MAX at 1 in |- *.
       
      zstep. zstep. rewrite (sk64_ovf2_eq X offset Ho).
      destruct (offset <? SysState.s64 (- SysState.s64 X)) eqn:O2.
      { unfold id in ESV. subst SV. apply KR. rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2. reflexivity. }
      zstep. zstep. zstep. sk64_vsh p 16 SV ESV. sk64_shz_rd SZ 2. zstep. zstep. if_false.
       
      zstep. zstep. zstep. rewrite (sk64_sign_nonneg_eq (gz_pos g) Hxp').
      destruct (gz_pos g <? 0) eqn:O3; cbn [negb].
      - pose proof O3 as Hneg. apply Z.ltb_lt in Hneg.
        zstep. zstep. rewrite (sk64_ovf3_eq X offset (gz_pos g) ltac:(clear - Hneg Hxp'; lia)).
        destruct (GzSeekM.GZ_OFF_MAX + gz_pos g <? SysState.s64 (SysState.s64 X + offset)) eqn:O4.
        + unfold id in ESV. subst SV. apply KR. rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2, O3, O4. reflexivity.
        + rewrite (sk64_sum_s64 X offset), EX. unfold id in ESV. subst SV. apply KG.
          rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2, O3, O4. reflexivity.
      - rewrite (sk64_sum_s64 X offset), EX. unfold id in ESV. subst SV. apply KG.
        rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2, O3. reflexivity. }

    

    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (P0 : forall (X : Z) (y3 y5 : word), SysState.s64 X = sk64_pos0 g whence ->
          evtF psegsAS RNG Q
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 X)
                     y3 a4 y5 a6 a7 (Z_to_bv 64 (p + 24)) (Z_to_bv 64 SHB) s4 s5 s6
                     (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAS.f_gzseek64 + 248))) fc0 rv0 mf ro0))
    end.
    { intros X y3 y5 EX.
      zstep. zstep. zstep. rewrite sk64_lts0_mod.
      remember (0 <? SysState.s64 X) as posflag eqn:Epos.
      zstep. zstep. rewrite sk64_lts_mod. rewrite (GzSeekM.s64_id offset Ho).
      lazymatch goal with
      | |- context [Z.b2z (SysState.s64 ?v <? offset)] =>
          remember (SysState.s64 v <? offset) as limitflag eqn:Elim
      end.
      change (limitflag = (SysState.s64 (GzSeekM.GZ_OFF_MAX + - (X mod 2^64)) <? offset)) in Elim.
      zstep. zstep.
      sk64_br_by (posflag && limitflag)%bool ltac:(destruct posflag, limitflag; reflexivity).
      assert (Flags : (posflag && limitflag)%bool =
        ((0 <? SysState.s64 X) && (GzSeekM.GZ_OFF_MAX - SysState.s64 X <? offset))%bool).
      { rewrite <- Epos. destruct posflag; [|reflexivity]. cbn [andb].
        symmetry in Epos. apply Z.ltb_lt in Epos.
        rewrite Elim. f_equal.
        rewrite <- (sk64_s64_nonneg_mod X) by (clear - Epos; lia).
        pose proof (sk64_s64_rng X) as RX.
        rewrite GzSeekM.s64_id by (unfold GzSeekM.GZ_OFF_MAX; clear - RX Epos; lia). ring. }
      destruct (posflag && limitflag)%bool eqn:O1.
      - unfold id in ESV. subst SV. apply KR. rewrite <- EX. unfold sk64_ovf_refuse. rewrite <- Flags. reflexivity.
      - apply (J X); [exact EX | symmetry; exact Flags]. }

    destruct HW as [W | W]; subst whence.
    - zstep. brF_t B0. clear B0. apply (P0 0). reflexivity.
    - zstep. brF_f B0. clear B0. zstep. zstep. brF_f B0. clear B0.
       
      zstep. zstep. zstep. sk64_vsh p 16 SV ESV. sk64_shz_rd SZ 2. zstep. zstep. if_false.
      zstep. zstep. zstep. sk64_vsh p 92 SV ESV. sk64_shz_rd SZ 11. zstep. zstep. zstep. if_false.
      zstep. rewrite (sx32_small (gz_past g)) by (clear - HPa; lia). zstep.
      destruct (Z.eq_dec (gz_past g) 0) as [Ep | Ep].
      + brF_t_by B0 ltac:(clear - B0 Ep HPa; Z.div_mod_to_equations; lia). clear B0.
        zstep. zstep. zstep. sk64_vsh p 112 SV ESV. sk64_shz_rd SZ 14. zstep. zstep. if_false.
        zstep. zstep. apply P0. unfold sk64_pos0. rewrite Ep.
        replace (gz_skip g + gz_pos g) with (gz_pos g + gz_skip g) by ring. reflexivity.
      + brF_f_by B0 ltac:(clear - B0 Ep HPa; Z.div_mod_to_equations; lia). clear B0.
        zstep. zstep. zstep. apply P0. unfold sk64_pos0. rewrite (proj2 (Z.eqb_neq _ _) Ep).
        rewrite ?Z.add_0_r, ?Z.add_0_l. reflexivity.
  Qed.
End GzSk64W3A.

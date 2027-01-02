(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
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

 
Local Lemma seqz_dir : forall d, - 2 ^ 31 <= d < 2 ^ 31 ->
  Z.b2z ((d + -1) mod 18446744073709551616 <? 1) = (if d =? 1 then 1 else 0).
Proof.
  intros d H. destruct (Z.eqb_spec d 1) as [->|N]; [reflexivity|].
  destruct (Z.ltb_spec ((d + -1) mod 18446744073709551616) 1) as [L|L]; [exfalso | reflexivity].
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma zx32_id : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v H. apply bv_eq. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.
Local Lemma lts_nn : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts.
  assert (U1 : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 b) = b) by (apply unsigned_lit; lia).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; lia).
  rewrite U1, U2. reflexivity.
Qed.

 
Local Lemma c4_swrap : forall x,
  bv_unsigned (Z_to_bv 64 (bv_swrap 32 x)) mod 2 ^ 32 = bv_unsigned (Z_to_bv 64 x) mod 2 ^ 32.
Proof.
  intros x. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

 
Local Ltac sx32s v := rewrite (sx32_small v) by lia || idtac.

 
Local Ltac brv :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      destruct c eqn:K;
      try (exfalso; unfold bv_eqb in K; rewrite ?Z_to_bv_unsigned, ?unsigned_lit_wrap in K;
           first [apply Z.eqb_eq in K | apply Z.eqb_neq in K | apply negb_true_iff in K; apply Z.eqb_neq in K
                 | apply negb_false_iff in K; apply Z.eqb_eq in K];
           unfold bv_wrap, bv_modulus in K; change (2 ^ Z.of_N 64) with 18446744073709551616 in K;
           Z.div_mod_to_equations; lia);
      try clear K
  end.

Section GzDirectWalkP.
  Context {rc : runConstT}.

   
   
   
  Local Lemma gzd_tailP : forall (Q : machine_state -> Prop) (p direct : Z) (M : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    0 < p -> p + 248 <= 2 ^ 64 -> - 2 ^ 31 <= direct < 2 ^ 31 ->
    rw_cells psegsS M (p + 64) [C4 (Z_to_bv 64 direct)] ->
    Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc ra) fc None M (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gzdirect + 140)) fc None M (seg_rom psegsS)).
  Proof.
    intros Q p direct M F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      P1 P2 DR CD K.
    zstep. sx32s direct. zstep. zstep. zstep.
    rewrite (seqz_dir direct) by lia. apply evt_done. exact K.
  Qed.

   
   
   
  Lemma gzd_nolook_machineP : forall (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p mode how have direct : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    (mode <> GZ_READ \/ how <> 0 \/ have <> 0) ->
    - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> - 2 ^ 31 <= direct < 2 ^ 31 ->
    rw_cells psegsS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsS m (p + 24) [C4 (Z_to_bv 64 mode)] ->
    rw_cells psegsS m (p + 64) [C4 (Z_to_bv 64 direct)] -> rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 how)] ->
    (forall a1' a2' : word,
       Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1' a2' a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzdirect) fc None m (seg_rom psegsS)).
  Proof.
    intros Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      p mode how have direct Ha0 Hp Hp2 NL MO HO HV DR CV CM CD CH K.
    subst a0.
     
    zstep. brv. zstep. sx32s mode. zstep. zstep. zstep.
    destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
    - unfold GZ_READ in MR. subst mode. brv.
       
      zstep. sx32s how. zstep.
      destruct (Z.eq_dec how 0) as [H0|HN0].
      + subst how. brv.
         
        zstep. sx32s have. zstep.
        assert (HVN : have <> 0) by (unfold GZ_READ in NL; lia).
        brv. eapply gzd_tailP; [exact Hp | exact Hp2 | exact DR | exact CD | apply K].
      + brv. eapply gzd_tailP; [exact Hp | exact Hp2 | exact DR | exact CD | apply K].
    - unfold GZ_READ in MNR. brv. eapply gzd_tailP; [exact Hp | exact Hp2 | exact DR | exact CD | apply K].
  Qed.

   
  

   
  Lemma gzd_entry_to_lookP : forall (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    rw_cells psegsS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m (p + 24) [C4 (Z_to_bv 64 GZ_READ)] ->
    rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 0)] ->
    mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 16 <= bv_unsigned sp ->
    bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
    (forall (a1' a2' : word) (m2 : mem),
       munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
       stk psegsS m2 lo (bv_unsigned sp - 16) ->
       rw_cells psegsS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
       Q (MS (mkR (Z_to_bv 64 (AddrPS.f_gzdirect + 56)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2
                (Z_to_bv 64 p) s1 (Z_to_bv 64 p) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrPS.f_gz_look) fc None m2 (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzdirect) fc None m (seg_rom psegsS)).
  Proof.
    intros Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p
      Ha0 Hp Hp2 CV CM CH MI ST LO0 LOSP SPHI SP16 K.
    subst a0. unfold GZ_READ in CM.
    pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    zstep. brv. zstep. sx32s 7247. zstep. zstep. zstep. brv.
    zstep. sx32s 0. zstep. brv.
    zstep. sx32s 0. zstep. brv.
     
    zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep.
    apply evt_done.
    replace (bv_unsigned sp + -16) with (bv_unsigned sp - 16) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

   
  

   
  Lemma gzd_from_lookP : forall (Q : machine_state -> Prop)
      (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 s00 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p have nx pos skip direct : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    0 <= have < 2 ^ 32 -> 0 <= nx < 2 ^ 64 -> - 2 ^ 63 <= pos < 2 ^ 63 -> 0 <= skip < 2 ^ 63 ->
    - 2 ^ 31 <= direct < 2 ^ 31 ->
    rw_cells psegsS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsS m (p + 8) [C8 (Z_to_bv 64 nx)] ->
    rw_cells psegsS m (p + 16) [C8 (Z_to_bv 64 pos)] -> rw_cells psegsS m (p + 64) [C4 (Z_to_bv 64 direct)] ->
    rw_cells psegsS m (p + 112) [C8 (Z_to_bv 64 skip)] ->
    mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp - 16) ->
    rw_cells psegsS m (bv_unsigned sp + -16) [C8 s00; C8 ra0] ->
    0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
    (p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' a3' a4' a5' : word) (m' : mem),
       munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       stk psegsS m' lo (bv_unsigned sp) ->
       rw_cells psegsS m' p [C4 (Z_to_bv 64 (have - Z.min have skip))] ->
       rw_cells psegsS m' (p + 8) [C8 (Z_to_bv 64 (nx + Z.min have skip))] ->
       rw_cells psegsS m' (p + 16) [C8 (Z_to_bv 64 (pos + Z.min have skip))] ->
       rw_cells psegsS m' (p + 112) [C8 (Z_to_bv 64 (skip - Z.min have skip))] ->
       Q (MS (mkR ra0 sp gp tp t0 t1 t2 s00 s1 (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1' a2' a3' a4' a5' a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzdirect + 56)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gzdirect + 56)) fc None m (seg_rom psegsS)).
  Proof.
    intros Q sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 s00 F fc m
      lo p have nx pos skip direct Hp Hp2 HV HN HP HS DR CV CN CP CD CS MI ST FR LO0 LOSP SPHI SP16 SEP K.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (zx32_id have) by lia.
     
    zstep. rewrite (lts_nn skip have) by lia.
    destruct (Z.ltb_spec skip have) as [LT|GE].
    - replace (skip <? have) with true by (symmetry; apply Z.ltb_lt; exact LT). cbv iota.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(Z.mod_small skip 4294967296) in * by lia.
      pose proof (Stdio_pure.rw_cells_C4_eq psegsS _ p [] _ (Z_to_bv 64 (have - skip)) [] (c4_swrap (have - skip)) CV)
        as CV'; cbn [app] in CV'.
      assert (EN : Z.min have skip = skip) by lia. rewrite EN in K.
      release_frame FR ST (bv_unsigned sp).
      eapply (gzd_tailP Q p direct); [lia | lia | lia | exact CD | ].
      eapply K; [exact MU | exact WM | exact MI | exact ST | exact CV' | exact CN | exact CP | exact CS].
    - replace (skip <? have) with false by (symmetry; apply Z.ltb_ge; exact GE). cbv iota.
       
      zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(Z.mod_small have 4294967296) in * by lia.
      pose proof (Stdio_pure.rw_cells_C4_eq psegsS _ p [] _ (Z_to_bv 64 (have - have)) [] (c4_swrap (have - have)) CV)
        as CV'; cbn [app] in CV'.
      assert (EN : Z.min have skip = have) by lia. rewrite EN in K.
      release_frame FR ST (bv_unsigned sp).
      eapply (gzd_tailP Q p direct); [lia | lia | lia | exact CD | ].
      eapply K; [exact MU | exact WM | exact MI | exact ST | exact CV' | exact CN | exact CP | exact CS].
  Qed.
End GzDirectWalkP.

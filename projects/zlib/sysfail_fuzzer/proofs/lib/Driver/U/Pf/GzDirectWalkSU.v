(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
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
Local Ltac bf K := first [br_f K; try clear K | idtac].
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
 
Local Ltac br_ne_ts K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?Z_to_bv_unsigned in K; apply Z.eqb_eq in K;
        unfold bv_wrap, bv_modulus in K; change (2 ^ Z.of_N 64) with 18446744073709551616 in K;
        Z.div_mod_to_equations; lia ]
  end.
 
Local Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if false then _ else _) _ _ _ _) => cbv iota
  | |- evt _ _ (MS _ _ (if true then _ else _) _ _ _ _) => cbv iota
  end.
Local Ltac sx32s v := rewrite (sx32_small v) by lia || idtac.

 
 
 
 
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
 
Local Lemma lxs64 : forall a, - 2 ^ 63 <= a < 2 ^ 63 ->
  Z.lxor (a mod 18446744073709551616) 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a Ha. change 18446744073709551616 with (2 ^ 64). change 9223372036854775808 with (2 ^ 63).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia). rewrite Zplus_mod_idemp_l. apply Z.mod_small. lia.
Qed.
Local Lemma lxs64p : forall a, 0 <= a < 2 ^ 63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof. intros a Ha. change 9223372036854775808 with (2 ^ 63). apply zb_lxor_pow2_small; lia. Qed.
 
Local Lemma ltu_small : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 ->
  bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.
 
Local Lemma neqb_same : forall b : bool, negb (bv_eqb (Z_to_bv 64 (Z.b2z b)) (Z_to_bv 64 (Z.b2z b))) = false.
Proof. intros [|]; vm_compute; reflexivity. Qed.

 
 
 
Lemma gzd_nolook_machineU : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p mode how have direct : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> Z.land p 7 = 0 -> p + 248 <= 2 ^ 64 ->
  (mode <> GZ_READ \/ how <> 0 \/ have <> 0) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> - 2 ^ 31 <= direct < 2 ^ 31 ->
  rw_cells psegsUS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsUS m (p + 24) [C4 (Z_to_bv 64 mode)] ->
  rw_cells psegsUS m (p + 64) [C4 (Z_to_bv 64 direct)] -> rw_cells psegsUS m (p + 72) [C4 (Z_to_bv 64 how)] ->
  (forall a1' a2' : word,
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1' a2' a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzdirect) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp L7 Hp2 NL MO HO HV DR CV CM CD CH HP.
  subst a0. unfold GZ_READ in *.
   
  zstep. bf B0. zstep. zstep. bf BA. zstep. sx32s mode. zstep. zstep.
  destruct (Z.eq_dec mode 7247) as [EM|NM].
  - subst mode. zstep. brc.
     
    zstep. sx32s how. zstep.
    destruct (Z.eq_dec how 0) as [EH|NH].
    + subst how. brc.
       
      zstep. sx32s have. zstep. br_ne_ts B3.
       
      zstep. sx32s direct. zstep. zstep. zstep. apply evt_done. rewrite (seqz_dir direct) by lia. apply HP.
    + br_ne_ts B2.
      zstep. sx32s direct. zstep. zstep. zstep. apply evt_done. rewrite (seqz_dir direct) by lia. apply HP.
  - zstep. br_ne_ts B1.
    zstep. sx32s direct. zstep. zstep. zstep. apply evt_done. rewrite (seqz_dir direct) by lia. apply HP.
Qed.

 


 
Lemma gzd_entry_to_lookU : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p lo : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> Z.land p 7 = 0 -> p + 248 <= 2 ^ 64 ->
  rw_cells psegsUS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m (p + 24) [C4 (Z_to_bv 64 GZ_READ)] ->
  rw_cells psegsUS m (p + 72) [C4 (Z_to_bv 64 0)] -> mem_inv psegsUS m ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
  bv_unsigned sp mod 16 = 0 -> p + 248 <= bv_unsigned sp - 16 ->
  (forall (a1' a2' : word) (m2 : mem),
     munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m2 -> wmono psegsUS m m2 -> mem_inv psegsUS m2 ->
     stk psegsUS m2 lo (bv_unsigned sp - 16) -> rw_cells psegsUS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzdirect + 64)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
                (Z_to_bv 64 p) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_look) fc None m2 (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzdirect) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp L7 Hp2 CV CM CH MI ST LO0 LOSP SPHI SP16 PSP HP.
  subst a0. unfold GZ_READ in CM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. bf B0. zstep. zstep. bf BA.
   
  zstep. zstep. zstep. zstep. brc.
   
  zstep. zstep. brc. zstep. zstep. brc.
   
  zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep.
  apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR].
Qed.

 


 

Lemma gzd_from_lookU : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p have nx pos skip direct : Z) (ra0 s00 : word) (lo : Z)
    (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2 ^ 64 ->
  0 <= have < 2 ^ 32 -> 0 <= nx < 2 ^ 64 -> - 2 ^ 63 <= pos < 2 ^ 63 -> 0 <= skip < 2 ^ 63 ->
  - 2 ^ 31 <= direct < 2 ^ 31 ->
  (Z.min have skip = 0 \/ 0 < nx) -> nx + Z.min have skip < 2 ^ 64 -> pos + Z.min have skip < 2 ^ 63 ->
  rw_cells psegsUS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsUS m (p + 8) [C8 (Z_to_bv 64 nx)] ->
  rw_cells psegsUS m (p + 16) [C8 (Z_to_bv 64 pos)] -> rw_cells psegsUS m (p + 64) [C4 (Z_to_bv 64 direct)] ->
  rw_cells psegsUS m (p + 112) [C8 (Z_to_bv 64 skip)] ->
  mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp - 16) ->
  rw_cells psegsUS m (bv_unsigned sp + -16) [C8 s00; C8 ra0] ->
  0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 16 ->
  (forall (a1' a2' a3' a4' a5' a6' : word) (m' : mem),
     munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned sp) ->
     rw_cells psegsUS m' p [C4 (Z_to_bv 64 (have - Z.min have skip))] ->
     rw_cells psegsUS m' (p + 8) [C8 (Z_to_bv 64 (nx + Z.min have skip))] ->
     rw_cells psegsUS m' (p + 16) [C8 (Z_to_bv 64 (pos + Z.min have skip))] ->
     rw_cells psegsUS m' (p + 112) [C8 (Z_to_bv 64 (skip - Z.min have skip))] ->
     P (MS (mkR ra0 sp gp tp t0 t1 t2 s00 s1 (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1' a2' a3' a4' a5' a6' a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra0) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzdirect + 64)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2
                        (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzdirect + 64)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp Hp2 HV HN HP HS DR NXP NXH PSH CV CN CP CD CS MI ST FR LO0 LOSP SPHI SP16 PSP K.
  assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  rewrite (zx32_id have) by lia.
   
  zstep. rewrite (lts_nn skip have) by lia.
  destruct (Z.ltb_spec skip have) as [LT|GE].
  -  
    assert (En : Z.min have skip = skip) by lia. rewrite ?En in *.
    try if_lit.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(Z.mod_small skip 4294967296) in * by lia.
    rewrite (ltu_small (skip + nx) nx) by lia.
    replace (skip + nx <? nx) with false by (symmetry; apply Z.ltb_ge; lia).
    try brc. try if_lit.
     
    zstep. zstep. zstep. zstep.
    assert (X1 : Z.lxor (Z.b2z (0 <? nx)) (Z.b2z (skip + nx <? 1)) = 1).
    { destruct (Z.ltb_spec 0 nx); destruct (Z.ltb_spec (skip + nx) 1); cbn; try reflexivity; exfalso; lia. }
    rewrite X1. try brc. try if_lit.
    

    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (lxs64p skip) by lia. rewrite !lxs64 by lia.
    replace (skip + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (pos + skip + 9223372036854775808 <? pos + 9223372036854775808) with false
      by (symmetry; apply Z.ltb_ge; lia).
    try brc. try if_lit.
    

    zstep. zstep. zstep. zstep. zstep.
    rewrite (lxs64p skip) by lia. rewrite (lxs64p (skip + - skip)) by lia.
    replace (skip + - skip + 9223372036854775808 <? skip + 9223372036854775808)
      with (9223372036854775808 <? skip + 9223372036854775808)
      by (destruct (Z.ltb_spec 9223372036854775808 (skip + 9223372036854775808));
          destruct (Z.ltb_spec (skip + - skip + 9223372036854775808) (skip + 9223372036854775808)); lia || reflexivity).
    rewrite neqb_same. try brc. try if_lit.
     
    zstep. zstep. sx32s direct. zstep. zstep. zstep. apply evt_done. rewrite (seqz_dir direct) by lia.
    lazymatch goal with
    | H : rw_cells _ ?M p [C4 (Z_to_bv 64 (bv_swrap 32 (have - skip)))] |- _ =>
        pose proof (Stdio_pure.rw_cells_C4_eq psegsUS M p [] _ (Z_to_bv 64 (have - skip)) [] (c4_swrap (have - skip)) H)
          as CV'; cbn [app] in CV'
    end.
    replace (skip + nx) with (nx + skip) in * by lia.
    replace (skip + - skip) with (skip - skip) in * by lia.
    eapply K; eassumption.
  -  
    assert (En : Z.min have skip = have) by lia. rewrite ?En in *.
    try if_lit. zstep.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(Z.mod_small have 4294967296) in * by lia.
    rewrite (ltu_small (have + nx) nx) by lia.
    replace (have + nx <? nx) with false by (symmetry; apply Z.ltb_ge; lia).
    try brc. try if_lit.
     
    zstep. zstep. zstep. zstep.
    assert (X1 : Z.lxor (Z.b2z (0 <? nx)) (Z.b2z (have + nx <? 1)) = 1).
    { destruct (Z.ltb_spec 0 nx); destruct (Z.ltb_spec (have + nx) 1); cbn; try reflexivity; exfalso; lia. }
    rewrite X1. try brc. try if_lit.
    

    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (lxs64p have) by lia. rewrite !lxs64 by lia.
    replace (have + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (pos + have + 9223372036854775808 <? pos + 9223372036854775808) with false
      by (symmetry; apply Z.ltb_ge; lia).
    try brc. try if_lit.
    

    zstep. zstep. zstep. zstep. zstep.
    rewrite (lxs64p have) by lia. rewrite (lxs64p (skip + - have)) by lia. rewrite (lxs64p skip) by lia.
    replace (skip + - have + 9223372036854775808 <? skip + 9223372036854775808)
      with (9223372036854775808 <? have + 9223372036854775808)
      by (destruct (Z.ltb_spec 9223372036854775808 (have + 9223372036854775808));
          destruct (Z.ltb_spec (skip + - have + 9223372036854775808) (skip + 9223372036854775808)); lia || reflexivity).
    rewrite neqb_same. try brc. try if_lit.
     
    zstep. zstep. sx32s direct. zstep. zstep. zstep. apply evt_done. rewrite (seqz_dir direct) by lia.
    lazymatch goal with
    | H : rw_cells _ ?M p [C4 (Z_to_bv 64 (bv_swrap 32 (have - have)))] |- _ =>
        pose proof (Stdio_pure.rw_cells_C4_eq psegsUS M p [] _ (Z_to_bv 64 (have - have)) [] (c4_swrap (have - have)) H)
          as CV'; cbn [app] in CV'
    end.
    replace (have + nx) with (nx + have) in * by lia.
    replace (skip + - have) with (skip - have) in * by lia.
    eapply K; eassumption.
Qed.

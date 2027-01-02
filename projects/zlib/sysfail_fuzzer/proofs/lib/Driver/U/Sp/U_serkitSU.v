(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_serbytes H_seru32 H_serstr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Lemma le_bytes_appSU : forall a b v, le_bytes (a + b) v = le_bytes a v ++ le_bytes b (v / 2^(8 * Z.of_nat a)).
Proof.
  induction a as [|a IH]; intros b v.
  - cbn [le_bytes Nat.add app]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.div_1_r. reflexivity.
  - cbn [le_bytes Nat.add app]. f_equal. rewrite IH. f_equal. f_equal.
    assert (P : 0 < 2 ^ (8 * Z.of_nat a)) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.div_div by lia. f_equal.
    rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. change (2^8) with 256. lia.
Qed.

Lemma ser_u64_splitSU : forall x, DslState.ser_u64 x = DslState.ser_u32 x ++ DslState.ser_u32 (x / 2^32).
Proof. intros x. unfold DslState.ser_u64, DslState.ser_u32. change 8%nat with (4 + 4)%nat. rewrite le_bytes_appSU. reflexivity. Qed.

Lemma ser_i64_splitSU : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_i64 t = DslState.ser_u32 t ++ DslState.ser_u32 (if t <? 0 then -1 else 0).
Proof.
  intros t Ht. unfold DslState.ser_i64. change (le_bytes 8 (m64 t)) with (DslState.ser_u64 (m64 t)). rewrite ser_u64_splitSU.
  unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  f_equal; apply ser_u32_mod.
  - apply Z.mod_mod_divide. exists (2^32). reflexivity.
  - destruct (Z.ltb_spec t 0); Z.div_mod_to_equations; lia.
Qed.

 
 
 
 
Lemma lw_loSU : forall v, DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 v))) = DslState.ser_u32 v.
Proof.
  intros v. rewrite ser_u32_swrap. apply ser_u32_mod. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

 
Lemma lw_hiSU : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 t))) 31) = DslState.ser_u32 (if t <? 0 then -1 else 0).
Proof.
  intros t Ht. rewrite sx32_small by exact Ht. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (Z.div 18446744073709551616 2) with 9223372036854775808.
  rewrite Z.shiftr_div_pow2 by lia. change (2^31) with 2147483648 in *.
  destruct (Z.ltb_spec t 0); Z.div_mod_to_equations; lia.
Qed.

 
Lemma ld_loSU : forall x, DslState.ser_u32 (bv_swrap 32 (x mod 18446744073709551616 + 0)) = DslState.ser_u32 x.
Proof.
  intros x. rewrite Z.add_0_r, ser_u32_swrap. apply ser_u32_mod. change 18446744073709551616 with (2^64).
  apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

 
Lemma ld_hiSU : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32) = DslState.ser_u32 (x / 2^32).
Proof.
  intros x Hx. apply ser_u32_mod. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (Z.div 18446744073709551616 2) with 9223372036854775808.
  rewrite Z.shiftr_div_pow2 by lia. change (2^32) with 4294967296. change (2^64) with 18446744073709551616 in Hx.
  Z.div_mod_to_equations. nia.
Qed.

 
Lemma i64_wordsSU : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 t))) ++ DslState.ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 t))) 31)
  = DslState.ser_i64 t.
Proof. intros t Ht. rewrite lw_loSU, (lw_hiSU t Ht), (ser_i64_splitSU t Ht). reflexivity. Qed.

Lemma u64_wordsSU : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (bv_swrap 32 (x mod 18446744073709551616 + 0)) ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32)
  = DslState.ser_u64 x.
Proof. intros x Hx. rewrite ld_loSU, (ld_hiSU x Hx), ser_u64_splitSU. reflexivity. Qed.

 
 
 
Lemma rw_cells_C1_bytesSU : forall m X (cs1 cs2 : list cell) (b : bv 8),
  rw_cells psegsUS m X (cs1 ++ C1 b :: cs2) -> bytes_at psegsUS m (X + Z.of_nat (cells_size cs1)) [b].
Proof.
  intros m X cs1 cs2 b H. pose proof (proj2 (proj1 (rw_cells_app psegsUS m X cs1 (C1 b :: cs2)) H)) as H2.
  pose proof (proj1 (proj1 (rw_cells_app psegsUS m _ [C1 b] cs2) H2)) as H3.
  exact (rw_cells_bytes_at psegsUS m _ [C1 b] H3).
Qed.

 
 
 
 
Ltac xkdSU mo mn MU WM :=
  repeat match goal with
  | H : mem_inv psegsUS mo |- _ => clear H
  | H : scells mo _ _ |- _ => clear H
  | H : rw_cells psegsUS mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
  | H : stk psegsUS mo ?l ?hh |- _ =>
      first [ let T := fresh "STx" in
              assert (T : stk psegsUS mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  | H : rw_cells psegsUS mo ?X ?cs |- _ =>
      first [ let T := fresh "RC" in
              assert (T : rw_cells psegsUS mn X cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  end.

Ltac sc_exactdSU := match goal with H : rw_cells psegsUS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => exact H end.

 
Ltac maccdSU MU WM :=
  match type of MU with munch _ ?mo ?mn =>
  match goal with
  | MUA : munch [(?a, ?b); (?c, ?d)] ?m0 mo, WMA : wmono psegsUS ?m0 mo |- _ =>
      let T1 := fresh "MUA" in let T2 := fresh "WMA" in
      assert (T1 : munch [(a, b); (c, d)] m0 mn)
        by (eapply munch_trans; [exact MUA| eapply munch_weaken; [| exact MU]]; unfold sub_fp; cbn [outside];
            intros ? HX; decompose [and] HX; repeat split; try exact I; lia);
      assert (T2 : wmono psegsUS m0 mn) by (eapply wmono_trans; [exact WMA| exact WM]);
      clear MUA WMA MU WM
  end end.

 
Ltac u32dSU SP off :=
  eapply evt_cut;
  [ eapply (dsl_ser_u32_spec SP);
      [assumption| eassumption| lia| assumption| first [vm_compute; reflexivity| reflexivity]| assumption| assumption| assumption
      | first [right; lia| left; lia]| sc_exactdSU] |];
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
  intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
  unfold scells in SCn;
  rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + off))) by (cbn; lia);
  match type of MUn with munch _ ?mo _ => xkdSU mo mN MUn WMn end;
  maccdSU MUn WMn.

 
Ltac w32dSU := match goal with H : rw_cells psegsUS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                 first [rewrite lw_loSU in H| rewrite ld_loSU in H| rewrite Z.add_0_r, ser_u32_swrap in H] end.
Ltac i64fdSU t := match goal with H : rw_cells psegsUS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                    rewrite <- app_assoc in H; rewrite (i64_wordsSU t) in H by lia end.
Ltac u64fdSU x := match goal with H : rw_cells psegsUS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                    rewrite <- app_assoc in H; rewrite (u64_wordsSU x) in H by lia end.
 
Ltac m32dSU :=
  apply ser_u32_mod;
  unfold sx32, bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus;
  rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
  change (2 ^ Z.of_N 64) with 18446744073709551616; change (2 ^ Z.of_N 32) with 4294967296;
  change (Z.div 18446744073709551616 2) with 9223372036854775808; change (Z.div 4294967296 2) with 2147483648;
  change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2^16) with 65536; change (2^31) with 2147483648; change (2^32) with 4294967296; change (2^64) with 18446744073709551616;
  Z.div_mod_to_equations; lia.
Ltac schdSU H := match goal with X : rw_cells psegsUS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rename X into H end.
 
Ltac i64dSU t := let H := fresh "SCx" in schdSU H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 t) in H
      by (rewrite (ser_i64_splitSU t) by lia; destruct (Z.ltb_spec t 0); f_equal; m32dSU) end.
 
Ltac u64dSU x := let H := fresh "SCx" in schdSU H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_u64 x) in H
      by (rewrite ser_u64_splitSU; f_equal; m32dSU) end.
 
Ltac u32gdSU x := let H := fresh "SCx" in schdSU H;
  match type of H with context [?p ++ DslState.ser_u32 ?a] =>
    replace (DslState.ser_u32 a) with (DslState.ser_u32 x) in H by m32dSU end.

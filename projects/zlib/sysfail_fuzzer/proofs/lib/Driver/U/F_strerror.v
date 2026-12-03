(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import StrErrorStmtSU.
Import ListNotations.
Open Scope Z_scope.

 
Definition idx_v (i : Z) : Z :=
  match image_bytes psegsUS (i * 2 + AddrUS.d_errmsgidx) 2 with
  | Some (b0 :: b1 :: _) => bv_unsigned b0 + 256 * bv_unsigned b1
  | _ => 0
  end.

 
Definition msg_b (k : nat) : list byte :=
  map (Z_to_bv 8) (StrError.bytes_of_string (nth k StrError.errmsg_strings String.EmptyString) ++ [0]).

 
Lemma tab_ok : forallb (fun k =>
    (0 <=? idx_v (Z.of_nat k)) && (idx_v (Z.of_nat k) + Z.of_nat (length (msg_b k)) <=? AddrUS.dz_errmsgstr)
    && ro_bytes_b psegsUS (Z.of_nat k * 2 + AddrUS.d_errmsgidx) (le2 (Z_to_bv 64 (idx_v (Z.of_nat k))))
    && ro_bytes_b psegsUS (AddrUS.d_errmsgstr + idx_v (Z.of_nat k)) (msg_b k)) (seq 0 132) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tab_at : forall i, 0 <= i < 132 ->
  0 <= idx_v i /\ idx_v i + Z.of_nat (length (msg_b (Z.to_nat i))) <= AddrUS.dz_errmsgstr /\
  ro_bytes_b psegsUS (i * 2 + AddrUS.d_errmsgidx) (le2 (Z_to_bv 64 (idx_v i))) = true /\
  ro_bytes_b psegsUS (AddrUS.d_errmsgstr + idx_v i) (msg_b (Z.to_nat i)) = true.
Proof.
  intros i Hi. pose proof tab_ok as T. rewrite forallb_forall in T.
  specialize (T (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in T by lia.
  apply andb_prop in T as [T T4]. apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2].
  apply Z.leb_le in T1. apply Z.leb_le in T2. auto.
Qed.

 
Lemma idx_cell : forall m i, mem_inv psegsUS m -> 0 <= i < 132 ->
  exists h, bv_unsigned h = idx_v i /\ ro_cells psegsUS m (i * 2 + AddrUS.d_errmsgidx) [C2 h].
Proof.
  intros m i MI Hi. destruct (tab_at i Hi) as (H0 & HB & HI & _).
  exists (Z_to_bv 64 (idx_v i)). split.
  - rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). lia.
  - pose proof (ro_cells_image psegsUS m _ _ MI HI) as RC.
    assert (RC' : ro_cells psegsUS m (i * 2 + AddrUS.d_errmsgidx) [CB (length (le2 (Z_to_bv 64 (idx_v i))))
                                                             (le2 (Z_to_bv 64 (idx_v i)))])
      by (apply RC; rewrite ?length_le2; lia).
    unfold ro_cells, cells_at in *. destruct RC' as [_ Hb]. split; [split; exact I | exact Hb].
Qed.

 
Lemma idx_code : forall e, - 2 ^ 31 <= e < 2 ^ 31 ->
  Z.land (Z.land (0 - Z.b2z (Z.land e 18446744073709551615 <? 132)) 18446744073709551615) (Z.land e 18446744073709551615)
  = StrError.strerror_idx e.
Proof.
  intros e He. unfold StrError.strerror_idx, StrError.ERRMSG_N.
  destruct (Z_lt_le_dec e 0) as [N | P].
  - assert (EL : Z.land e 18446744073709551615 = e + 2 ^ 64).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      rewrite <- (Z.mod_add e 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia. }
    rewrite EL.
    replace (e + 2 ^ 64 <? 132) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (0 <=? e) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - assert (EL : Z.land e 18446744073709551615 = e).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
    rewrite EL.
    replace (0 <=? e) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
    destruct (Z.ltb_spec e 132).
    + change (Z.land (0 - Z.b2z true) 18446744073709551615) with 18446744073709551615.
      rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      apply Z.mod_small. lia.
    + change (Z.land (0 - Z.b2z false) 18446744073709551615) with 0. apply Z.land_0_l.
Qed.

Lemma strerror_idx_range : forall e, 0 <= StrError.strerror_idx e < 132.
Proof.
  intros e. unfold StrError.strerror_idx, StrError.ERRMSG_N. destruct ((0 <=? e) && (e <? 132)) eqn:E; [|lia].
  apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Theorem strerrorSU_spec : strerrorSU_stmt.
Proof.
  unfold strerrorSU_stmt. intros until c. intros -> HE HTP RL RC MI.
  replace (bv_unsigned tp - 48) with (bv_unsigned tp + -48) in RL by lia.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  rewrite (idx_code e HE). pose proof (strerror_idx_range e) as IR.
  rewrite (Z.shiftl_mul_pow2 _ 1) by lia. change (2 ^ 1) with 2.
  rewrite (Z.add_comm AddrUS.d_errmsgidx).
  destruct (idx_cell m _ MI IR) as (h & EH & IC).
  remember (StrError.strerror_idx e) as i eqn:EI.
  lstep.                                     
  lstep. lstep. lstep. lstep.                
  lstep. lstep. lstep.                       
  apply evt_done. unfold strerrorSU_post. do 3 eexists. split; [reflexivity |].
  destruct (tab_at i IR) as (I0 & IB & _ & IS).
  assert (HZ : bv_unsigned (zx16 h) = idx_v i).
  { unfold zx16. rewrite Z_to_bv_unsigned, bv_wrap_small.
    - rewrite EH. apply Z.mod_small. lia.
    - change (bv_modulus 64) with (2 ^ 64). pose proof (Z.mod_pos_bound (bv_unsigned h) (2 ^ 16)). lia. }
  assert (EA : bv_unsigned (Z_to_bv 64 (AddrUS.d_errmsgstr + bv_unsigned (zx16 h))) = AddrUS.d_errmsgstr + idx_v i).
  { rewrite Z_to_bv_unsigned, bv_wrap_small, HZ; [reflexivity |]. rewrite HZ.
    change (bv_modulus 64) with (2 ^ 64). lia. }
  rewrite EA.
  assert (MB : msg_b (Z.to_nat i) = map (Z_to_bv 8) (StrError.strerror_m e ++ [0%Z]))
    by (unfold msg_b, StrError.strerror_m; rewrite <- EI; reflexivity).
  assert (LM : length (msg_b (Z.to_nat i)) = (length (StrError.strerror_m e) + 1)%nat)
    by (rewrite MB, length_map, length_app; reflexivity).
  split; [lia | split; [rewrite LM in IB; lia |]].
  pose proof (ro_cells_image psegsUS m _ _ MI IS) as RS.
  assert (RS' : ro_cells psegsUS m (AddrUS.d_errmsgstr + idx_v i)
                  [CB (length (msg_b (Z.to_nat i))) (msg_b (Z.to_nat i))]) by (apply RS; lia).
  unfold ro_cells, cells_at in RS'. destruct RS' as [_ Hb]. cbn [cells_bytes cbytes] in Hb.
  rewrite app_nil_r, MB in Hb. exact Hb.
Qed.

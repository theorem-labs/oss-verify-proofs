(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
Import ListNotations.
Open Scope Z_scope.

 
Definition idx_v (i : Z) : Z :=
  match image_bytes psegsAUS (i * 2 + AddrAUS.d_errmsgidx) 2 with
  | Some (b0 :: b1 :: _) => bv_unsigned b0 + 256 * bv_unsigned b1
  | _ => 0
  end.

 
Definition msg_b (k : nat) : list byte :=
  map (Z_to_bv 8) (StrError.bytes_of_string (nth k StrError.errmsg_strings String.EmptyString) ++ [0]).

 
Lemma tab_ok : forallb (fun k =>
    (0 <=? idx_v (Z.of_nat k)) && (idx_v (Z.of_nat k) + Z.of_nat (length (msg_b k)) <=? AddrAUS.dz_errmsgstr)
    && ro_bytes_b psegsAUS (Z.of_nat k * 2 + AddrAUS.d_errmsgidx) (le2 (Z_to_bv 64 (idx_v (Z.of_nat k))))
    && ro_bytes_b psegsAUS (AddrAUS.d_errmsgstr + idx_v (Z.of_nat k)) (msg_b k)) (seq 0 132) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tab_at : forall i, 0 <= i < 132 ->
  0 <= idx_v i /\ idx_v i + Z.of_nat (length (msg_b (Z.to_nat i))) <= AddrAUS.dz_errmsgstr /\
  ro_bytes_b psegsAUS (i * 2 + AddrAUS.d_errmsgidx) (le2 (Z_to_bv 64 (idx_v i))) = true /\
  ro_bytes_b psegsAUS (AddrAUS.d_errmsgstr + idx_v i) (msg_b (Z.to_nat i)) = true.
Proof.
  intros i Hi. pose proof tab_ok as T. rewrite forallb_forall in T.
  specialize (T (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in T by lia.
  apply andb_prop in T as [T T4]. apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2].
  apply Z.leb_le in T1. apply Z.leb_le in T2. auto.
Qed.

 
Lemma idx_cell : forall m i, mem_inv psegsAUS m -> 0 <= i < 132 ->
  exists h, bv_unsigned h = idx_v i /\ ro_cells psegsAUS m (i * 2 + AddrAUS.d_errmsgidx) [C2 h].
Proof.
  intros m i MI Hi. destruct (tab_at i Hi) as (H0 & HB & HI & _).
  exists (Z_to_bv 64 (idx_v i)). split.
  - rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). lia.
  - pose proof (ro_cells_image psegsAUS m _ _ MI HI) as RC.
    assert (RC' : ro_cells psegsAUS m (i * 2 + AddrAUS.d_errmsgidx) [CB (length (le2 (Z_to_bv 64 (idx_v i))))
                                                             (le2 (Z_to_bv 64 (idx_v i)))])
      by (apply RC; rewrite ?length_le2; lia).
    unfold ro_cells, cells_at in *. destruct RC' as [_ Hb]. split; [split; exact I | exact Hb].
Qed.

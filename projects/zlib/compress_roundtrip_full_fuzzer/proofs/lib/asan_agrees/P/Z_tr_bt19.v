                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_tr_bt_iface asan_agrees.P.Z_tr_kit asan_agrees.P.Z_tr_rod asan_agrees.P.Z_tr_emit asan_agrees.P.Z_tr_scan1 asan_agrees.P.Z_tr_cb3
     asan_agrees.P.Z_tr_bt1 asan_agrees.P.Z_tr_bt2 asan_agrees.P.Z_tr_bt3 asan_agrees.P.Z_tr_bt6 asan_agrees.P.Z_tr_bt7 asan_agrees.P.Z_tr_bt10 asan_agrees.P.Z_tr_bt11 asan_agrees.P.Z_tr_bt13 asan_agrees.P.Z_tr_bt16 asan_agrees.P.Z_tr_bt17 asan_agrees.P.Z_tr_bt18.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel GenCodesModel RefBuildTree1.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Z_tr_bt19p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Notation WBT L T N dsc lo sp := [(lo%Z, bv_unsigned sp); (T%Z, (T + 4 * N)%Z); ((dsc + 8)%Z, (dsc + 12)%Z); (dl_As L + 2976, dl_As L + 5968)] (only parsing).



Ltac bt_tree_lens LENS t :=
  lazymatch t with
  | TL => constr:(conj (ln_ltf _ LENS) (ln_ltd _ LENS))
  | TD => constr:(conj (ln_dtf _ LENS) (ln_dtd _ LENS))
  | TB => constr:(conj (ln_btf _ LENS) (ln_btd _ LENS))
  end.

Lemma dsB_cells_split : forall L s h1 h2 h3,
  dsB_cells L s h1 h2 h3
  = [C8 (wz (dl_As L + 212)); C4 (wz (ds_l_max_code s)); CB 4 h1; C8 (wz Z_SL_DESC)]
    ++ [C8 (wz (dl_As L + 2504)); C4 (wz (ds_d_max_code s)); CB 4 h2; C8 (wz Z_SD_DESC)]
    ++ [C8 (wz (dl_As L + 2748)); C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 (wz Z_SBL_DESC)].
Proof. intros. reflexivity. Qed.


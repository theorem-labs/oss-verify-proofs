(* reloc-zl14g5 679a57d0c0ab729a4b3bfbbe2c3386df *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_bt1 Z_tr_bt3 Z_tr_bt4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 RefBuildTree4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition l4R (L : dlay) (T HL node dsc mc : Z) (ra sp gp tp t1 t2 a6 a7 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp (wz HL) t1 t2 (wz (dl_As L + 2976)) (wz (dl_As L)) (wz node) (wz dsc) (wz 3) (wz (dl_As L + 5308)) (wz 2) (wz 1) a6 a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) s5 (wz (dl_As L + 3008)) s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma pqdownheap_heap : forall s t FC DL HP HL HM DP BC OL SL MC HP' k',
  pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP 1) 1 2 = (bt_upd s t FC DL HP' HL HM DP BC OL SL MC, k') ->
  ds_heap (pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t 1) = arr_set HP' k' (arr_get HP 1).
Proof.
  intros until k'. intros E. rewrite pqdownheap_flat. change (1 * 2) with 2. rewrite E. cbn [fst snd]. rewrite bt_heap_set, bt_heap. reflexivity.
Qed.

Ltac name_mem1 id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Notation W4 L := [(dl_As L + 3008, dl_As L + 5308)] (only parsing).



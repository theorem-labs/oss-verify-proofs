(* reloc-zl14g5 fe1b1a0d4835e906f51931872c57389e *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_tr_kit asan_agrees.P.Z_tr_rod asan_agrees.P.Z_tr_emit asan_agrees.P.Z_tr_cb3 asan_agrees.P.Z_tr_st4 asan_agrees.P.Z_tr_fb1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel TreesTab.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition blR (L : dlay) (sp : word) (last bufp mb r BV : Z) (s : deflate_state) (w : word)
    (ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  tfR L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz (dl_As L + 2750)) w (wz (ds_l_max_code s)) (wz 14) (wz (Z_BL_ORDER + r)) (wz (Z_BL_ORDER + (mb + 1)))
      (wz 16) (wz BV) s7 s8 s9 s10 s11 t3 t4 t5 t6.




Lemma bl_calls_S : forall s r k, bl_calls s r (S k) = (arr_get (ds_bl_tree_dl s) (arr_get bl_order_a r), 3) :: bl_calls s (r + 1) k.
Proof. reflexivity. Qed.



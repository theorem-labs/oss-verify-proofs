(* reloc-zl14g5 fcc9b90767ccc18dd993e363ce33f6e6 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_fb14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface plain_halts.P.Z_slow_model plain_halts.P.Z_slow_frame asan_agrees.P.Z_slow_kit
  asan_agrees.P.Z_slow_fbA asan_agrees.P.Z_slow_fbB asan_agrees.P.Z_slow_fbC asan_agrees.P.Z_slow_fill asan_agrees.P.Z_slow_hash asan_agrees.P.Z_slow_dist2 asan_agrees.P.Z_slow_dist asan_agrees.P.Z_slow_lit asan_agrees.P.Z_slow_litT asan_agrees.P.Z_slow_misc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow5 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.P.Z_slow asan_agrees.P.Z_adler32 asan_agrees.P.Zg_adler32_iface asan_agrees.P.Zg_defl_iface plain_halts.P.Zg_slow_frame plain_halts.P.Zg_slow_frameW asan_agrees.P.Zg_slow_fill asan_agrees.P.Zg_slow_fbD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section SLOWG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUTg : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.







End SLOWG.


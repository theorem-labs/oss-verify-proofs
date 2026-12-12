(* reloc-zl14g5 6cf2a166350f7eefd9d38989be95fda1 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit plain_halts.P.Z_defl_model asan_agrees.P.Z_defl_kit
  asan_agrees.P.Z_defl_path asan_agrees.P.Z_defl_entry asan_agrees.P.Z_defl_arms asan_agrees.P.Z_defl_pend asan_agrees.P.Z_defl_hdr asan_agrees.P.Z_defl_blocks asan_agrees.P.Z_defl_fin
  asan_agrees.P.Z_adler32 asan_agrees.P.Zg_adler32_iface asan_agrees.P.Zg_defl_iface asan_agrees.P.Zg_defl_iface2 asan_agrees.P.Zg_defl_path asan_agrees.P.Zg_defl_path2 asan_agrees.P.Zg_defl_entry asan_agrees.P.Zg_defl_pend asan_agrees.P.Zg_defl_hdr asan_agrees.P.Zg_defl_blocks asan_agrees.P.Zg_defl_blocks2 asan_agrees.P.Zg_defl_fin asan_agrees.P.Zg_defl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ASMG2.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.

Variables (R : deflate_state * Z) (Q : machine_state -> Prop).
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room_of_oleg2 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X [OL _]. apply box. lia. Qed.







End ASMG2.

Section DEFLG2.

End DEFLG2.

(* reloc-zl14g5 366063d71c97b35146fef062837413b7 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_defl_iface asan_agrees.P.Z_trees_iface asan_agrees.P.Z_adler32 plain_halts.P.Z_defl_model asan_agrees.P.Z_defl_path asan_agrees.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Export Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees FillWinModel SendModel RefDeflSlow6 RefDeflStored7 RefDeflSafeS AdlerModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition Z_DEFLATE_STORED : Z := 0x1a7e4.
Definition Z_TR_STORED_BLOCK : Z := 0x1d6cc.

Definition Z_STORED_STACK : Z := 160 + 80.
Definition Z_FILLWIN_STACKG : Z := 112 + 80.





Definition tsb_buf_ptr (L : dlay) (buf : option Z) : Z := match buf with Some off => dl_Aw L + off | None => 0 end.





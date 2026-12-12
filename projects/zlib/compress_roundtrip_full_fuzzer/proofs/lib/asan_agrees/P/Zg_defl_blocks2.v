(* reloc-zl14g5 61f3ebb207df8c8cbfb3d8984bba03cf *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.InitMem plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface plain_halts.P.Z_slow_model asan_agrees.P.Z_slow_kit plain_halts.P.Z_defl_model asan_agrees.P.Z_defl_kit
     asan_agrees.P.Z_flushpend asan_agrees.P.Z_defl_arms asan_agrees.P.Z_adler32 asan_agrees.P.Zg_adler32_iface asan_agrees.P.Zg_defl_iface asan_agrees.P.Zg_defl_iface2 asan_agrees.P.Z_defl_path asan_agrees.P.Zg_defl_path asan_agrees.P.Zg_defl_path2 asan_agrees.P.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).



Section BLOCKSG2.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).

End BLOCKSG2.

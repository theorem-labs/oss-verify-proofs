(* reloc-zl14g5 29b8d9cdf00c8bc50b45b9f5bb893393 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.InitMem plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_defl_iface plain_halts.P.Z_slow_model asan_agrees.P.Z_slow_kit asan_agrees.P.Z_tr_kit asan_agrees.P.Z_adler32 asan_agrees.P.Z_fw_model asan_agrees.P.Z_fw_kit asan_agrees.P.Z_fw_high
     asan_agrees.P.Zg_adler32_iface asan_agrees.P.Zg_defl_iface plain_halts.P.Zg_sto_model asan_agrees.P.Zg_sto_ole asan_agrees.P.Zg_sto_rdo asan_agrees.P.Zg_fw_model asan_agrees.P.Zg_fw_insert asan_agrees.P.Zg_fw_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel AdlerModel RefDeflStored1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW Require Crc32Iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Section READ.
Variables (L : dlay) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis LOG : lo <= bv_unsigned (r_sp r) - Z_FILLWIN_STACKG.

End READ.

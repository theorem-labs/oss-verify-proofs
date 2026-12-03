(* reloc-zl14g5 a6cfd921ecd20b12af19e72f7edf1af8 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_tr_kit Z_adler32
     Zg_adler32_iface Zg_defl_iface Zg_sto_model Zg_sto_ole Zg_sto_kit Zg_sto_rdo Zg_sto_used Zg_sto_fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel ZChkAdl AdlerModel
     RefDeflStored1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW Require Crc32Iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_FINAL : Z := 0x1ae28.
Definition Z_STO_HW2 : Z := 0x1ae24.


Section READ2.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).



Variables (Q : machine_state -> Prop) (X3 : deflate_state) (have : Z).
Let n := fmin have (cs_avail_in (ds_strm X3)).
Hypothesis HV3 : so_inv X3.
Hypothesis TIE : din_tie inp X3.
Hypothesis WS : ds_w_size X3 = 32768.
Hypothesis RAI : cs_avail_in (ds_strm X3) < 2^31.
Hypothesis RHV : 0 <= have /\ ds_strstart X3 + have <= 65536.

End READ2.

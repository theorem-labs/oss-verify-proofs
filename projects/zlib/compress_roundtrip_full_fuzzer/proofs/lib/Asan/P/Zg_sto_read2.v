(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 a6cfd921ecd20b12af19e72f7edf1af8 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_tr_kit Core.P.Z_adler32 Core.P.Zg_adler32_iface Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model
  Asan.P.Zg_sto_ole Asan.P.Zg_sto_kit Asan.P.Zg_sto_rdo Asan.P.Zg_sto_used Asan.P.Zg_sto_fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.ZChkAdl ubsan_halts.Z.AdlerModel
  ubsan_halts.Z.RefDeflStored1 ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflStored9
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.GzW.Crc32Iface.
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

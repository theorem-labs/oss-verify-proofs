(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 1068ca4223ad809c2217b1d49463ab1d *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)
(* 1.4 (                       , over     's runC head / emit / copy / rdo): the head has a second break exit (KB2 at
          , the flush test), so the loop carries a second break continuation; the copy reaches read_buf from two pcs
   (KRDO at         and        ), so the latch fact is proved once (KLT) and used by sto_rdo and sto_rdo2. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_tr_kit Core.P.Z_adler32 Core.P.Zg_adler32_iface Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model
  Asan.P.Zg_sto_ole Asan.P.Zg_sto_kit Asan.P.Zg_sto_head Asan.P.Zg_sto_emit Asan.P.Zg_sto_copy Asan.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.ZChkAdl ubsan_halts.Z.AdlerModel
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8
  ubsan_halts.Z.RefDeflSafeS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_EXIT1 : Z := 0x1ab58.

Section LOOP.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis TIEB : Forall (fun b => 0 <= b < 256) inp.

Record TS (X : deflate_state) : Prop := mkTS {
  ts_ti : st_entry X;
  ts_ws : ds_w_size X = 32768;
  ts_lbs : ds_lit_bufsize X = 16384;
  ts_inp : cs_input (ds_strm X) = arr_of_list inp;
  ts_ai : cs_avail_in (ds_strm X) < 2^31;
  ts_ao : cs_avail_out (ds_strm X) < 2^31 }.


End LOOP.

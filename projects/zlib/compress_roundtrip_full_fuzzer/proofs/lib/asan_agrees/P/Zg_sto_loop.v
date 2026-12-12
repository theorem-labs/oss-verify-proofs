(* reloc-zl14g5 1068ca4223ad809c2217b1d49463ab1d *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)
(* 1.4 (                       , over     's runC head / emit / copy / rdo): the head has a second break exit (KB2 at
          , the flush test), so the loop carries a second break continuation; the copy reaches read_buf from two pcs
   (KRDO at         and        ), so the latch fact is proved once (KLT) and used by sto_rdo and sto_rdo2. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.InitMem plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit asan_agrees.P.Z_tr_kit asan_agrees.P.Z_adler32
     asan_agrees.P.Zg_adler32_iface asan_agrees.P.Zg_defl_iface plain_halts.P.Zg_sto_model asan_agrees.P.Zg_sto_ole asan_agrees.P.Zg_sto_kit asan_agrees.P.Zg_sto_head asan_agrees.P.Zg_sto_emit asan_agrees.P.Zg_sto_copy asan_agrees.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel ZChkAdl AdlerModel
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS.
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

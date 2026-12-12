(* reloc-zl14g5 5bdf739ca62df04b94171017a67e4868 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.InitMem plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit asan_agrees.P.Z_tr_kit
     asan_agrees.P.Zg_defl_iface plain_halts.P.Zg_sto_model asan_agrees.P.Zg_sto_kit asan_agrees.P.Zg_sto_head asan_agrees.P.Zg_sto_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_RDO : Z := 0x1aaec.
Definition Z_STO_RDO2 : Z := 0x1aa80.


Section COPY.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).


Variables (Q : machine_state -> Prop) (X X4 : deflate_state).
Let left := ds_strstart X - ds_block_start X.
Let len := sb_len X.
Let n1 := lc_len left len.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis RLEN : 0 <= sb_len X <= 65535.
Hypothesis E4bs : ds_block_start X4 = ds_block_start X.
Hypothesis E4str : ds_strstart X4 = ds_strstart X.
Hypothesis RAO4 : 0 <= cs_avail_out (ds_strm X4) < 2^31.
Hypothesis RN1 : left <> 0 -> n1 <= cs_avail_out (ds_strm X4).
Hypothesis RM5 : Box (length (cs_out_rev (ds_strm (fst (st_copy X4 left len)))) <= length rest0)%nat.

End COPY.

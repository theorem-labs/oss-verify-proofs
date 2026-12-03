(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).



Definition hdr_cellsO (m : mem) (s : Z) (g : gz_header) (ex nm cm : Z) : Prop :=
  rw_cells psegsUS m (s + AddrUS.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__xflags) [C4 (Z_to_bv 64 (gzh_xflags g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__extra_max) [C4 (Z_to_bv 64 (gzh_extra_max g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__name_max) [C4 (Z_to_bv 64 (gzh_name_max g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__comm_max) [C4 (Z_to_bv 64 (gzh_comm_max g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
  /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__done) [C4 (Z_to_bv 64 (gzh_done g))].

 
Definition hdr_fitsO (g : gz_header) : Prop :=
  0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32 /\ 0 <= gzh_extra_max g < 2^32
  /\ 0 <= gzh_name_max g < 2^32 /\ 0 <= gzh_comm_max g < 2^32
  /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
  /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31.



Definition hbufO (m : mem) (pre : list block) (o : option (list Z)) (b : block) (p : Z) : Prop :=
  match o with
  | None => p = 0
  | Some l => In b pre /\ p = blk_addr b + 16 /\ 16 + Z.of_nat (length l) <= blk_size b
              /\ rw_cells psegsUS m p [CB (length l) (map (fun v => Z_to_bv 8 v) l)]
              /\ Forall (fun v => 0 <= v < 256) l /\ Z.of_nat (length l) < 2^16
  end.

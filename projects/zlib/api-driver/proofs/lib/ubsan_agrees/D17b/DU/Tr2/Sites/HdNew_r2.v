(*                              UBSan (DU) TWIN (        R3,    ,    ,    ) of                          (         , md5         ), module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.HdNew_r2. The text below is the plain twin's with only D17b.DP -> D17b.DU
   (vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}; D17b/DU RMalloc*, StdioFiles, RDriver_iface), AddrP -> AddrU, DPImg -> DUImg,
   the site imports LibRepPin_r2 / HdNew_r2 from their DU twins; the image-free plain-root theme LibRepDef_r2 is imported
   unchanged (as du/deflateReset_siteO_r2 does). The plain header that follows is the source record (its offsets are the
   plain pin's). Proof owner: the plain twin's owner (   ). *)
(*                              SHARED VOCABULARY FILE HdNew_r2 (        R3,    ,    ;     's word        (3); module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.HdNew_r2). The header-node vocabulary of 11-15 w2
   D17b/DP/Sp/A_hdnewO_stmt.v l.53-90 (hdr_cellsO, hdr_fitsO, hbufO), WORD FOR WORD (r2 AddrP's gz_header field offsets, the
   r2 image segments): the combined sites dsethdr_siteO_r2 (arm 8: hd_new + deflateSetHeader + the re-file) and its arm 18
   twin (hd_new + inflateGetHeader) state their header premises with it. DEFINITIONS ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the 80-byte gz_header struct at [s] as the arm's stores leave it (zlib.h's fields at AddrU's offsets): the record
    [g]'s scalar fields and the three buffer pointers [ex] / [nm] / [cm] (0 = Z_NULL) *)
Definition hdr_cellsO (m : mem) (s : Z) (g : gz_header) (ex nm cm : Z) : Prop :=
  rw_cells psegs m (s + AddrU.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__xflags) [C4 (Z_to_bv 64 (gzh_xflags g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__extra_max) [C4 (Z_to_bv 64 (gzh_extra_max g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__name_max) [C4 (Z_to_bv 64 (gzh_name_max g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__comm_max) [C4 (Z_to_bv 64 (gzh_comm_max g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
  /\ rw_cells psegs m (s + AddrU.o_gz_header__done) [C4 (Z_to_bv 64 (gzh_done g))].

(** the record's scalar fields fit their cells (word for word the range conjuncts of Orig/DP/ZtRepP.gzh_cells) *)
Definition hdr_fitsO (g : gz_header) : Prop :=
  0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32 /\ 0 <= gzh_extra_max g < 2^32
  /\ 0 <= gzh_name_max g < 2^32 /\ 0 <= gzh_comm_max g < 2^32
  /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
  /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31.

(** one optional buffer of the record: no buffer, a null pointer; a buffer [l], the payload of a block [b] of the new
    blocks [pre], holding exactly [l] (bytes; shorter than 2^16) at [p] = the block's payload address *)
Definition hbufO (m : mem) (pre : list block) (o : option (list Z)) (b : block) (p : Z) : Prop :=
  match o with
  | None => p = 0
  | Some l => In b pre /\ p = blk_addr b + 16 /\ 16 + Z.of_nat (length l) <= blk_size b
              /\ rw_cells psegs m p [CB (length l) (map (fun v => Z_to_bv 8 v) l)]
              /\ Forall (fun v => 0 <= v < 256) l /\ Z.of_nat (length l) < 2^16
  end.

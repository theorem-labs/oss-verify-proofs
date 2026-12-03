(*                              SITE THEME FILE LibRepRih_r2 (        R3, R7,    ,    ,    ): dsl.c's ihdr record as the FREE
   library representation [librep] (Tr2/ArmStmtP's binder) shows it: what the INLINED report_ihdr (r2 arm 20 at
   target_run+0x2250 .. +0x2308; dsl.c fa6ddf48 l.712-721) reads. 11-15 took it from the concrete LibRepP.librepP; it is not a
   field of Tr2/ArmStmtP.arm_machP. Stated generically over librep;        proves it at librepP.
   11-15 sources (w2 D17b/DP/Sp/P_infpushO.v, the 15 Nov package's text):
   - rih_buf_r2 / rih_cells_r2 : l.657-683 (rih_buf, rih_cells), restated with suffix _r2 word for word (that file is not built
     for r2);
   - LR_RIH : l.900-959 rih_cells_of_trep (TREP_IHDR_CELLS), used by the arm at LibRepP.lux_trep with the table invariant's
     ihdr-view fact (LibRepP.lux_ztinv, ZtInvU.ztinv) and the arena block ranges (RHEAP): here from librep and RHEAP directly.
   Module: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepRih_r2 (   ).
   Use as a Section Hypothesis  LR_RIH : LR_RIH_stmt librep. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section RihCells.
Context {rc : runConstT}.
(** a buffer the driver sees, at its saved pointer [p] with its saved cap: in the heap (below ATOP, off the image)
    (P_infpushO.v l.657 rih_buf) *)
Definition rih_buf_r2 (m : mem) (o : option (list Z)) (p cap : Z) : Prop :=
  match o with
  | None => p = 0
  | Some l => 0 < p /\ bytes_at psegs m p (to_bytes l) /\ Forall (fun v => 0 <= v < 256) l /\ cap = zlength l /\ zlength l < 2^16
              /\ p + zlength l <= ATOP /\ (p + zlength l <= AddrP.img_lo \/ AddrP.img_hi <= p)
  end.

(** dsl.c's ihdr record (h, extra, name, comment, the three caps) and what it points to (P_infpushO.v l.665 rih_cells) *)
Definition rih_cells_r2 (m : mem) (t : zt) : Prop :=
  exists (h e n c emax nmax cmax : Z) (pad : list byte),
    rw_cells psegs m (PDSL_STATICS + 40)
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad]
    /\ (if zt_ihdr t =? 0 then h = 0
        else let g := hd_lookup (zt_heads t) (zt_ihdr t) in
             let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
             0 < h /\ h mod 8 = 0 /\ h + 80 <= ATOP /\ (h + 80 <= AddrP.img_lo \/ AddrP.img_hi <= h)
             /\ rw_cells psegs m h [C4 (Z_to_bv 64 (gzh_text g))] /\ rw_cells psegs m (h + 8) [C8 (Z_to_bv 64 (gzh_time g))]
             /\ rw_cells psegs m (h + 16) [C4 (Z_to_bv 64 (gzh_xflags g))] /\ rw_cells psegs m (h + 20) [C4 (Z_to_bv 64 (gzh_os g))]
             /\ rw_cells psegs m (h + 32) [C4 (Z_to_bv 64 (gzh_extra_len g))]
             /\ rw_cells psegs m (h + 68) [C4 (Z_to_bv 64 (gzh_hcrc g))] /\ rw_cells psegs m (h + 72) [C4 (Z_to_bv 64 (gzh_done g))]
             /\ -2^31 <= gzh_text g < 2^31 /\ 0 <= gzh_time g < 2^64 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
             /\ 0 <= gzh_extra_len g < 2^32 /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31
             /\ rih_buf_r2 m (ib_extra b) e emax /\ rih_buf_r2 m (ib_name b) n nmax /\ rih_buf_r2 m (ib_comm b) c cmax).
End RihCells.

Section LibRepRih.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  (** the represented table shows its ihdr record and buffers in memory (rih_cells_of_trep at the table's representation,
      with the table invariant's view fact and the heap's block ranges) *)
  Definition LR_RIH_stmt : Prop :=
    forall (stH : PState) (LB : list block) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block),
      librep m d ps LA LBL -> RHEAP stH (LB ++ LA ++ LBL) m -> rih_cells_r2 m (d_t d).
End LibRepRih.

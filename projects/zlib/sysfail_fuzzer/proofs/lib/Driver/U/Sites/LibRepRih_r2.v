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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section RihCells.
Context {rc : runConstT}.


Definition rih_buf_r2 (m : mem) (o : option (list Z)) (p cap : Z) : Prop :=
  match o with
  | None => p = 0
  | Some l => 0 < p /\ bytes_at psegsUS m p (to_bytes l) /\ Forall (fun v => 0 <= v < 256) l /\ cap = zlength l /\ zlength l < 2^16
              /\ p + zlength l <= ATOP /\ (p + zlength l <= AddrUS.img_lo \/ AddrUS.img_hi <= p)
  end.

 
Definition rih_cells_r2 (m : mem) (t : zt) : Prop :=
  exists (h e n c emax nmax cmax : Z) (pad : list byte),
    rw_cells psegsUS m (PDSL_STATICS + 40)
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad]
    /\ (if zt_ihdr t =? 0 then h = 0
        else let g := hd_lookup (zt_heads t) (zt_ihdr t) in
             let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
             0 < h /\ h mod 8 = 0 /\ h + 80 <= ATOP /\ (h + 80 <= AddrUS.img_lo \/ AddrUS.img_hi <= h)
             /\ rw_cells psegsUS m h [C4 (Z_to_bv 64 (gzh_text g))] /\ rw_cells psegsUS m (h + 8) [C8 (Z_to_bv 64 (gzh_time g))]
             /\ rw_cells psegsUS m (h + 16) [C4 (Z_to_bv 64 (gzh_xflags g))] /\ rw_cells psegsUS m (h + 20) [C4 (Z_to_bv 64 (gzh_os g))]
             /\ rw_cells psegsUS m (h + 32) [C4 (Z_to_bv 64 (gzh_extra_len g))]
             /\ rw_cells psegsUS m (h + 68) [C4 (Z_to_bv 64 (gzh_hcrc g))] /\ rw_cells psegsUS m (h + 72) [C4 (Z_to_bv 64 (gzh_done g))]
             /\ -2^31 <= gzh_text g < 2^31 /\ 0 <= gzh_time g < 2^64 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
             /\ 0 <= gzh_extra_len g < 2^32 /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31
             /\ rih_buf_r2 m (ib_extra b) e emax /\ rih_buf_r2 m (ib_name b) n nmax /\ rih_buf_r2 m (ib_comm b) c cmax).
End RihCells.

Section LibRepRih.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  

  Definition LR_RIH_stmt : Prop :=
    forall (stH : PState) (LB : list block) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block),
      librep m d ps LA LBL -> RHEAP stH (LB ++ LA ++ LBL) m -> rih_cells_r2 m (d_t d).
End LibRepRih.

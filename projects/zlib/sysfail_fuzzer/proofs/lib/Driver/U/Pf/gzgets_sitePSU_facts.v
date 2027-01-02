(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzGetsM GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.

 
Definition consume_rep_stmt : Prop :=
  forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (n : Z)
         (pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.blk_is L (gz_self g) p 248 ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> GzStateP.gzrest psegsUS drC irC m L p g pa ma ia oa ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    gz_mode g = GZ_READ -> GzStateP.gz_apart L g p ->
    0 < n <= gz_have g ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
    rw_cells psegsUS m' p
      (GzStateP.gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrep psegsUS drC irC m' L p (GzGetsM.gz_x_consume n g).

 
Definition out_bytes_stmt : Prop :=
  forall (m : mem) (L : N -> option block) (p : Z) (g : gzst) (pa ma ia oa : Z),
    GzStateP.gzrest psegsUS drC irC m L p g pa ma ia oa ->
    gz_mode g = GZ_READ -> 0 < gz_have g -> GzStateP.gz_bufs g = true ->
    GzReadM.gz_rhinv g -> gz_ranges g ->
    bytes_at psegsUS m (oa + gz_next g) (to_bytes (GzGetsM.gz_x_avail g))
    /\ Z.of_nat (length (GzGetsM.gz_x_avail g)) = gz_have g
    /\ Forall (fun b => 0 <= b < 256) (GzGetsM.gz_x_avail g).

 
Definition eol_find_stmt : Prop :=
  forall (l : list Z), Forall (fun b => 0 <= b < 256) l ->
    find_byte 10 (to_bytes l) = option_map Z.to_nat (GzGetsM.eol_index l 0).

 
Definition io_minv_stmt {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop) : Prop :=
  forall (F : actxSU) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (errv : word) (lo hi : Z),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL errv ->
    SU_SC_IO <= lo -> lo <= hi -> hi <= SU_SC_IO + 32769 ->
    Frame.munch [(lo, hi)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    MemInvSUcNL hp F d st m' c LA LBL errv.

 
Definition io_rep_stmt {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop) : Prop :=
  forall (F : actxSU) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (errv : word)
         (L : N -> option block) (p : Z) (g : gzst) (lo hi : Z),
    MemInvSUcNL hp F d st m c LA LBL errv ->
    GzStateP.gzrep psegsUS drC irC m L p g -> GzStateP.gz_in_heap L g ((ac_lb F ++ LA) ++ LBL) ->
    SU_SC_IO <= lo -> lo <= hi -> hi <= SU_SC_IO + 32769 ->
    Frame.munch [(lo, hi)] m m' -> Frame.wmono psegsUS m m' ->
    GzStateP.gzrep psegsUS drC irC m' L p g.

 
Definition state_minv_stmt {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop) : Prop :=
  forall (F : actxSU) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (errv : word) (k : block) (p : Z),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL errv ->
    In k LBL -> blk_addr k = p -> 248 <= blk_size k ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    MemInvSUcNL hp F d st m' c LA LBL errv.

 
Definition locale_keep_stmt {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop) : Prop :=
  forall (F : actxSU) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (errv : word) (lo hi : Z),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL errv ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    ((SU_SC_IO <= lo /\ hi <= SU_SC_IO + 32769)
     \/ (exists k, In k LBL /\ blk_addr k <= lo /\ hi <= blk_addr k + blk_size k)
     \/ (ac_lo F <= lo /\ hi <= ac_sp F - SU_DS_FRAME)) ->
    Frame.munch [(lo, hi)] m m' -> Frame.wmono psegsUS m m' ->
    GzLocaleP.LOCALE_OK psegsUS m' (Z_to_bv 64 RATP).

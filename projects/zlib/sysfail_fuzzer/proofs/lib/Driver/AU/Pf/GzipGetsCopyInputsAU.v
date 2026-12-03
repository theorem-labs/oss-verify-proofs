(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA StackA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRangeAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.

Module Native := GzRdOpsNrLeafPfAU.
Local Notation wz := (Z_to_bv 64).
Local Notation zero := (Z_to_bv 8 0).
Local Notation io := AddrAUS.d_sc_io.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).

Definition copy_pre_at (rng:ExecF.footprint) (dest cursor:Z) (n:nat) (bs junk:list byte)
    (m:word->option byte) (stack_pointer:Z) : Prop :=
  let len:=Z.of_nat n in
    bytes_at psegsAUS m cursor bs /\ length bs=n /\ rw_cells psegsAUS m dest [CB n junk] /\
    shz psegsAUS m cursor len /\ shz psegsAUS m dest len /\
    Callee6a.asan_win m cursor len /\ Callee6a.asan_win m dest len /\ RtCellsA.rt_cellsA m /\
    stk_shz0 psegsAUS m stack_pointer 4096 /\ MemRel.mapped m (stack_pointer-4096) 4096 /\
    ExecF.rng rng (stack_pointer-4096) 4096 /\ ExecF.rng rng cursor len /\ ExecF.rng rng dest len /\
    CalleeF6a.win_shad_rng rng cursor len /\ CalleeF6a.win_shad_rng rng dest len.

Definition ready_at {rc:runConstT} dst R top lo mx d lib p g len cursor bytes old :=
  let k:=count bytes in
  exists raw b, copy_pre_at R dst cursor (length bytes) (GzStateP.zbytes bytes) raw mx (top-144) /\
    0<k<len /\ gz_have g<2^31 /\ gz_ranges g /\ gz_blkA mx p /\ gz_fpA R p /\
    AddrAUS.img_hi<=p /\ p+248<=lo /\ HIGHMEM_LO<=lo /\ lo<=top-4240 /\ top<=2^47 /\
    Native.nrl_geoA 144 top lo /\ Native.nrl_fpA R 144 top /\ mem_inv psegsAUS mx /\ stk psegsAUS mx lo (top-144) /\
    rw_cells psegsAUS mx p [C4 (wz (gz_have g))] /\ rw_cells psegsAUS mx (p+8) [C8 (wz cursor)] /\
    rw_cells psegsAUS mx (p+16) [C8 (wz (gz_pos g))] /\ rw_cells psegsAUS mx (dst+k) [C1 b] /\ rng R (dst+k) 1 /\
    u8ro psegsAUS mx (shadow_of (dst+k)) [zero] /\ rng R (shadow_of (dst+k)) 1 /\
    handle mx d lib p g /\ rw_cells psegsAUS mx io [CB 32769 old] /\
    (forall final,munch [(dst,dst+k+1);(top-4240,top-144);(p,p+4);(p+8,p+24)] mx final ->
      GzipGetcRangeAU.kept mx final (lm d lib) p g).

Definition ready {rc:runConstT} := @ready_at rc io.

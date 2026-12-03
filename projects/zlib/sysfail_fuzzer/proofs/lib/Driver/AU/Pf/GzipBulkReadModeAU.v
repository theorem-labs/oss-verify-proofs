(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module F:=GzipBulkReadFrameAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation pc off:=(wz (AddrAUS.f_gz_read+off)).
Definition target how n sz:=
  if ((how=?0) || (n <? 2*sz))%bool then 344 else if how=?1 then 744 else 784.

Lemma select p n got remain how sz top lo R m ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<n<=32768 -> 0<=sz<=65536 -> (how=0 \/ how=1 \/ how=2) ->
  F.locals q p m -> gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+72) [C4 (wz how)] ->
  rw_cells image m (p+40) [C4 (wz sz)] -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  evtF image R (fun last=>exists b1 b2 b3,last=MS
    (F.registers ra (wz q) gp tp t0 t1 t2 p got remain (wz n) b1 b2 b3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
    fr (pc (target how n sz)) fc None m (seg_rom image) /\ (target how n sz<>344 -> b2=wz n))
    (MS (F.registers ra (wz q) gp tp t0 t1 t2 p got remain (wz n) a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
    fr (pc 684) fc None m (seg_rom image)).
Proof.
  intros q width size modes slots (AL & SZ & RV) (FPB & FPS) mode field (low & align & high & floor & img) (RIMG & RSTK).
  pose proof (GzqRepCellsP.rw_cells_slice image m q _ 13 1 slots) as mode_shadow.
  pose proof (GzqRepCellsP.rw_cells_slice image m q _ 9 1 slots) as size_shadow.
  pose proof (GzqRepCellsP.rw_cells_slice image m q _ 10 1 slots) as size_ptr.
  change (rw_cells image m (q+104) [C8 (wz (shadow_of (p+72)))]) in mode_shadow.
  change (rw_cells image m (q+72) [C8 (wz (shadow_of (p+40)))]) in size_shadow.
  change (rw_cells image m (q+80) [C8 (wz (p+40))]) in size_ptr.
  unfold q,HIGHMEM_LO,shadow_of in *. unfold F.registers.
  GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  replace (Z.shiftr (p+72) 3+SHB) with (SV+9) in mode_shadow
    by (pose proof (GzipReadFrameA.shr3_offL p 9 0 AL ltac:(lia) ltac:(lia) ltac:(lia)) as shift;
        change (Z.shiftr (p+72) 3=Z.shiftr p 3+9) in shift;unfold id in ESV;lia).
  replace (Z.shiftr (p+40) 3+SHB) with (SV+5) in size_shadow
    by (pose proof (GzipReadFrameA.shr3_offL p 5 0 AL ltac:(lia) ltac:(lia) ltac:(lia)) as shift;
        change (Z.shiftr (p+40) 3=Z.shiftr p 3+5) in shift;unfold id in ESV;lia).
  GzipReadFrameA.shz_rd SZ 9. do 3 zstep. if_false. zstep. rewrite sx32_small by (destruct modes as [->|[->| ->]];lia).
  zstep. destruct modes as [->|more].
  - if_true. unfold id in ESV;subst SV;apply evtF_done;do 3 eexists;split;[reflexivity|easy].
  - assert (nz:how<>0) by lia. assert (nonnegative:0<=how<2^64) by lia.
    brF_f BMODE;clear BMODE. GzipReadFrameA.shz_rd SZ 5. do 3 zstep. if_false. do 2 zstep.
    rewrite sx32_small by lia. zstep. rewrite GzipReadFrameA.swrap32_smallL by lia;replace (n+0) with n by ring.
    zstep. rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite GzipReadFrameA.swrap32_smallL by lia.
    zstep. unfold target. rewrite (proj2 (Z.eqb_neq _ _) nz). cbn [orb].
    destruct (Z.ltb_spec n (2*sz)) as [small|direct].
    + brF_t BSHORT;clear BSHORT. unfold id in ESV;subst SV;apply evtF_done;do 3 eexists;split;[reflexivity|easy].
    + brF_f BLARGE;clear BLARGE. do 2 zstep. destruct more as [->| ->];[if_false|if_true].
      all: unfold id in ESV;subst SV;apply evtF_done;do 3 eexists;split;[reflexivity|easy].
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Local Notation image:=psegsAUS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLoopSetupAU.
Module F:=GzipFetchLoopSetupAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
Section Resume.
Context {rc:runConstT}.
Variables (p top lo:Z) (R:footprint) (m:word->option byte)
 (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Notation sp:=(top-192).
Definition finished (code:Z) last := exists y1,
   last=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz code) y1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom image) /\ stk image m lo top.
Definition continued last := exists x y k,
   last=MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) c1 x y b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 k c9 c10 c11
             t3 t4 t5 t6) fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom image) /\
   F.registers p c1 c2 c3 c4 c5 c6 c7 k c9 c10 c11.

Theorem select (look:bool) status have eof avail junk how :
  (if look then -2^31<=how<2^31 /\ rw_cells image m (p+72) [C4 (wz how)] else True) ->
  (status= -1 \/ status=0) -> 0<=have<2^31 -> (eof=0 \/ eof=1) -> 0<=avail<2^31 ->
  F.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> F.locals p sp m ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m p [C4 (wz have)] ->
  rw_cells image m (p+88) [C4 (wz eof)] -> rw_cells image m (p+144) [C4 (wz avail)] ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> mem_inv image m -> stk image m lo sp ->
  rw_cells image m sp (CB 88 junk::grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF image R (if status=? -1 then finished (-1)
     else if (look && (how=?0))%bool then finished 0
     else if (have=?0) && ((eof=?0) || (0<?avail)) then continued else finished 0)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) c1 (wz status) b1 b2 b3 b4 b5 b6 b7
          c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) fr (wz (AddrAUS.f_gz_fetch+(if look then 444 else 424))) fc None m (seg_rom image)).
Proof.
  intros mode code hv flags av regs locals (AL & SZ & RV) (FPB & FPS) count eof_cell input
    (low & align & high & floor & img) (RIMG & RSTK) MI ST FR.
  unfold finished,continued,grd_savedA,HIGHMEM_LO in *.
  unfold F.registers in regs;repeat match type of regs with _ /\ _ => let eq:=fresh "cached" in destruct regs as [eq regs] end;subst.
  unfold F.locals,shadow_of in *;repeat match type of locals with _ /\ _=>let cell:=fresh "slot" in destruct locals as [cell locals] end.
  GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  pose proof (fun _:True=>FR) as held_frame;clear FR.
  Ltac pop_fetch held ST top := let FR:=fresh "restored" in pose proof (held Logic.I) as FR;do 14 zstep;zstep;release_frame FR ST top;zstep;
    replace (top-192+192) with top by ring;
    apply evtF_done;eexists;split;[reflexivity|exact ST].
  Ltac next_fetch SV := apply evtF_done;do 3 eexists;split;
    [reflexivity|unfold F.registers,shadow_of,id in *;subst SV;repeat split;reflexivity].
  destruct code as [->| ->];cbn [Z.eqb].
  - destruct look;cbn [andb].
    + do 2 zstep. try if_true. pop_fetch held_frame ST top.
    + do 2 zstep. try if_false. zstep. pop_fetch held_frame ST top.
  - destruct look;cbn [andb].
    1: destruct mode as [signed how_cell];do 2 zstep;if_false;GzipReadFrameA.shz_rd SZ 9;do 2 zstep;if_false;zstep.
    1: destruct (Z.eqb_spec how 0) as [->|different];zstep.
    1: solve [try rewrite (sx32_small 0) by lia;if_true;do 2 zstep;pop_fetch held_frame ST top].
    1: rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 how 0 ltac:(lia) ltac:(lia) different).
    2: do 2 zstep;try if_true.
    all: GzipReadFrameA.shz_rd SZ 0;do 2 zstep;if_false;do 2 zstep.
    all: destruct (Z.eqb_spec have 0) as [->|nonzero].
    all: try solve [rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 have 0 ltac:(lia) ltac:(lia) nonzero);cbn [negb andb];
                    do 2 zstep;pop_fetch held_frame ST top].
    all: if_false;cbn [andb].
    all: do 0 zstep.
    all: GzipReadFrameA.shz_rd SZ 11;do 2 zstep;if_false.
    all: do 0 zstep.
    all: zstep;rewrite (sx32_small eof) by lia.
    all: destruct flags as [->| ->];cbn [Z.eqb orb];zstep.
    all: try solve [if_true;next_fetch SV].
    all: if_false;GzipReadFrameA.shz_rd SZ 18;do 2 zstep;if_false;zstep;rewrite (sx32_small avail) by lia.
    all: zstep;destruct (Z.ltb_spec 0 avail) as [pending|empty].
    all: try solve [brF_t nonzero_input;next_fetch SV].
    all: assert (avail=0) by lia;subst avail;if_false;zstep;do 2 zstep;pop_fetch held_frame ST top.
Qed.

Theorem run status have eof avail junk :
  (status= -1 \/ status=0) -> 0<=have<2^31 -> (eof=0 \/ eof=1) -> 0<=avail<2^31 ->
  F.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> F.locals p sp m ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m p [C4 (wz have)] ->
  rw_cells image m (p+88) [C4 (wz eof)] -> rw_cells image m (p+144) [C4 (wz avail)] ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> mem_inv image m -> stk image m lo sp ->
  rw_cells image m sp (CB 88 junk::grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF image R (if status=? -1 then finished (-1)
     else if (have=?0) && ((eof=?0) || (0<?avail)) then continued else finished 0)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) c1 (wz status) b1 b2 b3 b4 b5 b6 b7
          c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) fr (wz (AddrAUS.f_gz_fetch+424)) fc None m (seg_rom image)).
Proof. exact (select false status have eof avail junk 0 I). Qed.
End Resume.

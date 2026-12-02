(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A40_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).

Definition status overflow result size items err :=
  if (result =? 0) && (overflow || (negb (size =? 0) && negb (items =? 0)))
      && negb (err =? GzStateS.Z_OK) && negb (err =? GzReadM.Z_BUF_ERROR)
  then DslState.DSL_LIBERR else DslState.DSL_OK.

Section Driver.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (fr:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6:word)
  (base size items result err:Z) (overflow:bool).
Local Notation regs ret x0 x1 x2 x3 x4 x5 xerr :=
  (mkR ret sp gp tp t0 t1 t2 s0 (wz base) x0 x1 x2 x3 x4 a5 a6 a7 s2 s3 s4 x5 (wz (Z.b2z overflow)) s7 s8 s9 xerr (wz result) t3 t4 t5 t6).
Local Notation ev ip rs := (evtF image R Q (MS rs fr ip fc None m (seg_rom image))).
Local Notation start off rs := (ev (pc off) rs).
Local Notation original := (regs ra a0 a1 a2 a3 a4 s5 (wz err)).
Local Notation finished ret x0 xerr code := (ev (wz SAU_DEPI) (regs ret x0 a1 a2 a3 a4 (wz code) xerr)).

Lemma returned_report :
  finished ra a0 (wz err) 0 -> start 0x29e0 original.
Proof. intro done. do 2 zstep. exact done. Qed.

Lemma return_status :
  0<=result<2^64 -> 0<=items<2^64 -> 0<=size<2^64 -> -2^31<=err<2^31 ->
  0<=base -> base+96<=2^64 -> base mod 8=0 -> mem_inv image m ->
  (overflow=false -> rw_cells image m (base+72) [C8 (wz items)]) -> rng R (base+72) 8 ->
  (overflow=false -> rw_cells image m (base+80) [C8 (wz size)]) -> rng R (base+80) 8 ->
  (forall x0 xerr,finished ra x0 xerr (status overflow result size items err)) ->
  start 0x3af0 original.
Proof.
  intros rr nr sr er low high aligned mem item_cell item_range size_cell size_range done.
  unfold status,GzStateS.Z_OK,GzReadM.Z_BUF_ERROR,DslState.DSL_LIBERR,DslState.DSL_OK in done.
  zstep. destruct (Z.eq_dec result 0) as [->|positive].
  2: { brF_t nonzero. zstep. rewrite (proj2 (Z.eqb_neq result 0) positive) in done. apply done. }
  if_false. zstep. destruct overflow.
  - if_false. zstep. destruct (Z.eq_dec err 0) as [->|nonzero].
    + if_true. zstep. apply done.
    + rewrite SU_A40_walk.eqb_ev0_40 by lia.
      rewrite (proj2 (Z.eqb_neq err 0) nonzero). cbn [negb].
      do 4 zstep. rewrite SU_A40_walk.snez5_40 by lia.
      rewrite (proj2 (Z.eqb_neq err 0) nonzero) in done. destruct (err =? -5);apply done.
  - specialize (item_cell eq_refl). specialize (size_cell eq_refl). if_true. zstep. zstep. zstep. destruct (Z.eq_dec items 0) as [->|n].
    + if_true. rewrite Bool.andb_false_r in done. apply done.
    + brF_f count_nz. zstep. zstep. destruct (Z.eq_dec size 0) as [->|sz].
      * if_true. apply done.
      * brF_f size_nz. zstep. destruct (Z.eq_dec err 0) as [->|e].
        -- if_true. rewrite Bool.andb_false_r in done. apply done.
        -- rewrite SU_A40_walk.eqb_ev0_40 by lia. rewrite (proj2 (Z.eqb_neq err 0) e).
           do 3 zstep. rewrite SU_A40_walk.snez5_40 by lia.
           rewrite (proj2 (Z.eqb_neq err 0) e),(proj2 (Z.eqb_neq size 0) sz),(proj2 (Z.eqb_neq items 0) n) in done.
           destruct (err =? -5);apply done.
Qed.

Lemma after_note (vm:Z) :
  0<=result<2^64 -> 0<=size<2^64 -> 0<=base -> base+96<=2^64 -> base mod 8=0 ->
  mem_inv image m -> (overflow=false -> rw_cells image m (base+80) [C8 (wz size)]) -> rng R (base+80) 8 ->
  rw_cells image m (base+88) [C8 (wz vm)] -> rng R (base+88) 8 ->
  ((overflow=true \/ result=0) -> start 0x3af0 original) ->
  (overflow=false -> 0<result -> ev (wz AddrAUS.f_dsl_report)
    (regs (pc 0x29e0) (wz vm) (wz 0x23620) (wz 0) (wz AddrAUS.d_sc_io) (wz (result*size)) s5 (wz err))) ->
  start 0x3ac4 original.
Proof.
  intros rr sr low high aligned mem size_cell size_range vm_cell vm_range finish report.
  zstep. destruct overflow.
  - if_true. apply finish;auto.
  - specialize (size_cell eq_refl). if_false. zstep. destruct (Z.eq_dec result 0) as [->|nz].
    + if_true. apply finish;auto.
    + brF_f nonzero. do 10 zstep. rewrite ?(Z.mod_small result 18446744073709551616),?(Z.mod_small size 18446744073709551616) by lia.
      apply report;[reflexivity|lia].
Qed.
End Driver.

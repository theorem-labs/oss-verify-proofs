(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ZdStmtDU to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-12: share deflate initialization between library and driver calls. *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import AddrUS DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU ZdStmtDUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require ABI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct Precision.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

#[local] Abbreviation entry := (@site request).
Section Mode.
Variable precise : bool.
Definition native := if precise then deflateInit2_stmtUE rep else deflateInit2_stmtU rep.

Definition pre (s : entry) :=
  let r := regs s in let d := initial_world s in let st := process s in
  let LB := blocks s in let LBL := owned s in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let errv := err s in
  let lo := low s in let ab := aux s in let pv := ptr s in
  let i := argument s in let level := compression i in let wb := window i in
  let ml := memory_level i in let st0 := strategy i in
  RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d /\
  rw_cells psegsUS m RERRNO [C4 errv] /\ required precise st /\ rauxv_ok m ab /\ mem_inv psegsUS m /\
  ArmStmtSU.prelro_cells0 m /\
  stk psegsUS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZD_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47 /\
  bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 (fc r) /\
  0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZD_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\
  ids_ok (d_blocks d) (d_alloc_n d) /\
  rw_cells psegsUS m pv fresh_zstream_cells /\ pv mod 8 = 0 /\ 0 < pv /\ rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE /\
  ((exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b)
   \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE <= ab)) /\
  -2^31 <= level < 2^31 /\ -2^31 <= wb < 2^31 /\ -2^31 <= ml < 2^31 /\ -2^31 <= st0 < 2^31.

Definition clients (s : entry) := rclient_addr (blocks s ++ owned s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := zdiX (ptr s).

Definition post (s : entry) (out : @response result) :=
  let '(((os, zr), d'), st', ms') := out in let r := regs s in
  let d := initial_world s in let st := process s in let LB := blocks s in let LBL := owned s in
  let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let lo := low s in let ab := aux s in let pv := ptr s in let errv := err s in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : heap),
    errno_result precise errv (fun returned => exists (nb : list (N * (bptr * Z))) (NL : list block),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ frm0 fc'
    /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
    /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
    /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
    /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ after_break precise st' (ps_so st' = ps_so st
    /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
    /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 returned] /\ rauxv_ok m' ab
    /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pv) m m'
    /\ -2^31 <= zr_rc zr < 2^31
    /\ match os with
       | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                    /\ (forall HA, rep m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                    /\ ds_gzhead ds = 0
       | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                 /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                               /\ rw_cells psegsUS m' (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
       end)).

Definition start (s : entry) := ABI.start (seg_rom psegsUS) (regs s) U_DEFLATEINIT2_
  (ptr s) U_ZLIB_VERSION_STR ZSTRM_SIZE (argument s).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[next zr] d] st] ms] Post. unfold post, errno_result, after_break in Post.
  destruct precise; cbn beta iota zeta in Post.
  all: Operation.expose_memory Post ms; apply Preserve.preserve; intros a B C W.
  all: match goal with H : USpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B C W)) end.
Qed.

Definition image : layout := Direct.image psegsUS start scratch pre post preserve.
Definition semantics : Agreement.interpreter image :=
  Direct.semantics psegsUS start scratch pre post preserve.

End Mode.

Theorem lift precise : native precise -> contract (image precise).
Proof.
  intro H. apply Hooked.lift. intros s Valid.
  destruct precise; unfold native in H.
  - unfold deflateInit2_stmtUE in H. apply_premises H Valid.
  - destruct Valid as (Heap & Rel & Cells & Err & _ & Rest).
    pose proof (conj Heap (conj Rel (conj Cells (conj Err Rest)))) as V.
    unfold deflateInit2_stmtU in H. apply_premises H V.
Qed.

Theorem lower precise : contract (image precise) -> native precise.
Proof.
  intro H. destruct precise; unfold native; intros until errv; intros Heap Rel Cells Err.
  1: intro Brk.
  2: pose proof I as Brk.
  all: pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack d st LB LBL (fun _ => None) rs lo ab pv errv (args level wb ml st0))
        (conj Heap (conj Rel (conj Cells (conj Err (conj Brk facts)))))))).
Qed.
End Direct.

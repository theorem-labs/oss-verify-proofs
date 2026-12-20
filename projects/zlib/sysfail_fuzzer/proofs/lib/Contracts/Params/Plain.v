(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend Intervals.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflatePlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Conditions.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Section ChangeSettings.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
Variable table : heap -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
#[local] Abbreviation cursors := zs_cursors.
#[local] Abbreviation native := (deflateParams_stmtP rep table).

Record entry := invoke {
  base : site;
  regions : list block; world : DslZlibS.zt;
  requested : Z; mode : Z; dest : Z; size : Z; padding : list byte
}.
Definition lookup i := DslZlib.hd_lookup (DslZlibS.zt_heads (world i)) (ds_gzhead (state (base i))).
Definition logical i :=
  let s := base i in
  args (lookup i) (state s) (DeflatePlain.stream s) (size i) (requested i) (mode i).

Definition pre i :=
  let s := base i in
  let L := owners s in let HA := handles s in let LA := regions i in let t := world i in
  let r := regs s in let m := mem r in let sp := x2 r in let ra := x1 r in
  let lo := low s in let pv := ptr s in let outp := dest i in let out_cap := size i in
  let ds := state s in
  rep m L HA pv (DeflatePlain.stream s) ds /\ table m t LA HA /\
  zd_pre m lo sp ra (fc r) /\
  stk_apart L pv ds lo sp /\
  ArmStmtS.prelro_cells0 m /\
  ATOP <= lo /\
  (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) /\
  cursors m pv 0 0 outp out_cap /\
  rw_cells psegsS m outp [CB (Z.to_nat out_cap) (padding i)] /\
  0 <= out_cap < 2^31 /\
  (outp + out_cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) /\
  0 < outp /\
  (bv_unsigned sp <= outp \/ outp + out_cap <= lo) /\
  Conditions.change (logical i) (
    (forall a, outp - 1 <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) /\
    bv_unsigned sp <= 2^63 /\
    pv + ZSTRM_SIZE <= 2^63 /\
    outp + out_cap <= 2^63 /\
    (forall m' : heap, munch (strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
        table m' t LA HA) /\
    DeflateHdrpDef.HDRP (lookup i) ds /\
    Conditions.header_ready (logical i)).

Definition start i := Backend.start2 backend AddrPS.f_deflateParams (base i) (requested i) (mode i).
Definition outputs i :=
  let s := base i in
  blocks s ++ [(dest i, dest i + size i)].
Definition footprint_of i := let s := base i in outputs i ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post i (out : result) ms :=
  let s := base i in
  let r := regs s in let '(next, zr) := out in
  zd_ret (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (outputs i)
    (mem r) (zr_rc zr)
    (fun m => rep m (owners s) (handles s) (ptr s) (zr_strm zr) next /\
      cursors m (ptr s) 0 0 (dest i + zlength (zr_output zr)) (size i - zlength (zr_output zr)) /\
      (exists tail, rw_cells psegsS m (dest i) [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
        CB (Z.to_nat (size i - zlength (zr_output zr))) tail]) /\
      zlength (zr_output zr) <= size i /\ Forall (fun x => 0 <= x < 256) (zr_output zr) /\
      DeflateHdrpDef.HDRP (lookup i) next
    ) ms.

Definition abi : Operation.layout input result.
Proof.
  refine (Backend.bind backend base logical start
    (fun i => Intervals.covered (footprint_of i)) pre post _).
  intros s [next zr] ms Post. unfold post, zd_ret in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind input result abi
    (fun i => Resource.Build_resource (Channel.space psegsS (dest i) (size i) (padding i))
      (emp))
    (fun i r => Channel.prefix psegsS (dest i) (size i) (zr_output (snd r))) _ _ (fun _ _ _ h => h)).
  - intro i. Channel.resources pre i.
    lazymatch goal with
    | |- Factor.factor ?P _ =>
      let f := constr:(ltac:(Factor.gather) : Factor.factor P
        (rw_cells psegsS (mem (regs (base i))) (dest i) [CB (Z.to_nat (size i)) (padding i)] /\
         True)) in exact f
    end.
  - intros i [next zr] ms Post. change (post i (next, zr) ms) in Post.
    unfold post, zd_ret in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. Channel.initialized.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro H. apply Write.lift. intros s V.
  unfold deflateParams_stmtP in H. apply_premises H V.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until junk.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Write.lower _ _ H
        (invoke (pack L HA rs lo pv z ds) LA t level strategy outp out_cap junk) facts))).
Qed.
End ChangeSettings.

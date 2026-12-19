(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Channel Ports Factor.
Import ListNotations.
Open Scope Z_scope.

Section Pump.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
Variable table : heap -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
#[local] Abbreviation native := (deflate_stmtP rep table).

Record entry := invoke {
  base : site;
  regions : list block; world : DslZlibS.zt;
  mode : Z; source : Z; dest : Z; size : Z;
  payload : list Z; padding : list byte
}.
Definition current i :=
  DslZlib.hd_lookup (DslZlibS.zt_heads (world i)) (ds_gzhead (state (base i))).
Definition logical i :=
  let s := base i in
  args (current i) (state s) (DeflatePlain.stream s) (payload i) (size i) (mode i).

Definition pre i :=
  let s := base i in
  let L := owners s in let HA := handles s in let LA := regions i in let t := world i in
  let r := regs s in let m := mem r in let sp := x2 r in let ra := x1 r in
  let lo := low s in let pv := ptr s in let outp := dest i in let out_cap := size i in
  let ds := state s in let z := DeflatePlain.stream s in let flush := mode i in
  let inp := source i in let inb := payload i in let junk := padding i in
  rep m L HA pv z ds /\
  table m t LA HA /\
  zd_pre m lo sp ra (fc r) /\
  stk_apart L pv ds lo sp /\
  ArmStmtS.prelro_cells0 m /\
  ATOP <= lo /\
  (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) /\
  zs_cursors m pv inp (zlength inb) outp out_cap /\
  bytes_at psegsS m inp (Stdio.to_bytes inb) /\
  Forall (fun b => 0 <= b < 256) inb /\
  zlength inb < 2^31 /\
  rw_cells psegsS m outp [CB (Z.to_nat out_cap) junk] /\
  0 <= out_cap < 2^31 /\
  (outp + out_cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) /\
  0 < outp /\
  (bv_unsigned sp <= outp \/ outp + out_cap <= lo) /\
  Z_NO_FLUSH <= flush <= Z_TREES /\
  ZArmsD.dslp_deflate_bad (current i) ds (zlength inb) out_cap flush = false /\
  0 < inp /\
  (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) /\
  (forall a, inp - 1 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) /\
  (forall a, outp - 1 <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a /\ ~ (inp - 1 <= a
      < inp + zlength inb)) /\
  bv_unsigned sp <= 2^63 /\
  pv + ZSTRM_SIZE <= 2^63 /\
  inp + zlength inb < 2^63 /\
  outp + out_cap <= 2^63 /\
  DeflateHdrpDef.HDRP (current i) ds /\
  (ds_gzhead ds <> 0 -> (forall l, gzh_name (current i) = Some l -> In 0 l) /\ (forall l, gzh_comment (current i)
      = Some l -> In 0 l) /\ (forall l, gzh_extra (current i) = Some l -> Z.land (gzh_extra_len (current i))
      65535 <= ZIface.zlength l)) /\
  (forall m' : heap, munch (strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
      table m' t LA HA).

Definition start i := Backend.start1 backend AddrPS.f_deflate (base i) (mode i).
Definition updated i :=
  let s := base i in
  blocks s ++ [(dest i, dest i + size i)].
Definition touched i := let s := base i in updated i ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post i (out : result) ms :=
  let s := base i in
  let r := regs s in let '(next, zr) := out in
  zd_ret (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (updated i)
    (mem r) (zr_rc zr)
    (fun m => rep m (owners s) (handles s) (ptr s) (zr_strm zr) next /\
      zs_cursors m (ptr s) (source i + zr_consumed zr) (zlength (payload i) - zr_consumed zr) (dest i + zlength
      (zr_output zr)) (size i - zlength (zr_output zr)) /\
      (exists tail, rw_cells psegsS m (dest i) [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
        CB (Z.to_nat (size i - zlength (zr_output zr))) tail]) /\
      0 <= zr_consumed zr <= zlength (payload i) /\ zlength (zr_output zr) <= size i /\ Forall (fun x => 0 <= x
      < 256) (zr_output zr) /\
      DeflateHdrpDef.HDRP (current i) next
    ) ms.

Definition abi : Operation.layout input result.
Proof.
  refine (Backend.bind backend base logical start
    (fun i => Intervals.covered (touched i)) pre post _).
  intros i [next zr] ms Post. unfold post, zd_ret in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Channel.Build_layout bytes capacity (Ports.operation abi model) psegsS
    (source) (dest) (padding)
    (fun s => emp)
    (fun s => emp)
    (fun s _ => zr_output (snd (model (logical s)))) _ _).
  - intro s. cbn beta zeta. Channel.resources pre s.
    Channel.extract psegsS (mem (regs (base s))) (source s) (payload s)
      (dest s) (size s) (padding s)
      (True /\ True).
    unfold ZIface.zlength. Channel.buffers_apart.
  - intros s ms Post.
    change (post s (model (logical s)) ms) in Post.
    change (holds (Channel.prefix psegsS (dest s) (size s) (zr_output (snd (model (logical s))))) (ms_mem ms)).
    destruct (model (logical s)) as [next zr].
    unfold post, zd_ret in Post.
    cbn beta iota zeta in Post. Operation.expose_memory Post ms.
    Channel.initialized.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro H. apply Ports.lift. intros i V. change (pre i) in V.
  unfold deflate_stmtP in H. apply_premises H V.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until junk.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower (ports image) model H
        (invoke (pack L HA rs lo pv z ds) LA t
          flush inp outp out_cap inb junk) facts))).
Qed.
End Pump.

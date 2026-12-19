(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Frame Mem Cells Step SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOffset Require Import Spec.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Resource Handle.
Open Scope Z_scope.

Record site (T : Type) := pack {
  regs : registers; file : Z; kind : Z; descriptor : Z; avail : Z;
  state : SysState.sysS; err : word; low : Z; extra : T
}.
Arguments pack {T} _ _ _ _ _ _ _ _ _.
Arguments regs {T} _.
Arguments file {T} _.
Arguments kind {T} _.
Arguments descriptor {T} _.
Arguments avail {T} _.
Arguments state {T} _.
Arguments err {T} _.
Arguments low {T} _.
Arguments extra {T} _.

Section ABI.
Context {T : Type} (s : site T).
Definition argument := inputs (negb (file s =? 0)) (kind s) (descriptor s) (avail s)
  (state s) (bv_unsigned (err s)).
Definition calls := gzoffset_calls (file s) (kind s).
Definition seek := SysState.sys_lseek (state s) (bv_unsigned (err s)) (descriptor s) 0 1.
Lemma skip : calls = false -> model argument = Skipped.
Proof.
  unfold model, argument, calls, gzoffset_calls, gz_mode_ok.
  cbn [present mode]. intros D. rewrite D. reflexivity.
Qed.
Lemma sought r e next : calls = true -> seek = (r, e, next) ->
  model argument = Sought (gzoffset_val (file s) (kind s) (avail s) r) e next.
Proof.
  unfold model, argument, calls, gzoffset_calls, gz_mode_ok, seek, gzoffset_val.
  cbn [present mode fd system errno available]. intros D E. rewrite D, E.
  unfold gz_mode_ok. unfold gz_mode_ok in D.
  destruct (file s =? 0), ((kind s =? GZ_READ) || (kind s =? GZ_WRITE))%bool; try discriminate; reflexivity.
Qed.

Definition sp := bv_unsigned (x2 (regs s)).
Definition ep := errno_addr (x4 (regs s)).
Definition zones base depth := [(sp-depth, sp); (TrampSysStmt.PLAN_TAB base, TrampSysStmt.SYS_END base); (ep, ep+4)].
Definition writes base depth (w : word) :=
  let x := bv_unsigned w in
  sp-depth <= x < sp \/ TrampSysStmt.PLAN_TAB base <= x < TrampSysStmt.SYS_END base \/ ep <= x < ep+4.
Definition returned (rom n : heap) v a b c d e f g h i j k l m o :=
  let r := regs s in
  MS (mkR (x1 r) (x2 r) (x3 r) (x4 r) a b c (x8 r) (x9 r) (Z_to_bv 64 v)
    d e f g h i j (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r)
    (x25 r) (x26 r) (x27 r) k l m o) (fr r) (ret_pc (x1 r)) (fc r) None n rom.

Definition post (segs : list Segment) base depth local_depth (v : result) ms :=
  let r := regs s in
  exists n, wmono segs (mem r) n /\ mem_inv segs n /\ stk segs n (low s) sp /\
  match v with
  | Skipped => munch [(sp-local_depth,sp)] (mem r) n /\
      exists d e, ms = returned (seg_rom segs) n (-1) (x5 r) (x6 r) (x7 r) d e
        (x13 r) (x14 r) (x15 r) (x16 r) (x17 r) (x28 r) (x29 r) (x30 r) (x31 r)
  | Sought z code sys => munch (zones base depth) (mem r) n /\
      TrampSysStmt.sys_cells segs base n sys /\ rw_cells segs n ep [C4 (Z_to_bv 64 code)] /\
      exists a b c d e f g h i j k l m o, ms = returned (seg_rom segs) n z a b c d e f g h i j k l m o
  end.
Lemma preserve segs base depth local_depth (fits : local_depth <= depth) v ms :
  post segs base depth local_depth v ms ->
  modifies (writes base depth) (mem (regs s)) (ms_mem ms).
Proof.
  intros (n & _ & _ & _ & H) w Out.
  unfold writes in Out.
  destruct v.
  - destruct H as (M & d & e & ->). apply M. split; [|exact I].
    intros [Lo Hi]. apply Out. left. split; [|exact Hi].
    exact (Z.le_trans _ _ _ (proj1 (Z.sub_le_mono_l _ _ sp) fits) Lo).
  - destruct H as (M & _ & _ & a & b & c & d & e & f & g & h & i & j & k & l & m & o & ->).
    apply M. exact (conj (fun H => Out (or_introl H))
      (conj (fun H => Out (or_intror (or_introl H))) (conj (fun H => Out (or_intror (or_intror H))) I))).
Qed.
End ABI.

Definition owned {T} segs (t : site T) :=
  let p := file t in
  Resource.both (Handle.fields segs (p + 24)
    [C4 (Z_to_bv 64 (kind t)); C4 (Z_to_bv 64 (descriptor t))])
    (Handle.fields segs (p + 144) [C4 (Z_to_bv 64 (avail t))]).

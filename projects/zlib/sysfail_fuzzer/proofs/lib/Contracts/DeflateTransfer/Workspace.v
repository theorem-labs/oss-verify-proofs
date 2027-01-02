(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Share the DeflKit6, FlushPend and ReadBuf interfaces. *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2Tac MemRel DSLayout ZSLayout FillWinMem DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
Local Open Scope Z_scope.

Abbreviation sizes ws hs ds start capacity w pv hd st :=
  (arr_len w = 2 * ws /\ arr_len pv = ws%Z /\ arr_len hd = hs /\ cs_input st = cs_input (ds_strm ds)
   /\ Z.of_nat (length (cs_out_rev st)) + cs_avail_out st = start + capacity
   /\ 0 <= cs_avail_out st /\ start <= Z.of_nat (length (cs_out_rev st))).

Abbreviation surroundings rod rom mem sp K F m1 m :=
  (rod m%function /\ rom m%function /\ agree_out F m1 m /\ mapped m (sp - K) K /\ (forall x, mem x <> None -> m%function x <> None)).

Abbreviation buffers segs W PV HD strm zp S out env valid m1 m w pv hd st :=
  (cells segs m W 1 1 (arr_len w) (arr_get w)
   /\ cells segs m PV 2 2 (arr_len pv) (arr_get pv)
   /\ cells segs m HD 2 2 (arr_len hd) (arr_get hd)
   /\ zsl_scalars segs m strm zp S st /\ zsl_input segs m zp st /\ out m%function zp st
   /\ env m1 m%function st /\ valid w pv hd st).

Abbreviation owns trees arrays ws hs lbs m1 m X :=
  (trees m X /\ arrays m1 m (ds_window X) (ds_prev X) (ds_head X) (ds_strm X)
   /\ (ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lbs)).

Section Frame.
Variables rod rom : heap -> Prop.
Variables mem : heap.
Variables sp K : Z.

Lemma store (F : franges) (m1 m : heap) (b : Z) (bs : list byte) (image : region)
    (stable : forall n n', rom n -> agrees image n n' -> rom n') :
  surroundings rod rom mem sp K F m1 m ->
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  sub_franges F b (Z.of_nat (length bs)) ->
  apart (fun x => in_franges F (bv_unsigned x)) image ->
  rod (wbytes m (zw b) bs) ->
  surroundings rod rom mem sp K F m1 (wbytes m (zw b) bs).
Proof.
  intros (_ & Read & Same & Stack & Grow) Lo Hi Sub Sep Data.
  split; [exact Data|]. split.
  - pose (P := {| support := image; holds := rom;
                    local := fun n n' E H => stable n n' H E |}).
    exact (Footprint.lift (fun x => in_franges F (bv_unsigned x)) _ _
      (agree_out_wbytes F m m b bs (agree_out_refl _ _) Lo Hi Sub) P Sep Read).
  - split; [exact (agree_out_wbytes _ _ _ _ _ Same Lo Hi Sub)|].
    split; [apply mapped_wbytes; exact Stack|].
    intros x H. apply wbytes_grows. exact (Grow x H).
Qed.

Lemma extend {F G : franges} {m1 m : heap} :
  surroundings rod rom mem sp K F m1 m ->
  (forall x, in_franges F x -> in_franges G x) ->
  surroundings rod rom mem sp K G m1 m.
Proof.
  intros (A & B & Same & C) Sub. split; [exact A|]. split; [exact B|]. split; [|exact C].
  intros x H. apply Same. intro In. exact (H (Sub _ In)).
Qed.
End Frame.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_updwinU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition lblit (bs : list byte) (o : nat) (src : list byte) : list byte :=
  firstn o bs ++ src ++ skipn (o + length src) bs.

Lemma lblit_length : forall bs o src, (o + length src <= length bs)%nat -> length (lblit bs o src) = length bs.
Proof.
  intros bs o src H. unfold lblit. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Definition uw_out (wbits wsize whave wnext copy : Z) (bs dcb : list byte) : Z * Z * list byte :=
  let ws := 2 ^ wbits in
  let wh := if wsize =? 0 then 0 else whave in
  let wn := if wsize =? 0 then 0 else wnext in
  if ws <=? copy then (ws, 0, skipn (Z.to_nat (copy - ws)) dcb)
  else if copy <=? ws - wn then ((if wh <? ws then wh + copy else wh), (if wn + copy =? ws then 0 else wn + copy),
                                lblit bs (Z.to_nat wn) dcb)
  else (ws, copy - (ws - wn), lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (ws - wn)) dcb)) 0 (skipn (Z.to_nat (ws - wn)) dcb)).

Lemma pow2_wbits : forall w, 0 <= w <= 23 -> 1 <= 2 ^ w <= 8388608.
Proof.
  intros w H. split; [pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)); lia|].
  change 8388608 with (2 ^ 23). apply Z.pow_le_mono_r; lia.
Qed.

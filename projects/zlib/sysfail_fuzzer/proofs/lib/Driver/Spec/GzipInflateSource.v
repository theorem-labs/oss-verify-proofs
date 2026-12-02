(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState InflateArms Inflate InflateInv InflateInvC InflatePad InflatePadObliv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcDispatchMono InflatePadOblivInput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzipInflateOrigin.
Local Open Scope Z_scope.



Definition source ni no c := exists prefix plain,
  c = cpad prefix (padc plain) /\ CINV (ni - 4) no plain.

Lemma of_origin ni no wn total w :
  origin ni no wn total w -> source ni no (w_c w).
Proof.
  intros (prefix & [s c r] & -> & _ & ranges & _).
  exists prefix, c. split; [reflexivity|]. exact (LRNGq_C _ _ _ _ _ _ _ ranges).
Qed.

Definition view w :=
  (exists prefix input, ic_input (w_c w) = arr_padp prefix (arr_pad4 input)) /\
  InfcDispatchMono.Mc 4 4 w.

Lemma prepare ni no wn total s c r :
  view (mkW s c r) -> pinvc ni no wn total (mkW s c r) -> source ni no c.
Proof.
  intros ((prefix & a & values) & next & call_next) (_ & ranges & _).
  pose proof (LRNGq_C _ _ _ _ _ _ _ ranges) as call.
  destruct c as [input ix ai out ox ao ti tout ad dt msg].
  cbn [w_c w_r ic_input ic_next_in] in values, call_next. subst input.
  eexists prefix, (mkIC a (ix - 4) ai out ox ao ti tout ad dt msg). split.
  - unfold cpad, padc, icset_input, icset_next_in. cbn [ic_input ic_next_in].
    replace (ix - 4 + 4) with ix by lia. reflexivity.
  - unfold CINV in call |- *.
    cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in
         ic_total_out ic_adler ic_data_type] in *.
    destruct call as (input_size & output_size & _ & h & sum & o & av & osum & ibytes & rest).
    change (arr_len a + 4 = ni) in input_size.
    split; [lia|]. split; [exact output_size|]. split; [lia|]. split; [exact h|]. split; [lia|].
    split; [exact o|]. split; [exact av|]. split; [exact osum|]. split; [|exact rest].
    intros i fits. specialize (ibytes (i + 4) ltac:(lia)).
    rewrite arr_get_padp in ibytes by lia. now rewrite arr_get_pad4' in ibytes.
Qed.

Lemma enter prefix s c r :
  0 <= ic_next_in c -> 0 <= ir_next r -> view (spad prefix (wpad (mkW s c r))).
Proof.
  intros call regs. split.
  - exists prefix, (ic_input c). reflexivity.
  - change (4 <= ir_next r + 4 /\ 4 <= ic_next_in c + 4). lia.
Qed.

Lemma continue iv flush ni no wn total w w' tag :
  pinvc ni no wn total w -> view w -> dispatch iv flush w = ARun tag w' -> view w'.
Proof.
  intros inv (input & bounds) step. pose proof inv as ((ni32 & no32) & _).
  pose proof (InfcDispatchMono.dispatch_mono iv flush ni no wn total ni32 no32 4 4
    (Z.le_refl 4) w inv bounds) as after.
  pose proof (InflatePadOblivInput.kI_dispatch iv flush w) as same.
  rewrite step in after, same. split; [rewrite <- same in input; exact input|exact after].
Qed.

Lemma table_loop {A} (loop : AM A) ni no wn total w tag w' :
  InflatePadOblivInput.kI loop -> InfcDispatchMono.kPm loop ->
  pinvc ni no wn total w -> view w -> loop w = ARun tag w' -> view w'.
Proof.
  intros keep moves inv (input & bounds) step.
  pose proof (keep w) as same.
  pose proof (InfcDispatchMono.kPm_ares _ moves 4 4 w (Z.le_refl 4)
    (InfcDispatchMono.Pm_of_pinvc _ _ _ _ _ _ w inv bounds)) as after.
  rewrite step in after, same. split; [rewrite <- same in input; exact input|exact after].
Qed.

Lemma lengths k ni no wn total w tag w' :
  pinvc ni no wn total w -> view w -> lenlens_while1 k w = ARun tag w' -> view w'.
Proof.
  apply (table_loop _ ni no wn total w tag w' (InflatePadOblivInput.i_lenlens_while1 k)
    (InfcDispatchMono.pm_lenlens_while1 k)).
Qed.

Lemma need n ni no wn total w tag w' :
  pinvc ni no wn total w -> view w -> NEEDBITS n w = ARun tag w' -> view w'.
Proof.
  apply (table_loop _ ni no wn total w tag w' (InflatePadOblivInput.kI_NEEDBITS n)
    (InfcDispatchMono.kPm_NEEDBITS n)).
Qed.

Lemma codes k ni no wn total w tag w' :
  pinvc ni no wn total w -> view w -> codelens_while k w = ARun tag w' -> view w'.
Proof.
  apply (table_loop _ ni no wn total w tag w' (InflatePadOblivInput.i_codelens_while k)
    (InfcDispatchMono.pm_codelens_while k)).
Qed.

Definition plain_regs r := irset_in (irset_next r (ir_next r - 4)) (ir_in r - 4).

Lemma restore_regs r : padr (plain_regs r) = r.
Proof.
  destruct r as [next have put left hold bit input out ret]. unfold padr, plain_regs, irset_in, irset_next.
  cbn [ir_next ir_in]. f_equal; lia.
Qed.

Lemma fast_origin ni no wn total s c r :
  source ni no c -> 4 <= ir_next r -> pinvc ni no wn total (mkW s c r) ->
  ir_bits r < 8 -> origin ni no wn total (mkW s c r).
Proof.
  intros (prefix & c0 & -> & plain_call) past (bounds & ranges & state & extra & _ & check & window) bits.
  apply LRNGq_iff in ranges. destruct ranges as (state_range & padded_call & regs & win & cross).
  exists prefix, (mkW s c0 (plain_regs r)). split.
  { change (mkW s (cpad prefix (padc c0)) r = mkW s (cpad prefix (padc c0)) (padr (plain_regs r))).
    now rewrite restore_regs. }
  destruct r as [next have put left hold bit input out ret].
  unfold plain_regs, irset_in, irset_next. cbn [ir_next ir_in] in *.
  split.
  { destruct bounds as [in32 out32]. destruct regs as (lo & hv & sum & _).
    cbn [ir_next ir_have] in *. lia. }
  split.
  { apply LRNGq_iff. split; [exact state_range|]. split; [exact plain_call|]. split.
    - unfold RINV in regs |- *.
      cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in *.
      destruct regs as (a & b & c & d & e & f & g & h & i & j & k). repeat split; lia.
    - exact (conj win cross). }
  split; [exact state|]. split; [exact extra|].
  split; [left; exact bits|exact (conj check window)].
Qed.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require FastResult.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface InflateState InflateFast InflateInvC InflatePad InflatePadObliv InflatePadOblivFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastPost.
Local Open Scope Z_scope.

Section Native.
Context {fx : FPState}.

Lemma physical_input segs mem base n prefix a :
  GzipInputBytes.bytes segs mem base n (arr_get (arr_padp prefix (arr_pad4 a))) ->
  cells segs mem (base + 4) 1 1 (n - 4) (arr_get a).
Proof.
  intros actual i inside. specialize (actual (i + 4) ltac:(lia)).
  rewrite arr_get_padp in actual by lia. rewrite arr_get_pad4' in actual.
  replace (base + 4 + 1 * i) with (base + 1 * (i + 4)) by lia. exact actual.
Qed.

Lemma fast_post segs lfx dfx mem sp c r zp s base out win mem' w' prefix :
  FPOST segs lfx dfx mem sp c r zp s (base + 4) out win mem' w' ->
  FPOST segs lfx dfx mem sp (cpad prefix (padc c)) (padr r) zp s base out win mem'
    (spad prefix (wpad w')).
Proof.
  destruct w' as [state after regs]. unfold FPOST, FastResult.post, FastResult.with_output. rewrite wpad_eq. unfold spad.
  cbv zeta. cbn [w_s w_c w_r].
  intros (-> & same_input & totals & size & bytes & cells_out & next_in & avail_in &
          next_out & avail_out & scalars & msg & frame & grows & input_bound & rest).
  destruct c as [input i ai output o ao ti tout ad kind m].
  destruct after as [input' i' ai' output' o' ao' ti' tout' ad' kind' m'].
  cbv beta iota zeta delta [padc cpad icset_next_in icset_input] in *.
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in
       ic_total_out ic_adler ic_data_type ic_msg] in *. subst input'.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact totals|].
  split; [exact size|]. split; [exact bytes|]. split; [exact cells_out|].
  split; [replace (base + (i' + 4)) with (base + 4 + i') by lia; exact next_in|].
  split; [exact avail_in|]. split; [exact next_out|]. split; [exact avail_out|].
  split; [exact scalars|]. split; [exact msg|]. split; [exact frame|]. split; [exact grows|].
  split; [change (0 <= i' + 4 <= arr_len input + 4); lia|exact rest].
Qed.
End Native.

Lemma fast_result prefix s c r :
  0 <= ic_next_in c ->
  spad prefix (wpad (inflate_fast (mkW s c r))) =
    inflate_fast (mkW s (cpad prefix (padc c)) (padr r)).
Proof.
  intros next. rewrite <- inflate_fast_pad.
  rewrite <- (fast_spad prefix (wpad (mkW s c r))).
  - reflexivity.
  - change (4 <= ic_next_in c + 4). lia.
Qed.

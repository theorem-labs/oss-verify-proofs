(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m GzWrite_m GzWriteRun GzCompRunPf ZHooksS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfPrintfU GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU.
Import ListNotations.
Local Open Scope Z_scope.
Module P := GzVprintfPfPrintfU.
Local Notation splice := GzPrintf_m.gzv_splice.
Definition contents data out q av n r := splice (splice data (q+av+n-1) [0]) (q+av) (firstn (Z.to_nat (Z.min r (n-1))) out++[0]).
Definition writer g b data out q r := gz_set_next_in (GpBuf q)
  (gz_set_in (Some (b,contents data out q (gz_avail_in g) (gz_size g) r)) g).
Lemma bytes g b data out q r :
  gz_in g=Some(b,data) -> GzWriteRun.gz_wokw g -> gz_size g<>0 -> (gz_avail_in g=0 -> q=0) ->
  0<=q -> 0<=gz_avail_in g -> q+gz_avail_in g<=gz_size g -> r=Z.of_nat(length out) ->
  GzWrite_m.byte_list out ->
  let av:=gz_avail_in g in let n:=gz_size g in let s:=contents data out q av n r in
  length s=length data /\ gz_slice s q (q+av)=gz_slice data q (q+av) /\
  (r<n -> gz_slice s q (q+av+r)=gz_slice data q (q+av)++firstn (Z.to_nat r) out) /\
  nth (Z.to_nat (q+av+n-1)) s 0=0 /\ GzWriteRun.gz_wokw (writer g b data out q r).
Proof.
  intros buffer good sized qzero q0 av0 room len outbytes av n s.
  destruct (GzVprintfPfHeadU.hd_wok_next g good sized) as (size & bound & (b' & data' & found & length_data & inputbytes) & _).
  rewrite buffer in found;injection found as <- <-. unfold GzWrite_m.zlen in length_data.
  destruct (P.pr_bs2 data out q av n r q0 av0 ltac:(unfold n;lia) ltac:(unfold n,av;lia)
    ltac:(lia) len) as (length_s & live & added & nul & valid). fold s in length_s,live,added,nul,valid.
  split;[exact length_s|]. split;[exact live|]. split;[exact added|]. split;[exact nul|].
  unfold writer. change (GzWriteRun.gz_wokw (gz_set_next_in (GpBuf q) (gz_set_avail_in (gz_avail_in g) (gz_set_in (Some(b,s)) g)))).
  apply P.pr_wokw_out with (s:=data); [exact good|exact sized|exact buffer|change (Z.of_nat (length s)=2*gz_want g);rewrite length_s;lia|exact (valid inputbytes outbytes)|].
  unfold GzCompRunPf.in_okv. destruct (Z.eq_dec av 0) as [zero|positive].
  - left. split;[exact zero|]. right;exists q;split;[reflexivity|]. specialize (qzero zero);unfold av,n in *;lia.
  - right. exists q;split;[reflexivity|];split;[exact q0|];split;[lia|exact room].
Qed.
Lemma program {H} (hk:ZHooksS.gzhooks H) g b data out q r :
  gz_in g=Some(b,data) ->
  (if gz_avail_in g=?0 then gz_set_next_in (GpBuf 0) g else g)=gz_set_next_in (GpBuf q) g ->
  0<=r -> nth (Z.to_nat (q+gz_avail_in g+gz_size g-1)) (contents data out q (gz_avail_in g) (gz_size g) r) 0=0 ->
  GzVprintfPhasesAU.gzv_bodyA hk g out r =
    if (r=?0) || (gz_size g<=?r) then ZIface.sret (0,writer g b data out q r) else GzPrintf_m.gzv_tail hk (writer g b data out q r) r.
Proof.
  intros data_at normalized pos nul. unfold GzVprintfPhasesAU.gzv_bodyA. rewrite normalized.
  unfold GzPrintf_m.gzv_inb,GzPrintf_m.gzv_set_inb.
  change (gz_in (gz_set_next_in (GpBuf q) g)) with (gz_in g). rewrite data_at.
  cbn [gz_set_next_in gz_next_in GzPrintf_m.gzv_off gz_avail_in gz_size].
  fold (contents data out q (gz_avail_in g) (gz_size g) r). rewrite nul, (proj2 (Z.ltb_ge _ _) pos).
  rewrite !orb_false_r. reflexivity.
Qed.
Lemma q_zero g q :
  (if gz_avail_in g=?0 then gz_set_next_in (GpBuf 0) g else g)=gz_set_next_in (GpBuf q) g ->
  gz_avail_in g=0 -> q=0.
Proof. intros same zero. rewrite zero in same. pose proof (f_equal gz_next_in same) as eq;cbn in eq;congruence. Qed.
Lemma footprint g b data out q r :
  gz_in g=Some(b,data) -> gz_blks (writer g b data out q r)=gz_blks g.
Proof. intro input. unfold writer. change (gz_blks (gz_set_in (Some (b,contents data out q (gz_avail_in g) (gz_size g) r)) g)=gz_blks g).
  apply P.pr_set_in_blks with (s:=data);exact input. Qed.

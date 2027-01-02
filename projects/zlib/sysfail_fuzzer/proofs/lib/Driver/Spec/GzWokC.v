(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState GzHeader DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition gz_wokc (g : gzst) : Prop :=
  gz_mode g = GZ_WRITE

  /\ 8 <= gz_want g /\ 2 * gz_want g <= 8388640
  /\ (gz_direct g = 0 \/ gz_direct g = 1)
  /\ 0 <= gz_skip g
  /\ (gz_again g = 0 \/ gz_again g = 1) /\ (gz_reset g = 0 \/ gz_reset g = 1) /\ (gz_finish g = 0 \/ gz_finish g = 1)

  /\ (gz_size g = 0 -> gz_in g = None /\ gz_out g = None /\ gz_strm g = GzNoStrm /\ gz_avail_in g = 0)
  /\ (gz_size g <> 0 ->
        gz_size g = gz_want g
        /\ (exists b bs, gz_in g = Some (b, bs) /\ zlen bs = 2 * gz_want g /\ byte_list bs)
        /\ ((exists a, gz_next_in g = GpAt a)
            \/ (gz_avail_in g = 0 /\ exists q, gz_next_in g = GpBuf q /\ 0 <= q <= 2 * gz_want g)
            \/ (exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ 0 < gz_avail_in g /\ q + gz_avail_in g <= 2 * gz_want g))
        /\ (gz_direct g = 1 -> gz_out g = None /\ gz_strm g = GzNoStrm)
        /\ (gz_direct g = 0 ->
              exists b os z ds q,
                gz_out g = Some (b, os) /\ zlen os = gz_want g /\ byte_list os
                /\ gz_strm g = GzDef z ds
                /\ DeflateState.ds_gzhead ds = 0
                /\ DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384
                /\ DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds
                /\ gz_next_out g = GpBuf q /\ 0 <= gz_next g /\ gz_next g <= q /\ q <= gz_size g
                /\ gz_avail_out g = gz_size g - q)).

 
Lemma gz_wok_wokc : forall g, gz_wok g -> gz_wokc g.
Proof.
  intros g H. unfold gz_wok in H. unfold gz_wokc.
  destruct H as (HM & HW & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  refine (conj HM (conj HW (conj HW2 (conj HD (conj HS (conj HA (conj HR (conj HF (conj H0 _))))))))).
  intros HN. destruct (H1 HN) as (HSZ & HIN & HP & HDR & HDF).
  split; [exact HSZ|]. split; [exact HIN|]. split; [| split; [exact HDR| exact HDF]].
  destruct HP as [(HA0 & [HAt|HBuf])|(q & Hq & Hq0 & Ha & Hb)].
  - left. exists 0. exact HAt.
  - right. left. split; [exact HA0| exact HBuf].
  - right. right. exists q. split; [exact Hq|]. split; [exact Hq0|]. split; [exact Ha| lia].
Qed.

 
Lemma gz_wokc_wok : forall g, gz_wokc g ->
  (gz_size g <> 0 ->
     (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0)
     /\ (forall q, gz_next_in g = GpBuf q -> 0 < gz_avail_in g -> q + gz_avail_in g <= gz_size g)) ->
  gz_wok g.
Proof.
  intros g H HB. unfold gz_wokc in H. unfold gz_wok.
  destruct H as (HM & HW & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  refine (conj HM (conj HW (conj HW2 (conj HD (conj HS (conj HA (conj HR (conj HF (conj H0 _))))))))).
  intros HN. destruct (H1 HN) as (HSZ & HIN & HP & HDR & HDF). destruct (HB HN) as (BA & BB).
  split; [exact HSZ|]. split; [exact HIN|]. split; [| split; [exact HDR| exact HDF]].
  destruct HP as [(a & Ha)|[(HA0 & HBuf)|(q & Hq & Hq0 & Ha & Hb)]].
  - destruct (BA a Ha) as (-> & HA0). left. split; [exact HA0| left; exact Ha].
  - left. split; [exact HA0| right; exact HBuf].
  - right. exists q. split; [exact Hq|]. split; [exact Hq0|]. split; [exact Ha| exact (BB q Hq Ha)].
Qed.

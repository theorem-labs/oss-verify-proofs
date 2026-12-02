(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateHead GzHeader ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzErrorS StrError GzReadFuel.
Import ListNotations.
Open Scope Z_scope.

Section DcModel.
  Context (hk : ZHooksS.gzhooks ZHooksS.zgS).
  #[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

   
  Definition dafter (f : nat) (had : Z) (acc : list Z) (g1 : gzst)
      (ri : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) : SMG (Z * list Z * gzst) :=
    let '((st', zr), _) := ri in
    let k := ZIface.zr_consumed zr in
    let acc' := acc ++ ZIface.zr_output zr in
    let q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end in
    let g2 := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                (gz_set_avail_in (gz_avail_in g1 - k) (gz_set_next_in (GpBuf (q + k)) g1)) in
    let g2 := if (0 <? Z.of_nat (length acc')) then gz_set_junk 0 g2 else g2 in
    let r := ZIface.zr_rc zr in
    if (r =? ZIface.Z_STREAM_ERROR) || (r =? ZIface.Z_NEED_DICT) then
      ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt)) (fun g3 => ZIface.sret (r, acc', g3))
    else if r =? ZIface.Z_MEM_ERROR then
      ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom)) (fun g3 => ZIface.sret (r, acc', g3))
    else if r =? ZIface.Z_DATA_ERROR then
      if gz_junk g2 =? 1 then ZIface.sret (ZIface.Z_OK, acc', gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2)))
      else
        let zm := ZIface.zs_msg (ZIface.zr_strm zr) in
        ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_DATA_ERROR
                        (Some (if zm =? ZIface.MSG_NULL then GzReadM.msg_data_error else ZApiMisc.zmsg zm)))
          (fun g3 => ZIface.sret (r, acc', g3))
    else if (had - Z.of_nat (length acc') =? 0) || (r =? ZIface.Z_STREAM_END) then ZIface.sret (r, acc', g2)
    else GzReadM.gz_decomp_loop StrError.strerror_m err hk f had r acc' g2.

   
  Definition dacc (acc : list Z) (ri : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) : list Z :=
    acc ++ ZIface.zr_output (snd (fst ri)).
  Definition dg2 (acc : list Z) (g1 : gzst) (ri : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header)
      : gzst :=
    let zr := snd (fst ri) in
    let k := ZIface.zr_consumed zr in
    let q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end in
    let g2 := gz_set_strm (GzInf (ZIface.zr_strm zr) (fst (fst ri)))
                (gz_set_avail_in (gz_avail_in g1 - k) (gz_set_next_in (GpBuf (q + k)) g1)) in
    if (0 <? Z.of_nat (length (dacc acc ri))) then gz_set_junk 0 g2 else g2.
  Definition drc (ri : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) : Z := ZIface.zr_rc (snd (fst ri)).
   
  Definition dg2c (g1 : gzst) (ri : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) : gzst :=
    let zr := snd (fst ri) in
    let k := ZIface.zr_consumed zr in
    let q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end in
    gz_set_strm (GzInf (ZIface.zr_strm zr) (fst (fst ri)))
      (gz_set_avail_in (gz_avail_in g1 - k) (gz_set_next_in (GpBuf (q + k)) g1)).
  Lemma dg2_strm : forall acc g1 ri, gz_strm (dg2 acc g1 ri) = GzInf (ZIface.zr_strm (snd (fst ri))) (fst (fst ri)).
  Proof. intros acc g1 ri. unfold dg2. destruct (0 <? Z.of_nat (length (dacc acc ri))); reflexivity. Qed.
  Lemma dg2_eq : forall acc g1 ri,
    dg2 acc g1 ri = if 0 <? Z.of_nat (length (dacc acc ri)) then gz_set_junk 0 (dg2c g1 ri) else dg2c g1 ri.
  Proof. intros. reflexivity. Qed.

   
  Lemma dafter_corrupt : forall f had acc g1 ri, drc ri = ZIface.Z_STREAM_ERROR \/ drc ri = ZIface.Z_NEED_DICT ->
    dafter f had acc g1 ri
    = ZIface.sbind (GzErrorS.gz_error_h hk (dg2 acc g1 ri) ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt))
        (fun g3 => ZIface.sret (drc ri, dacc acc ri, g3)).
  Proof.
    intros f had acc g1 [[st' zr] hd] H. unfold drc in H. cbn [fst snd] in H. unfold dafter, dg2, dacc, drc. cbn [fst snd].
    replace ((ZIface.zr_rc zr =? ZIface.Z_STREAM_ERROR) || (ZIface.zr_rc zr =? ZIface.Z_NEED_DICT)) with true
      by (destruct H as [-> | ->]; reflexivity).
    reflexivity.
  Qed.

  Lemma dafter_oom : forall f had acc g1 ri, drc ri = ZIface.Z_MEM_ERROR ->
    dafter f had acc g1 ri
    = ZIface.sbind (GzErrorS.gz_error_h hk (dg2 acc g1 ri) ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
        (fun g3 => ZIface.sret (drc ri, dacc acc ri, g3)).
  Proof.
    intros f had acc g1 [[st' zr] hd] H. unfold drc in H. cbn [fst snd] in H. unfold dafter, dg2, dacc, drc. cbn [fst snd].
    rewrite H. reflexivity.
  Qed.

  Lemma dafter_junk : forall f had acc g1 ri, drc ri = ZIface.Z_DATA_ERROR -> gz_junk (dg2 acc g1 ri) = 1 ->
    dafter f had acc g1 ri
    = ZIface.sret (ZIface.Z_OK, dacc acc ri, gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 (dg2 acc g1 ri)))).
  Proof.
    intros f had acc g1 [[st' zr] hd] H J. unfold drc in H. cbn [fst snd] in H. unfold dafter, dg2, dacc, drc in *.
    cbn [fst snd] in *. rewrite H. cbv zeta in J |- *. rewrite J. reflexivity.
  Qed.

  Lemma dafter_data : forall f had acc g1 ri, drc ri = ZIface.Z_DATA_ERROR -> gz_junk (dg2 acc g1 ri) <> 1 ->
    dafter f had acc g1 ri
    = ZIface.sbind (GzErrorS.gz_error_h hk (dg2 acc g1 ri) ZIface.Z_DATA_ERROR
                      (Some (if ZIface.zs_msg (ZIface.zr_strm (snd (fst ri))) =? ZIface.MSG_NULL
                             then GzReadM.msg_data_error else ZApiMisc.zmsg (ZIface.zs_msg (ZIface.zr_strm (snd (fst ri)))))))
        (fun g3 => ZIface.sret (drc ri, dacc acc ri, g3)).
  Proof.
    intros f had acc g1 [[st' zr] hd] H J. unfold drc in H. cbn [fst snd] in H. unfold dafter, dg2, dacc, drc in *.
    cbn [fst snd] in *. rewrite H. cbv zeta in J |- *. rewrite (proj2 (Z.eqb_neq _ 1) J). reflexivity.
  Qed.

  Lemma dafter_other : forall f had acc g1 ri,
    drc ri <> ZIface.Z_STREAM_ERROR -> drc ri <> ZIface.Z_NEED_DICT -> drc ri <> ZIface.Z_MEM_ERROR ->
    drc ri <> ZIface.Z_DATA_ERROR ->
    dafter f had acc g1 ri
    = if (had - Z.of_nat (length (dacc acc ri)) =? 0) || (drc ri =? ZIface.Z_STREAM_END)
      then ZIface.sret (drc ri, dacc acc ri, dg2 acc g1 ri)
      else GzReadM.gz_decomp_loop StrError.strerror_m err hk f had (drc ri) (dacc acc ri) (dg2 acc g1 ri).
  Proof.
    intros f had acc g1 [[st' zr] hd] H1 H2 H3 H4. unfold drc in *. cbn [fst snd] in *. unfold dafter, dg2, dacc, drc.
    cbn [fst snd]. rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.eqb_neq _ _) H2), (proj2 (Z.eqb_neq _ _) H3),
      (proj2 (Z.eqb_neq _ _) H4). reflexivity.
  Qed.

   
  Definition drest (f : nat) (had ret : Z) (acc : list Z) (ra : Z * gzst) : SMG (Z * list Z * gzst) :=
    let '(rc, g1) := ra in
    if rc =? -1 then ZIface.sret (gz_err g1, acc, g1)
    else if gz_avail_in g1 =? 0 then
      ZIface.sbind (if gz_again g1 =? 0 then GzErrorS.gz_error_h hk g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) else ZIface.sret g1)
        (fun g2 => ZIface.sret (ret, acc, g2))
    else
      match gz_strm g1 with
      | GzInf z st =>
          ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st
                          (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)
                          ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
            (fun ri => dafter f had acc g1 ri)
      | _ => ZIface.sret (ZIface.Z_STREAM_ERROR, acc, g1)
      end.

   
  Lemma drest_fail : forall f had ret acc g1, drest f had ret acc (-1, g1) = ZIface.sret (gz_err g1, acc, g1).
  Proof. intros. reflexivity. Qed.

  Lemma drest_eof : forall f had ret acc rc g1, rc <> -1 -> gz_avail_in g1 = 0 ->
    drest f had ret acc (rc, g1)
    = ZIface.sbind (if gz_again g1 =? 0 then GzErrorS.gz_error_h hk g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof)
                    else ZIface.sret g1)
        (fun g2 => ZIface.sret (ret, acc, g2)).
  Proof.
    intros f had ret acc rc g1 H A. unfold drest. rewrite (proj2 (Z.eqb_neq _ _) H), A. reflexivity.
  Qed.

  Lemma drest_infl : forall f had ret acc rc g1 z st, rc <> -1 -> gz_avail_in g1 <> 0 -> gz_strm g1 = GzInf z st ->
    drest f had ret acc (rc, g1)
    = ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st
                      (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)
                      ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
        (fun ri => dafter f had acc g1 ri).
  Proof.
    intros f had ret acc rc g1 z st H A S. unfold drest.
    rewrite (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.eqb_neq _ _) A), S. reflexivity.
  Qed.

   
  Lemma dloop_S : forall f had ret acc g,
    GzReadM.gz_decomp_loop StrError.strerror_m err hk (S f) had ret acc g
    = ZIface.sbind (if gz_avail_in g =? 0 then GzReadM.gz_avail_m StrError.strerror_m err hk g else ZIface.sret (0, g))
        (fun ra => drest f had ret acc ra).
  Proof. intros f had ret acc g. reflexivity. Qed.

   
  Definition dtail (tgt : GzReadM.gz_target) (r : Z * list Z * gzst) : SMG (Z * list Z * gzst) :=
    let '(ret, bytes, g1) := r in
    let have := Z.of_nat (length bytes) in
    let g2 := match tgt with
              | GzReadM.GzToOut =>
                  match gz_out g1 with
                  | Some (bo, oo) => gz_set_x have 0 (gz_pos g1) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)
                  | None => gz_set_have have g1
                  end
              | GzReadM.GzToUser => gz_set_have have g1
              end in
    if ret =? ZIface.Z_STREAM_END then ZIface.sret (0, bytes, gz_set_how LOOK (gz_set_junk 0 g2))
    else ZIface.sret (if ret =? ZIface.Z_OK then 0 else -1, bytes, g2).

   
  Lemma dtail_pure : forall tgt r, exists a, forall gh, dtail tgt r gh = Prog.MRet (a, gh).
  Proof.
    intros tgt [[ret bytes] g1]. unfold dtail.
    destruct (ret =? ZIface.Z_STREAM_END); eexists; intros gh; reflexivity.
  Qed.

  Lemma ddecomp_eq : forall f g tgt n,
    GzReadFuel.rd_decomp StrError.strerror_m f hk g tgt n
    = ZIface.sbind (GzReadM.gz_decomp_loop StrError.strerror_m err hk f n ZIface.Z_OK [] g) (fun r => dtail tgt r).
  Proof. intros f g tgt n. reflexivity. Qed.
End DcModel.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  GzHeader DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u DS6u DeflBlkApi6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefStatus ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdDeflRepZcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdDeflPostZcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefDeflatePost DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import ZtSizeKeepD ZtSizeKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdNormW.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Corollary szg_deflate_core_g_fields : forall gzh s flush,
  let X := fst (deflate_core_g gzh s flush) in
  ds_w_bits X = ds_w_bits s /\ ds_w_mask X = ds_w_mask s /\ ds_hash_bits X = ds_hash_bits s
  /\ ds_hash_mask X = ds_hash_mask s /\ ds_hash_shift X = ds_hash_shift s /\ ds_window_size X = ds_window_size s
  /\ ds_pending_buf_size X = ds_pending_buf_size s.
Proof.
  intros gzh s flush X. pose proof (szg_deflate_core_g gzh s flush) as E. fold X in E. unfold szk in E.
  injection E as E1 E2 E3 E4 E5 E6 E7. repeat split; assumption.
Qed.

 
Lemma bk_deflate_core_g : forall gzh s flush, DeflInvBk.bk (fst (deflate_core_g gzh s flush)) = DeflInvBk.bk s.
Proof.
  intros gzh s flush. destruct (deflateStateCheck s) eqn:D.
  - unfold deflate_core_g. rewrite D. reflexivity.
  - exact (proj1 (ZDefKeepG.deflate_core_g_gk gzh s flush D)).
Qed.

 
 
 

Lemma windowA_normw : forall (m : mem) p X, DS6u.ds6u_windowA m p X -> DS6u.ds6u_windowA m p (normw X).
Proof.
  intros m p X H. unfold DS6u.ds6u_windowA in *. rewrite normw_window, amap8_len.
  intros i Hi. rewrite amap8_get. exact (cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

Lemma pendA_normw : forall (m : mem) p X, DS6u.ds6u_pendA m p X -> DS6u.ds6u_pendA m p (normw X).
Proof.
  intros m p X H. unfold DS6u.ds6u_pendA in *. rewrite normw_pending_buf, amap8_len.
  intros i Hi. rewrite amap8_get. exact (cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

 
Local Ltac postg_one X WA PBA :=
  first [ unfold normw; autorewrite with dsf; assumption
        | rewrite normw_window, amap8_len; assumption
        | rewrite normw_pending_buf, amap8_len; assumption
        | exact (windowA_normw _ _ _ WA)
        | exact (pendA_normw _ _ _ PBA)
        | exact (normw_bytes X)
        | destruct X; assumption ].

 
Lemma srep_at_after_n : forall (m m' : mem) L HA pv z ds S p gh z' X,
  (ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegsUS m m' -> (zsrep_hz AddrUS.f_zcalloc AddrUS.f_zcfree) m' pv S z' -> ds_gzhead X = gh ->
  DS6u.ds6u_scalars m' S p X -> DS6u.ds6u_arrays m' S X -> TreeModel.tree_lens X ->
  DS6u.ds6u_windowA m' p X -> DS6u.ds6u_prevA m' p X -> DS6u.ds6u_headA m' p X -> DS6u.ds6u_pendA m' p X ->
  ds_self_blk X = ds_self_blk ds -> ds_window_blk X = ds_window_blk ds -> ds_prev_blk X = ds_prev_blk ds ->
  ds_head_blk X = ds_head_blk ds -> ds_pending_buf_blk X = ds_pending_buf_blk ds ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepU.dsk_ranges X -> ZdRepU.dsizesU X -> ZdRepU.dsk_inv X S p ->
  (ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0) m' L HA pv z' (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
Proof.
  intros m m' L HA pv z ds S p gh z' X SA WM ZS' GX SC AR TL WA PA HDA PBA
         ESB EWB EPB EHB EBB LW LP LH LB RG SZ IV.
  refine (srep_at_after m m' L HA pv z ds S p gh z' (normw X) SA WM ZS'
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
   
  1-5: postg_one X WA PBA. 1-5: postg_one X WA PBA. 1-5: postg_one X WA PBA. 1-5: postg_one X WA PBA.
  all: postg_one X WA PBA.
Qed.

 
Lemma srep_at_run_g : forall (m m' : mem) L HA pv z ds S p gh (inb : list Z) cap flush inp outp resv ma
    (gzh : gz_header),
  let X := fst (deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) in
  (ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegsUS m m' ->
  DeflBlkApi6u.ZR6u m' S p (ZdDeflRepZcU.zp_of inp outp resv) X ->
  DeflBlkApi6_free.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) X ->
  zmsgU (cs_msg (ds_strm X)) = Some ma ->
  0 <= cs_total_in (ds_strm X) < 2^64 -> 0 <= cs_total_out (ds_strm X) < 2^64 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  -2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ZdRepU.dsk_ranges X -> dinv_m X ->
  (ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0) m' L HA pv (zstrm_of_cs (ds_strm X)) (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
Proof.
  intros m m' L HA pv z ds S p gh inb cap flush inp outp resv ma gzh X SA WM ZR LZ EMA TIR TOR ADR DTR RG IM.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
  destruct ZR as (SC & AR & TL & WA & PA & HDA & PBA & ZL & _ & _). rewrite PS in ZL.
  pose proof (DeflInvBk.dkeep_of_bk _ _
                (bk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)) as DK.
  fold X in DK. destruct DK as (ESB & EWB & EPB & EHB & EBB & _).
  cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead set_strm] in ESB, EWB, EPB, EHB, EBB.
  assert (GX : ds_gzhead X = gh).
  { pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
      as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. reflexivity. }
  destruct LZ as (LW0 & LH0 & LL0 & LW & LP & LH & LB & _).
  cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in LW0, LH0, LL0, LW, LP, LH, LB.
  pose proof SZ0 as SZ1.
  destruct SZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH & AB & _).
  destruct (szg_deflate_core_g_fields gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  assert (SZ : ZdRepU.dsizesU X) by exact (dsizes_after ds X SZ1 E1 E2 E3 E4 E5 E6 E7 LW0 LH0 LL0 LW LP LH LB).
  assert (IV : ZdRepU.dsk_inv X S p).
  { pose proof SA as SA2. destruct SA2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV0).
    apply (dsk_inv_after ds X S p IV0 IM); clear - LW LP LH LB AW AP AH AB; lia. }
  apply (srep_at_after_n m m' L HA pv z ds S p gh _ X SA WM
           (zsrep_after m m' pv S z inp outp resv (ds_strm X) ma ZS WM ZL EMA TIR TOR ADR DTR) GX
           SC AR TL WA PA HDA PBA ESB EWB EPB EHB EBB); try lia.
  all: assumption.
Qed.

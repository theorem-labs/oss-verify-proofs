(*              (C', deflateParams' twin of cprime_deflate_ok,           ;                ask for the arm budget's
   params arm): one deflateParams() call does not raise strstart - block_start + lookahead above a floor of one window:
     span' + lookahead' <= max (span + lookahead) 2^16.
   Without the flush the three fields are kept (deflateParams_switch touches head / prev / matches / level / config /
   strategy only); with it the state is deflate_core_g's at avail_in 0, bounded by cprime_deflate_ok at inb = [] and
   flush = Z_BLOCK, or the switch of a state whose measure is 0. The premises are deflateParams_stmtU's model premises:
   CPRIME_DEFLATE's for the inner call, with the flush guard's disjunct for its dslp_deflate_bad. Model level, image
   free. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState DeflateLz Deflate DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdCpTopU.
Import ListNotations.
Local Open Scope Z_scope.

Definition CPRIME_PARAMS : Prop :=
  forall (gzh : gz_header) (ds : deflate_state) (z : zstrm) (out_cap level strategy : Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
    0 <= out_cap < 2^31 ->
    (ZArmsD.dslp_params_flush ds level strategy = false
     \/ ZArmsD.dslp_deflate_bad gzh ds 0 out_cap Z_BLOCK = false) ->
    DeflateHdrpDef.HDRP gzh ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
       /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
    (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
    ds_strstart (fst (deflateParams_pm gzh ds (mkZCall [] out_cap z) level strategy))
      - ds_block_start (fst (deflateParams_pm gzh ds (mkZCall [] out_cap z) level strategy))
      + ds_lookahead (fst (deflateParams_pm gzh ds (mkZCall [] out_cap z) level strategy))
    <= Z.max (ds_strstart ds - ds_block_start ds + ds_lookahead ds) (2^16).

(** the switch keeps the three fields *)
Lemma sw_span3 : forall s nl st,
  ds_strstart (deflateParams_switch s nl st) = ds_strstart s
  /\ ds_block_start (deflateParams_switch s nl st) = ds_block_start s
  /\ ds_lookahead (deflateParams_switch s nl st) = ds_lookahead s.
Proof.
  intros s nl st. unfold deflateParams_switch. cbv zeta.
  destruct (negb (ds_level s =? nl)); [| repeat split].
  destruct (configuration_table nl) as [[[g l] n] c].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1) |]; repeat split.
Qed.

Theorem cprime_params_ok : CPRIME_PARAMS.
Proof.
  intros gzh ds z out_cap level st R4 RD TI TO DT OC GU HP NUL BYX.
  (* the inner call's bound *)
  pose proof (ZdCpTopU.cprime_deflate_ok gzh ds z [] out_cap Z_BLOCK R4 RD TI TO DT (Forall_nil _)
                ltac:(reflexivity) OC ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia)) as CB.
  rewrite ZdDeflResGU.gm_fstG in CB. change (zlength (@nil Z)) with 0 in CB.
  unfold deflateParams_pm, deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call (mkZCall [] out_cap z)) as cs eqn:Ecs.
  assert (E0 : ds_strstart (set_strm ds cs) - ds_block_start (set_strm ds cs) + ds_lookahead (set_strm ds cs)
               = ds_strstart ds - ds_block_start ds + ds_lookahead ds) by reflexivity.
  destruct (deflateStateCheck (set_strm ds cs)); [cbn [fst]; lia |].
  destruct (((if level =? Z_DEFAULT_COMPRESSION then 6 else level) <? 0)
            || (9 <? (if level =? Z_DEFAULT_COMPRESSION then 6 else level)) || (st <? 0) || (Z_FIXED <? st)) eqn:BADA;
    [cbn [fst]; lia |].
  destruct ((negb (st =? ds_strategy (set_strm ds cs))
             || negb (cfg_func (ds_level (set_strm ds cs)) =? cfg_func (if level =? Z_DEFAULT_COMPRESSION then 6 else level)))
            && negb (ds_last_flush (set_strm ds cs) =? -2)) eqn:FLC.
  - (* the flush: deflate(strm, Z_BLOCK) *)
    assert (BAD : ZArmsD.dslp_deflate_bad gzh ds 0 out_cap Z_BLOCK = false).
    { destruct GU as [PF|BD]; [| exact BD]. exfalso.
      unfold ZArmsD.dslp_params_flush in PF. cbv zeta in PF.
      cbn [ds_strategy ds_level ds_last_flush set_strm] in FLC.
      apply andb_true_iff in FLC as [F1 F2].
      rewrite BADA in PF. rewrite (proj1 (negb_true_iff _) F2) in PF. cbn [orb] in PF.
      exact (diff_false_true (eq_trans (eq_sym PF) F1)). }
    specialize (CB BAD HP NUL BYX). subst cs.
    destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call (mkZCall [] out_cap z))) Z_BLOCK) as [y e].
    cbn [fst] in CB.
    destruct (e =? Z_STREAM_ERROR); [cbn [fst]; lia |].
    destruct (negb (cs_avail_in (ds_strm y) =? 0)
              || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0)) eqn:BUF; [cbn [fst]; lia |].
    cbn [fst]. apply orb_false_iff in BUF as [_ B2]. apply negb_false_iff, Z.eqb_eq in B2.
    destruct (sw_span3 y (if level =? Z_DEFAULT_COMPRESSION then 6 else level) st) as (S1 & S2 & S3).
    rewrite S1, S2, S3. lia.
  - (* no flush: the switch on the call's state *)
    cbn [fst].
    destruct (sw_span3 (set_strm ds cs) (if level =? Z_DEFAULT_COMPRESSION then 6 else level) st) as (S1 & S2 & S3).
    rewrite S1, S2, S3. lia.
Qed.

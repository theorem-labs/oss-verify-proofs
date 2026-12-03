(*            (Orig/     ),             route (c2), the block invariant of a FRESH deflate stream. A successful
   deflateInit2_m hands out the reset of [s_fin S5 ..] (A_deffInitU.dinit2_status_wrap walks the same five binds), and
   that state passes the state check (its status is INIT_STATE, kept by the five grants and s_fin), so
   ZdRdiSymLoU.blk_reset_ok gives dsk_blk. The two U create tails (A3_ctail, A_wdtail) pass it to A_hputL.hput_siteL
   (its c2 premise, LAST). Model level, U only; the walk is A_deffInitU own, copied. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState InflateState Trees DeflateLz Deflate DeflateApi2
  Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiSymLoU.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Theorem blk_ok_init : forall St (hooks : zhooks St) zc lvl method wb ml strat g ds zr g',
  deflateInit2_m hooks zc lvl method wb ml strat g = Prog.MRet ((Some ds, zr), g') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
Proof.
  intros St hooks zc lvl method wb ml strat g ds zr g' E. unfold deflateInit2_m in E.
  destruct (di_bad _ _ _ _ _) eqn:DB; [unfold sret in E; congruence|].
  unfold dinit_body, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r0 g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r0 as [[b0 g0]|]; [| unfold sret in E; congruence].
  unfold dinit_k1, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rw g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k2, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rp g3] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k3, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rh g4] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k4, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rb g5] & _ & E). cbv beta in E. cbn [fst snd] in E.
  set (S5 := s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) ml) rb) in E.
  assert (SW5 : ds_status S5 = INIT_STATE /\ ds_wrap S5 = di_wrap wb).
  { unfold S5.
    destruct (A_deffInitU.sw_s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) ml) rb) as [A1 B1].
    destruct (A_deffInitU.sw_s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) ml) as [A2 B2].
    destruct (A_deffInitU.sw_s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) as [A3 B3].
    destruct (A_deffInitU.sw_s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) as [A4 B4].
    destruct (A_deffInitU.sw_s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) as [A5 B5].
    destruct (A_deffInitU.sw_s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) as [A6 B6].
    rewrite A1, A2, A3, A4, A5, A6, B1, B2, B3, B4, B5, B6. split; reflexivity. }
  clearbody S5. unfold dinit_k5 in E.
  destruct (ds_window_blk S5), (ds_prev_blk S5), (ds_head_blk S5), (ds_pending_buf_blk S5);
    try (cbv zeta in E; unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as (u & _ & E); cbv beta in E; unfold sret in E;
         congruence).
  destruct (A_deffInitU.sw_s_fin S5 (di_level lvl) strat method) as [SF _].
  assert (CK : deflateStateCheck (s_fin S5 (di_level lvl) strat method) = false).
  { unfold deflateStateCheck. rewrite SF, (proj1 SW5). reflexivity. }
  pose proof (ZdRdiSymLoU.blk_reset_ok _ CK) as BK.
  destruct (deflateReset (s_fin S5 (di_level lvl) strat method)) as [s rc]. cbn [fst] in BK.
  unfold sret in E. injection E as Es _ _. subst ds. exact BK.
Qed.

Print Assumptions blk_ok_init.

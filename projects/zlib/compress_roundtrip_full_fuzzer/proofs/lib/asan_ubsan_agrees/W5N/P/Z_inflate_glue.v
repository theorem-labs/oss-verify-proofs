(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                        md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                        md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* w5-carry r2 (unit-d): P/Z_inflate_glue.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_top_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.HarnessSmall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefZApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateRel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeTY2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.RefInflateEqS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflate_runA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.InflateFrameIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG Require Import RefInflateEqB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma W0_FI : forall s zc,
  FI (zs_total_in (zc_strm zc)) (zlength (zc_input zc)) (zlength (zc_input zc)) (W0 s zc).
Proof.
  intros s zc. unfold FI, W0. cbn [w_c w_r ic_total_in ir_in ic_input ir_ret icall_of_zcall].
  rewrite arr_len_of_list. unfold Z_OK. repeat split; lia.
Qed.

Lemma zi_step : forall s_a x comprc gw ok,
  IREL s_a x -> ATY s_a -> ZC (zi_zcall comprc x 1 1) ->
  let zc := zi_zcall comprc x 1 1 in
  let r_a := inflate_p (wans_g gw ok) s_a zc Z_NO_FLUSH in
  let zr := snd (fst r_a) in
  exists s_c', zi_inflate comprc x 1 1 ok = (mkIZ s_c' (zr_strm zr), zlength (zc_input zc) - zr_consumed zr, 1 - zlength (zr_output zr), zr_output zr, zr_rc zr)
               /\ IREL (fst (fst r_a)) (mkIZ s_c' (zr_strm zr)) /\ ATY (fst (fst r_a))
               /\ zi_wants_window comprc x = snd (inflate_p (wans_g gw true) s_a zc Z_NO_FLUSH).
Proof.
  intros s_a x comprc gw ok HI HA HZ. cbv zeta.
  pose proof (IREL_step s_a x (zi_zcall comprc x 1 1) gw ok Z_NO_FLUSH HI HZ) as (E1 & _ & E3). cbv zeta in E1, E3.
  pose proof (IREL_step s_a x (zi_zcall comprc x 1 1) gw true Z_NO_FLUSH HI HZ) as (_ & E2' & _). cbv zeta in E2'.
  unfold zi_inflate, zi_wants_window.
  destruct (inflate_p (wans ok) (iz_s x) (zi_zcall comprc x 1 1) Z_NO_FLUSH) as [[s_c' zr_c] ask_c] eqn:EC. cbn [fst snd] in E1, E3.
  exists s_c'. rewrite <- E1. split; [reflexivity|]. split; [rewrite E1; exact E3|]. split; [|symmetry; exact E2'].
  destruct HI as (_ & _ & INVa & _).
  pose proof (inflate_p_pure (wans_g gw ok) s_a (zi_zcall comprc x 1 1) Z_NO_FLUSH (RefInflateSafeS2.INV_check _ INVa)) as PP.
  destruct (fst (inflate_p (wans_g gw ok) s_a (zi_zcall comprc x 1 1) Z_NO_FLUSH)) as [sa' zra] eqn:EA. cbn [fst].
  exact (inflate_aty s_a _ _ _ sa' zra INVa HA PP).
Qed.

Lemma final_leave_facts : forall s c r TI0 TOT0 NO,
  REGS c r -> BK NO TOT0 (mkW s c r) -> ic_total_in c = TI0 -> ir_in r = arr_len (ic_input c) ->
  0 <= TI0 -> TI0 + arr_len (ic_input c) < 2 ^ 64 -> 0 <= TOT0 -> TOT0 + NO < 2 ^ 64 ->
  let c1 := snd (lv_pre (s_rest s r) (c_rest c r) r) in
  ic_next_in c1 = ir_next r /\ ic_avail_in c1 = ir_have r /\ ic_next_out c1 = ir_put r /\ ic_avail_out c1 = ir_left r
  /\ ic_total_in c1 = TI0 + ir_next r /\ ic_total_out c1 = TOT0 + ir_put r
  /\ ic_outbuf c1 = ic_outbuf c /\ ic_input c1 = ic_input c.
Proof.
  intros s c r TI0 TOT0 NO HR (B1 & _ & _ & BC) ETI EIN R1 R2 R3 R4. cbv zeta.
  destruct HR as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & Rli & Rlo).
  rewrite lv_pre_shape. cbv zeta. cbn [snd].
  assert (EI : wrap32 (ir_in r - ic_avail_in (c_rest c r)) = ir_next r).
  { unfold c_rest. cbn [ic_avail_in icset_avail_in]. rewrite EIN, <- Rnh. replace (ir_next r + ir_have r - ir_have r) with (ir_next r) by lia. apply wrap32_id. lia. }
  assert (EO : wrap64 (ic_total_out (c_rest c r) + wrap32 (ir_out r - ic_avail_out (c_rest c r))) = TOT0 + ir_put r).
  { unfold c_rest. cbn [ic_total_out ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out].
    destruct BC as [(A1 & A2)|(A1 & A2 & _)]; cbn [w_c w_r] in A1, A2.
    - rewrite A1, A2, <- B1. cbn [w_c]. rewrite <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia.
      rewrite (wrap32_id (ir_put r)) by lia. apply wrap64_id. cbn [w_c] in B1. lia.
    - rewrite A1, A2, Z.sub_diag. change (wrap32 0) with 0. rewrite Z.add_0_r. cbn [w_c] in B1. rewrite <- B1 in R4. rewrite <- Rpl in R4.
      rewrite (wrap64_id (TOT0 + ir_put r)) by lia. apply wrap64_id. lia. }
  rewrite EI.
  destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0));
    unfold c_rest in *; cbn [ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_outbuf ic_input
                              icset_data_type icset_adler icset_total_out icset_total_in icset_avail_in icset_next_in icset_avail_out icset_next_out] in *;
    rewrite ?EO, ETI; (repeat split; try reflexivity); apply wrap64_id; lia.
Qed.

Lemma window_blit_bytes : forall (win src : arr) d so n,
  (forall i, 0 <= i < arr_len win -> 0 <= arr_get win i < 256) -> (forall j, so <= j < so + n -> 0 <= arr_get src j < 256) ->
  forall i, 0 <= i < arr_len (arr_blit win d src so n) -> 0 <= arr_get (arr_blit win d src so n) i < 256.
Proof.
  intros win src d so n HW HS i Hi. rewrite arr_len_blit in Hi. rewrite arr_get_blit.
  destruct ((d <=? i) && (i <? d + Z.max 0 n) && arr_inb win i) eqn:E; [|apply HW; exact Hi].
  apply andb_prop in E. destruct E as [E _]. apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply HS. lia.
Qed.


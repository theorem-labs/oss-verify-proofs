(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_slow_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 105 of its 136 lines of code are new or changed and 158 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_FbKit.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateSafe FillWinModel RefDeflSafeLF DeflateOverlay RefDeflFastM RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_libiface L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_HfKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** _tr_flush_block's buf argument (G's B/Z_slowA_kit2.bufvA) *)
Definition bufvB (L : dlay) (Y : deflate_state) : Z := match fb_buf Y with Some off => dl_Aw L + off | None => 0 end.

(** ** flush_block_only as flush_pending, and flush_pending's premises (G's B/Z_slowA_fbA, image-free) *)

Lemma fbo_fp : forall X last, flush_block_only X last = flush_pending (P.Z_slow_model.fbo2 X last).
Proof. intros X last. unfold flush_block_only, P.Z_slow_model.fbo2, P.Z_slow_model.fbo1, fb_buf, fb_len. reflexivity. Qed.

Lemma fbo2_facts : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (P.Z_slow_model.fbo2 X last) /\ ds_lit_bufsize (P.Z_slow_model.fbo2 X last) * 4 = 65536 /\ 0 <= cs_avail_out (ds_strm (P.Z_slow_model.fbo2 X last)) < 2^31
  /\ ds_strm (P.Z_slow_model.fbo2 X last) = ds_strm (P.Z_slow_model.fbo1 X last) /\ ds_strstart (P.Z_slow_model.fbo1 X last) = ds_strstart X
  /\ cs_out_rev (ds_strm (P.Z_slow_model.fbo1 X last)) = cs_out_rev (ds_strm X).
Proof.
  intros X last FOK LBS RAO.
  destruct (P.Z_slow_model.flush_ok_fbo X last FOK LBS) as (_ & _ & _ & _ & _ & _ & _ & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Z_slow_model.tfb_keep X last) as (E1 & _ & EO & EAO).
  pose proof (PF_fields _ _ (PF_tfb X (fb_buf X) (fb_len X) last)) as (_ & _ & (_ & Elb & _) & _).
  assert (ELB2 : ds_lit_bufsize (P.Z_slow_model.fbo2 X last) = 16384) by (unfold P.Z_slow_model.fbo2, P.Z_slow_model.fbo1; dsred; rewrite Elb; exact LBS).
  assert (ES2 : ds_strm (P.Z_slow_model.fbo2 X last) = ds_strm (P.Z_slow_model.fbo1 X last)) by (unfold P.Z_slow_model.fbo2; dsred; reflexivity).
  split; [|split; [lia| split; [rewrite ES2, EAO; exact RAO| split; [exact ES2| split; [exact E1| exact EO]]]]].
  unfold fp_ok. rewrite ELB2. change (16384 * 4) with 65536. cbv zeta. fold (P.Z_slow_model.fbo3 X last).
  split; [exact BI9|]. split; [exact RP10|]. split; [exact PB10|]. split; [exact RPO10|]. split; [exact RPOL| exact RTO].
Qed.

(** ** UBSan's signed-overflow test on strstart - block_start (G's B/Z_slowA_kit2, image-free) *)

Lemma sub_guard : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change (Z.lxor ?a 9223372036854775808) with (Z.lxor a (2^63)).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  match goal with |- Z.b2z (?a <? ?b) = Z.b2z (?c <? ?d) =>
    destruct (Z.ltb_spec a b); destruct (Z.ltb_spec c d); try reflexivity; exfalso; Z.div_mod_to_equations; lia end.
Qed.

Lemma sub_guard_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change (Z.lxor ?a 9223372036854775808) with (Z.lxor a (2^63)).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  match goal with |- Z.b2z (?a <? ?b) = Z.b2z (?c <? ?d) =>
    destruct (Z.ltb_spec a b); destruct (Z.ltb_spec c d); try reflexivity; exfalso; Z.div_mod_to_equations; lia end.
Qed.

Lemma sub_guardB : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (Z.land bs 18446744073709551615) 9223372036854775808)
  = Z.b2z (Z.lxor (Z.land (ss + - Z.land bs 18446744073709551615) 18446744073709551615) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. change (2^64) with 18446744073709551616.
  replace (ss + - (bs mod 18446744073709551616)) with (ss - bs mod 18446744073709551616) by lia. apply sub_guard; lia.
Qed.

Lemma sub_guardB_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss + - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof. intros ss bs Hss Hbs. replace (ss + - bs) with (ss - bs) by lia. apply sub_guard_pos; lia. Qed.

(** ** [HINVB] across a call that writes the output *)

Section KITO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Local Notation HI := (HINVB RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Lemma HINVB_callo : forall Σc Σ' k k' X X' (m m' : mem) zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv (Wc : list (Z * Z)),
  HI Σc k X m zp1 zp2 zp3 zresv ->
  rt_after RT Σ' (sp_ + -208) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) Wc m m' ->
  (forall x, outside (slow_W L rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -208 <= x < sp_ -> outside Wc x) ->
  DST haI bsegs m' L X' -> rw_cells bsegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) ->
  dout bsegs m' L rest0 (ds_strm X') -> (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  HI Σ' (k + k') X' m' zq1 zq2 zq3 zqv.
Proof.
  intros until Wc. intros SI RA SAME' PRESc W1 W2 ST ZS OUT' ROOM'. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG.
  pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (de_top _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split.
  { clear - SAME SAME'. destruct SAME as (A1 & A2 & A3 & A4 & A5). destruct SAME' as (B1 & B2 & B3 & B4 & B5).
    split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence| lia]. }
  split.
  { apply (denvA_ret RT AF Σc Σ' m m' L (sp_ + -208) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
    - intros x Hx. apply W1. clear - Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. apply W1. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). pose proof (la_w _ _ LAY) as (_ & _ & _ & Iw). pose proof (la_p _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (la_h _ _ LAY) as (_ & _ & _ & Ih). pose proof (la_b _ _ LAY) as (_ & _ & _ & Ib). cbn [di_top haI] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split.
  { intros a Ha Ho. rewrite (PRESc a); [exact (PRES a Ha Ho)| |].
    - rewrite EL, EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
    - apply W1. exact Ho. }
  split; [exact (wmono_trans _ _ _ _ WMe WM')|]. split.
  { apply (rw_cells_agree bsegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRHB, FRMHB, hufB_slots, hufB_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRHB, FRMHB, hufB_slots, hufB_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split; [exact OUT'|]. split; [constructor; exact ROOM'|].
  unfold din in *. apply (bytes_at_agree bsegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  pose proof (fi_ni _ _ _ _ _ _ IO') as NI0. pose proof (fi_io _ _ _ _ _ _ IO') as SEPio. pose proof (fi_is _ _ _ _ _ _ IO') as SEPis. pose proof (fi_iw _ _ _ _ _ _ IO') as SEPiw. pose proof (fi_ip _ _ _ _ _ _ IO') as SEPip. pose proof (fi_ih _ _ _ _ _ _ IO') as SEPih. pose proof (fi_ib _ _ _ _ _ _ IO') as SEPib. pose proof (fi_iS _ _ _ _ _ _ IO') as SEPiS.
  unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.
End KITO.

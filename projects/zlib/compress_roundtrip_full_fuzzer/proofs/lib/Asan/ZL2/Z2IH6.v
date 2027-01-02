(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [14] (pc-inflate           ): the state allocation the harness logs is sizeof(struct inflate_state) at zlib 1.4, 7176 bytes (1.3.1: 7160): init_eq and its two uses. *)
(* [14] (pc-inflate           ,           Gate 2): Z2IH6 at zlib 1.4 IN PLACE by                                 over the live 1.3.1 text: the one RT reference ZRepro.zr_inf_call becomes ZRepro14.zr_inf_call14 (the premise of the stream-end run), and the unused 1.3.1 Require ZRepro is dropped. *)
(** * ZL2.Z2IH6 — IH6 at Z2Inst.zo2 with cu := Z2Cu.z2_cu, below the I4d bound (pc-inflate,           ;        I8).
      NEW.

    [dec_room]: I3Top.i3_zga_zero's chain at any room n (not only |x|), read at the inflate_p level for a window
      answer: the fresh zero-junk handle at windowBits iwb, fed all of F with room n, consumes F, writes x and
      answers Z_STREAM_END whenever RT's call does (link 1, RtTop.rt_dist_stmt3, gives that for every n >= |x|).
    [z2_cu_ok]: uncompress2 of a J1 zlib frame c of X into exactly |X| bytes answers Z_OK, X and |c|, when
      |c| <= 4294967290 (one inflate call takes all of c: avail_in is |c|).
    r2 (          ): r1's IH6 at z2_cu ([I4D6], [ih6_zo2]) is dropped: under road (A) (         ) the top uses the
      Spec model's cu, and IH6 there is        's ZL2/Z2IH6S, which reads only [dec_room]. r2 also drops r1's
      Set Default Timeout line (inert: r1 built). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvCall
  Core.ZlibSpec.zmodel.InflateInvApi ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.Uncompr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateInvC
  Core.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate Core.Spec.PngModel.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl Core.BridgeM.IFuelInfl Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.ILoop Core.BridgeW.Infl.ITopExit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZRun Core.R2.ZS2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2.ZS2a Core.R2.ZS2f Core.R2.ZS2m
  Core.R2.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3Init Core.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.RtGlueJ1 Core.ZL2.DhRt Asan.ZL2.Z2Inst Asan.ZL2.Z2Glue Core.ZL2.Z2Cu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.I3bL1.RtTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRepro14.
  

Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** 1. The one-call decode at any room *)

Theorem dec_room : forall iwb F x n s' z', iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  hdr_ok iwb F ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F n = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall ans, ans <> None ->
  zr_consumed (snd (fst (inflate_p ivar_ref ans (s0W iwb) (mkZCall F n (z0W iwb)) Z_NO_FLUSH))) = zlength F
  /\ zr_output (snd (fst (inflate_p ivar_ref ans (s0W iwb) (mkZCall F n (z0W iwb)) Z_NO_FLUSH))) = x
  /\ zr_rc (snd (fst (inflate_p ivar_ref ans (s0W iwb) (mkZCall F n (z0W iwb)) Z_NO_FLUSH))) = Z_STREAM_END.
Proof.
  intros iwb F x n s' z' Hz Hb HF4 Hn Hgz E ans Hns.
  assert (HF : zlength F < 2 ^ 32) by (clear - HF4; lia).
  destruct (rt_sideW iwb n F x (zlength F) s' z' Hz Hb HF Hn Hgz E)
    as (qf & q' & EL & Hret & EV & Hout & Hcons).
  destruct (s5_loopW iwb F n _ qf Hz Hb HF Hn Hgz EL Hret) as (wf & Ewf & Hfin).
  pose proof (s5_leave_lenW iwb F n wf (iwb_zga_ok iwb Hz) Hb HF Hn Ewf) as Hlenin.
  pose proof (rt_leave_obrW (Core.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F n)) qf) as Hobr.
  rewrite EV in Hobr. cbn [fst snd] in Hobr. destruct (Hobr eq_refl) as [Hob Hbr].
  pose proof Hfin as ((_ & _ & _ & Hnx & Hhv & _ & _ & Hlen & _ & Hput & _ & Hp0 & _ & _ & Harr & _) & _).
  rewrite Hbr in Hcons.
  assert (Hnext : ir_next (w_r wf) = zlength F)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen in Hcons; unfold
      zlength in Hcons, Hlenin |- *; lia).
  assert (Hxs : arr_slice (ic_outbuf (w_c wf)) 0 (ir_put (w_r wf)) = x).
  { rewrite Hout, Hob, (arr_rel_slice _ _ 0 (ir_put (w_r wf)) 0 (ir_put (w_r wf)) Harr) by lia.
    unfold Core.Spec.PngModel.Inflate.ob_slice. rewrite Hput. reflexivity. }
  pose proof (s0W_facts iwb) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hchk & _).
  assert (Ep : inflate_p ivar_ref ans (s0W iwb) (mkZCall F n (z0W iwb)) Z_NO_FLUSH = inf_leave_p ans Z_NO_FLUSH wf).
  { rewrite (Core.R2W.ZS2f.inflate_p_unf ivar_ref ans (s0W iwb) (mkZCall F n (z0W iwb)) Z_NO_FLUSH Hchk).
    rewrite (Core.R2W.ZS2m.cs_W1M (s0W iwb) (mkZCall F n (z0W iwb))).
    change (W1M (s0W iwb) (icall_of_zcall (mkZCall F n (z0W iwb)))) with (w0W iwb F n).
    rewrite Ewf. reflexivity. }
  rewrite Ep. destruct (leave_p_finG ans wf qf Hfin Hret (or_introl Hns)) as (C0 & O0 & R0).
  rewrite C0, O0, R0, Hnext, Hxs. split; [reflexivity | split; reflexivity].
Qed.

(** ** 2. uncompress2's plumbing at the harness oracle *)

Lemma init_eq : inflateInit2_m ivar_ref hz_hooks (mkZCall [] 0 zstrm0) DEF_WBITS (mkHS Z2Cu.o0 5 [] false)
  = MRet ((Some (s0W 15), zret0 (z0W 15) Z_OK), mkHS Z2Cu.o0 6 [HEmalloc 7176 (Some 5)] false).
Proof. vm_compute. reflexivity. Qed.

Lemma siter_stop : forall {A B : Type} (p : positive) (step : A -> SM hst (A + B)) a st b st',
  step a st = MRet (inr b, st') -> siterK_pos p step a st = MRet (inr b, st').
Proof.
  intros A B p. induction p as [q IH | q IH |]; intros step a st b st' H; cbn [siterK_pos].
  - unfold sbind. cbv beta. rewrite H. cbn [mbind fst snd]. unfold kcont, sret. reflexivity.
  - unfold sbind. cbv beta. rewrite (IH step a st b st' H). cbn [mbind fst snd]. unfold kcont, sret. reflexivity.
  - exact H.
Qed.

Lemma loop_stop : forall src fuel x st x' st', 0 < fuel ->
  uncompress2_body ivar_ref hz_hooks src x st = MRet (x', st') -> (u2_err x' =? Z_OK) = false ->
  uncompress2_loop ivar_ref hz_hooks src fuel x st = MRet (x', st').
Proof.
  intros src fuel x st x' st' Hf Hb He.
  unfold uncompress2_loop, sloopZ, siterZ.
  destruct fuel as [|p|p]; [lia| |lia].
  unfold sbind at 1. cbv beta.
  rewrite (siter_stop p _ x st x' st').
  - cbn [mbind fst snd]. unfold sret. reflexivity.
  - unfold sbind. cbv beta. rewrite Hb. cbn [mbind fst snd]. unfold sret. cbv beta. rewrite He. reflexivity.
Qed.

Lemma end_ret : forall s zc st, exists r st', inflateEnd_m hz_hooks s zc st = MRet (r, st').
Proof.
  intros s zc st. unfold inflateEnd_m.
  destruct (inflateStateCheck s); [unfold sret; eexists; eexists; reflexivity|].
  destruct (is_window_blk s); unfold sbind, sret; cbn; eexists; eexists; reflexivity.
Qed.

Lemma wrap32_id : forall v, 0 <= v < 2 ^ 32 -> wrap32 v = v.
Proof. intros v H. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma wrap64_id : forall v, 0 <= v < 2 ^ 64 -> wrap64 v = v.
Proof. intros v H. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma zfirstn_all : forall (c : list Z), zfirstn (zlength c) c = c.
Proof. intros c. unfold zfirstn, zlength. rewrite Nat2Z.id. apply firstn_all. Qed.

(** One body trip of uncompress2's loop from the fresh state, when the call takes all of c. *)
Lemma body_one : forall c L s1 zr asked log,
  0 < L <= 2 ^ 28 -> zlength c <= 4294967290 ->
  inflate_p ivar_ref (Some (IB_WINDOW, jorc [])) (s0W 15) (mkZCall c L (z0W 15)) Z_NO_FLUSH = ((s1, zr), asked) ->
  zr_consumed zr = zlength c ->
  uncompress2_body ivar_ref hz_hooks c (mkU2 (s0W 15) (z0W 15) (zlength c) L 0 0 0 [] Z_OK) (mkHS Z2Cu.o0 6 log false)
  = MRet (mkU2 s1 (zr_strm zr) 0 0 (zlength c) 0 (wrap32 (L - zlength (zr_output zr)))
               (List.rev_append (zr_output zr) []) (zr_rc zr), hstep Z2Cu.o0 6 log false asked).
Proof.
  intros c L s1 zr asked log HL Hc Ei Hcons.
  pose proof (zlength_nonneg c) as Hc0.
  unfold uncompress2_body. cbn [u2_avail_out u2_left u2_avail_in u2_len u2_in_pos u2_out_rev u2_s u2_z].
  rewrite !Z.eqb_refl. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_ge U2_MAX L)) by (unfold U2_MAX; lia).
  rewrite (proj2 (Z.ltb_ge U2_MAX (zlength c))) by (unfold U2_MAX; lia).
  cbv beta iota zeta.
  rewrite (wrap32_id L) by lia. rewrite (wrap32_id (zlength c)) by lia. rewrite !Z.sub_diag.
  change (wrap64 0) with 0.
  change (zskipn 0 c) with c. rewrite zfirstn_all.
  unfold sbind. cbv beta. rewrite inflate_hz.
  change (hans Z2Cu.o0 6) with (Some (IB_WINDOW, jorc [])). rewrite Ei. cbn [mbind fst snd].
  unfold sret. rewrite Hcons, Z.sub_diag, Z.add_0_l. change (wrap32 0) with 0. reflexivity.
Qed.

Lemma rev_rev_append : forall (l : list Z), List.rev_append (List.rev_append l []) [] = l.
Proof. intros l. rewrite <- !rev_alt. apply rev_involutive. Qed.

(** uncompress2 into n bytes, when its one inflate call (room L = n, or 1 for n = 0) takes all of c and ends. *)
Lemma u2_main : forall c n L s1 zr asked,
  0 <= n <= 2 ^ 28 -> L = (if n =? 0 then 1 else n) -> zlength c <= 4294967290 ->
  inflate_p ivar_ref (Some (IB_WINDOW, jorc [])) (s0W 15) (mkZCall c L (z0W 15)) Z_NO_FLUSH = ((s1, zr), asked) ->
  zr_consumed zr = zlength c -> zr_rc zr = Z_STREAM_END ->
  Z2Cu.z2_cu c n = (Z_OK, (if n =? 0 then [] else zr_output zr), zlength c).
Proof.
  intros c n L s1 zr asked Hn HL Hc Ei Hcons Hrc.
  pose proof (zlength_nonneg c) as Hc0.
  assert (HL0 : 0 < L <= 2 ^ 28) by (rewrite HL; destruct (Z.eqb_spec n 0); lia).
  unfold Z2Cu.z2_cu, uncompress2_m. cbv zeta.
  unfold sbind at 1. cbv beta. rewrite init_eq. cbn [mbind fst snd zret0 zr_strm zr_rc].
  rewrite <- HL.
  unfold sbind at 1. cbv beta.
  rewrite (loop_stop c (n + zlength c + 4) _ _ _ _ ltac:(lia) (body_one c L s1 zr asked _ HL0 Hc Ei Hcons)
             ltac:(cbn [u2_err]; rewrite Hrc; reflexivity)).
  cbn [mbind fst snd u2_len u2_avail_in u2_left u2_z u2_s u2_err u2_out_rev u2_avail_out].
  rewrite Hrc, Z.eqb_refl, Z.add_0_l, Z.sub_0_r, (wrap64_id (zlength c)) by lia.
  destruct (Z.eqb_spec n 0) as [E0 | E0]; cbn [negb andb].
  - destruct (end_ret s1 (mkZCall [] 0 (zr_strm zr)) (hstep Z2Cu.o0 6 [HEmalloc 7176 (Some 5)] false asked))
      as (r & st3 & He).
    destruct (zs_total_out (zr_strm zr) =? 0); cbn [negb andb];
      (destruct (Z_STREAM_END =? Z_BUF_ERROR); cbn [negb andb]);
      unfold sbind at 1; cbv beta; rewrite He; cbn [mbind fst snd]; unfold sret; reflexivity.
  - destruct (end_ret s1 (mkZCall [] 0 (zr_strm zr)) (hstep Z2Cu.o0 6 [HEmalloc 7176 (Some 5)] false asked))
      as (r & st3 & He).
    unfold sbind at 1. cbv beta. rewrite He. cbn [mbind fst snd]. unfold sret. rewrite rev_rev_append. reflexivity.
Qed.

(** ** 3. uncompress2 of a J1 zlib frame, and IH6 *)

Theorem z2_cu_ok : forall c X, J1Frame.J1Frame J1Frame.J1Zlib 15 c X -> zlength X <= RtLoop.RT_INPUT_CAP ->
  zlength c <= 4294967290 -> Z2Cu.z2_cu c (zlength X) = (Z_OK, X, zlength c).
Proof.
  intros c X HJ HX Hc.
  pose proof (zlength_nonneg X) as HX0.
  set (n := zlength X) in *.
  set (L := if n =? 0 then 1 else n).
  assert (Hrt : RtGlueIface.rt_iwb_ok J1Frame.J1Zlib 15 15)
    by (cbn; right; left; unfold J1Frame.j1_weff; cbn; lia).
  assert (HL : zlength X <= L < 2 ^ 31)
    by (unfold L, n, RtLoop.RT_INPUT_CAP in *; destruct (Z.eqb_spec (zlength X) 0); lia).
  destruct (RtTop.rt_dist_stmt3 J1Frame.J1Zlib 15 c X 15 HJ Hrt Hc L HL) as (s' & z' & E & _).
  pose proof (RtGlueJ1.j1_frame_bytes _ _ _ _ HJ) as Hb. unfold J1Frame.j1_bytes in Hb.
  assert (Hz : iwb_zga 15) by (left; right; left; lia).
  destruct (dec_room 15 c X L s' z' Hz Hb ltac:(lia) ltac:(lia) (Z2Glue.hdr_ok_of_J1 _ _ _ _ 15 HJ Hrt) E
              (Some (IB_WINDOW, jorc [])) ltac:(discriminate)) as (C0 & O0 & R0).
  destruct (inflate_p ivar_ref (Some (IB_WINDOW, jorc [])) (s0W 15) (mkZCall c L (z0W 15)) Z_NO_FLUSH)
    as [[s1 zr] asked] eqn:Ei.
  cbn [fst snd] in C0, O0, R0.
  rewrite (u2_main c n L s1 zr asked ltac:(unfold RtLoop.RT_INPUT_CAP in HX; lia) eq_refl Hc Ei C0 R0).
  destruct (Z.eqb_spec n 0) as [E0 | E0]; [| rewrite O0; reflexivity].
  destruct X as [|b X']; [reflexivity|]. exfalso. unfold n, zlength in E0. cbn [length] in E0. lia.
Qed.

(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * I3bL1.RtTopR — link 1 r3 for a raw stream (              ,           ;        I3b link 1). NEW.

    [rt_top_raw]: at every windowBits the harness agreement allows for raw deflate (wrap 0), RT's one call over a J1
    raw stream at any room n with |X| <= n < 2^31 returns (Z_STREAM_END, |enc|, _, _, X), and every state its loop
    reaches satisfies RtDistW2 at 2 ^ j1_weff w. Run: HEAD at wrap 0 goes straight to the first block's header
    ([BsAsmW.bs_blocksW] with the TYPEDO source at HEAD, as BsAsm's head0 walk), the blocks ([BsAsmW.bs_walkW]),
    then the raw tail ([RtTail.rt_raw_tail_br]); the call by [RtRun.rt_run_close]. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0E.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0C.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6I.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6AsmSupport.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GtInfTotal.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W2Stream.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6W.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Top.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Seg.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.BsAsmW.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtHeadZ.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTail.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTailOb.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtRun.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtInit.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.J1Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.I3bL1 Require Import
  DecBytes.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6AsmSupport14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro14.                                    
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.   (* [14] *)

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** [14] ZReproQ6I.zr_step_at_head0 at 1.4: at wrap 0, 1.4's HEAD goes straight to TYPEDO as 1.3.1's does (the
    1.4 reorder only touches the zlib header check). *)
Lemma zr_step14_at_head0 : forall c q,
  h_mode (s_hdr (q_st q)) = M_HEAD -> h_wrap (s_hdr (q_st q)) = 0 ->
  inf_step14 c q = inf_TYPEDO c (qmode q M_TYPEDO).
Proof.
  intros c q Hm Hw. unfold inf_step14, q_mode. rewrite Hm.
  unfold inf_HEAD14. cbv zeta. rewrite Hw. reflexivity.
Qed.

Theorem rt_top_raw : forall w enc X iwb,
  J1Frame J1Raw w enc X -> RtGlueIface.rt_iwb_ok J1Raw w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  forall n, ZIface.zlength X <= n < 2 ^ 64 ->
  exists s' z', ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n
                = Some (Z_STREAM_END, ZIface.zlength enc, s', z', X)
    /\ RtDistW2 (2 ^ j1_weff w) (inf_ctx (I3Top.rt_argsW iwb enc n)) (inf_st0 (I3Top.rt_argsW iwb enc n)).
Proof.
  intros w enc X iwb HJ Hiwb Henc n Hn.
  destruct HJ as (Hwin & HBody).
  set (W := 2 ^ j1_weff w).
  pose proof (j1_weff_range J1Raw w Hwin) as [Hweff Hw8].
  assert (HW15 : W <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in HW15.
  assert (HW0 : 0 <= W) by (apply Z.pow_nonneg; lia).
  assert (HWr : 0 <= W <= (rt_bud - 1)) by lia.
  pose proof (rt_iwb_iwb_ok J1Raw w iwb Hwin Hiwb) as Hok.
  pose proof (rt_stW_fields iwb Hok) as (Fm & Fh & Fb & Fwr & Fwb & Fl & Ft & Fwh & Fws & Fsn & Fo).
  assert (Hw0 : h_wrap (s_hdr (I3Top.rt_stW iwb)) = 0).
  { rewrite Fwr. unfold RtGlueIface.rt_iwb_ok in Hiwb. cbv iota in Hiwb. exact (proj1 (iw_raw iwb ltac:(lia))). }
  (* bytes and lengths *)
  pose proof HBody as (HBy & (remx & HDX & _) & _).
  assert (HBenc : Forall (fun b => 0 <= b < 256) enc) by exact HBy.
  assert (Henc' : zlen enc <= (rt_bud - 6)) by exact Henc.
  assert (HXn : zlen X <= n) by exact (proj1 Hn).
  assert (HX0 : 0 <= zlen X) by (unfold zlen; lia).
  assert (Hn' : 0 <= n <= (rt_bud - 1)) by lia.
  assert (HE0 : 0 <= zlen enc) by (unfold zlen; lia).
  (* the start *)
  set (c := inf_ctx (I3Top.rt_argsW iwb enc n)).
  set (q0 := inf_st0 (I3Top.rt_argsW iwb enc n)).
  assert (Hq0 : q0 = q0r (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n).
  { unfold q0. rewrite (I3Top.rt_q0_eqW iwb enc n Hok). reflexivity. }
  assert (Hc : zr_cflush_ok c) by exact (rt_ctx_ok iwb enc n).
  assert (Hm0 : h_mode (s_hdr (q_st q0)) = M_HEAD) by (rewrite Hq0; exact Fm).
  assert (Hwr0 : h_wrap (s_hdr (q_st q0)) = 0) by (rewrite Hq0; exact Hw0).
  assert (EB0 : q_br q0 = {| br_in := zlist enc; br_have := zlen enc; br_next := 0; br_hold := 0; br_bits := 0 |})
    by (rewrite Hq0; reflexivity).
  assert (EO0 : q_ob q0 = {| o_buf := zzero; o_put := 0; o_left := n |}) by (rewrite Hq0; reflexivity).
  assert (EST : br_stream (q_br q0) = bytes_bits enc).
  { rewrite EB0. exact (zr_br_stream_at [] enc 0). }
  assert (EOS : ob_slice (q_ob q0) 0 (o_put (q_ob q0)) = []) by (rewrite EO0; reflexivity).
  destruct (j1_body_strict w enc X [] HBody eq_refl) as (rem & Hrem8 & HDS & HBKS).
  rewrite !app_nil_r in HDS. rewrite !app_nil_r in HBKS.
  assert (G0 : GoodW W c q0).
  { apply goodw_plain; [rewrite Hq0; cbn [q0r q_st]; rewrite Fo; exact HW0| | | | |]; rewrite Hm0; discriminate. }
  (* the blocks, from HEAD *)
  assert (PACK : bs_packW c q0 X rem W).
  { apply (bs_blocksW (length (br_stream (q_br q0))) (S (length (bytes_bits enc))) (S (length (bytes_bits enc)))
             c q0 (qmode q0 M_TYPEDO) X rem W Hc).
  { intros q0' fs0 fb0 X0 rem0 Hf He0 Hm0' HD0 HX0' HBK0 HO0.
    exact (bs_walkW (S (length (br_stream (q_br q0')))) fs0 fb0 c q0' X0 rem0 W Hc (Nat.lt_succ_diag_r _)
             He0 Hm0' HD0 HX0' HO0 HBK0 HWr). }
  { exact (Nat.le_refl _). }
  { rewrite EB0. unfold br_wf. cbn [br_bits br_hold br_have br_in].
    refine (conj _ (conj _ (conj _ _))); [lia | change (Z.shiftl 1 0) with 1; lia | lia |].
    exact (zlist_bytes enc HBenc). }
  { rewrite EO0. cbn. lia. }
  { rewrite EO0. cbn. lia. }
  { rewrite EO0. rewrite Hq0. cbn [q0r q_out o_put o_left]. lia. }
  { rewrite Hq0. cbn [q0r q_out]. lia. }
  { rewrite Hq0. cbn [q0r q_st]. exact Fwh. }
  { rewrite Hq0. cbn [q0r q_st]. rewrite Fsn. discriminate. }
  { rewrite Hq0. reflexivity. }
  { apply zr_haligned_bits0. rewrite EB0. reflexivity. }
  { rewrite EB0. cbn [br_have br_bits]. change (0 / 8) with 0. lia. }
  { rewrite EOS, EST. exact HDS. }
  { rewrite Hq0. cbn [q0r q_out]. exact HXn. }
  { exact (zr_step14_at_head0 c q0 Hm0 Hwr0). }   (* [14] *)
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { rewrite Hq0. cbn [q0r q_st qmode qset_st set_mode s_hdr h_last]. exact Fl. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { reflexivity. }
  { exact G0. }
  { rewrite EOS, EST. exact HBKS. }
  { exact HWr. } }
  destruct PACK
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl'
        & Hws' & Hwh' & Hsn' & Hha' & Hbud' & Hck' & Htot' & HSeg & HoW').
  (* the raw tail *)
  assert (Hwq' : h_wrap (s_hdr (q_st q')) = 0) by (rewrite Hwr'; exact Hwr0).
  destruct (rt_raw_tail_br c q' Hc Hwq' Hm' Hl') as (q2 & HL2 & Hret2 & Hob2 & Hmd2 & Hws2 & Hhv2).
  assert (Hhave' : br_have (q_br q') = 0).
  { pose proof (br_stream_length (q_br q') Hwf') as HLn. rewrite Hrem in HLn.
    destruct Hwf' as (Hbb & _ & Hhh & _). lia. }
  pose proof (zr_iterloop_compose14 k c q0 q' 2 _ HI HL2) as HC.
  destruct (rt_run_close iwb enc n (k + 2) q2 X Hok HBenc Henc' Hn' HC Hret2 ltac:(rewrite Hhv2; exact Hhave')
              ltac:(rewrite Hob2; exact HS)) as (s' & z' & Hcall).
  exists s', z'. split; [exact Hcall|].
  (* RtDistW2 *)
  destruct (type_last_step c q' Hc Hm' Hl') as (qC & ESC & MC & OC).
  apply (rtdist_from_tail W c q0 k q' qC).
  - exact HSeg.
  - exact HI.
  - apply goodw_plain; [exact HoW'| | | | |]; rewrite Hm'; discriminate.
  - exact ESC.
  - apply (tail_good W c qC); [left; exact MC | rewrite OC; exact HoW'].
Qed.

End RtBudS.

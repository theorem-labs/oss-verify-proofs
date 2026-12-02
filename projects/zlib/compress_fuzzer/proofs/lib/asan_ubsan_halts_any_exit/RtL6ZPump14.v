(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Ltac rtl6zpump_fs_shed :=
  repeat match goal with
  | H : (_ <= _)%Z |- _ => revert H
  | H : (_ < _)%Z |- _ => revert H
  | H : (_ >= _)%Z |- _ => revert H
  | H : (_ > _)%Z |- _ => revert H
  | H : @eq Z _ _ |- _ => revert H
  | H : not _ |- _ => revert H
  | H : @eq bool _ _ |- _ => revert H
  | H : @eq nat _ _ |- _ => revert H
  | H : (_ <= _)%nat |- _ => revert H
  | H : (_ < _)%nat |- _ => revert H
  | H : (_ >= _)%nat |- _ => revert H
  | H : (_ > _)%nat |- _ => revert H
  | H : @eq N _ _ |- _ => revert H
  | H : (_ <= _)%N |- _ => revert H
  | H : (_ < _)%N |- _ => revert H
  | H : _ /\ _ |- _ => revert H
  | H : _ \/ _ |- _ => revert H
  | H : _ <-> _ |- _ => revert H
  end;
  repeat match goal with H : _ |- _ => clear H end.
Ltac Zify.zify_pre_hook ::= rtl6zpump_fs_shed.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsIn Inflate DeflateSpec StepReach
  DynTblOkHolds.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  DeclIface ZRepro ZReproL0E ZReproL0C ZReproQ6A ZReproQ6I ZReproQ6W
  W2Stream Q6AsmSupport Q6RawTail Q6ZlibEntry Q6GzipEntry GtInfTotal
  GtAdlerChunk GtCrcChunk GtDecPump ZRRawShell ZrRawAsm ZREmitClose
  Gap7Strict Gap7WrappersD RtL6ZEmit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Decapp DecappStrict
  Q6TailPos ZREmitDecode ZReproG6RawLen GtBodySelect BsAsm.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import RtL6ZPump.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import BsAsm14 Gap7WrappersD14 GtInfTotal14 Q6AsmSupport14 Q6TailPos14 Spec.PngModel.Inflate14 Spec.PngModel.Inflate14Iter ZRepro14 ZRepro14T ZReproL0E14.

Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Theorem ZRepro_Pump_l6z_holds14 : ZR_PumpSucceeds14 6 15.
Proof.
  unfold ZR_PumpSucceeds14.
  intros x enc flush cap Hx Hdef HF Hcap Hcap32.
  assert (Hxn : 0 <= zlen x) by (unfold zlen; lia).
  (* supply: the emitter face + Some-injection *)
  destruct (ZRepro_Emitter_l6z_holds x Hx)
    as (enc' & Hdef' & Hbound & HBy & HFr).
  rewrite Hdef in Hdef'. injection Hdef' as <-.
  destruct HFr as (b0 & b1 & body & ad & Hfr & Hhok & HBD & Htm).
  unfold ZlibFramed in Hfr.
  clear HBD.
  pose proof zr_l6z_body_strict_holds as Hzlstrict.
  destruct (Hzlstrict x Hx)
    as (encV & b0V & b1V & bodyV & adV & HdefV & HfrV & _ & HvalV).
  rewrite Hdef in HdefV. injection HdefV as <-.
  unfold ZlibFramed in HfrV.
  rewrite Hfr in HfrV.
  destruct (zr_app_inj [b0; b1] [b0V; b1V] _ _ eq_refl HfrV) as [_ Htl].
  assert (HLb : length body = length bodyV).
  { pose proof (f_equal (@length Z) Htl) as HLL.
    rewrite !length_app in HLL.
    change (length (be32 ad)) with 4%nat in HLL.
    change (length (be32 adV)) with 4%nat in HLL.
    lia. }
  destruct (zr_app_inj body bodyV (be32 ad) (be32 adV) HLb Htl)
    as [HbodyE _].
  subst bodyV.
  destruct HvalV as (remb & EDS & Hpadb).
  set (REST := body ++ be32 ad) in *.
  assert (Hlen : zlen enc <= 4294967290).
  { assert (Hxr : 0 <= zlen x < 67108864)
      by (split; [lia | exact (proj2 Hx)]).
    pose proof (zr_bound_fits 15 (zlen x) Hxr). lia. }
  assert (Hln : 0 <= zlen enc) by (unfold zlen; lia).
  (* byte facts through the frame split *)
  pose proof HBy as HBy2.
  rewrite Hfr in HBy2.
  apply Forall_app in HBy2. destruct HBy2 as [Hhd _].
  assert (Hb0 : 0 <= b0 < 256) by (exact (Forall_inv Hhd)).
  assert (Hb1 : 0 <= b1 < 256)
    by (exact (Forall_inv (Forall_inv_tail Hhd))).
  (* the trailer value's range *)
  assert (HAD : 0 <= ad < 4294967296).
  { rewrite Htm. unfold adler_init.
    assert (HV : AdVal (adler32_z (adler32_z 0 true []) false x)).
    { apply adval_step; [exact adval_init|].
      split; [| intro K; discriminate K].
      intros b Hb. destruct Hx as [HxF _].
      rewrite Forall_forall in HxF. exact (HxF b Hb). }
    exact (proj2 HV). }
  (* reduce to the Z_FINISH run *)
  assert (HFIN : exists y, zr_inflate14 Z_FINISH 15 cap enc = Some y).
  2:{ destruct HFIN as [y Hy]. exists y.
      destruct HF as [-> | ->].
      - apply zr_inflate_transfer14;
          [ unfold Z_NO_FLUSH, Z_BLOCK; lia
          | unfold Z_NO_FLUSH, Z_TREES; lia
          | exact Hy ].
      - exact Hy. }
  (* open the driver *)
  unfold zr_inflate14.
  rewrite zr_init_15'.
  unfold zr_inf_call14.
  match goal with |- context [inflate_model14 ?a] => set (A := a) end.
  assert (HR : ReachSt (inf_st0 A)).
  { apply (reach_entry_fresh zr_zz0 zr_zi0 15 A zr_init_15').
    - reflexivity.
    - exact (zlist_bytes enc HBy).
    - unfold A. cbn [g_avail_in]. lia.
    - unfold A. cbn [g_avail_out]. lia.
    - intros j. unfold A. cbn [g_outbuf]. cbv [zzero zconst]. lia. }
  destruct (inflate_model_total_reach14 DynTblOk_holds A
              eq_refl eq_refl eq_refl HR) as (r & Hrun & _).
  (* the driver's entry state, in the walk's zrq spelling *)
  assert (E0 : inf_st0 A = zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap).
  { rewrite <- Hfr.
    unfold A, inf_st0, zrq.
    cbn [g_st g_z g_inbuf g_avail_in g_next_in g_outbuf g_next_out
         g_avail_out g_flush].
    replace (h_mode (s_hdr zr_zi0)) with M_HEAD by reflexivity.
    cbn [s_hold s_bits].
    f_equal; f_equal; first [reflexivity | lia
                            | f_equal; first [reflexivity | lia]]. }
  assert (EC : inf_ctx A = zr_ic) by reflexivity.
  assert (HCfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  destruct (zr_zl_entry_pos14 zr_zz0 b0 b1 REST zzero 0 cap Hb0 Hb1 Hhok
              (proj2 (proj2 (proj2 Hhok))))
    as (z1 & dm & Hstep).
  set (q1 := zrq (zr_zist_t M_TYPE dm) z1 ([b0; b1] ++ REST) 2 zzero 0 cap).
  pose proof (inf_iter14_one zr_ic _ q1 Hstep) as HI1.
  (* length bookkeeping *)
  assert (HLE : zlen ([b0; b1] ++ REST) = zlen enc) by (rewrite Hfr; reflexivity).
  assert (HL2 : zlen ([b0; b1] ++ REST) = 2 + zlen REST).
  { rewrite zlen_app. replace (zlen [b0; b1]) with 2 by reflexivity. lia. }
  assert (HRn : 0 <= zlen REST) by (unfold zlen; lia).
  (* the entry band at the post-header state *)
  assert (Hwf1 : br_wf (q_br q1)).
  { unfold q1, zrq, br_wf. cbn [q_br br_bits br_hold br_have br_in].
    refine (conj _ (conj _ (conj _ _))).
    - lia.
    - change (Z.shiftl 1 0) with 1. lia.
    - lia.
    - intros i. apply zlist_bytes. rewrite <- Hfr. exact HBy. }
  assert (Hentry1 : zr_body_entry q1).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
             (conj _ (conj _ (conj _ _)))))))))).
    - exact Hwf1.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - exact Hcap32.
    - reflexivity.
    - unfold q1, zrq. cbn. lia.
    - reflexivity.
    - reflexivity.
    - apply zr_haligned_bits0. reflexivity.
    - unfold q1, zrq. cbn [q_br br_have br_bits].
      change (0 / 8) with 0. lia. }
  (* the stream view at the post-header state *)
  assert (EBR : q_br q1 = {| br_in := zlist ([b0; b1] ++ REST);
                             br_have := zlen REST;
                             br_next := zlen [b0; b1];
                             br_hold := 0; br_bits := 0 |}).
  { unfold q1, zrq. cbn [q_br].
    f_equal; first [reflexivity | lia]. }
  assert (EST : br_stream (q_br q1) = bytes_bits REST)
    by (rewrite EBR; exact (zr_br_stream_at [b0; b1] REST 0)).
  assert (Hdec1 : dec_stream_from_strict (br_stream (q_br q1))
                    (ob_slice (q_ob q1) 0 (o_put (q_ob q1)))
                  = Some (x, remb ++ bytes_bits (be32 ad))).
  { rewrite EST. unfold REST.
    rewrite w2_bytes_bits_app.
    replace (ob_slice (q_ob q1) 0 (o_put (q_ob q1))) with (@nil Z)
      by reflexivity.
    exact (DecappStrict.dec_stream_from_strict_app _ _ _ _ _
             (Decapp.bytes_bits_mod8 _) EDS). }
  (* THE SELECTION — the head proof, posed here *)
  pose proof BsAsm14.zr_body_select_holds14 as HselC.
  destruct (HselC zr_ic q1 x (remb ++ bytes_bits (be32 ad))
              HCfl Hentry1 ltac:(reflexivity) Hdec1 ltac:(exact Hcap))
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl'
        & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hws' & Hwh' & Hsn' & Hha'
        & Hbud' & Hck' & Htot').
  destruct (Q6TailPos14.zr_zl_tail_pos14 q' remb ad
              ltac:(rewrite Hwr'; reflexivity)
              ltac:(rewrite Hfl'; reflexivity)
              Hm' Hl' Hwf' Hha'
              ltac:(rewrite Hout', Hsum; unfold q1, zrq; cbn; lia)
              Hrem
              Hpadb
              HAD
              ltac:(rewrite Hfl', Hck', HS;
                    replace (h_flags (s_hdr (q_st q1))) with 0
                      by reflexivity;
                    replace (h_check (s_hdr (q_st q1)))
                      with (adler32_z 0 true []) by reflexivity;
                    unfold upd_check;
                    change (0 =? 0) with true; cbv iota;
                    rewrite Htm; unfold adler_init; reflexivity)
              ltac:(rewrite Hfl', Hck';
                    replace (h_flags (s_hdr (q_st q1))) with 0
                      by reflexivity;
                    replace (h_check (s_hdr (q_st q1)))
                      with (adler32_z 0 true []) by reflexivity;
                    unfold upd_check;
                    change (0 =? 0) with true; cbv iota;
                    exact (Q6TailPos.adler32_z_nil_fix _ adval_init)))
    as (n & q2 & HL & Hret2 & Hmd2 & Hwsz2).
  (* compose the run *)
  assert (HIall : inf_iter14 (1 + k) zr_ic
                    (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap)
                  = Some q').
  { rewrite (inf_iter14_add 1 k zr_ic _ q1 HI1). exact HI. }
  pose proof (zr_iterloop_compose14 (1 + k) zr_ic _ q' n _ HIall HL) as HC.
  (* resolve the driver's loop *)
  pose proof Hrun as HrunG.
  unfold inflate_model14 in Hrun.
  cbv beta zeta in Hrun.
  replace (g_state_null A || g_out_null A
           || g_in_null A && negb (g_avail_in A =? 0))%bool
    with false in Hrun by reflexivity.
  cbv beta iota in Hrun.
  rewrite E0, EC in Hrun.
  destruct (inf_loop14
              (inf_fuel (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap))
              zr_ic (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap))
    as [s|] eqn:ELOOP;
    [| discriminate Hrun].
  assert (Es : s = InfLeave q2)
    by (exact (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC)).
  subst s.
  cbv beta iota in Hrun.
  destruct (inf_leave zr_ic q2) as [q3 r0] eqn:ELV.
  cbv beta iota in Hrun.
  injection Hrun as Hr. subst r.
  destruct (zr_leave_done_fin zr_ic q2 ltac:(reflexivity) Hret2 Hmd2
              ltac:(rewrite Hwsz2, Hws'; reflexivity))
    as (Hr3 & _).
  rewrite ELV in Hr3. cbn [snd] in Hr3. subst r0.
  rewrite HrunG.
  cbn [r_ret r_q].
  rewrite Z.eqb_refl.
  eexists. reflexivity.
Qed.

(* restore: importers of this file see the Zify default hook. *)
Ltac Zify.zify_pre_hook ::= idtac.

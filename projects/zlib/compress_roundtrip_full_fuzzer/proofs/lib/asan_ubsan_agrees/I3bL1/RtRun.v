(** * I3bL1.RtRun — RT's one call, from a loop that leaves at STREAM_END with all input read (              ,
                ;        I3b link 1). NEW.

    [rt_run_close]: if RT's loop at the fresh handle reaches a leave at Z_STREAM_END with nothing left in the bit
    reader and the output X, then the call returns (Z_STREAM_END, |enc|, _, _, X). The driver's own fuel is resolved
    by totality ([GtInfTotal.inflate_model_total_reach] from the fresh handle) plus uniqueness, as
    Gap7WrappersD does; the leave keeps the reader and the output ([RtTail]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsIn plain_halts.Spec.PngModel.Inflate ubsan_agrees.Spec.PngModel.StepReach ubsan_agrees.Spec.PngModel.DynTblOkHolds.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Q6AsmSupport OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GtInfTotal.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require I3Init I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.I3bL1 Require RtTail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.GtInfTotal14 plain_halts.Q6AsmSupport14 plain_halts.Spec.PngModel.Inflate14 plain_halts.ZRepro14.                                    

Local Open Scope Z_scope.

Lemma rt_run_close : forall iwb enc n K qL X,
  I3Init.iwb_ok iwb -> Forall (fun b => 0 <= b < 256) enc -> zlen enc <= 4294967290 -> 0 <= n <= 4294967295 ->
  inf_loop14 K (inf_ctx (I3Top.rt_argsW iwb enc n)) (inf_st0 (I3Top.rt_argsW iwb enc n)) = Some (InfLeave qL) ->
  q_ret qL = Z_STREAM_END -> br_have (q_br qL) = 0 -> ob_slice (q_ob qL) 0 (o_put (q_ob qL)) = X ->
  exists s' z', ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n
                = Some (Z_STREAM_END, ZIface.zlength enc, s', z', X).
Proof.
  intros iwb enc n K qL X Hok HBy Hlen Hn HL Hret Hhave HX.
  set (a := I3Top.rt_argsW iwb enc n) in *.
  assert (HR : ReachSt (inf_st0 a)).
  { apply (reach_entry_fresh (I3Top.rt_zW iwb) (I3Top.rt_stW iwb) iwb a (proj1 (I3Top.W_facts iwb Hok))).
    - reflexivity.
    - exact (zlist_bytes enc HBy).
    - unfold a, I3Top.rt_argsW, I3Top.rt_argsW'. cbn [g_avail_in]. unfold zlen in *. lia.
    - unfold a, I3Top.rt_argsW, I3Top.rt_argsW'. cbn [g_avail_out]. lia.
    - intros j. unfold a, I3Top.rt_argsW, I3Top.rt_argsW'. cbn [g_outbuf]. cbv [zzero zconst]. lia. }
  destruct (inflate_model_total_reach14 DynTblOk_holds a eq_refl eq_refl eq_refl HR) as (r & Hrun & _).
  unfold inflate_model14 in Hrun. cbv beta zeta in Hrun.
  replace (g_state_null a || g_out_null a || g_in_null a && negb (g_avail_in a =? 0))%bool
    with false in Hrun by reflexivity.
  cbv beta iota in Hrun.
  destruct (inf_loop14 (inf_fuel (inf_st0 a)) (inf_ctx a) (inf_st0 a)) as [s|] eqn:ELOOP; [|discriminate Hrun].
  assert (Es : s = InfLeave qL) by exact (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HL).
  subst s.
  rewrite I3Top.rt_callW_eq.
  change (I3Top.rt_argsW' (I3Top.rt_zW iwb) (I3Top.rt_stW iwb) enc n) with a.
  rewrite ELOOP. cbv beta iota.
  assert (HW : n_walloc (inf_ctx a) = true) by reflexivity.
  pose proof (RtTail.leave_ret (inf_ctx a) qL HW Hret) as R1.
  pose proof (RtTail.leave_br (inf_ctx a) qL HW) as R2.
  pose proof (RtTail.leave_ob (inf_ctx a) qL HW) as R3.
  destruct (inf_leave (inf_ctx a) qL) as [q' r'] eqn:EL.
  cbn [fst snd] in R1, R2, R3.
  exists (q_st q'), (q_z q').
  rewrite R1, R2, R3, Hhave, HX.
  replace (zlen enc - 0) with (ZIface.zlength enc) by (unfold ZIface.zlength, zlen; lia).
  reflexivity.
Qed.

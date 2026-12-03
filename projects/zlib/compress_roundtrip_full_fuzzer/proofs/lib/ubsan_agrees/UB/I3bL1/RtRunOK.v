(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * I3bL1.RtRunOK — piece (b3) of IH3 (iii), part 3: RT's one call from a loop that leaves at Z_OK with all
    input read (pc-inflate,           ;       ). As I3bL1/RtRun.rt_run_close (              ), with the leave's
    code read through ZReproL0E.zr_leave_shape: a Z_OK leave answers Z_OK, or Z_BUF_ERROR when it made no
    progress. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.StepReach.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.DynTblOkHolds.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZRepro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproL0E.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.GtInfTotal.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.GtInfTotal14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZRepro14.                                    

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma leave_ret_ok : forall c q0, n_walloc c = true -> q_ret q0 = Z_OK ->
  snd (inf_leave c q0) = Z_OK \/ snd (inf_leave c q0) = Z_BUF_ERROR.
Proof.
  intros c q0 HW Hr. rewrite (proj1 (zr_leave_shape c q0 HW)). cbv zeta.
  change (q_ret (q_restore q0)) with (q_ret q0). rewrite Hr.
  destruct (_ && _)%bool; [right | left]; reflexivity.
Qed.

Lemma rt_run_close_ok : forall iwb enc n K qL X,
  I3Init.iwb_ok iwb -> Forall (fun b => 0 <= b < 256) enc -> zlen enc <= (rt_bud - 6) -> 0 <= n <= (rt_bud - 1) ->
  inf_loop14 K (inf_ctx (I3Top.rt_argsW iwb enc n)) (inf_st0 (I3Top.rt_argsW iwb enc n)) = Some (InfLeave qL) ->
  q_ret qL = Z_OK -> br_have (q_br qL) = 0 -> ob_slice (q_ob qL) 0 (o_put (q_ob qL)) = X ->
  exists s' z' rc, ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n
                   = Some (rc, ZIface.zlength enc, s', z', X) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).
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
  pose proof (leave_ret_ok (inf_ctx a) qL HW Hret) as R1.
  pose proof (RtTail.leave_br (inf_ctx a) qL HW) as R2.
  pose proof (RtTail.leave_ob (inf_ctx a) qL HW) as R3.
  destruct (inf_leave (inf_ctx a) qL) as [q' r'] eqn:EL.
  cbn [fst snd] in R1, R2, R3.
  exists (q_st q'), (q_z q'), r'.
  rewrite R2, R3, Hhave, HX.
  replace (zlen enc - 0) with (ZIface.zlength enc) by (unfold ZIface.zlength, zlen; lia).
  split; [reflexivity | exact R1].
Qed.

End RtBudS.

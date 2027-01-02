(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePushGuardA InflatePushCursorAccessA
  InflatePushCursorFrameA InflatePushCursorLayoutA InflatePushLastStoreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
Import ListNotations.
Local Open Scope Z_scope.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushGuardA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.

Local Lemma stack_word m lo hi a : stk psegsAS m lo hi -> lo<=a -> a+8<=hi ->
  exists v,rw_cells psegsAS m a [C8 v].
Proof.
  intros stack low high. destruct (FreeFrameBand.stack_bytes psegsAS m lo hi a 8 stack low high) as (bs & data).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.c8_of_CB _ _ _ data) as (v & word & _);now exists v.
Qed.

Local Lemma read_shadow m p : rw_cells psegsAS m p [C1 (Z_to_bv 8 0)] ->
  ov_read_bytes psegsAS m (wz p) 1=Some [Z_to_bv 8 0].
Proof.
  intro cell. pose proof (rw_cells_read _ _ _ _ O _ cell eq_refl) as read.
  change (ov_read_bytes psegsAS m (wz (p+0)) 1=Some [Z_to_bv 8 0]) in read;now rewrite Z.add_0_r in read.
Qed.
Local Ltac shadow_at addr :=
  lazymatch goal with |- evtFA _ _ _ (MS _ _ _ _ _ ?mx _) =>
    match goal with h:rw_cells _ mx addr [C1 _] |- _ => pose proof (read_shadow _ _ h) end
  end.

Section Prefix.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (Q:machine_state->Prop)
  (m:mem) (pv inp outp x:Z) (bytes:list Z) (cap fl:N) (s9 s10:word)
  (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let size:=zlength bytes.
Let dst:=InflatePushCursorFrameA.write_fields (InflatePushCursorLayoutA.prefix F pv inp outp bytes cap) m.
Definition at_read :=
  MS (arm_regsSA F FB (wz size) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz x) (wz (Z.of_N fl)) a2 a3 a4 a5 a6 a7
    (wz pv) (wz Guard.input_base) (wz Guard.output_base) s9 s10 (wz SHB) t3 t4 t5 t6) fr
    (wz (addr! (AddrAS.f_dsl_step+0x45c4))) fc None m (seg_rom psegsAS).
Theorem walk :
  InflatePushCursorAccessA.ready R m pv -> ATOP<=sp -> 0<=sp -> sp+120<2^47 -> mem_inv psegsAS m ->
  stk psegsAS m sp (sp+120) -> rng R sp 120 -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz inp)] -> rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz outp)] ->
  
  (forall old y2 y3 y4 y5 y6 y7,rw_cells psegsAS dst (pv+32) [C4 old] -> 
   evtFA psegsAS R Q (InflatePushLastStoreA.before_calculation F dst pv x fl (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) (wz size) ra t0 t1 t2 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 fr fc)) ->
  evtFA psegsAS R Q at_read.
Proof.
  intros (region & aligned & access & (ni & ai & no & ao & ci & cn & co & ca) & shadow)
    top low high valid stack stack_range image global_in global_out  next.
  pose proof (Block.ablk_lin _ _ region) as (above_image & positive & stream_end & upper).
  pose proof (Block.ablk_disj_band _ _ region) as band.
  unfold Block.AIMG_HI,Block.KLS in *. pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
  destruct (shadow 0 ltac:(lia) eq_refl) as [r0 q0];rewrite Z.add_0_r in r0,q0.
  destruct (shadow 8 ltac:(lia) eq_refl) as [r8 q8].
  destruct (shadow 24 ltac:(lia) eq_refl) as [r24 q24].
  destruct (shadow 32 ltac:(lia) eq_refl) as [r32 q32]. clear shadow.
  assert (apart:shadow_of (pv+32)+1<=pv \/ pv+112<=shadow_of pv) by
    (unfold shadow_of,SHB;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (below:forall k,0<=k<=32 -> 0<=shadow_of (pv+k)<sp) by
    (intros k bound;unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (ordered:forall k,0<=k<=32 -> shadow_of pv<=shadow_of (pv+k)<=shadow_of (pv+32)) by
    (intros k bound;unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  pose proof (below 0 ltac:(lia)) as b0;rewrite Z.add_0_r in b0.
  pose proof (below 8 ltac:(lia));pose proof (below 24 ltac:(lia));pose proof (below 32 ltac:(lia)).
  pose proof (ordered 8 ltac:(lia));pose proof (ordered 24 ltac:(lia));clear ordered below band.
  assert (word:forall off,0<=off<=112 -> exists v,rw_cells psegsAS m (sp+off) [C8 v]) by
    (intros off bound;apply (stack_word _ sp (sp+120));[exact stack|lia|lia]).
  destruct (word 24 ltac:(lia));destruct (word 32 ltac:(lia));destruct (word 40 ltac:(lia));destruct (word 48 ltac:(lia));
    destruct (word 56 ltac:(lia));destruct (word 64 ltac:(lia));destruct (word 72 ltac:(lia)). destruct (word 80 ltac:(lia)). clear word stack.
  unfold at_read, arm_regsSA, InflatePushLastStoreA.before_calculation,Guard.input_base,Guard.output_base in *.
  unfold dst,InflatePushCursorLayoutA.prefix,InflatePushCursorLayoutA.writes in next.
  cbn [removelast InflatePushCursorFrameA.write_fields] in next.
  unfold Guard.output_base in next.
  replace (wa (pv)) with (wa ((pv)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+8)) with (wa ((pv+8)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+24)) with (wa ((sp+24)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+24)) with (wa ((pv+24)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+40)) with (wa ((sp+40)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+56)) with (wa ((sp+56)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+64)) with (wa ((sp+64)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+80)) with (wa ((sp+80)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+72)) with (wa ((sp+72)+0)) in next by now rewrite Z.add_0_r.
  unfold sp,size,shadow_of in *.
  do 2 zstep. shadow_at (Z.shiftr pv 3+SHB). do 2 zstep. try brF_t taken.
  do 5 zstep. shadow_at (Z.shiftr (pv+8) 3+SHB). do 2 zstep. try brF_t taken2.
  do 4 zstep. shadow_at (Z.shiftr (pv+24) 3+SHB). do 2 zstep. try brF_t taken3.
  do 6 zstep. shadow_at (Z.shiftr (pv+32) 3+SHB). do 2 zstep. try brF_t taken4. do 5 zstep.
  eapply next;eassumption.
Qed.
End Prefix.

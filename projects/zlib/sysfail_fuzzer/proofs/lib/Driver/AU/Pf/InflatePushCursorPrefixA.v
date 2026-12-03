(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushGuardA InflatePushCursorAccessA
  InflatePushCursorFrameA InflatePushCursorLayoutA InflatePushLastStoreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
Import ListNotations.
Local Open Scope Z_scope.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.

Local Lemma stack_word m lo hi a : stk psegsAUS m lo hi -> lo<=a -> a+8<=hi ->
  exists v,rw_cells psegsAUS m a [C8 v].
Proof.
  intros stack low high. destruct (FreeFrameBand.stack_bytes psegsAUS m lo hi a 8 stack low high) as (bs & data).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.c8_of_CB _ _ _ data) as (v & word & _);now exists v.
Qed.

Local Lemma read_shadow m p : rw_cells psegsAUS m p [C1 (Z_to_bv 8 0)] ->
  ov_read_bytes psegsAUS m (wz p) 1=Some [Z_to_bv 8 0].
Proof.
  intro cell. pose proof (rw_cells_read _ _ _ _ O _ cell eq_refl) as read.
  change (ov_read_bytes psegsAUS m (wz (p+0)) 1=Some [Z_to_bv 8 0]) in read;now rewrite Z.add_0_r in read.
Qed.
Local Ltac shadow_at addr :=
  lazymatch goal with |- evtFA _ _ _ (MS _ _ _ _ _ ?mx _) =>
    match goal with h:rw_cells _ mx addr [C1 _] |- _ => pose proof (read_shadow _ _ h) end
  end.

Section Prefix.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (Q:machine_state->Prop)
  (m:mem) (pv inp outp x:Z) (bytes:list Z) (cap fl:N) (s8:word)
  (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F. Let size:=zlength bytes.
Let dst:=InflatePushCursorFrameA.write_fields (InflatePushCursorLayoutA.prefix F pv inp outp bytes cap) m.
Definition at_read :=
  MS (arm_regsSAU F FB (wz size) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz x) a1 a2 a3 a4 a5 a6 a7
    (wz pv) (wz Guard.input_base) s8 (wz Guard.output_base) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr
    (wz (addr! (AddrAUS.f_dsl_step+0x191c))) fc None m (seg_rom psegsAUS).
Theorem walk :
  InflatePushCursorAccessA.ready R m pv -> ATOP<=sp -> 0<=sp -> sp+120<2^47 -> mem_inv psegsAUS m ->
  stk psegsAUS m sp (sp+120) -> rng R sp 120 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz inp)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  rw_cells psegsAUS m (sp+80) [C8 (wz (Z.of_N cap))] ->
  (forall old y1 y2 y3 y4 y5 y6 y7,rw_cells psegsAUS dst (pv+32) [C4 old] -> rw_cells psegsAUS dst (sp+80) [C8 (wz (Z.of_N cap))] ->
   evtFA psegsAUS R Q (InflatePushLastStoreA.before_calculation F dst pv x (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz size) s8 ra t0 t1 t2 y1 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 fr fc)) ->
  evtFA psegsAUS R Q at_read.
Proof.
  intros (region & aligned & access & (ni & ai & no & ao & ci & cn & co & ca) & shadow)
    top low high valid stack stack_range image global_in global_out saved_cap next.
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
  assert (word:forall off,0<=off<=112 -> exists v,rw_cells psegsAUS m (sp+off) [C8 v]) by
    (intros off bound;apply (stack_word _ sp (sp+120));[exact stack|lia|lia]).
  destruct (word 24 ltac:(lia));destruct (word 32 ltac:(lia));destruct (word 40 ltac:(lia));destruct (word 48 ltac:(lia));
    destruct (word 56 ltac:(lia));destruct (word 64 ltac:(lia));destruct (word 72 ltac:(lia)).  clear word stack.
  unfold at_read, arm_regsSAU, InflatePushLastStoreA.before_calculation,Guard.input_base,Guard.output_base in *.
  unfold dst,InflatePushCursorLayoutA.prefix,InflatePushCursorLayoutA.writes in next.
  cbn [removelast InflatePushCursorFrameA.write_fields] in next.
  unfold Guard.output_base in next.
  replace (wa (pv)) with (wa ((pv)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+72)) with (wa ((sp+72)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+8)) with (wa ((pv+8)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+24)) with (wa ((sp+24)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+32)) with (wa ((sp+32)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+40)) with (wa ((sp+40)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+48)) with (wa ((sp+48)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+24)) with (wa ((pv+24)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+64)) with (wa ((sp+64)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (sp+56)) with (wa ((sp+56)+0)) in next by now rewrite Z.add_0_r.
  unfold sp,size,shadow_of in *.
  zstep. replace (Z.land pv 7) with 0 by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;lia).
  zstep. try brF_t aligned_branch. do 2 zstep. shadow_at (Z.shiftr pv 3+SHB). do 2 zstep. try brF_t taken.
  do 6 zstep. shadow_at (Z.shiftr (pv+8) 3+SHB). do 2 zstep. try brF_t taken2.
  do 4 zstep. shadow_at (Z.shiftr (pv+24) 3+SHB). do 2 zstep. try brF_t taken3.
  do 10 zstep. shadow_at (Z.shiftr (pv+32) 3+SHB). do 2 zstep. try brF_t taken4. zstep.
  eapply next;eassumption.
Qed.
End Prefix.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateNewByteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewRead1A DeflateNewRead2A DeflateNewRead3A DeflateNewRead4A DeflateNewRead5A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel DeflateNewOperands.
Module Ops := DeflateNewOperands.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Reads.
Context {rc:runConstT}.
Lemma run (Q:machine_state->Prop) (R:footprint) (m:word->option byte) (v:Z) (c:vmc) (P:list byte) (FR:bvmap 5 word) (fc:bv 32)
(x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
    VAT psegsAS m v c -> u8ro psegsAS m (mv_prog c) P -> mem_inv psegsAS m -> u8_pre v c P -> 0 < mv_prog_len c ->
    shz0 psegsAS m v VSIZE -> shz psegsAS m (mv_prog c) (mv_prog_len c) ->
    amem_rng v VSIZE -> amem_rng (mv_prog c) (mv_prog_len c) ->
    rng R v VSIZE -> rng R (shadow_of v) (Z.of_nat (nshz v VSIZE)) ->
    rng R (mv_prog c) (mv_prog_len c) -> rng R (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))) ->
    (forall m5 u10 u11 u12 u13 u14 u15, VAT psegsAS m5 v (Ops.after 5 c) -> munch [(v+16,v+24)] m m5 -> wmono psegsAS m m5 -> mem_inv psegsAS m5 ->
      evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 u10 u11 u12 u13 u14 u15 x16 x17 x18 x19 (wz (v)) x21 (wz (Ops.value 0 c P mod 12-2)) (wz (Ops.value 1 c P mod 11)) (wz (Ops.value 2 c P mod 6)) x25 (wz (DeflateNewModel.width (Ops.value 3 c P mod 8) (Ops.value 4 c P mod 3))) (wz (SHB)) x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3810))) fc None m5 (seg_rom psegsAS))) ->
    evtF psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (v)) x21 x22 x23 x24 x25 x26 (wz (SHB)) x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x14f8))) fc None m (seg_rom psegsAS)).
Proof.
  intros vat pb mi pre len zv zp vm pm vr vs pr ps done.
  assert (shadow16 : Z.shiftr (v+16) 3+SHB=Z.shiftr v 3+SHB+2) by (rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  eapply (DeflateNewRead1A.read Q R m v c P);first [assumption|solve [unfold u8_pre,Ops.step in *;assumption]|idtac].
  intros m1 u11 u14 u15 vat1 pb1 mi1 zv1 zp1 w1 mono1.
  set (c1:=set_pc c (u8_pc c)) in *.
  pose proof (u8_pre_next v c P pre) as pre1. fold c1 in pre1.
  rewrite <-shadow16. rename u11 into a11_1, u14 into a14_1, u15 into a15_1.
  eapply (DeflateNewRead2A.read Q R m1 v c1 P);first [assumption|solve [unfold u8_pre,Ops.step in *;assumption]|idtac].
  intros m2 u11 u14 u15 vat2 pb2 mi2 zv2 zp2 w2 mono2.
  set (c2:=set_pc c1 (u8_pc c1)) in *.
  pose proof (u8_pre_next v c1 P pre1) as pre2. fold c2 in pre2.
  rewrite <-shadow16. rename u11 into a11_2, u14 into a14_2, u15 into a15_2.
  eapply (DeflateNewRead3A.read Q R m2 v c2 P);first [assumption|solve [unfold u8_pre,Ops.step in *;assumption]|idtac].
  intros m3 u11 u14 u15 vat3 pb3 mi3 zv3 zp3 w3 mono3.
  set (c3:=set_pc c2 (u8_pc c2)) in *.
  pose proof (u8_pre_next v c2 P pre2) as pre3. fold c3 in pre3.
  rewrite <-shadow16. rename u11 into a11_3, u14 into a14_3, u15 into a15_3.
  eapply (DeflateNewRead4A.read Q R m3 v c3 P);first [assumption|solve [unfold u8_pre,Ops.step in *;assumption]|idtac].
  intros m4 u11 u14 u15 vat4 pb4 mi4 zv4 zp4 w4 mono4.
  set (c4:=set_pc c3 (u8_pc c3)) in *.
  pose proof (u8_pre_next v c3 P pre3) as pre4. fold c4 in pre4.
  rewrite <-shadow16. rename u11 into a11_4, u14 into a14_4, u15 into a15_4.
  eapply (DeflateNewRead5A.read Q R m4 v c4 P FR fc (u8_val c3 P mod 8));
    [exact vat4|exact pb4|exact mi4|exact pre4|exact len|exact zv4|exact zp4|exact vm|exact pm|exact vr|exact vs|exact pr|exact ps|exact (Z.mod_pos_bound _ 8 eq_refl)|].
  intros m5 u10 u11 u12 u13 u14 u15 vat5 pb5 mi5 zv5 zp5 w5 mono5.
  set (c5:=set_pc c4 (u8_pc c4)) in *.
  unfold Ops.value,Ops.step in done. cbn [Ops.after] in done.
  change (Ops.step c) with c1 in done. change (Ops.step c1) with c2 in done. change (Ops.step c2) with c3 in done.
  change (Ops.step c3) with c4 in done. change (Ops.step c4) with c5 in done.
  eapply (done m5 u10 u11 u12 u13 u14 u15 vat5);[| |exact mi5].
  - exact (munch_trans _ _ _ _ w1 (munch_trans _ _ _ _ w2 (munch_trans _ _ _ _ w3 (munch_trans _ _ _ _ w4 w5)))).
  - exact (wmono_trans _ _ _ _ mono1 (wmono_trans _ _ _ _ mono2 (wmono_trans _ _ _ _ mono3 (wmono_trans _ _ _ _ mono4 mono5)))).
Qed.
End Reads.

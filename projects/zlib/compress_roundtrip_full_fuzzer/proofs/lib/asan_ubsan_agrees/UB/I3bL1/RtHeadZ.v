(* UB twin of                 (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.RtHeadZ — RT's zlib header step at any windowBits that accepts it (              ,           ;
             I3b link 1).

    [rt_zl_head]: from the call's start state over [b0; b1] ++ rest at any RT state at HEAD with wrap 5 (zlib) or 7
    (auto-detect), hold and bits 0, and a window that is 0 (taken from the header) or at least CINFO + 8, a valid
    zlib header without FDICT takes ONE step to TYPE, two bytes in, with flags 0 and the adler start check.
    Gap7WrappersD.zr_zl_entry_pos's proof, the state's fields read from hypotheses instead of computed. *)
(* [14] (pc-inflate           , P2 of TrArms road (A)): RT14. rt_zl_head is stated at inf_step14 (1.4 inf_HEAD14:
   the window-size check before the wbits store); the statement is otherwise 1.3.1's, and so is the state it
   reaches. Only the window test of the proof changed. *)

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
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Codec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.   (* [14] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0C.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.DeclIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Gap7WrappersD.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

(** The call's start state ([I3Top.rt_q0_eqW]'s record). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition q0r (st : IState) (z : Strm) (enc : list Z) (n : Z) : InfSt :=
  {| q_st := st; q_z := z;
     q_br := {| br_in := zlist enc; br_have := zlen enc; br_next := 0; br_hold := 0; br_bits := 0 |};
     q_ob := {| o_buf := zzero; o_put := 0; o_left := n |};
     q_in := zlen enc; q_out := n; q_ret := Z_OK |}.

Lemma rt_zl_head : forall c st z b0 b1 rest n,
  h_mode (s_hdr st) = M_HEAD -> s_hold st = 0 -> s_bits st = 0 ->
  (h_wrap (s_hdr st) = 5 \/ h_wrap (s_hdr st) = 7) ->
  (w_wbits (s_win st) = 0 \/ Z.shiftr b0 4 + 8 <= w_wbits (s_win st) <= 15) ->
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  ZlibHeaderOk b0 b1 ->
  exists q1,
    inf_step14 c (q0r st z ([b0; b1] ++ rest) n) = InfCont q1
    /\ h_mode (s_hdr (q_st q1)) = M_TYPE
    /\ q_br q1 = {| br_in := zlist ([b0; b1] ++ rest); br_have := zlen rest; br_next := 2;
                    br_hold := 0; br_bits := 0 |}
    /\ q_ob q1 = {| o_buf := zzero; o_put := 0; o_left := n |}
    /\ q_in q1 = zlen ([b0; b1] ++ rest) /\ q_out q1 = n /\ q_ret q1 = Z_OK
    /\ h_wrap (s_hdr (q_st q1)) = h_wrap (s_hdr st)
    /\ h_flags (s_hdr (q_st q1)) = 0
    /\ h_check (s_hdr (q_st q1)) = adler32_z 0 true []
    /\ h_last (s_hdr (q_st q1)) = h_last (s_hdr st)
    /\ h_total (s_hdr (q_st q1)) = h_total (s_hdr st)
    /\ w_whave (s_win (q_st q1)) = w_whave (s_win st)
    /\ w_wsize (s_win (q_st q1)) = w_wsize (s_win st)
    /\ t_sane (s_tab (q_st q1)) = t_sane (s_tab st)
    /\ u_offset (s_cur (q_st q1)) = u_offset (s_cur st).
Proof.
  intros c st z b0 b1 rest n Hm Hh Hb Hwr Hwb Hb0 Hb1 HOK.
  destruct HOK as (HCM & HCINFO & HCHK & HFD).
  unfold u8 in HCM, HCINFO, HCHK.
  rewrite (Z.mod_small b0 256) in HCM, HCINFO, HCHK by lia.
  rewrite (Z.mod_small b1 256) in HCHK by lia.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen ([b0; b1] ++ rest) = 2 + zlen rest).
  { rewrite zlen_app. unfold zlen. cbn [length]. lia. }
  assert (Hlen' : zlen (b0 :: b1 :: rest) = 2 + zlen rest) by exact Hlen.
  assert (Hw0 : (h_wrap (s_hdr st) =? 0) = false) by (destruct Hwr as [E|E]; rewrite E; reflexivity).
  assert (Hw1 : (Z.land (h_wrap (s_hdr st)) 1 =? 0) = false) by (destruct Hwr as [E|E]; rewrite E; reflexivity).
  assert (Hmag : (b0 + b1 * 256 =? 35615) = false).
  { apply Z.eqb_neq. intro E. assert (E0 : b0 = 31) by lia. subst b0. discriminate HCM. }
  unfold inf_step14, q_mode. cbn [q0r q_st]. rewrite Hm. cbv iota.
  unfold inf_HEAD14. cbv zeta. cbn [q0r q_st q_br]. rewrite Hw0. cbv beta iota.
  match goal with |- context [inf_nb 16 ?br] =>
    replace br with {| br_in := zlist ([b0; b1] ++ rest);
                       br_have := zlen ([b0; b1] ++ rest);
                       br_next := 0; br_hold := 0; br_bits := 0 |}
      by reflexivity end.
  rewrite inf_nb_pull2 by lia.
  replace (zlist ([b0; b1] ++ rest) 0) with b0 by reflexivity.
  replace (zlist ([b0; b1] ++ rest) (0 + 1)) with b1 by reflexivity.
  cbn [br_hold br_bits br_in br_next br_have].
  rewrite (zr_hold2_val b0 b1).
  rewrite Hmag, andb_false_r. cbv beta iota.
  rewrite Hw1. cbn [orb].
  (* FCHECK *)
  match goal with |- context [if negb (?T =? 0) then _ else _] =>
    destruct (Z.eqb_spec T 0) as [EF|EF] end.
  2:{ exfalso. apply EF.
      unfold br_bits_of. cbn [br_hold].
      rewrite (zr_hold2_land255 b0 b1 Hb0 Hb1).
      rewrite (zr_hold2_shr8 b0 b1 Hb0 Hb1).
      rewrite Z.shiftl_mul_pow2 by lia.
      change (2 ^ 8) with 256.
      exact HCHK. }
  cbn [negb].
  (* CM *)
  match goal with |- context [if negb (?C =? Z_DEFLATED) then _ else _] =>
    destruct (Z.eqb_spec C Z_DEFLATED) as [EC|EC] end.
  2:{ exfalso. apply EC.
      unfold br_bits_of. cbn [br_hold].
      rewrite (zr_hold2_land15 b0 b1 Hb0 Hb1).
      unfold Z_DEFLATED.
      rewrite <- HCM.
      change 15 with (Z.ones 4).
      rewrite Z.land_ones by lia.
      change (2 ^ 4) with 16. reflexivity. }
  cbn [negb]. cbv zeta.
  unfold br_dropbits. cbn [br_hold br_bits].
  rewrite (zr_hold2_shr4 b0 b1 Hb0 Hb1).
  unfold br_bits_of. cbn [br_hold].
  rewrite (zr_hold2_cinfo b0 b1 Hb0 Hb1).
  assert (HCsh : b0 / 16 = Z.shiftr b0 4)
    by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (HFD0 : Z.land (b0 / 16 + b1 * 16) 512 = 0).
  { apply (zr_hold2_fdict b0 b1 Hb0 Hb1).
    unfold u8. rewrite (Z.mod_small b1 256) by lia.
    unfold u8 in HFD. rewrite (Z.mod_small b1 256) in HFD by lia. exact HFD. }
  (* the window test, at both window cases ([14] 1.4 checks the window size FIRST and stores wbits := len only
     after it; at wbits 0 the check is len > 15 alone) *)
  destruct Hwb as [Hwb|Hwb].
  - rewrite Hwb. change (0 =? 0) with true. cbn [negb andb]. rewrite Bool.orb_false_r.
    match goal with |- context [if ?T1 then _ else _] =>
      lazymatch T1 with Z.ltb 15 _ => replace T1 with false end end.
    2:{ symmetry. apply Z.ltb_ge. cbn. lia. }
    cbv beta iota.
    rewrite HFD0. change (0 =? 0) with true. cbv beta iota.
    eexists. split; [reflexivity|].
    cbn. repeat split; try reflexivity; try lia.
    unfold br_initbits; cbn [br_in br_have br_next]; f_equal; lia.
  - assert (Hnz : (w_wbits (s_win st) =? 0) = false) by (apply Z.eqb_neq; lia).
    rewrite Hnz. cbn [negb andb]. cbv beta iota.
    match goal with |- context [if ?T1 || ?T2 then _ else _] =>
      replace T1 with false; [replace T2 with false|] end.
    2:{ symmetry. apply Z.ltb_ge. lia. }
    2:{ symmetry. apply Z.ltb_ge. lia. }
    cbn [orb]. cbv beta iota.
    rewrite HFD0. change (0 =? 0) with true. cbv beta iota.
    eexists. split; [reflexivity|].
    cbn. repeat split; try reflexivity; try lia.
    unfold br_initbits; cbn [br_in br_have br_next]; f_equal; lia.
Qed.

End RtBudS.

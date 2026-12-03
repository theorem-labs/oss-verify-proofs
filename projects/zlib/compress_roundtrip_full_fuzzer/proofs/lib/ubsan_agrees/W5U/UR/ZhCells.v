(** * W5U.UR.ZhCells —         (          , ZTOPU: the UBSan driver chain).  NEW.
    The relocated driver chain (W5U/UR) keeps plain's zl_statics (W5U/UR/Zlib_iface: relro, GOT, mrepl). W5U/U's
    zl_statics, which the instance's env (ZL2W/RtEnvLXU) reads, has one more conjunct: 16 rw bytes at
    W5U/U/Zlib_iface.ZH_STATICS =        . On this image that address lies inside cli.c's read stage [       ,        )
    (a carried gzio constant), so it cannot be carried through the read loop by agreement. It needs no carrying:
    segment 3 is writable and its          bytes cover the range, so those 16 bytes are readable and writable in EVERY
    memory (a written byte is m a = Some b, an unwritten one the segment's).
    - [zh_cells_any]: the ZH conjunct in every memory;
    - [zl_statics_U_of_UR] / [zl_statics_UR_of_U]: the two zl_statics agree up to it (the relro / GOT / mrepl
      constants are equal in the two Zlib_iface texts). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_main_A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
From Stdlib Require PrimString PrimInt63 Uint63.
Local Notation psegs := RtImageU.rtu_psegs.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module ZU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface expanded *)
(* kitfix4 alias stage: Module ZR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface expanded *)

Notation mem := (word -> option byte).

Module ZH_CELLS__.
Import PrimInt63 Uint63.
(** Drv_main_A's PERF_HEX__.stk_of_seg__ without its "m a = None" premise: a written byte is read back as written *)
Lemma stk_of_seg_any__ : forall segs (m : word -> option byte) (seg : Segment) (c : PrimString.string) (lo hi : Z),
  (0 <= lo)%Z -> (hi <= 2^64)%Z ->
  (forall a : Z, (lo <= a < hi)%Z -> find_segment segs a 1 = Some seg) ->
  seg_readable seg = true -> seg_writable seg = true -> seg_bytes seg = [c] ->
  (Z.of_N (seg_base seg) <= lo)%Z ->
  (2 * (hi - Z.of_N (seg_base seg)) <= Uint63.to_Z (PrimString.length c))%Z ->
  PERF_HEX__.hex_all_z__ c (2 * (lo - Z.of_N (seg_base seg))) (Z.to_nat (2 * (hi - lo))) = true ->
  stk segs m lo hi.
Proof.
  intros segs m seg c lo hi L0 H64 FS RD WR SB BL LEN HX.
  split; [exact L0|]. split; [exact H64|]. intros a Ha.
  assert (Ua : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  destruct (m (wa a)) as [b0|] eqn:Hm.
  { split; [unfold wview; rewrite Hm; discriminate| exists b0; unfold mrd; rewrite Hm; reflexivity]. }
  remember (Z.to_N (a - Z.of_N (seg_base seg))) as off eqn:Hoff.
  assert (Eoff : Z.of_N off = (a - Z.of_N (seg_base seg))%Z) by (rewrite Hoff; rewrite Z2N.id by lia; reflexivity).
  assert (KEY : exists b, segment_byte_at [c] off = Some b).
  { cbn [segment_byte_at].
    assert (LT : (off <? Z.to_N (Uint63.to_Z (PrimString.length c) / 2))%N = true).
    { apply N.ltb_lt. apply N2Z.inj_lt. rewrite Eoff, Z2N.id by (apply Z.div_pos; [apply Uint63.to_Z_bounded| lia]).
      cut (a - Z.of_N (seg_base seg) + 1 <= Uint63.to_Z (PrimString.length c) / 2)%Z; [lia|].
      apply Z.div_le_lower_bound; lia. }
    rewrite LT. apply PERF_HEX__.hex_byte_at_some__.
    - rewrite Eoff. lia.
    - apply (PERF_HEX__.hex_all_z_spec__ c _ _ HX). rewrite Eoff, Z2Nat.id by lia. lia.
    - apply (PERF_HEX__.hex_all_z_spec__ c _ _ HX). rewrite Eoff, Z2Nat.id by lia. lia. }
  destruct KEY as [b KEY].
  split.
  - unfold wview. rewrite Hm, Ua, (FS a Ha), WR, SB. rewrite <- Hoff, KEY. discriminate.
  - exists b. unfold mrd. rewrite Hm. unfold seg_rom, memory_read. rewrite Ua, (FS a Ha), RD, SB. rewrite <- Hoff.
    change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite KEY. reflexivity.
Qed.
End ZH_CELLS__.

Lemma zh_stk_any : forall m : mem, stk psegs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.ZH_STATICS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.ZH_STATICS + 16).
Proof.
  intros m. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.ZH_STATICS.
  apply (ZH_CELLS__.stk_of_seg_any__ psegs m Tgt_compress_roundtrip_full_fuzzer_ubsan_segment_003
           Tgt_compress_roundtrip_full_fuzzer_ubsan_seg_bytes_003).
  - lia.
  - lia.
  - intros a Ha. apply find_seg3__. lia.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn. lia.
  - apply Z.leb_le. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma two_c8_of_stk_any : forall (m : mem) a, 0 <= a -> a + 16 <= 2 ^ 64 -> stk psegs m a (a + 16) ->
  exists w1 w2 : word, rw_cells psegs m a [C8 w1; C8 w2].
Proof.
  intros m a A0 A1 S.
  destruct S as (_ & _ & S).
  pose (rd := fun i : Z => match mrd psegs m (wa (a + i)) with Some b => b | None => Z_to_bv 8 0 end).
  assert (RD : forall i : Z, 0 <= i < 16 -> mrd psegs m (wa (a + i)) = Some (rd i)).
  { intros i Hi. destruct (S (a + i) ltac:(lia)) as [_ [b Hb]]. unfold rd. rewrite Hb. reflexivity. }
  exists (le_bytes_to_word [rd 0; rd 1; rd 2; rd 3; rd 4; rd 5; rd 6; rd 7]),
         (le_bytes_to_word [rd 8; rd 9; rd 10; rd 11; rd 12; rd 13; rd 14; rd 15]).
  split; [split|].
  - cbn. repeat split; exact I.
  - cbn [cells_bytes cbytes].
    rewrite (le8_le_bytes_to_word [rd 0; rd 1; rd 2; rd 3; rd 4; rd 5; rd 6; rd 7] eq_refl).
    rewrite (le8_le_bytes_to_word [rd 8; rd 9; rd 10; rd 11; rd 12; rd 13; rd 14; rd 15] eq_refl).
    rewrite app_nil_r. split; [exact A0|]. split; [cbn [length app]; lia|].
    intros i Hi. cbn [length app] in Hi.
    rewrite (RD (Z.of_nat i) ltac:(lia)).
    do 16 (destruct i as [|i]; [reflexivity|]).
    lia.
  - split; [exact A0|]. split; [cbn; lia|].
    intros i Hi. cbn in Hi. destruct (S (a + i) ltac:(lia)) as [W _]. exact W.
Qed.

Lemma zh_cells_any : forall m : mem, exists v1 v2 : word, rw_cells psegs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.ZH_STATICS [C8 v1; C8 v2].
Proof.
  intros m. apply two_c8_of_stk_any; [unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.ZH_STATICS; lia| unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.ZH_STATICS; lia| apply zh_stk_any].
Qed.

Lemma zl_statics_U_of_UR : forall m : mem, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.zl_statics m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.zl_statics m.
Proof.
  intros m (N1 & N2 & MR). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.zl_statics.
  split; [exact N1|]. split; [exact N2|]. split; [apply zh_cells_any| exact MR].
Qed.

Lemma zl_statics_UR_of_U : forall m : mem, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.zl_statics m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.zl_statics m.
Proof.
  intros m (N1 & N2 & _ & MR). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.zl_statics.
  split; [exact N1|]. split; [exact N2| exact MR].
Qed.

(** the env and the frame the fuzz call hands back (RtEnvLXU's, at W5U/U/Zlib_iface) read at the chain's
    W5U/UR/Zlib_iface: the same definitions but for zl_statics' ZH conjunct (the rest by conversion) *)
Section Env.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma lx_env_UR_of_U : forall m s OW LB sp tp B lo errv canary,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.lx_env m s OW LB sp tp B lo errv canary -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.lx_env m s OW LB sp tp B lo errv canary.
Proof.
  intros m s OW LB sp tp B lo errv canary (H1 & H2 & H3 & H4).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.lx_env. split; [exact H1|]. split; [exact H2|]. split; [exact (zl_statics_UR_of_U m H3)| exact H4].
Qed.

Lemma lx_pres_UR_of_U : forall LB SP X m m', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.lx_pres LB SP X m m' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.lx_pres LB SP X m m'.
Proof. intros LB SP X m m' H. exact H. Qed.
End Env.

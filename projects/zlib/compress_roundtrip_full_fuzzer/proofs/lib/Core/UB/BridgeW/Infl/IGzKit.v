(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                       (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * BridgeM.Infl.IGzKit — facts the gzip header pairs read (       ,           , R2 B1). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmHeadKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** NEEDBITS(16) from an empty accumulator pulls exactly two bytes. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma nb16_0 : forall b b', ZBitsIn.br_bits b = 0 -> UB.Spec.PngModel.Inflate.inf_nb 16 b =
  UB.Spec.PngModel.Inflate.NBOk b' ->
  ZBitsIn.br_next b' = ZBitsIn.br_next b + 2 /\ ZBitsIn.br_bits b' = 16
  /\ ZBitsIn.br_hold b' = ZBitsIn.br_hold b + ZBitsIn.br_in b (ZBitsIn.br_next b) + Z.shiftl (ZBitsIn.br_in b
    (ZBitsIn.br_next b + 1)) 8.
Proof.
  intros [bin bh bn bho bb] b' H0 E. cbn [ZBitsIn.br_bits] in H0. subst bb.
  unfold UB.Spec.PngModel.Inflate.inf_nb in E. change (Z.to_nat 16) with (S (S (S 13))) in E.
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 <? 16) with true in E. cbv iota in E.
  unfold ZBitsIn.br_pullbyte in E. cbn [ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_in]
    in E.
  destruct (bh =? 0); [discriminate E|].
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 + 8 <? 16) with true in E. cbv iota in E.
  unfold ZBitsIn.br_pullbyte in E. cbn [ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_in]
    in E.
  destruct (bh - 1 =? 0); [discriminate E|].
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 + 8 + 8 <? 16) with false in E. cbv iota in
    E.
  injection E as <-. cbn [ZBitsIn.br_next ZBitsIn.br_bits ZBitsIn.br_hold ZBitsIn.br_in].
  rewrite Z.shiftl_0_r. change (0 + 8) with 8. split; [lia|]. split; [reflexivity|]. lia.
Qed.

(** NEEDBITS(32) from an empty accumulator pulls exactly four bytes. *)
Lemma nb32_0 : forall b b', ZBitsIn.br_bits b = 0 -> UB.Spec.PngModel.Inflate.inf_nb 32 b =
  UB.Spec.PngModel.Inflate.NBOk b' ->
  ZBitsIn.br_next b' = ZBitsIn.br_next b + 4 /\ ZBitsIn.br_bits b' = 32.
Proof.
  intros [bin bh bn bho bb] b' H0 E. cbn [ZBitsIn.br_bits] in H0. subst bb.
  unfold UB.Spec.PngModel.Inflate.inf_nb in E. change (Z.to_nat 32) with (S (S (S (S (S 27))))) in E.
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 <? 32) with true in E. cbv iota in E.
  unfold ZBitsIn.br_pullbyte in E. cbn [ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_in]
    in E.
  destruct (bh =? 0); [discriminate E|].
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 + 8 <? 32) with true in E. cbv iota in E.
  unfold ZBitsIn.br_pullbyte in E. cbn [ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_in]
    in E.
  destruct (bh - 1 =? 0); [discriminate E|].
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 + 8 + 8 <? 32) with true in E. cbv iota in E.
  unfold ZBitsIn.br_pullbyte in E. cbn [ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_in]
    in E.
  destruct (bh - 1 - 1 =? 0); [discriminate E|].
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 + 8 + 8 + 8 <? 32) with true in E. cbv iota
    in E.
  unfold ZBitsIn.br_pullbyte in E. cbn [ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_in]
    in E.
  destruct (bh - 1 - 1 - 1 =? 0); [discriminate E|].
  cbn [UB.Spec.PngModel.Inflate.inf_nb_go ZBitsIn.br_bits] in E. change (0 + 8 + 8 + 8 + 8 <? 32) with false in E. cbv
    iota in E.
  injection E as <-. cbn [ZBitsIn.br_next ZBitsIn.br_bits]. split; [lia | reflexivity].
Qed.

(** The CRC-32 of the gzip magic, both models (concrete). *)
Lemma crc_magic :
  ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_init [wrap8 35615;
    wrap8 (Z.shiftr 35615 8)]
  = Checksum.crc32_z (Checksum.crc32_z 0 true 0 []) false 0 [Z.land 35615 255; Z.land (Z.shiftr 35615 8) 255].
Proof. vm_compute. reflexivity. Qed.

Lemma crc_init : ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_init = Checksum.crc32_z 0 true 0 [].
Proof. vm_compute. reflexivity. Qed.

(** S5's reader written as [setbr r b], whatever the state component. *)
Lemma hold_setbr : forall r b, ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold (setbr r b) = ZBitsIn.br_hold b.
Proof. reflexivity. Qed.
Lemma setbr_setbr : forall r b b', setbr (setbr r b) b' = setbr r b'.
Proof. reflexivity. Qed.
Lemma initbits_setbr : forall r b, ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits
  (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold (setbr r b) 0) 0 = setbr r (ZBitsIn.br_initbits b).
Proof.
  intros r b. apply iregs_ext; autorewrite with s5ir_bits s5ir_hold; setbr_cbn; reflexivity.
Qed.

Lemma brel_mkW_s : forall s s' c r b, brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) b -> brel
  (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s' c r) b.
Proof. intros s s' c r b H. exact H. Qed.

(** NEEDBITS on an [ubsan_halts.ZlibSpec.zmodel.InflateState.mkW] state whose reader agrees with RT's [b]. *)
Lemma ab_nb : forall s0 c r b b' n, brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s0 c r) b -> 0 <= n <= 32 ->
  UB.Spec.PngModel.Inflate.inf_nb n b = UB.Spec.PngModel.Inflate.NBOk b' ->
  forall {B} (k : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s,
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind (InflateArmsU.NEEDBITS n) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k tt (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c (setbr
    r b')).
Proof.
  intros s0 c r b b' n Hb Hn Hf B k s.
  destruct (needbits_sim (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) b b' n (brel_mkW_s _ _ _ _ _ Hb) Hn Hf) as
    (E & _).
  rewrite (abind_ARun _ _ _ _ _ E). rewrite wbr_mkW. reflexivity.
Qed.

(** INITBITS keeps [brel] against RT's [br_initbits]. *)
Lemma brel_init : forall s0 s c r b, brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s0 c (setbr r b)) b ->
  brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c (setbr r (ZBitsIn.br_initbits b))) (ZBitsIn.br_initbits b).
Proof.
  intros s0 s c r b Hb. pose proof (proj2 (initbits_sim _ _ Hb)) as H.
  rewrite wbr_mkW, setbr_setbr in H. exact (brel_mkW_s _ _ _ _ _ H).
Qed.

(** The same with any S5 registers around RT's reader, and any call record with the same input. *)
Lemma brel_init_r : forall s0 s c r r' b, brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s0 c (setbr r b)) b ->
  brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c (setbr r' (ZBitsIn.br_initbits b))) (ZBitsIn.br_initbits b).
Proof.
  intros s0 s c r r' b Hb. pose proof (proj2 (initbits_sim _ _ Hb)) as H. rewrite wbr_mkW in H. exact H.
Qed.

Lemma brel_c : forall s s' c c' r b, ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c' =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c -> brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) b ->
  brel (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s' c' r) b.
Proof. intros s s' c c' r b E H. unfold brel in *. cbv zeta in *. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
  ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in *. rewrite E. exact H. Qed.

(** CHECK's INITBITS, after its two [out] writes, as a reader move. *)
Lemma initbits_out_setbr : forall r b o1 o2,
  ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold
    (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out (setbr r b)
    o1) o2) 0) 0
  = setbr (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out r o2) (ZBitsIn.br_initbits b).
Proof.
  intros r b o1 o2. apply iregs_ext; autorewrite with s5ir_bits s5ir_hold s5ir_out; setbr_cbn;
    autorewrite with s5ir_out; reflexivity.
Qed.

(** In a gzip stream the flags are never 0 (inflateReset's -1 before FLAGS, minigzip's 8 after), and RT's flags and
    check are S5's. *)
Lemma icore_gz_flags : forall w q, icore w q ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 6 \/
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <> 0)) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <> 0 /\
    UB.Spec.PngModel.Inflate.h_flags (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  /\ UB.Spec.PngModel.Inflate.h_check (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_check (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w).
Proof.
  intros w q H Hw6. unfold icore, iw_rel, ist_core_rel, hdr_rel in H. cbv zeta in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap _ = 6 \/ _) -> _ /\ _ |- _ => destruct (H Hw6)
    as [_ Hg] end.
  split; [| split; congruence].
  intros E. destruct (Z.eq_dec (ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) (-1)) as [E1|E1]; [lia|].
  destruct (Hg E1) as [E2 _]. lia.
Qed.

End RtBudS.

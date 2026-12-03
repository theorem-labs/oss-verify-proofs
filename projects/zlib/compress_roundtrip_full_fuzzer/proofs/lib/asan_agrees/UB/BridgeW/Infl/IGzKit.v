(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                       (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * BridgeM.Infl.IGzKit — facts the gzip header pairs read (       ,           , R2 B1). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmHeadKit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** NEEDBITS(16) from an empty accumulator pulls exactly two bytes. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma nb16_0 : forall b b', RB.br_bits b = 0 -> RI.inf_nb 16 b = RI.NBOk b' ->
  RB.br_next b' = RB.br_next b + 2 /\ RB.br_bits b' = 16
  /\ RB.br_hold b' = RB.br_hold b + RB.br_in b (RB.br_next b) + Z.shiftl (RB.br_in b (RB.br_next b + 1)) 8.
Proof.
  intros [bin bh bn bho bb] b' H0 E. cbn [RB.br_bits] in H0. subst bb.
  unfold RI.inf_nb in E. change (Z.to_nat 16) with (S (S (S 13))) in E.
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 <? 16) with true in E. cbv iota in E.
  unfold RB.br_pullbyte in E. cbn [RB.br_have RB.br_next RB.br_hold RB.br_bits RB.br_in] in E.
  destruct (bh =? 0); [discriminate E|].
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 + 8 <? 16) with true in E. cbv iota in E.
  unfold RB.br_pullbyte in E. cbn [RB.br_have RB.br_next RB.br_hold RB.br_bits RB.br_in] in E.
  destruct (bh - 1 =? 0); [discriminate E|].
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 + 8 + 8 <? 16) with false in E. cbv iota in E.
  injection E as <-. cbn [RB.br_next RB.br_bits RB.br_hold RB.br_in].
  rewrite Z.shiftl_0_r. change (0 + 8) with 8. split; [lia|]. split; [reflexivity|]. lia.
Qed.

(** NEEDBITS(32) from an empty accumulator pulls exactly four bytes. *)
Lemma nb32_0 : forall b b', RB.br_bits b = 0 -> RI.inf_nb 32 b = RI.NBOk b' ->
  RB.br_next b' = RB.br_next b + 4 /\ RB.br_bits b' = 32.
Proof.
  intros [bin bh bn bho bb] b' H0 E. cbn [RB.br_bits] in H0. subst bb.
  unfold RI.inf_nb in E. change (Z.to_nat 32) with (S (S (S (S (S 27))))) in E.
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 <? 32) with true in E. cbv iota in E.
  unfold RB.br_pullbyte in E. cbn [RB.br_have RB.br_next RB.br_hold RB.br_bits RB.br_in] in E.
  destruct (bh =? 0); [discriminate E|].
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 + 8 <? 32) with true in E. cbv iota in E.
  unfold RB.br_pullbyte in E. cbn [RB.br_have RB.br_next RB.br_hold RB.br_bits RB.br_in] in E.
  destruct (bh - 1 =? 0); [discriminate E|].
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 + 8 + 8 <? 32) with true in E. cbv iota in E.
  unfold RB.br_pullbyte in E. cbn [RB.br_have RB.br_next RB.br_hold RB.br_bits RB.br_in] in E.
  destruct (bh - 1 - 1 =? 0); [discriminate E|].
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 + 8 + 8 + 8 <? 32) with true in E. cbv iota in E.
  unfold RB.br_pullbyte in E. cbn [RB.br_have RB.br_next RB.br_hold RB.br_bits RB.br_in] in E.
  destruct (bh - 1 - 1 - 1 =? 0); [discriminate E|].
  cbn [RI.inf_nb_go RB.br_bits] in E. change (0 + 8 + 8 + 8 + 8 <? 32) with false in E. cbv iota in E.
  injection E as <-. cbn [RB.br_next RB.br_bits]. split; [lia | reflexivity].
Qed.

(** The CRC-32 of the gzip magic, both models (concrete). *)
Lemma crc_magic :
  IS.icrc32_upd IS.icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]
  = Checksum.crc32_z (Checksum.crc32_z 0 true 0 []) false 0 [Z.land 35615 255; Z.land (Z.shiftr 35615 8) 255].
Proof. vm_compute. reflexivity. Qed.

Lemma crc_init : IS.icrc32_init = Checksum.crc32_z 0 true 0 [].
Proof. vm_compute. reflexivity. Qed.

(** S5's reader written as [setbr r b], whatever the state component. *)
Lemma hold_setbr : forall r b, IS.ir_hold (setbr r b) = RB.br_hold b.
Proof. reflexivity. Qed.
Lemma setbr_setbr : forall r b b', setbr (setbr r b) b' = setbr r b'.
Proof. reflexivity. Qed.
Lemma initbits_setbr : forall r b, IS.irset_bits (IS.irset_hold (setbr r b) 0) 0 = setbr r (RB.br_initbits b).
Proof.
  intros r b. apply iregs_ext; autorewrite with s5ir_bits s5ir_hold; setbr_cbn; reflexivity.
Qed.

Lemma brel_mkW_s : forall s s' c r b, brel (IS.mkW s c r) b -> brel (IS.mkW s' c r) b.
Proof. intros s s' c r b H. exact H. Qed.

(** NEEDBITS on an [IS.mkW] state whose reader agrees with RT's [b]. *)
Lemma ab_nb : forall s0 c r b b' n, brel (IS.mkW s0 c r) b -> 0 <= n <= 32 -> RI.inf_nb n b = RI.NBOk b' ->
  forall {B} (k : unit -> IS.AM B) s, IS.abind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.NEEDBITS n) k (IS.mkW s c r) = k tt (IS.mkW s c (setbr r b')).
Proof.
  intros s0 c r b b' n Hb Hn Hf B k s.
  destruct (needbits_sim (IS.mkW s c r) b b' n (brel_mkW_s _ _ _ _ _ Hb) Hn Hf) as (E & _).
  rewrite (abind_ARun _ _ _ _ _ E). rewrite wbr_mkW. reflexivity.
Qed.

(** INITBITS keeps [brel] against RT's [br_initbits]. *)
Lemma brel_init : forall s0 s c r b, brel (IS.mkW s0 c (setbr r b)) b ->
  brel (IS.mkW s c (setbr r (RB.br_initbits b))) (RB.br_initbits b).
Proof.
  intros s0 s c r b Hb. pose proof (proj2 (initbits_sim _ _ Hb)) as H.
  rewrite wbr_mkW, setbr_setbr in H. exact (brel_mkW_s _ _ _ _ _ H).
Qed.

(** The same with any S5 registers around RT's reader, and any call record with the same input. *)
Lemma brel_init_r : forall s0 s c r r' b, brel (IS.mkW s0 c (setbr r b)) b ->
  brel (IS.mkW s c (setbr r' (RB.br_initbits b))) (RB.br_initbits b).
Proof.
  intros s0 s c r r' b Hb. pose proof (proj2 (initbits_sim _ _ Hb)) as H. rewrite wbr_mkW in H. exact H.
Qed.

Lemma brel_c : forall s s' c c' r b, IS.ic_input c' = IS.ic_input c -> brel (IS.mkW s c r) b -> brel (IS.mkW s' c' r) b.
Proof. intros s s' c c' r b E H. unfold brel in *. cbv zeta in *. cbn [IS.w_c IS.w_r] in *. rewrite E. exact H. Qed.

(** CHECK's INITBITS, after its two [out] writes, as a reader move. *)
Lemma initbits_out_setbr : forall r b o1 o2,
  IS.irset_bits (IS.irset_hold (IS.irset_out (IS.irset_out (setbr r b) o1) o2) 0) 0
  = setbr (IS.irset_out r o2) (RB.br_initbits b).
Proof.
  intros r b o1 o2. apply iregs_ext; autorewrite with s5ir_bits s5ir_hold s5ir_out; setbr_cbn;
    autorewrite with s5ir_out; reflexivity.
Qed.

(** In a gzip stream the flags are never 0 (inflateReset's -1 before FLAGS, minigzip's 8 after), and RT's flags and
    check are S5's. *)
Lemma icore_gz_flags : forall w q, icore w q ->
  (IS.is_wrap (IS.w_s w) = 6 \/ (IS.is_wrap (IS.w_s w) = 7 /\ IS.is_flags (IS.w_s w) <> 0)) ->
  IS.is_flags (IS.w_s w) <> 0 /\ RI.h_flags (RI.s_hdr (RI.q_st q)) = IS.is_flags (IS.w_s w)
  /\ RI.h_check (RI.s_hdr (RI.q_st q)) = IS.is_check (IS.w_s w).
Proof.
  intros w q H Hw6. unfold icore, iw_rel, ist_core_rel, hdr_rel in H. cbv zeta in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : (IS.is_wrap _ = 6 \/ _) -> _ /\ _ |- _ => destruct (H Hw6) as [_ Hg] end.
  split; [| split; congruence].
  intros E. destruct (Z.eq_dec (IS.is_flags (IS.w_s w)) (-1)) as [E1|E1]; [lia|].
  destruct (Hg E1) as [E2 _]. lia.
Qed.

End RtBudS.

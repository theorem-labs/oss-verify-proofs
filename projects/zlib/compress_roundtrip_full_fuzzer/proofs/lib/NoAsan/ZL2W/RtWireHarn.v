(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtWireHarn (unit-d,           ;             ). NEW.
    [14] rt14 twin (          s2): RT_MODEL_txt and zoU's equation are at the 1.4 zops [zo14w] (DhRt14.zo14RT at
    Z2Inst's inflate half) in place of Z2Inst.zo2; nothing else changes.
    The round-trip wiring's harness side, for RtWireTop's laws:
    - [FOKr]: the payloads the harness law covers at a fuel: RtLoop's entry answers at RtMFoS's reference zops
      [zoU p0r cu_spec], at the oracle of the model's file system;
    - [HRT_of_RT]: pc-inflate's RT_MODEL r3 (stated here by its text at ptr := gptr, ie := fun _ => RZ_OK) gives
      RtWireTop's HRT at [FOKr]; [zoU_zo2]: zoU is Z2Inst's zo2 at (p0r, [], (p0r, [])) and that ie, by its text;
    - the plan's bounds the harness's budgets need: the payload after the plan is no longer than the input
      ([plan_rest_len]); deflate's five blocks at a decoded plan take at most 2^20 bytes ([DPEAK_plan]); compressBound
      below 2^28 is at most 11/8 of its argument plus 13 ([rt_cbound_le]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Fs Specs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtGlueIface
  NoAsan.ZL2.Z2Inst Core.ZL2.D5Compress2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.DhRt14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtMFoSF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtGlueFuel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
Import ListNotations.
Local Open Scope Z_scope.

(* lps #2049: the file mode's lemmas are RtMFoSF's (its zoU and DPEAK are ZL2/RtMFoS's by their text) *)

(* ------------------------------------------------------------------------- *)
(** * 1. The covered payloads, and HRT from RT_MODEL's text *)

Definition p0r : NoAsan.ZL2.RtMSpec.gptr := (((0%N, 0), 0), 0).

(** lps #2049: at the oracle of EVERY inode of the model's files (the harness's name is resolved by the model; only a
    regular file's inode is read, RtMFoSF.mstream_file_fo) *)
Definition FOKr (F : Fs.Fs) (fuel : nat) (d : list Z) : Prop :=
  forall ino, exists tr, rtl_entry (NoAsan.ZL2W.RtMFoSF.zoU p0r RtCuSpec.cu_spec) (NoAsan.ZL2W.RtMFoSF.fsI F ino) fuel d
    = ROk tr.

(** [14] the 1.4 zops: rt14's DhRt14.zo14RT at Z2Inst's inflate half, which is pc-inflate's Z2Glue14.zo14 by its
    text (Z2Glue14.zo14_is_zo14RT) *)
Definition zo14w (p : NoAsan.ZL2.RtMSpec.gptr) (junk : list Z) (grant : NoAsan.ZL2.RtMSpec.gptr * list Z) (ie : istate
  NoAsan.ZL2.RtMSpec.gptr -> Z) : zops :=
  DhRt14.zo14RT (istate NoAsan.ZL2.RtMSpec.gptr) (@z2_ii NoAsan.ZL2.RtMSpec.gptr p junk) (@z2_ic NoAsan.ZL2.RtMSpec.gptr
    grant) ie (@z2_iti NoAsan.ZL2.RtMSpec.gptr)
    (@z2_ito NoAsan.ZL2.RtMSpec.gptr) RtCuSpec.cu_spec.

Lemma zoU_zo14 : NoAsan.ZL2W.RtMFoSF.zoU p0r RtCuSpec.cu_spec = zo14w p0r [] (p0r, []) (fun _ => RZ_OK).
Proof. reflexivity. Qed.

(** RT_MODEL at 1.4: pc-inflate's RT_MODEL r3 (ZL2/Z2HaltsPlain) word for word at ptr := gptr and
    ie := fun _ => RZ_OK, with RtTrunc's FS_BYTES unfolded, and zo2 replaced by the 1.4 zops [zo14w] (what
    Z2Glue14.rt_glue64_zo14 states) *)
Definition RT_MODEL_txt : Prop :=
  forall (p : NoAsan.ZL2.RtMSpec.gptr) junk grant fs, (match fs_file fs with RFReg d => bytes d | _ => True end) ->
    forall inp, bytes inp -> rlen inp < 2 ^ 32 ->
    exists fuel tr, rtl_entry (zo14w p junk grant (fun _ => RZ_OK)) fs fuel inp = ROk tr.

Lemma map_bv_bytes : forall d : list byte, bytes (map bv_unsigned d).
Proof.
  intros d. unfold bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R. exact R.
Qed.

(** lps #2049: one fuel for every inode.  An inode's bytes are those of a row of the model's inode table, or the empty
    file (Fs.fs_inode), so finitely many oracles occur; RT_MODEL answers each at some fuel, and an answer keeps with
    more fuel (RtGlueFuel.rtl_entry_more), so the largest of those fuels serves them all. *)
Theorem HRT_of_RT : RT_MODEL_txt -> forall F d, Forall (fun c => 0 <= c < 256) d -> zlength d <
  ubsan_halts.W5P.P.Driver_rt.MAX_INPUT ->
  exists fuel, FOKr F fuel d.
Proof.
  intros HRT F d Hb Hl.
  assert (Hlen : rlen d < 2 ^ 32) by (unfold rlen; unfold zlength, ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in Hl; lia).
  set (orc := fun dat : list byte =>
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.mkFs (RFReg (map bv_unsigned
                  dat)) (fun _ => false)).
  assert (ONE : forall dat : list byte, exists fuel tr, rtl_entry (NoAsan.ZL2W.RtMFoSF.zoU p0r RtCuSpec.cu_spec) (orc
    dat) fuel d = ROk tr).
  { intros dat. rewrite zoU_zo14. exact (HRT p0r [] (p0r, []) (orc dat) (map_bv_bytes dat) d Hb Hlen). }
  assert (MANY : forall L : list (list byte), exists fuel, forall dat, In dat L ->
            exists tr, rtl_entry (NoAsan.ZL2W.RtMFoSF.zoU p0r RtCuSpec.cu_spec) (orc dat) fuel d = ROk tr).
  { induction L as [|dat L IH].
    - exists O. intros dat [].
    - destruct (ONE dat) as (f1 & tr1 & E1). destruct IH as (f2 & E2).
      exists (Nat.max f1 f2). intros dat' [<- | Hin].
      + exists tr1. apply (RtGlueFuel.rtl_entry_more _ _ f1); [lia| exact E1].
      + destruct (E2 dat' Hin) as (tr2 & E2'). exists tr2.
        apply (RtGlueFuel.rtl_entry_more _ _ f2); [lia| exact E2']. }
  destruct (MANY ([] :: map (fun e => ino_data (snd e)) (fs_inodes F))) as (fuel & Hf).
  exists fuel. intros ino. apply (Hf (fs_ino_data F ino)).
  unfold fs_ino_data, fs_inode. destruct (itab_find (fs_inodes F) ino) as [n|] eqn:E; [right| left; reflexivity].
  apply in_map_iff. exists (ino, n). split; [reflexivity|].
  revert E. generalize (fs_inodes F) as t. intros t E.
  induction t as [|[j m] t IH]; cbn [itab_find] in E; [discriminate E|].
  destruct (Z.eqb ino j) eqn:Ej.
  - injection E as <-. apply Z.eqb_eq in Ej. subst j. left. reflexivity.
  - right. exact (IH E).
Qed.

(* ------------------------------------------------------------------------- *)
(** * 2. The plan's bounds *)

Lemma rd8_len : forall c, (length (snd (rd8 c)) <= length c)%nat.
Proof. intros [|b c]; cbn; lia. Qed.

Lemma rd16_len : forall c, (length (snd (rd16 c)) <= length c)%nat.
Proof.
  intros c. unfold rd16. pose proof (rd8_len c) as H1. destruct (rd8 c) as [lo c1]. cbv beta iota zeta.
  pose proof (rd8_len c1) as H2. destruct (rd8 c1) as [hi c2]. cbn [snd] in *. lia.
Qed.

Lemma piece_of_len : forall c max, (length (snd (piece_of c max)) <= length c)%nat.
Proof.
  intros c max. unfold piece_of. pose proof (rd8_len c) as H1. destruct (rd8 c) as [s c1]. cbv beta iota zeta.
  pose proof (rd16_len c1) as H2. destruct (rd16 c1) as [v c2]. cbn [snd] in *. lia.
Qed.

Lemma steps_of_len : forall n fl c, (length (snd (steps_of n fl c)) <= length c)%nat.
Proof.
  induction n as [|n IH]; intros fl c; cbn [steps_of]; [cbn [snd]; lia|].
  pose proof (piece_of_len c RT_PIECE_MAX) as H1. destruct (piece_of c RT_PIECE_MAX) as [i c1]. cbv beta iota zeta.
  pose proof (piece_of_len c1 RT_PIECE_MAX) as H2. destruct (piece_of c1 RT_PIECE_MAX) as [o c2]. cbv beta iota zeta.
  pose proof (rd8_len c2) as H3. destruct (rd8 c2) as [f c3]. cbv beta iota zeta.
  pose proof (IH fl c3) as H4. destruct (steps_of n fl c3) as [rest c4]. cbn [snd] in *. lia.
Qed.

Lemma settings_decode_len : forall c, (length (snd (settings_decode c)) <= length c)%nat.
Proof.
  intros c. unfold settings_decode.
  pose proof (rd8_len c) as H1. destruct (rd8 c) as [b0 c1]. cbv beta iota zeta.
  pose proof (rd8_len c1) as H2. destruct (rd8 c1) as [b1 c2]. cbv beta iota zeta.
  pose proof (rd8_len c2) as H3. destruct (rd8 c2) as [b2 c3]. cbv beta iota zeta.
  pose proof (rd8_len c3) as H4. destruct (rd8 c3) as [b3 c4]. cbv beta iota zeta.
  pose proof (rd8_len c4) as H5. destruct (rd8 c4) as [b4 c5]. cbv beta iota zeta.
  pose proof (rd8_len c5) as H6. destruct (rd8 c5) as [b5 c6]. cbn [snd] in *. lia.
Qed.

Lemma plan_rest_len : forall d, rlen (snd (plan_decode d)) <= rlen d.
Proof.
  intros d. unfold rlen. apply Nat2Z.inj_le. unfold plan_decode.
  pose proof (settings_decode_len d) as H1. destruct (settings_decode d) as [s c1]. cbv beta iota zeta.
  pose proof (rd8_len c1) as H2. destruct (rd8 c1) as [m c2]. cbv beta iota zeta.
  pose proof (rd8_len c2) as H3. destruct (rd8 c2) as [bd c3]. cbv beta iota zeta.
  pose proof (steps_of_len RT_STEPS dflush_of c3) as H4. destruct (steps_of RT_STEPS dflush_of c3) as [ds c4].
  cbv beta iota zeta.
  pose proof (rd8_len c4) as H5. destruct (rd8 c4) as [bi c5]. cbv beta iota zeta.
  pose proof (steps_of_len RT_STEPS iflush_of c5) as H6. destruct (steps_of RT_STEPS iflush_of c5) as [is c6].
  cbn [snd] in *. lia.
Qed.

Lemma pset_settings : forall d, p_set (fst (plan_decode d)) = fst (settings_decode d).
Proof.
  intros d. unfold plan_decode.
  destruct (settings_decode d) as [s c1]. cbv beta iota zeta.
  destruct (rd8 c1) as [m c2]. cbv beta iota zeta.
  destruct (rd8 c2) as [bd c3]. cbv beta iota zeta.
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4]. cbv beta iota zeta.
  destruct (rd8 c4) as [bi c5]. cbv beta iota zeta.
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6]. reflexivity.
Qed.

Lemma settings_form : forall c, exists b2 b3 b4,
  s_wbits (fst (settings_decode c)) = wbits_of (b2 mod 3) (window_of (b2 mod 3) b3)
  /\ s_mem (fst (settings_decode c)) = 1 + b4 mod 9.
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c1]. cbv beta iota zeta.
  destruct (rd8 c1) as [b1 c2]. cbv beta iota zeta.
  destruct (rd8 c2) as [b2 c3]. cbv beta iota zeta.
  destruct (rd8 c3) as [b3 c4]. cbv beta iota zeta.
  destruct (rd8 c4) as [b4 c5]. cbv beta iota zeta.
  destruct (rd8 c5) as [b5 c6]. cbn [fst s_wbits s_mem]. exists b2, b3, b4. split; reflexivity.
Qed.

Lemma wb9_rng : forall f b, 9 <= NoAsan.ZL2.RtMSpec.wb9 (wbits_of (f mod 3) (window_of (f mod 3) b)) <= 15.
Proof.
  intros f b. pose proof (Z.mod_pos_bound f 3 ltac:(lia)) as Hf.
  pose proof (Z.mod_pos_bound b 8 ltac:(lia)) as H8. pose proof (Z.mod_pos_bound b 7 ltac:(lia)) as H7.
  set (g := f mod 3) in *. unfold NoAsan.ZL2.RtMSpec.wb9, wbits_of, window_of. cbv zeta.
  assert (Hg : g = 0 \/ g = 1 \/ g = 2) by lia.
  destruct Hg as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb];
    repeat match goal with
           | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
           | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
           end; lia.
Qed.

Lemma DPEAK_le : forall wb ml, 9 <= NoAsan.ZL2.RtMSpec.wb9 wb <= 15 -> 1 <= ml <= 9 -> NoAsan.ZL2W.RtMFoSF.DPEAK wb ml
  <= 2 ^ 20.
Proof.
  intros wb ml Hw Hm. unfold NoAsan.ZL2W.RtMFoSF.DPEAK, NoAsan.ZL2.RtMSpec.dsizes, NoAsan.ZL2W.RtMFoSF.zsz,
    NoAsan.ZL2.RtMSpec.SIZEOF_deflate_state. cbv zeta.
  set (t := NoAsan.ZL2.RtMSpec.wb9 wb) in *.
  assert (A1 : 0 < 2 ^ t /\ 2 ^ t <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg| apply Z.pow_le_mono_r]; lia).
  assert (A2 : 0 < 2 ^ (ml + 7) /\ 2 ^ (ml + 7) <= 2 ^ 16) by (split; [apply Z.pow_pos_nonneg| apply Z.pow_le_mono_r]; lia).
  assert (A3 : 0 < 2 ^ (ml + 6) /\ 2 ^ (ml + 6) <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg| apply Z.pow_le_mono_r]; lia).
  change (2 ^ 15) with 32768 in *. change (2 ^ 16) with 65536 in *. change (2 ^ 20) with 1048576.
  repeat match goal with |- context [?a =? 0] => destruct (Z.eqb_spec a 0) end; lia.
Qed.

Lemma DPEAK_plan : forall d,
  NoAsan.ZL2W.RtMFoSF.DPEAK (s_wbits (p_set (fst (plan_decode d)))) (s_mem (p_set (fst (plan_decode d)))) <= 2 ^ 20.
Proof.
  intros d. rewrite pset_settings. destruct (settings_form d) as (b2 & b3 & b4 & E1 & E2). rewrite E1, E2.
  apply DPEAK_le; [apply wb9_rng|]. pose proof (Z.mod_pos_bound b4 9 ltac:(lia)). lia.
Qed.

Lemma rt_cbound_le : forall n, 0 <= n -> rt_cbound n <= n + 3 * (n / 8) + 13 /\ 0 <= rt_cbound n.
Proof.
  intros n Hn. unfold rt_cbound. rewrite Core.ZRepro.zr_compress_bound_agrees.
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (D1 : n / 2 ^ 12 <= n / 8) by (apply Z.div_le_compat_l; [lia| split; [lia| apply Z.le_trans with 8; [lia| cbn; lia]]]).
  assert (D2 : n / 2 ^ 14 <= n / 8) by (apply Z.div_le_compat_l; [lia| split; [lia| apply Z.le_trans with 8; [lia| cbn; lia]]]).
  assert (D3 : n / 2 ^ 25 <= n / 8) by (apply Z.div_le_compat_l; [lia| split; [lia| apply Z.le_trans with 8; [lia| cbn; lia]]]).
  assert (P1 : 0 <= n / 2 ^ 12) by (apply Z.div_pos; lia). assert (P2 : 0 <= n / 2 ^ 14) by (apply Z.div_pos; lia).
  assert (P3 : 0 <= n / 2 ^ 25) by (apply Z.div_pos; lia). lia.
Qed.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV draft (ASan 1.4 edition of                   , from live         's carry): NOT BUILT.
   1.4's inflateInit2_ memsets the state past byte 8 and inflateReset stores the rest, so the fresh state is fully
   determined (                    table; its iar_stateR14 draft         ).  Edits from the 1.3.1 text:
   - ist_rawA4 / ist_rawT4 / Recast: the allocator's junk read at the 1.4 layout (33 head cells, 168 bytes; the tail at
     7160; lens / work / codes at 168 / 808 / 1384; the block 7176).  Kept for the 1.4 inflateInit2_ walk's junk side.
   - ist_initA / ist_initT / iinit_IST_A (1.3.1's kept-junk post) are REPLACED by ist_init14A / ist_init14T /
     iinit_IST14A: the post is concrete (ZG_irep 1.4's isA order) and the arrays are one zero block at A+168.
     iinit_IST14A is the ASan twin of plain 1.4's                   Section IST14W (t14), over any segment list.
   - The zero helpers (z0 oracle, repeat slices) are local copies with an A suffix (plain's are inside its walk files). *)
(* [N4a]                     c14 W5A/A/ZG_iinit_kit.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5a-carry (            ): A/ZG_iinit_kit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.ZTaintI.   (* [N6a] ZG, as W5N.P.Z_irep *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation bz := (Z_to_bv 8 0).

(* [A14] the 1.4 head (33 cells: reqwrap at 20, a pad at 36, reqbits at 64, a pad at 84) and tail (at 7160) *)
Definition ist_rawA4 (junk : list byte) : list cell :=
  [C8 (jw junk 0); C4 (wz (init_u32 (orc junk) 8 0)); C4 (wz (init_u32 (orc junk) 12 0)); C4 (wz (init_u32 (orc junk) 16 0)); C4 (wz (init_u32 (orc junk) 20 0));
   C4 (wz (init_u32 (orc junk) 24 0)); C4 (wz (init_u32 (orc junk) 28 0)); C4 (wz (init_u32 (orc junk) 32 0)); C4 (wz (init_u32 (orc junk) 36 0));
   C8 (jw junk 40); C8 (jw junk 48); C8 (jw junk 56);
   C4 (wz (init_u32 (orc junk) 64 0)); C4 (wz (init_u32 (orc junk) 68 0)); C4 (wz (init_u32 (orc junk) 72 0)); C4 (wz (init_u32 (orc junk) 76 0));
   C4 (wz (init_u32 (orc junk) 80 0)); C4 (wz (init_u32 (orc junk) 84 0)); C8 (jw junk 88);
   C8 (jw junk 96); C4 (wz (init_u32 (orc junk) 104 0)); C4 (wz (init_u32 (orc junk) 108 0)); C4 (wz (init_u32 (orc junk) 112 0)); C4 (wz (init_u32 (orc junk) 116 0));
   C8 (jw junk 120); C8 (jw junk 128);
   C4 (wz (init_u32 (orc junk) 136 0)); C4 (wz (init_u32 (orc junk) 140 0)); C4 (wz (init_u32 (orc junk) 144 0)); C4 (wz (init_u32 (orc junk) 148 0));
   C4 (wz (init_u32 (orc junk) 152 0)); C4 (wz (init_u32 (orc junk) 156 0)); C8 (jw junk 160)].
Definition ist_rawT4 (junk : list byte) : list cell :=
  [C4 (wz (init_u32 (orc junk) 7160 0)); C4 (wz (init_u32 (orc junk) 7164 0)); C4 (wz (init_u32 (orc junk) 7168 0)); CB 4 (jp junk 7172 4)].

Section Sub.
Variable segs : list Segment.

Lemma cb_sub : forall (m : mem) A (junk : list byte) (off n : nat), rw_cells segs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells segs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB segs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as S.
  cbn [app mk_CB_cells] in S.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in S.
  apply Startup_glue.rw_cells_app in S. destruct S as [_ S]. apply Startup_glue.rw_cells_app in S. destruct S as [S _].
  cbn [cells_size csize] in S. rewrite Nat.add_0_r in S. exact S.
Qed.

Lemma cb_subZ : forall (m : mem) A (junk : list byte) (off n : Z), rw_cells segs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells segs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.
End Sub.

Section Recast.
Variable segs : list Segment.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Hypothesis H : rw_cells segs m As [CB (Z.to_nat 7176) junk].
Local Notation g := (orc junk).

Lemma irecast_len : length junk = Z.to_nat 7176.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.
Lemma irecast_lenZ : Z.of_nat (length junk) = 7176.
Proof. rewrite irecast_len. apply Z2Nat.id. lia. Qed.

Local Ltac prep GA off n :=
  pose proof irecast_len as LEN; pose proof irecast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ segs m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma irecast_A4 : rw_cells segs m As (ist_rawA4 junk).
Proof.
  prep GA 0 168. rewrite Z.add_0_r in GA.
  eapply (ubsan_halts.P.InitMem.rw_cells_recast segs); [exact GA| | | reflexivity].
  - unfold ist_rawA4. cbn [cells_wf cell_wf]. repeat split.
  - unfold ist_rawA4, jw. cbn [cells_bytes cbytes].
    rewrite ?le8_orc, ?le4_orc by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 0) (Z.to_nat 168))).
    change (sub junk (Z.to_nat 0) (Z.to_nat 168))
      with (sub junk (Z.to_nat 0) (sum_nat [8;4;4;4;4;4;4;4;4;8;8;8;4;4;4;4;4;4;8;8;4;4;4;4;8;8;4;4;4;4;4;4;8]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma irecast_T4 : rw_cells segs m (As + 7160) (ist_rawT4 junk).
Proof.
  prep GA 7160 16.
  eapply (ubsan_halts.P.InitMem.rw_cells_recast segs); [exact GA| | | reflexivity].
  - unfold ist_rawT4, jp. cbn [cells_wf cell_wf]. repeat split. apply sub_length. lia.
  - unfold ist_rawT4, jw, jp. cbn [cells_bytes cbytes].
    rewrite ?le8_orc, ?le4_orc by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 7160) (Z.to_nat 16))).
    change (sub junk (Z.to_nat 7160) (Z.to_nat 16)) with (sub junk (Z.to_nat 7160) (sum_nat [4;4;4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma irecast_lens : u16arr segs m (As + 168) (av16 (iarr_u16_of g 168 320) 320).
Proof.
  prep GA 168 640. apply u8arr_of_rw_cells in GA. unfold u16arr.
  rewrite (av16_orc junk _ 168 320) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply (init_u16_ole _ (orc_range junk))). exact GA.
Qed.
Lemma irecast_work : u16arr segs m (As + 808) (av16 (iarr_u16_of g 808 288) 288).
Proof.
  prep GA 808 576. apply u8arr_of_rw_cells in GA. unfold u16arr.
  rewrite (av16_orc junk _ 808 288) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply (init_u16_ole _ (orc_range junk))). exact GA.
Qed.
Lemma irecast_codes : u32arr segs m (As + 1384) (av32 (iarr_u32_of g 1384 1444) 1444).
Proof.
  prep GA 1384 5776. apply u8arr_of_rw_cells in GA. unfold u32arr. destruct GA as [GB GW]. split.
  - rewrite (av32_orc junk _ 1384 1444) by (try lia; intros i Hi; unfold iarr_u32_of; rewrite arr_get_init; apply (init_u32_ole _ (orc_range junk))). exact GB.
  - rewrite av32_length. rewrite sub_length in GW by lia. exact GW.
Qed.
End Recast.

(** * [A14] the fresh 1.4 state (inflateInit2_ + inflateReset at windowBits wb): every cell concrete *)

(** the zero oracle's integer cells are 0 (copies of plain 1.4 W5N/P/Z_iinit's z0 lemmas) *)
Lemma z0_rangeA : forall i : Z, 0 <= (fun _ : Z => 0) i < 256.
Proof. intros i. cbv beta. lia. Qed.
Lemma init_u16_z0A : forall b i, init_u16 (fun _ : Z => 0) b i = 0.
Proof. intros b i. rewrite (init_u16_ole _ z0_rangeA). apply ole_zero. intros k _. reflexivity. Qed.
Lemma init_u32_z0A : forall b i, init_u32 (fun _ : Z => 0) b i = 0.
Proof. intros b i. rewrite (init_u32_ole _ z0_rangeA). apply ole_zero. intros k _. reflexivity. Qed.
Lemma init_u64_z0A : forall b i, init_u64 (fun _ : Z => 0) b i = 0.
Proof. intros b i. rewrite (init_u64_ole _ z0_rangeA). apply ole_zero. intros k _. reflexivity. Qed.

Local Transparent zseq.
Lemma u32s_zero_seqA : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = repeat bz (4 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u32s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (4 * S n)%nat with (4 + 4 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.
Lemma av32_zeroA : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u32s (av32 a n) = repeat bz (Z.to_nat (4 * n)).
Proof.
  intros a n Hn Hf. unfold av32, zseq. rewrite (u32s_zero_seqA (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.

(** slices of a zero block *)
Lemma skipn_repeatA : forall (x : byte) k n, skipn k (repeat x n) = repeat x (n - k).
Proof. intros x k. induction k as [|k IH]; intros [|n]; cbn; try reflexivity. apply IH. Qed.
Lemma firstn_repeatA : forall (x : byte) k n, (k <= n)%nat -> firstn k (repeat x n) = repeat x k.
Proof. intros x k. induction k as [|k IH]; intros [|n] Hk; cbn; try reflexivity; try lia. f_equal. apply IH. lia. Qed.
Lemma sub_repeatA : forall (x : byte) N off n, (off + n <= N)%nat -> sub (repeat x N) off n = repeat x n.
Proof. intros x N off n Hn. unfold sub. rewrite skipn_repeatA. apply firstn_repeatA. lia. Qed.

Section ZBlk.
Variable segs : list Segment.
Variables (m : mem) (A : Z).
Hypothesis GZ : rw_cells segs m (A + 168) [CB (Z.to_nat 6992) (repeat bz (Z.to_nat 6992))].

Local Ltac zslice G off n :=
  assert (GZ' : rw_cells segs m (A + 168) [CB (length (repeat bz (Z.to_nat 6992))) (repeat bz (Z.to_nat 6992))])
    by (rewrite repeat_length; exact GZ);
  pose proof (cb_subZ segs m (A + 168) _ off n GZ' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as G;
  rewrite sub_repeatA in G by lia; clear GZ'.

Lemma zblk_lens : rw_cells segs m (A + 168) [CB (Z.to_nat 640) (repeat bz (Z.to_nat 640))].
Proof using segs m A GZ. zslice G 0 640. rewrite Z.add_0_r in G. exact G. Qed.
Lemma zblk_work : rw_cells segs m (A + 808) [CB (Z.to_nat 576) (repeat bz (Z.to_nat 576))].
Proof using segs m A GZ. zslice G 640 576. replace (A + 168 + 640) with (A + 808) in G by lia. exact G. Qed.
Lemma zblk_codes : rw_cells segs m (A + 1384) [CB (Z.to_nat 5776) (repeat bz (Z.to_nat 5776))].
Proof using segs m A GZ. zslice G 1216 5776. replace (A + 168 + 1216) with (A + 1384) in G by lia. exact G. Qed.
End ZBlk.

(** the post, cell for cell in ZG_irep 1.4's isA order (=             's ia_cellsA14 at iar_stateR14's values) *)
Definition ist_init14A (S A wr wbits : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz wr); C4 (wz wr); C4 (wz 0); C4 (wz (-1)); C4 (wz 32768); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz wbits); C4 (wz wbits); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (A + 1384)); C8 (wz (A + 1384));
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (A + 1384))].
Definition ist_init14T : list cell := [C4 (wz 1); C4 (wz (-1)); C4 (wz 0); CB 4 (repeat bz 4)].

(** plain 1.4 Zn_iinit_wb's ired14 (Z_ikit's ired plus the reqwrap / reqbits projections and setters: a projection
    over the new setters must reduce here, or the kernel meets it at Qed) *)
Ltac ired14A := cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler icset_data_type icset_msg irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret wset_s wset_c wset_r].

Ltac iinit_red14A :=
  unfold iinit_of_wb, ireset_s, s_pre, is_of_oracle, lay_ref;
  cbn [lay_mode lay_last lay_wrap lay_havedict lay_flags lay_dmax lay_check lay_total lay_head lay_wbits lay_wsize lay_whave lay_wnext lay_window lay_hold lay_bits
       lay_length lay_offset lay_extra lay_lencode lay_distcode lay_lenbits lay_distbits lay_ncode lay_nlen lay_ndist lay_have lay_next lay_lens lay_work lay_codes
       lay_sane lay_back lay_was Z_irep.il_S Z_irep.il_As Z_irep.il_Aw Z_irep.il_NI Z_irep.il_NO];
  ired14A;
  cbn [Z_irep.win_addr ZG_irep.cp_addr Z_irep.il_As Z_irep.il_S].

Section IST14.
Variable I : iimg.
Variable segs : list Segment.

Lemma iinit_IST14A : forall (m : mem) S A NI NO wb (junk : list byte),
  rw_cells segs m A (ist_init14A S A (ir2_wrap wb) (ir2_wb wb)) ->
  rw_cells segs m (A + 7160) ist_init14T ->
  rw_cells segs m (A + 168) [CB (Z.to_nat 6992) (repeat bz (Z.to_nat 6992))] ->
  ilay_okA I (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) wb) ->
  IST I segs m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) wb).
Proof.
  intros m S A NI NO wb junk GA GT GZ LOK.
  pose proof (zblk_lens segs m A GZ) as ZL. pose proof (zblk_work segs m A GZ) as ZW. pose proof (zblk_codes segs m A GZ) as ZC.
  constructor.
  - unfold isA, isA_cells. iinit_red14A. unfold HEAD.
    rewrite ?init_u16_z0A, ?init_u32_z0A, ?init_u64_z0A. rewrite !Z.mul_0_r, !Z.add_0_r.
    unfold ist_init14A in GA. exact GA.
  - unfold isT. exists (repeat bz 4). unfold isT_cells. iinit_red14A. rewrite ?init_u32_z0A.
    unfold ist_init14T in GT. exact GT.
  - unfold ilens, u16arr. iinit_red14A. apply u8arr_of_rw_cells in ZL.
    rewrite (av16_zero _ 320) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply init_u16_z0A).
    exact ZL.
  - unfold iwork, u16arr. iinit_red14A. apply u8arr_of_rw_cells in ZW.
    rewrite (av16_zero _ 288) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply init_u16_z0A).
    exact ZW.
  - unfold icodes, u32arr. iinit_red14A. apply u8arr_of_rw_cells in ZC. destruct ZC as [ZB ZW']. split.
    + rewrite (av32_zeroA _ 1444) by (try lia; intros i Hi; unfold iarr_u32_of; rewrite arr_get_init; apply init_u32_z0A).
      exact ZB.
    + (* [A14 build a8p1] the goal's av32 prints as P.Z_dview.av32 (another av32 is in scope), so the unqualified
         pattern of the 1.3.1 script did not match (            ) *)
      rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_length. rewrite repeat_length
        in ZW'. exact ZW'.
  - unfold iwin. iinit_red14A. exact Logic.I.
  - unfold iarrs. iinit_red14A. unfold iarr_u16_of, iarr_u32_of. rewrite !arr_len_init. repeat split; try reflexivity.
    intros NE. exfalso. apply NE. reflexivity.
  - exact LOK.
Qed.
End IST14.

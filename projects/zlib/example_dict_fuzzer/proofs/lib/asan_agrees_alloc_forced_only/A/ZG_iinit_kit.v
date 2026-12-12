(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: written or adapted for zlib/example_large_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/A/ZG_iinit_kit.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Startup_glue Zh_kit Z_kit Z_dview Z_dinit_kit Z_irep Z_ikit Z_iinit_kit InitMem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_ireset2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState RefInflateSafeTY RefInflateInit1 RefInflateInit_run ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZG_iinit_kit () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_ireset2=ireset14_postC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem?rw_cells_recastC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<ZG_iinit_kit;ist_init14AK47Corelib4Init5Logic3and01I47Corelib4Init5Logic4True00I47Corelib4Init5Logic3and00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4list00C47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le4I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2eq01C46Stdlib5Lists4List9app_assocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<ZG_iinit_kit8le8_0014C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<ZG_iinit_kit>le8_hd_flags14C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<ZG_iinit_kit?le8_mode_last14C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation bz := (Z_to_bv 8 0).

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
  eapply (InitMem.rw_cells_recast segs); [exact GA| | | reflexivity].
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
  eapply (InitMem.rw_cells_recast segs); [exact GA| | | reflexivity].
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
Proof. zslice G 0 640. rewrite Z.add_0_r in G. exact G. Qed.
Lemma zblk_work : rw_cells segs m (A + 808) [CB (Z.to_nat 576) (repeat bz (Z.to_nat 576))].
Proof. zslice G 640 576. replace (A + 168 + 640) with (A + 808) in G by lia. exact G. Qed.
Lemma zblk_codes : rw_cells segs m (A + 1384) [CB (Z.to_nat 5776) (repeat bz (Z.to_nat 5776))].
Proof. zslice G 1216 5776. replace (A + 168 + 1216) with (A + 1384) in G by lia. exact G. Qed.
End ZBlk.

Lemma u16s_zero_seqA : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = repeat bz (2 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (2 * S n)%nat with (2 + 2 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.
Lemma av16_zeroA : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u16s (av16 a n) = repeat bz (Z.to_nat (2 * n)).
Proof.
  intros a n Hn Hf. unfold av16, zseq. rewrite (u16s_zero_seqA (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.

Definition ist_init14A (S A : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C4 (wz 0); C4 (wz (-1)); C4 (wz 32768); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (A + 1384)); C8 (wz (A + 1384));
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (A + 1384))].
Definition ist_init14T : list cell := [C4 (wz 1); C4 (wz (-1)); C4 (wz 0); CB 4 (repeat bz 4)].

Ltac ired14A := cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler icset_data_type icset_msg irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret wset_s wset_c wset_r].

Ltac iinit_red14A :=
  unfold iinit_of, ireset_s, s_pre, is_of_oracle, lay_ref;
  cbn [lay_mode lay_last lay_wrap lay_havedict lay_flags lay_dmax lay_check lay_total lay_head lay_wbits lay_wsize lay_whave lay_wnext lay_window lay_hold lay_bits
       lay_length lay_offset lay_extra lay_lencode lay_distcode lay_lenbits lay_distbits lay_ncode lay_nlen lay_ndist lay_have lay_next lay_lens lay_work lay_codes
       lay_sane lay_back lay_was Z_irep.il_S Z_irep.il_As Z_irep.il_Aw Z_irep.il_NI Z_irep.il_NO];
  ired14A; change (ir2_wrap MAX_WBITS) with 5; change (ir2_wb MAX_WBITS) with 15;
  cbn [Z_irep.win_addr ZG_irep.cp_addr Z_irep.il_As Z_irep.il_S].

Lemma le8_mode_last14 : le8 (wz 16180) = le4 (wz 16180) ++ le4 (wz 0).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.
Lemma le8_hd_flags14 : le8 (wz (-4294967296)) = le4 (wz 0) ++ le4 (wz (-1)).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.
Lemma le8_0014 : le8 (wz 0) = le4 (wz 0) ++ le4 (wz 0).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.
Lemma le8_sane_back14 : le8 (wz 18446744069414584321) = le4 (wz 1) ++ le4 (wz (-1)).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.

Section IST14R.
Variable segs : list Segment.
Lemma ist14A_of_post : forall (m : mem) S A, rw_cells segs m A (Z_ireset2.ireset14_post S A) -> rw_cells segs m A (ist_init14A S A).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZG_iinit_kit ()) [] "p%1p%2p'2g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1O1S14O1O1O1S15O1S16O1g002;Q10Q11Q14O1O1S17O1pB1000g002]S18Q18g003;p,4segsf2f0g004[S19f1f0O2O4g006Cp,4segsf3f1Q19f2f1O2S1:g007kf2f1O2S1;f0g009TS1<g009oS1=g00:KS1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1>Q1=Q1=O2S1?O2S1@O2S1AO2S1BO2S1CO2S1DO2S1EO2S1FO2S1GO2S1HO2S1IO2S1JO2S1KO2S1LO2S1MO2S1NO2S1OO2S1PO2S1QO2S1RO2S1SO2S1TO2S1UO2S1VO2S1WO2S1XO2S1YO2S1ZO2S1[O2S1\O2S1]O2g00:fS1^Q1<Q1=Q1]Q1^Q1<Q1=Q1\Q1^Q1<Q1=Q1[Q1^Q1<Q1=Q1ZQ1^Q1<Q1=Q1YQ1^Q1<Q1=Q1XQ1^Q1<Q1=Q1WQ1^Q1<Q1=Q1VQ1^Q1<Q1=Q1UQ1^Q1<Q1=Q1TQ1^Q1<Q1=Q1SQ1^Q1<Q1=Q1RQ1^Q1<Q1=Q1QQ1^Q1<Q1=Q1PQ1^Q1<Q1=Q1OQ1^Q1<Q1=Q1NQ1^Q1<Q1=Q1MQ1^Q1<Q1=Q1LQ1^Q1<Q1=Q1KQ1^Q1<Q1=Q1JQ1^Q1<Q1=Q1IQ1^Q1<Q1=Q1HQ1^Q1<Q1=Q1GQ1^Q1<Q1=Q1FQ1^Q1<Q1=Q1EQ1^Q1<Q1=Q1DQ1^Q1<Q1=Q1CQ1^Q1<Q1=Q1BQ1^Q1<Q1=Q1AQ1^Q1<Q1=Q1@Q1^Q1<Q1=Q1?Q1^Q1<Q1=Q1=Q1^Q1^O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4g00;BS1_g00<cS1`g00=CS1ag00>bS1bg00@AS1cQ16f2O2S1dO1S1eQ1`Q1ag00@gS1fQ1cQ16g00BFS1gQ12Q12g00BdS1hQ12Q1hQ1hQ12Q12Q1hQ1hQ1hQ1hQ1hQ13O1O1O1S1iO1O1O1O1O1O1O1O1O1O1O1O2S1jO1Q1`Q1aQ1fQ1cQ16g00CIO2S1kO1S1lQ1`Q1aQ1fQ1cQ16Q1gQ1hQ12Q13O1O1S1mO1O2S1nO1S1oQ1`Q1aQ1oQ1`Q1aQ1lQ1`Q1aQ1fQ1cQ16g00CgS1pQ13O1O2S1qO1Q1`Q1aQ1fQ1cQ16Q1gQ12Q12Q12Q12Q12Q12Q12Q12Q12Q15O1O1O1O1O1O1O1O1O1S1rO1O2S1sO1S1tQ1`Q1aQ1lQ1`Q1aQ1bQ1kO1S1uQ1`Q1aQ1uQ1`Q1aQ1uQ1`Q1aQ1fQ1cQ16Q1gQ1iO1O2S1vO1S1wQ1`Q1aQ1wQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1uQ1`Q1aQ1uQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1bQ1cQ16g00DES1xf1Q1gQ12Q12Q12Q1hQ12Q1hQ1hQ12Q1mO1O1O1O1O1O1O1O1O1S1yO2O2S1zO1S1{Q1`Q1aQ1{Q1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1lQ1`Q1aQ1{g00DbS1|Q1aO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S1}O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S1~O1eQ1_Q1;O1eg00EBS20g00E`Q17O1S21g00F@S22Q17g00F]S23Q1jO1S24Q23Q1kO1S25O3S26Q21g00H7S27Q21Q22Q17g00HQS28Q1cQ16f3O2O1S29Q22Q17Q24Q22Q17Q25Q22Q17Q23Q1nO1S2:Q22Q17Q2:Q22Q17Q25Q22Q17Q23Q1qO1S2;Q22Q17Q23Q1sO1S2<Q22Q17Q25Q22Q17Q28Q1kO1S2=Q22Q17Q2=Q22Q17Q2=Q22Q17Q23Q1vO1S2>Q22Q17Q2>Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2=Q22Q17Q2=Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q28Q1cQ16Q1xf2Q1yO2O2O1S2?Q22Q17Q2?Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2?Q1|Q17O1S2@O3O3O3O3O3O3O3O3O3O3O3O3O3S2AO3O3O3O3S2BO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S2CQ22Q17Q29Q22Q17f0Q22Q17Q2:Q22Q17Q2:Q22Q17Q28Q1cQ16Q1pQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1rO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S2DO1S2EQ22Q17Q2<Q22Q17Q25Q22Q17Q2=Q22Q17Q2=Q22Q17Q2=Q22Q17Q2>Q22Q17Q2>Q22Q17Q2=Q2BO3O3O3O3O3O3O3O3S2FO3O3O3O3O3O3i201lpB0120Q20Q21Q22Q17Q25Q2;O3S2GQ21Q27Q21Q2CQ22Q17Q29Q22Q17Q26Q22Q17Q2:Q22Q17Q2:Q22Q17f0Q2FO3O3O3O3O3O3pB0120Q20Q21Q22Q17Q25Q25O3S2HQ21Q27Q21Q22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17f0Q22Q17f0Q22Q17f0Q22Q17Q2>Q22Q17Q2>Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17f0Q22Q17f0Q2AO3O3O3O3S2IO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q22Q17Q29Q22Q17Q26Q22Q17Q2:Q22Q17Q2:Q22Q17Q2GQ22Q17Q2<Q22Q17Q25Q22Q17f0Q22Q17f0Q22Q17f0Q22Q17Q2>Q22Q17Q2>Q22Q17f0Q2IO3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120g00IkS2JQ21Q22Q17Q25Q22Q17Q25Q22Q17Q2HQ22Q17Q2HQ22Q17Q2>Q22Q17Q2>Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2HQ22Q17Q2HQ22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q28Q1zO1S2KQ22Q17Q2KQ22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2KQ2@O3O3O3O3O3O3O3O3O3O3O3O3O3S2LO3S2MO3S2NO3O3O3O3O3O3S2OO3S2PO3S2QO3O3Q21Q27Q21Q22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25f0O3S2RO3O3O3O3O3O3O3O3S2SQ22Q17Q29Q22Q17Q26Q22Q17Q2:Q22Q17Q2:Q22Q17Q2GQ22Q17Q2<Q22Q17Q25Q22Q17Q2HQ22Q17Q2HQ22Q17Q2HQ22Q17Q2>Q22Q17Q2>Q22Q17Q2HQ22Q17Q25Q22Q17Q25Q22Q17Q2HQ22Q17Q2HQ2AO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S2TO3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2PO3O3Q21Q27Q21Q22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17Q25Q2RO3S2UO3S2VO3O3O3O3O3O3O3O3S2WQ2TO3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2OO3O3Q21Q27Q21Q22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17Q25Q2VO3S2XO3S2YO3O3O3O3O3O3O3O3S2ZQ2TO3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2MO3O3Q21Q27Q21Q22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2>Q22Q17Q2>Q2XO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q22Q17Q29Q22Q17Q26Q22Q17Q2:Q22Q17Q2:Q22Q17Q2GQ22Q17Q2<Q22Q17Q25Q22Q17Q2HQ22Q17Q2HQ22Q17Q2HQ22Q17Q2>Q22Q17Q2>Q22Q17Q2HQ2UO3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2LO3O3S2[Q21Q27Q21Q22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2>Q22Q17Q2>Q22Q17Q25Q2YO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q22Q17Q29Q22Q17Q26Q22Q17Q2:Q22Q17Q2:Q22Q17Q2GQ22Q17Q2<Q22Q17Q25Q22Q17Q2HQ22Q17Q2HQ22Q17Q2HQ22Q17Q2>Q22Q17Q2>Q22Q17Q2HQ2XO3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q2JQ21Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q2GQ22Q17Q2<Q22Q17Q25Q22Q17Q2HQ22Q17Q2HQ22Q17Q2HQ22Q17Q2>Q22Q17Q2>Q22Q17Q2HQ22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q2[O3O3O3O3S2\O3S2]O3O3S2^O3S2_O3S2`O3S2aO3O3S2bO3S2cO3O3S2dO3O3Q21Q27Q21Q22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2>Q22Q17Q2>Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q2AO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S2eQ22Q17Q29f0O3O3pB0120Q2JQ21Q22Q17Q25Q22Q17Q2;Q2bO3O3Q21Q27Q21Q2eQ22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:f0O3O3O3O3O3O3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2`O3O3Q21Q27Q21Q2eQ2SO3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2_O3O3Q21Q27Q21Q2eQ2WO3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2^O3O3Q21Q27Q21Q2eQ2ZO3pB0120Q2JQ21Q22Q17Q25Q22Q17Q25Q2\O3O3S2fQ21Q27Q21Q2eQ22Q17Q29Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2>Q22Q17Q2>f0O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120g00JGS2gQ21Q22Q17Q28Q1dO1Q22Q17Q24Q22Q17Q25Q22Q17Q2:Q22Q17Q2:Q22Q17Q25Q22Q17Q2;Q22Q17Q2<Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q25Q22Q17Q2>Q22Q17Q2>Q2fO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O2Q2]g00JaS2hQ17Q25Q25Q2\O4O6Q2_Q2hQ17Q25Q25Q2^O4O6Q2`Q2hQ17Q25Q25Q2_O4O6Q2aQ2hQ17Q25Q25Q2`O4O6Q2cQ2hQ17Q25Q2;Q2bO4O6Q22Q17Q26Q2dO3Q2hQ17Q24Q25Q2dO4O6Q2MQ2hQ17Q25Q25Q2LO4O6Q2NQ2hQ17Q25Q25Q2MO4O6Q2PQ2hQ17Q25Q25Q2OO4O6Q2QQ2hQ17Q25Q25Q2PO4O6Q22Q17Q2HQ2QO3Q2hQ17Q25Q25Q2QO4O6Q2=g00K?O6Q2Eg00LeO6Q28Q1jO1g00NQO6Q27Q21g00P>S2iQ1~O1Q2iQ1`Q1aQ1eQ1`Q1aQ1bQ1jO1Q1`Q1aQ1oQ1`Q1aQ1oQ1`Q1aQ1bQ2DO1Q1`Q1aQ1tQ1`Q1aQ1lQ1`Q1aQ1uQ1`Q1aQ1uQ1`Q1aQ1uQ1`Q1aQ1wQ1`Q1aQ1wQ1`Q1aQ1uQ1}O3O3O3O3O3O3O3O3O3O3O3O3O3O1O3eQ27Q21Q2iQ1;O1Q2iQ1:O1O3eQ2gg00Qbg00RAQ1:O1O2O9i212GApB0121i221ApB0122i231SpB0123i241mpB0124o").
Qed.
Lemma ist14T_of_post : forall (m : mem) A, rw_cells segs m (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)] ->
  rw_cells segs m (A + 7160) ist_init14T.
Proof.
  intros m A GT. eapply (InitMem.rw_cells_recast segs); [exact GT| | | reflexivity].
  - unfold ist_init14T. cbn [cells_wf cell_wf]. rewrite repeat_length. repeat split.
  - unfold ist_init14T. cbn [cells_bytes cbytes]. rewrite le8_sane_back14. rewrite <- !app_assoc. reflexivity.
Qed.
End IST14R.

Section IST14.
Variable I : iimg.
Variable segs : list Segment.

Lemma iinit_IST14A : forall (m : mem) S A NI NO (junk : list byte),
  rw_cells segs m A (ist_init14A S A) ->
  rw_cells segs m (A + 7160) ist_init14T ->
  rw_cells segs m (A + 168) [CB (Z.to_nat 6992) (repeat bz (Z.to_nat 6992))] ->
  ilay_okA I (Z_irep.mkIL S A 0 NI NO) (iinit_of (orc junk)) ->
  IST I segs m (Z_irep.mkIL S A 0 NI NO) (iinit_of (orc junk)).
Proof.
  intros m S A NI NO junk GA GT GZ LOK.
  pose proof (zblk_lens segs m A GZ) as ZL. pose proof (zblk_work segs m A GZ) as ZW. pose proof (zblk_codes segs m A GZ) as ZC.
  constructor.
  - unfold isA, isA_cells. iinit_red14A. unfold HEAD.
    rewrite ?init_u16_z0A, ?init_u32_z0A, ?init_u64_z0A. rewrite !Z.mul_0_r, !Z.add_0_r.
    unfold ist_init14A in GA. exact GA.
  - unfold isT. exists (repeat bz 4). unfold isT_cells. iinit_red14A. rewrite ?init_u32_z0A.
    unfold ist_init14T in GT. exact GT.
  - unfold ilens, u16arr. iinit_red14A. apply u8arr_of_rw_cells in ZL.
    rewrite (av16_zeroA _ 320) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply init_u16_z0A).
    exact ZL.
  - unfold iwork, u16arr. iinit_red14A. apply u8arr_of_rw_cells in ZW.
    rewrite (av16_zeroA _ 288) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply init_u16_z0A).
    exact ZW.
  - unfold icodes, u32arr. iinit_red14A. apply u8arr_of_rw_cells in ZC. destruct ZC as [ZB ZW']. split.
    + rewrite (av32_zeroA _ 1444) by (try lia; intros i Hi; unfold iarr_u32_of; rewrite arr_get_init; apply init_u32_z0A).
      exact ZB.
    + rewrite av32_length. rewrite repeat_length in ZW'. exact ZW'.
  - unfold iwin. iinit_red14A. exact Logic.I.
  - unfold iarrs. iinit_red14A. unfold iarr_u16_of, iarr_u32_of. rewrite !arr_len_init. repeat split; try reflexivity.
    intros NE. exfalso. apply NE. reflexivity.
  - exact LOK.
Qed.
End IST14.

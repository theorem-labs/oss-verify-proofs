(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Startup_glue Zh_kit Z_kit Z_dview Z_dinit_kit Z_irep Z_ikit Z_iinit_kit InitMem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface InflateState RefInflateSafeTY RefInflateInit1 RefInflateInit_run ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition ist14 (strm mode last wrap reqwrap havedict flags dmax total head reqbits wbits wsize whave wnext hold bits
                  lencode distcode next : Z) : list cell :=
  [C8 (wz strm); C4 (wz mode); C4 (wz last); C4 (wz wrap); C4 (wz reqwrap); C4 (wz havedict); C4 (wz flags); C4 (wz dmax);
   C4 (wz 0); C8 (wz 0); C8 (wz total); C8 (wz head); C4 (wz reqbits); C4 (wz wbits); C4 (wz wsize); C4 (wz whave);
   C4 (wz wnext); C4 (wz 0); C8 (wz 0); C8 (wz hold); C4 (wz bits); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz lencode); C8 (wz distcode); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz next)].

Definition ist14_tail (sane back : Z) : list cell := [C4 (wz sane); C4 (wz back); C4 (wz 0); C4 (wz 0)].

Definition zeros (n : Z) : list byte := repeat (Z_to_bv 8 0) (Z.to_nat n).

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

Lemma zeros_len : forall n, 0 <= n -> length (zeros n) = Z.to_nat n.
Proof. intros n _. unfold zeros. apply repeat_length. Qed.

Lemma skipn_repeat14 : forall {X} (x : X) (n k : nat), skipn k (repeat x n) = repeat x (n - k).
Proof.
  intros X x n k. revert n. induction k as [|k IH]; intros n; [cbn [skipn]; rewrite Nat.sub_0_r; reflexivity|].
  destruct n as [|n]; [reflexivity|]. cbn [repeat skipn]. rewrite IH. reflexivity.
Qed.
Lemma firstn_repeat14 : forall {X} (x : X) (n k : nat), (k <= n)%nat -> firstn k (repeat x n) = repeat x k.
Proof.
  intros X x n k. revert n. induction k as [|k IH]; intros n Hk; [reflexivity|].
  destruct n as [|n]; [lia|]. cbn [repeat firstn]. rewrite IH by lia. reflexivity.
Qed.

Lemma sub_zeros : forall n off k, 0 <= off -> 0 <= k -> off + k <= n ->
  sub (zeros n) (Z.to_nat off) (Z.to_nat k) = zeros k.
Proof.
  intros n off k Ho Hk Hn. unfold sub, zeros. rewrite skipn_repeat14. rewrite firstn_repeat14 by lia.
  reflexivity.
Qed.

(* the zeroed block, cut into the head row, the three arrays and the tail row *)
Section Recast14.
Variable segs : list Segment.
Variable m : mem.
Variable As : Z.
Hypothesis H : rw_cells segs m As [CB (Z.to_nat 7176) (zeros 7176)].

Local Ltac prep GA off n :=
  let H' := fresh in
  pose proof H as H'; rewrite <- (zeros_len 7176) in H' at 1 by lia;
  pose proof (cb_subZ segs m As (zeros 7176) off n H' ltac:(lia) ltac:(lia) ltac:(rewrite zeros_len by lia; lia)) as GA;
  clear H'; rewrite (sub_zeros 7176 off n) in GA by lia.

Lemma irecast14_head : rw_cells segs m As (ist14 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).
Proof.
  prep GA 0 168. rewrite Z.add_0_r in GA.
  eapply (InitMem.rw_cells_recast segs); [exact GA| | | reflexivity].
  - unfold ist14. cbn [cells_wf cell_wf]. repeat split.
  - unfold ist14, zeros. vm_compute. reflexivity.
Qed.

Lemma irecast14_tail : rw_cells segs m (As + 7160) (ist14_tail 0 0).
Proof.
  prep GA 7160 16.
  eapply (InitMem.rw_cells_recast segs); [exact GA| | | reflexivity].
  - unfold ist14_tail. cbn [cells_wf cell_wf]. repeat split.
  - unfold ist14_tail, zeros. vm_compute. reflexivity.
Qed.

Lemma irecast14_lens : rw_cells segs m (As + 168) [CB (Z.to_nat 640) (zeros 640)].
Proof. prep GA 168 640. exact GA. Qed.
Lemma irecast14_work : rw_cells segs m (As + 808) [CB (Z.to_nat 576) (zeros 576)].
Proof. prep GA 808 576. exact GA. Qed.
Lemma irecast14_codes : rw_cells segs m (As + 1384) [CB (Z.to_nat 5776) (zeros 5776)].
Proof. prep GA 1384 5776. exact GA. Qed.
End Recast14.

(* the model's fresh 1.4 state over the zeroed block: the oracle reads 0 everywhere (P/Z_iinit's Zeros section, here
   over the whole block) *)
Lemma nth_repeat14 : forall {X} (x : X) n k, nth k (repeat x n) x = x.
Proof. intros X x n. induction n as [|n IH]; intros k; [destruct k; reflexivity|]. destruct k; [reflexivity| apply IH]. Qed.

Lemma orc_zeros : forall k, 0 <= k < 7176 -> orc (zeros 7176) k = 0.
Proof. intros k Hk. unfold orc, zeros. rewrite nth_repeat14. reflexivity. Qed.
Lemma izero16_z : forall b i, 0 <= b + 2 * i -> b + 2 * i + 2 <= 7176 -> init_u16 (orc (zeros 7176)) b i = 0.
Proof.
  intros b i H1 H2. rewrite (init_u16_ole (orc (zeros 7176)) (orc_range (zeros 7176))). apply ole_zero.
  intros k Hk. apply orc_zeros. cbn in Hk. lia.
Qed.
Lemma izero32_z : forall b i, 0 <= b + 4 * i -> b + 4 * i + 4 <= 7176 -> init_u32 (orc (zeros 7176)) b i = 0.
Proof.
  intros b i H1 H2. rewrite (init_u32_ole (orc (zeros 7176)) (orc_range (zeros 7176))). apply ole_zero.
  intros k Hk. apply orc_zeros. cbn in Hk. lia.
Qed.
Lemma izero64_z : forall b i, 0 <= b + 8 * i -> b + 8 * i + 8 <= 7176 -> init_u64 (orc (zeros 7176)) b i = 0.
Proof.
  intros b i H1 H2. rewrite (init_u64_ole (orc (zeros 7176)) (orc_range (zeros 7176))). apply ole_zero.
  intros k Hk. apply orc_zeros. cbn in Hk. lia.
Qed.

(* the 1.4 model (zmemzero) builds the fresh arrays from the zero oracle *)
Lemma z0_range14 : forall i : Z, 0 <= (fun _ : Z => 0) i < 256.
Proof. intros i. cbv beta. lia. Qed.
Lemma init_u16_z0_14 : forall b i, init_u16 (fun _ : Z => 0) b i = 0.
Proof. intros b i. rewrite (init_u16_ole _ z0_range14). apply ole_zero. intros k _. reflexivity. Qed.
Lemma init_u32_z0_14 : forall b i, init_u32 (fun _ : Z => 0) b i = 0.
Proof. intros b i. rewrite (init_u32_ole _ z0_range14). apply ole_zero. intros k _. reflexivity. Qed.
Lemma init_u64_z0_14 : forall b i, init_u64 (fun _ : Z => 0) b i = 0.
Proof. intros b i. rewrite (init_u64_ole _ z0_range14). apply ole_zero. intros k _. reflexivity. Qed.

Local Transparent zseq.
Lemma u32s_zero_seq14 : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = repeat (Z_to_bv 8 0) (4 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u32s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (4 * S n)%nat with (4 + 4 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.
Lemma av32_zero14 : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u32s (av32 a n) = repeat (Z_to_bv 8 0) (Z.to_nat (4 * n)).
Proof.
  intros a n Hn Hf. unfold av32, zseq. rewrite (u32s_zero_seq14 (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.

Local Ltac ired14 := cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler icset_data_type icset_msg irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret wset_s wset_c wset_r].

Ltac iinit_redA14 :=
  unfold iinit_of, ireset_s, s_pre, is_of_oracle, lay_ref;
  cbn [lay_mode lay_last lay_wrap lay_havedict lay_flags lay_dmax lay_check lay_total lay_head lay_wbits lay_wsize lay_whave lay_wnext lay_window lay_hold lay_bits
       lay_length lay_offset lay_extra lay_lencode lay_distcode lay_lenbits lay_distbits lay_ncode lay_nlen lay_ndist lay_have lay_next lay_lens lay_work lay_codes
       lay_sane lay_back lay_was Z_irep.il_S Z_irep.il_As Z_irep.il_Aw Z_irep.il_NI Z_irep.il_NO];
  ired14; change (ir2_wrap MAX_WBITS) with 5; change (ir2_wb MAX_WBITS) with 15;
  cbn [Z_irep.win_addr ZG_irep.cp_addr Z_irep.il_As Z_irep.il_S].

Section InitIST14.
Variable I : iimg.
Variable segs : list Segment.
Lemma iinit_IST14_A : forall (m : mem) S A NI NO,
  rw_cells segs m A (ist14 S 16180 0 5 5 0 (-1) 32768 0 0 15 15 0 0 0 0 0 (A + 1384) (A + 1384) (A + 1384)) ->
  rw_cells segs m (A + 7160) (ist14_tail 1 (-1)) ->
  rw_cells segs m (A + 168) [CB (Z.to_nat 640) (zeros 640)] ->
  rw_cells segs m (A + 808) [CB (Z.to_nat 576) (zeros 576)] ->
  rw_cells segs m (A + 1384) [CB (Z.to_nat 5776) (zeros 5776)] ->
  ilay_okA I (Z_irep.mkIL S A 0 NI NO) (iinit_of (orc (zeros 7176))) ->
  IST I segs m (Z_irep.mkIL S A 0 NI NO) (iinit_of (orc (zeros 7176))).
Proof.
  intros m S A NI NO GA GT ZL ZW ZC LOK.
  constructor.
  - unfold isA, isA_cells. iinit_redA14.
    rewrite ?izero32_z, ?izero64_z, ?izero16_z by lia.
    unfold HEAD. rewrite ?Z.mul_0_r, ?Z.add_0_r. unfold ist14 in GA. exact GA.
  - unfold isT. exists (le4 (wz 0)). unfold isT_cells. iinit_redA14.
    rewrite ?izero32_z by lia. unfold ist14_tail in GT.
    eapply (InitMem.rw_cells_recast segs); [exact GT| | | reflexivity].
    + cbn [cells_wf cell_wf]. repeat split; try apply length_le4.
    + cbn [cells_bytes cbytes]. reflexivity.
  - unfold ilens, u16arr. iinit_redA14. apply u8arr_of_rw_cells in ZL. unfold zeros in ZL.
    rewrite (Z_dinit_kit.av16_zero _ 320) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init;
                                                first [apply init_u16_z0_14 | apply izero16_z; lia]).
    exact ZL.
  - unfold iwork, u16arr. iinit_redA14. apply u8arr_of_rw_cells in ZW. unfold zeros in ZW.
    rewrite (Z_dinit_kit.av16_zero _ 288) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init;
                                                first [apply init_u16_z0_14 | apply izero16_z; lia]).
    exact ZW.
  - unfold icodes, u32arr. iinit_redA14. apply u8arr_of_rw_cells in ZC. unfold zeros in ZC. destruct ZC as [ZB ZW']. split.
    + rewrite (av32_zero14 _ 1444) by (try lia; intros i Hi; unfold iarr_u32_of; rewrite arr_get_init;
                                       first [apply init_u32_z0_14 | apply izero32_z; lia]).
      exact ZB.
    + lazymatch goal with |- context [length (av32 ?a ?n)] =>
        replace (4 * Z.of_nat (length (av32 a n)))
          with (Z.of_nat (length (repeat (Z_to_bv 8 0) (Z.to_nat 5776)))) by (rewrite av32_length, repeat_length; lia) end.
      exact ZW'.
  - unfold iwin. iinit_redA14. exact Logic.I.
  - unfold iarrs. iinit_redA14. unfold iarr_u16_of, iarr_u32_of. rewrite !arr_len_init. repeat split; try reflexivity.
    intros NE. exfalso. apply NE. reflexivity.
  - exact LOK.
Qed.
End InitIST14.

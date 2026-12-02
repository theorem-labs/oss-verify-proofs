(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require GlobShzA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

#[local] Abbreviation SEG3 := Tgt_checksum_fuzzer_dsl_asan_segment_003.



Definition SW_OFF : N := Z.to_N (AddrA.d_ser_win - AddrA.seg3_lo).



Definition sw_is_some {A : Type} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition sw_bytes_ok : bool := sw_is_some (segment_read_bytes (seg_bytes SEG3) SW_OFF (Z.to_nat 40960)).

Lemma sw_bytes_ok_true : sw_bytes_ok = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sw_seg3 : seg_readable SEG3 = true /\ seg_writable SEG3 = true /\ seg_base SEG3 = Z.to_N AddrA.seg3_lo.
Proof. vm_compute. auto. Qed.

Lemma srb_byte : forall bs n off L, segment_read_bytes bs off n = Some L ->
  forall i, (i < n)%nat -> exists b, segment_byte_at bs (off + N.of_nat i) = Some b.
Proof.
  intros bs n. induction n as [|n IH]; intros off L H i Hi; [lia|].
  cbn [segment_read_bytes] in H.
  destruct (segment_byte_at bs off) as [b|] eqn:E; [|discriminate].
  destruct (segment_read_bytes bs (off + 1) n) as [r|] eqn:E2; [|discriminate].
  destruct i as [|i].
  - exists b. rewrite N.add_0_r. exact E.
  - destruct (IH (off + 1)%N r E2 i ltac:(lia)) as (b' & Hb').
    exists b'. replace (off + N.of_nat (S i))%N with (off + 1 + N.of_nat i)%N by lia. exact Hb'.
Qed.

Lemma sw_byte : forall x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 ->
  exists b, segment_byte_at (seg_bytes SEG3) (Z.to_N (x - AddrA.seg3_lo)) = Some b.
Proof.
  intros x Hx.
  assert (T : match segment_read_bytes (seg_bytes SEG3) SW_OFF (Z.to_nat 40960) with Some _ => true | None => false end
              = true) by (vm_compute; reflexivity).
  destruct (segment_read_bytes (seg_bytes SEG3) SW_OFF (Z.to_nat 40960)) as [L|] eqn:E; [|discriminate].
  destruct (srb_byte _ _ _ L E (Z.to_nat (x - AddrA.d_ser_win)) ltac:(lia)) as (b & Hb).
  exists b. replace (Z.to_N (x - AddrA.seg3_lo)) with (SW_OFF + N.of_nat (Z.to_nat (x - AddrA.d_ser_win)))%N
    by (unfold SW_OFF; lia).
  exact Hb.
Qed.

Lemma sw_find : forall x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> find_segment psegs x 1 = Some SEG3.
Proof.
  intros x Hx. rewrite p_find_segment_1 by lia.
  replace (AddrA.img_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.seg1_lo) with false by (symmetry; apply Z.leb_gt; lia).
  replace (AddrA.seg1_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.seg2_lo) with false by (symmetry; apply Z.leb_gt; lia).
  replace (AddrA.seg2_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.seg3_lo) with false by (symmetry; apply Z.leb_gt; lia).
  replace (AddrA.seg3_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.img_hi) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

 
Lemma sw_rom : forall x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> exists b, seg_rom psegs (Mem.wa x) = Some b.
Proof.
  intros x Hx. pose proof sw_seg3 as (R & _ & B).
  destruct (sw_byte x Hx) as (b & Hb). exists b.
  unfold seg_rom, memory_read. rewrite Mem.wa_unsigned by lia. change (Z.of_N 1) with 1.
  rewrite (sw_find x Hx). cbv beta iota zeta. rewrite R, B. change (N.to_nat 1) with 1%nat.
  cbn [segment_read_bytes]. rewrite Hb. reflexivity.
Qed.

 
Lemma sw_wview : forall (m : word -> option byte) x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> wview psegs m (Mem.wa x) <> None.
Proof.
  intros m x Hx. pose proof sw_seg3 as (_ & W & B).
  unfold wview. destruct (m (Mem.wa x)); [discriminate|].
  rewrite Mem.wa_unsigned by lia. rewrite (sw_find x Hx). cbv beta iota zeta. rewrite W, B.
  destruct (sw_byte x Hx) as (b & Hb). rewrite Hb. discriminate.
Qed.

 
Lemma sw_cells : forall (m : word -> option byte),
  exists jw, Step.rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 40960) jw].
Proof.
  intros m.
  set (f := fun i : nat => match Mem.mrd psegs m (Mem.wa (AddrA.d_ser_win + Z.of_nat i)) with
                           | Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat 40960))).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [|exact I]. rewrite length_map, length_seq. reflexivity.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    split; [lia|]. split; [rewrite length_map, length_seq; lia|].
    intros i Hi. rewrite length_map, length_seq in Hi.
    rewrite nth_error_map, (nth_error_nth' _ 0%nat) by (rewrite length_seq; exact Hi).
    rewrite seq_nth by exact Hi. cbn [option_map]. unfold f. rewrite Nat.add_0_l.
    destruct (Mem.mrd psegs m (Mem.wa (AddrA.d_ser_win + Z.of_nat i))) as [b|] eqn:E; [reflexivity|].
    exfalso. unfold Mem.mrd in E. destruct (m (Mem.wa (AddrA.d_ser_win + Z.of_nat i))); [discriminate|].
    destruct (sw_rom (AddrA.d_ser_win + Z.of_nat i) ltac:(lia)) as (b & Hb). rewrite Hb in E. discriminate.
  - cbn [cells_size csize]. rewrite Nat.add_0_r.
    split; [lia|]. split; [lia|]. intros i Hi. apply sw_wview. lia.
Qed.

Section SerWin.
  Context {rc : runConstT}.

   
  Lemma serwin_TopA : forall m, GlobShzTopA.glob_shzTopA m -> Mem.mem_inv psegs m ->
    (exists jw, Step.rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 40960) jw]) /\ shz psegs m AddrA.d_ser_win 32768
    /\ Callee6a.asan_win m AddrA.d_ser_win 32768.
  Proof.
    intros m G _. split; [exact (sw_cells m)|].
    apply (GlobShzA.glob_okA m AddrA.d_ser_win 32768 (GlobShzTopA.gs_tabTopA m G)).
    - unfold GlobShzA.ASAN_GLOBALS_A. cbn [In]. repeat (first [left; reflexivity | right]).
    - unfold GlobShzA.relro_globA. lia.
  Qed.
End SerWin.

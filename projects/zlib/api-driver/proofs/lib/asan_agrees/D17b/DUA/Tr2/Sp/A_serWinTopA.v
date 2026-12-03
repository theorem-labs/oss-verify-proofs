(* HAND EDITION OF A MOVED TWIN: ONE DERIVED LITERAL CORRECTED, nothing else (owner of the edition       ).
   THE LITERAL: `SW_OFF`, an N: THE OFFSET OF THE SYMBOL `ser_win` (dsl.c's static window buffer, LOCAL, 40960 bytes)
   INSIDE LOAD SEGMENT 3 (the rw- data segment, TgtO_checksum_fuzzer_dsl_asan_segment_003): SW_OFF = (address of
   ser_win) - (base of segment 3).
   WHERE THE ORIGINAL's TWO NUMBERS WERE READ: Orig/DUA/AddrA.v (round o9's tree, as it stands in F/trial/tr3/tree):
   l.2462 `Notation d_ser_win := ([a1115])` and l.36 `Notation seg3_lo := ([a1115])`; the text's own `sw_seg3`
   checks `seg_base SEG3` by vm_compute. So SW_OFF = d_ser_win - seg3_lo (11-15 values: [a1115]).
   The patched image: d_ser_win = [a1115], the same segment base, which the twin kept.
   FOR ANOTHER IMAGE (the delivered one): take ITS AddrA's d_ser_win and seg3_lo and subtract; the text's `sw_byte`
   has the check: its step `unfold SW_OFF; lia` fails when SW_OFF is not (the address in the text) - seg3_lo (the
   twin with the patched number had no product in round o9's tree).
   THE KIND, for the moving tool's list: a literal equal to (a moved address) - (a segment base), standing in a
   Definition of its own, with the address only in a comment beside it. *)
(*        (                ),            (G2, the ASan ORIGINAL image):                             the mover's twin
            with ONE number corrected (spec                                      ): SW_OFF, ser_win's offset in
   segment 3, is the original's (the twin kept the patched image's value beside the moved address: a derived literal
   the mover did not move; 11-15 values [a1115]). r2 (         ): every such number by AddrA name.        's header (its [a1115] is the patched address): *)
(* reloc14 c19d5a95b58fa534691742abb59e62bf *)
(*         (ASan serializers,           ;                 ): SERWIN, the K_INF / K_DEF serializers' Section law on
   dsl.c's static ser_win (A_serInfA / A_serDefA,              /                form), at the composition's glob_shzA,
   GlobShzTopA.glob_shzTopA:
   - its 40960 bytes' cells: the image's .bss in segment 3 (rw-), whose data holds every one of them (checked once by
     vm_compute), so the read view and the writable view are defined there whatever the overlay holds;
   - the shadow and the ASan window of its C array's 32768 bytes: GlobShzA.glob_okA at the descriptor row
     ([a1115], 32768). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec RunConst Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

#[local] Abbreviation SEG3 := Tgt_checksum_fuzzer_dsl_asan_segment_003.

(** ser_win lies at this offset of segment 3. r2 (         ,                  , declines_a1): the derived literal
    (11-15: the 11-15 address of ser_win minus segment 3's base) written as d_ser_win - seg3_lo of the r2 pin's AddrA *)
Definition SW_OFF : N := Z.to_N (AddrA.d_ser_win - AddrA.seg3_lo).

(** every byte of ser_win's 40960 is in segment 3's data.     (         ): the match through a helper with a variable
    scrutinee (the same bool, definitionally): a `match` written on the closed read made the elaborator reduce the whole
    40960-byte read (23.4 s;                       ), vm_compute does it in 0.7 s *)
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

(** the read view: the segment's byte when the overlay holds none *)
Lemma sw_rom : forall x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> exists b, seg_rom psegs (Mem.wa x) = Some b.
Proof.
  intros x Hx. pose proof sw_seg3 as (R & _ & B).
  destruct (sw_byte x Hx) as (b & Hb). exists b.
  unfold seg_rom, memory_read. rewrite Mem.wa_unsigned by lia. change (Z.of_N 1) with 1.
  rewrite (sw_find x Hx). cbv beta iota zeta. rewrite R, B. change (N.to_nat 1) with 1%nat.
  cbn [segment_read_bytes]. rewrite Hb. reflexivity.
Qed.

(** the writable view *)
Lemma sw_wview : forall (m : word -> option byte) x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> wview psegs m (Mem.wa x) <> None.
Proof.
  intros m x Hx. pose proof sw_seg3 as (_ & W & B).
  unfold wview. destruct (m (Mem.wa x)); [discriminate|].
  rewrite Mem.wa_unsigned by lia. rewrite (sw_find x Hx). cbv beta iota zeta. rewrite W, B.
  destruct (sw_byte x Hx) as (b & Hb). rewrite Hb. discriminate.
Qed.

(** ser_win's 40960 bytes as one cell, whatever the memory *)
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

  (** SERWIN at glob_shzTopA (mem_inv is not needed: the cells hold at any memory) *)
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

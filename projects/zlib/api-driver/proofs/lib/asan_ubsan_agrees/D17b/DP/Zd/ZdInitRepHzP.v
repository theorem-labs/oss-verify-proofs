(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files):        's recipe (                 with             , md5         ) run on the P fa file ZdInitRepP, its
   ranges located by content and its names converted by        's zdp_conv substitutions (                ).
          's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at a hook kind;          ): ZdInitRepU's layer D generic in the hook kind: the z_stream
   segment 1 leaves (ZdInitRawHzP.zs_st_hz: the hook pointers za / zf, and bytes j0 / j1 deflateInit2_ never stores) as
   ZdInitRstHzP.zsrepI_hz (every counter / cursor cell a junk word of those bytes: zs_fields), and the state handed to
   deflateReset as srep_atI0_hz (init_srepI0's body,                 ). The twin, its scalars and arrays are ZdInitRepU's
   own (hook-free). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p TrInit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP ZdInitCellP ZdInitRstP ZdInitRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitRstHzP ZdInitRawHzP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require PSpFrame.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a junk C4: four bytes read as one little-endian word (PSpFrame.junk8_C8's 4-byte twin) *)
Lemma junk4_C4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (PSpFrame.zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  assert (R : 0 <= PSpFrame.zjunk bs < 2^64).
  { unfold PSpFrame.zjunk. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdInitCellP.bytes_le_to_Z_nonneg bs) as N. rewrite bytes_le_to_Z_le_val in *.
    pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R. rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold PSpFrame.zjunk. rewrite <- L. apply PSpFrame.Z_to_le_bytes_to_Z.
Qed.

Local Notation zj := PSpFrame.zjunk.

(** the z_stream after the state store, field by field: every byte deflateInit2_ did not store read as a junk word *)
Definition zs_fields (j0 j1 : list byte) (S za zf : Z) : list cell :=
  [C8 (Z_to_bv 64 (zj (sl j0 0 8))); C4 (Z_to_bv 64 (zj (sl j0 8 4))); CB 4 (sl j0 12 4);
   C8 (Z_to_bv 64 (zj (sl j0 16 8))); C8 (Z_to_bv 64 (zj (sl j0 24 8)));
   C4 (Z_to_bv 64 (zj (sl j0 32 4))); CB 4 (sl j0 36 4); C8 (Z_to_bv 64 (zj (sl j0 40 8)));
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (zj (sl j1 0 4))); CB 4 (sl j1 4 4); C8 (Z_to_bv 64 (zj (sl j1 8 8)));
   C8 (Z_to_bv 64 (zj (sl j1 16 8)))].

(** the bytes the field split reads, back together (by the 64 / 24 bytes' cases) *)
Lemma j0_merge : forall (j0 rest : list byte), length j0 = 64%nat ->
  sl j0 0 8 ++ (sl j0 8 4 ++ (sl j0 12 4 ++ (sl j0 16 8 ++ (sl j0 24 8 ++ (sl j0 32 4 ++ (sl j0 36 4
    ++ (sl j0 40 8 ++ rest)))))))
  = firstn 48 j0 ++ rest.
Proof. intros j0 rest L. do 64 (destruct j0 as [|? j0]; [discriminate L|]). reflexivity. Qed.

Lemma j1_merge : forall (j1 : list byte), length j1 = 24%nat -> sl j1 0 4 ++ (sl j1 4 4 ++ (sl j1 8 8 ++ sl j1 16 8)) = j1.
Proof. intros j1 L. do 24 (destruct j1 as [|? j1]; [discriminate L|]). destruct j1; [reflexivity | discriminate L]. Qed.

Lemma zs_st_fields : forall (m : mem) pv j0 j1 S za zf, length j0 = 64%nat -> length j1 = 24%nat ->
  rw_cells psegs m pv (zs_st_hz za zf j0 j1 S) -> rw_cells psegs m pv (zs_fields j0 j1 S za zf).
Proof.
  intros m pv j0 j1 S za zf L0 L1 H.
  assert (E8 : forall b o, (o + 8 <= length b)%nat -> cbytes (C8 (Z_to_bv 64 (zj (sl b o 8)))) = sl b o 8).
  { intros b o Hb. pose proof (PSpFrame.junk8_C8 (sl b o 8) (sl_len b o 8 Hb)) as E.
    cbn [cells_bytes] in E. rewrite app_nil_r in E. exact E. }
  assert (E4 : forall b o, (o + 4 <= length b)%nat -> cbytes (C4 (Z_to_bv 64 (zj (sl b o 4)))) = sl b o 4).
  { intros b o Hb. pose proof (junk4_C4 (sl b o 4) (sl_len b o 4 Hb)) as E.
    cbn [cells_bytes] in E. rewrite app_nil_r in E. exact E. }
  eapply InitMem.rw_cells_recast; [exact H | | |].
  - unfold zs_fields. cbn [cells_wf cell_wf]. rewrite !sl_len by lia. repeat split; auto.
  - unfold zs_st_hz, zs_fields. cbn [cells_bytes].
    rewrite (E8 j0 0%nat), (E4 j0 8%nat), (E8 j0 16%nat), (E8 j0 24%nat), (E4 j0 32%nat), (E8 j0 40%nat),
      (E4 j1 0%nat), (E8 j1 8%nat), (E8 j1 16%nat) by lia.
    cbn [cbytes]. rewrite !app_nil_r.
    rewrite (j0_merge j0 _ L0), (j1_merge j1 L1). reflexivity.
  - reflexivity.
Qed.

Section Hz.
Variables (za zf hdr : Z) (j0 j1 : list byte).
Hypothesis L0 : length j0 = 64%nat.
Hypothesis L1 : length j1 = 24%nat.

Local Ltac zsf HF WZ :=
  first
    [ apply cell_rw8; [eapply st_C8; [exact HF | reflexivity | lia | reflexivity] | eapply wr_at_sub; [exact WZ | lia | lia | lia]]
    | apply cell_rw4; [eapply st_C4; [exact HF | reflexivity | lia | reflexivity] | eapply wr_at_sub; [exact WZ | lia | lia | lia]] ].

(** the z_stream after the state store, as the entry form deflateReset takes *)
Lemma init_zsrepI_hz : forall (m : mem) pv S, rw_cells psegs m pv (zs_st_hz za zf j0 j1 S) ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> zsrepI_hz za zf m pv S.
Proof.
  intros m pv S HZ P0 P8 PH.
  pose proof HZ as (_ & WZ). change (Z.of_nat (cells_size (zs_st_hz za zf j0 j1 S))) with 112 in WZ.
  pose proof (zs_st_fields m pv j0 j1 S za zf L0 L1 HZ) as HF.
  unfold zsrepI_hz.
  split; [zsf HF WZ|]. split; [zsf HF WZ|]. split; [zsf HF WZ|]. split; [zsf HF WZ|].
  split; [eexists _, _, _, _, _; split; [zsf HF WZ|]; split; [zsf HF WZ|]; split; [zsf HF WZ|]; split; [zsf HF WZ | zsf HF WZ]|].
  split; [eexists _, _, _, _, _; split; [zsf HF WZ|]; split; [zsf HF WZ|]; split; [zsf HF WZ|]; split; [zsf HF WZ | zsf HF WZ]|].
  lia.
Qed.

Lemma init_srepI0_hz : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  rw_cells psegs m pv (zs_st_hz za zf j0 j1 S) ->
  rw_cells psegs m S (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  init_u64 (bor body) 56 0 = 0 ->   (* zlib 1.4 (STATEMENT CHANGE, as ZdInitRepU.init_srepI0): gzhead is not stored *)
  rw_cells psegs m W [CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m P [CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m H [CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  rw_cells psegs m B [CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  ((0 < S /\ S + 5968 <= AddrP.img_lo) \/ AddrP.img_hi <= S) -> S + 5968 <= 2^47 ->
  ((0 < W /\ W + 2 * Z.shiftl 1 wb9 <= AddrP.img_lo) \/ AddrP.img_hi <= W) -> W + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < P /\ P + 2 * Z.shiftl 1 wb9 <= AddrP.img_lo) \/ AddrP.img_hi <= P) -> P + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < H /\ H + 2 * Z.shiftl 1 (ml + 7) <= AddrP.img_lo) \/ AddrP.img_hi <= H) -> H + 2 * Z.shiftl 1 (ml + 7) <= 2^47 ->
  ((0 < B /\ B + Z.shiftl 1 (ml + 6) * 4 <= AddrP.img_lo) \/ AddrP.img_hi <= B) -> B + Z.shiftl 1 (ml + 6) * 4 <= 2^47 ->
  P mod 2 = 0 -> H mod 2 = 0 ->
  let D := twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  dsk_blocks_hz hdr L D S (DSLayout.DSP pv W P H B) -> dsk_apart pv S (DSLayout.DSP pv W P H B) D ->
  srep_atI0_hz za zf hdr m L HA pv zstrm0 D S (DSLayout.DSP pv W P H B) 0.
Proof.
  intros m L HA S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ HC HL HZ56
    HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 IS SU IW WU IP PU IH HU IB BU P2 H2 D BLK APt.
  assert (I0 : 0 < AddrP.img_hi) by (vm_compute; reflexivity).
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  unfold srep_atI0_hz, dsk_wr, dsk_invI, dsk_bytes, dsizesUI, DS6p.ds6p_windowA, DS6p.ds6p_prevA, DS6p.ds6p_headA,
    DS6p.ds6p_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  split; [exact (init_zsrepI_hz m pv S HZ P0 P8 PH)|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold gzh_addr; reflexivity|].
  split; [exact (init_scalarsI m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia) HZ56)|].
  split; [exact (init_arrays m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold dsk_rangesI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
    change (ds_bi_valid D) with (swrap32 (init_u32 (bor body) 5940 0)). change (ds_wrap D) with wr.
    change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7). change (ds_level D) with lv.
    pose proof (init_u64_range (bor body) 40 0). pose proof (swrap32_range (init_u32 (bor body) 5940 0)). lia. }
  split.
  { change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7).
    change (ds_w_size D) with (Z.shiftl 1 wb9). change (ds_w_mask D) with (Z.shiftl 1 wb9 - 1).
    change (ds_hash_size D) with (Z.shiftl 1 (ml + 7)). change (ds_hash_mask D) with (Z.shiftl 1 (ml + 7) - 1).
    change (ds_hash_shift D) with ((ml + 7 + 3 - 1) / 3). change (ds_lit_bufsize D) with (Z.shiftl 1 (ml + 6)).
    change (ds_pending_buf_size D) with (Z.shiftl 1 (ml + 6) * 4).
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. rewrite !Z.shiftl_1_l.
    repeat split; try lia; f_equal; lia. }
  split.
  { unfold blk_bytes. rewrite !arr_len_init.
    split; intros i Hi; rewrite arr_get_init; apply init_u8_range. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_window].
    eapply blk_bytes_cells; [exact HW | exact LW | exact EW | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_prev].
    eapply blk_ush_cells; [exact HP | exact LP | exact EP | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_head].
    eapply blk_ush_cells; [exact HH | exact LH | exact EH | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_pending_buf].
    eapply blk_bytes_cells; [exact HB | exact LB | exact EB | lia | lia]. }
  split; [exact BLK|].
  split.
  { cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf DSLayout.p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    (* r15: the z_stream's 112 bytes, from the stream's cells (all 112 bytes) *)
    pose proof HZ as (_ & WZ). change (Z.of_nat (cells_size (zs_st_hz za zf j0 j1 S))) with 112 in WZ.
    unfold DS6p.ds6p_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. unfold DS6p.ds6p_SIZE.
    repeat split; lia. }
Qed.

End Hz.

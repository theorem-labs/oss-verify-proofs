(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA ZiRepLawsA ZiInitCellA A_i2ModelA A_i2StmtS A_irkStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma cell_agreeA : forall (m m' : mem) a w v, MemRel.cell psegsAUS m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell psegsAUS m' a w v.
Proof. intros m m' a w v C AG A0 A1. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.cell_keepK psegsAUS m m' a w v A0 A1 AG C). Qed.

Lemma cell_eqm32A : forall (m : mem) a v v', MemRel.cell psegsAUS m a 4 v -> v mod 2^32 = v' mod 2^32 -> MemRel.cell psegsAUS m a 4 v'.
Proof.
  intros m a v v' C E. unfold MemRel.cell in *. rewrite C. f_equal.
  rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). rewrite <- (Z_to_le_bytes_mod 4 v' 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

Lemma le_bytes_addA : forall n k z, Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.

Lemma le8_splitA : forall v, Z_to_le_bytes 8 v = Z_to_le_bytes 4 v ++ Z_to_le_bytes 4 (v / 2^32).
Proof.
  intros v. change 8%nat with (4 + 4)%nat. rewrite le_bytes_addA. change (8 * Z.of_nat 4) with 32.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma rw_cells_split8A : forall (m : mem) A v, rw_cells psegsAUS m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegsAUS m A [C4 (Z_to_bv 64 v); C4 (Z_to_bv 64 (v / 2^32))].
Proof.
  intros m A v H. eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv. symmetry. apply le8_splitA.
Qed.

Lemma rw_cells_cons2A : forall (m : mem) A c1 c2 cs,
  rw_cells psegsAUS m A (c1 :: c2 :: cs) <-> rw_cells psegsAUS m A [c1] /\ rw_cells psegsAUS m (A + Z.of_nat (csize c1)) (c2 :: cs).
Proof.
  intros. change (c1 :: c2 :: cs) with ([c1] ++ (c2 :: cs)). rewrite rw_cells_app. cbn [cells_size].
  rewrite Nat.add_0_r. reflexivity.
Qed.

Lemma wrap8_rngA : forall x, 0 <= wrap8 x < 256.
Proof. intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma u16_rng : forall g base i, 0 <= init_u16 g base i < 2^16.
Proof.
  intros g base i. unfold init_u16.
  pose proof (wrap8_rngA (g (base + 2 * i))). pose proof (wrap8_rngA (g (base + 2 * i + 1))). lia.
Qed.
Lemma u32_rng : forall g base i, 0 <= init_u32 g base i < 2^32.
Proof.
  intros g base i. unfold init_u32.
  pose proof (u16_rng g base (2 * i)). pose proof (u16_rng g base (2 * i + 1)). lia.
Qed.
Lemma u64_rng : forall g base i, 0 <= init_u64 g base i < 2^64.
Proof.
  intros g base i. unfold init_u64.
  pose proof (u32_rng g base (2 * i)). pose proof (u32_rng g base (2 * i + 1)). lia.
Qed.
Lemma u16_shift : forall g base i, init_u16 g base i = init_u16 g (base + 2 * i) 0.
Proof.
  intros g base i. unfold init_u16.
  replace (base + 2 * i + 2 * 0) with (base + 2 * i) by lia. replace (base + 2 * i + 2 * 0 + 1) with (base + 2 * i + 1) by lia.
  reflexivity.
Qed.
Lemma u32_shift : forall g base i, init_u32 g base i = init_u32 g (base + 4 * i) 0.
Proof.
  intros g base i. unfold init_u32, init_u16.
  replace (base + 4 * i + 2 * (2 * 0)) with (base + 2 * (2 * i)) by lia.
  replace (base + 4 * i + 2 * (2 * 0) + 1) with (base + 2 * (2 * i) + 1) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1)) with (base + 2 * (2 * i + 1)) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1) + 1) with (base + 2 * (2 * i + 1) + 1) by lia.
  reflexivity.
Qed.

Lemma skipn_repA : forall (z : byte) f N, skipn f (repeat z N) = repeat z (N - f).
Proof.
  induction f as [|f IH]; intros N.
  - rewrite Nat.sub_0_r. reflexivity.
  - destruct N as [|N]; [reflexivity|]. cbn [repeat skipn Nat.sub]. apply IH.
Qed.

Lemma firstn_repA : forall (z : byte) w N, (w <= N)%nat -> firstn w (repeat z N) = repeat z w.
Proof.
  induction w as [|w IH]; intros N H; [reflexivity|].
  destruct N as [|N]; [lia|]. cbn [firstn repeat]. f_equal. apply IH. lia.
Qed.

Lemma le_zeroA : forall w, Z_to_le_bytes w 0 = repeat (Z_to_bv 8 0) w.
Proof.
  induction w as [|w IH]; [reflexivity|].
  cbn [Z_to_le_bytes repeat]. rewrite ?Z.shiftr_0_l. rewrite IH. reflexivity.
Qed.

Lemma zpiece_cellA : forall (m : mem) S cs (o n k w : nat),
  rw_cells psegsAUS m S cs -> cell_at cs o = Some (CB n (repeat (Z_to_bv 8 0) n)) -> (k + w <= n)%nat ->
  0 <= S -> S + Z.of_nat (o + n) <= 2^64 -> MemRel.cell psegsAUS m (S + Z.of_nat (o + k)) w 0.
Proof.
  intros m S cs o n k w H C KW S0 SH. apply CellBridge.cell_ov. rewrite le_zeroA.
  assert (E : repeat (Z_to_bv 8 0) n = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.sl (repeat (Z_to_bv 8 0) (o + n)) o n).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.sl. rewrite skipn_repA. replace (o + n - o)%nat with n by lia.
    rewrite firstn_repA by lia. reflexivity. }
  rewrite E in C.
  pose proof (ZiInitCellA.piece_read m S cs o n (repeat (Z_to_bv 8 0) (o + n)) (o + k) w H C
                ltac:(rewrite repeat_length; lia) ltac:(lia) ltac:(lia) S0 SH) as R.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.sl in R. rewrite skipn_repA, firstn_repA in R by lia. exact R.
Qed.

Lemma arr16_zeroA : forall off n i, arr_get (iarr_u16_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u16_of. rewrite arr_get_init. reflexivity. Qed.
Lemma arr32_zeroA : forall off n i, arr_get (iarr_u32_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u32_of. rewrite arr_get_init. reflexivity. Qed.

Definition ist2A b (wr w : Z) : inflate_state :=
  mkIS HEAD 0 wr 0 (-1) 32768 0 0 0 w 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (iarr_u16_of (fun _ : Z => 0) 152 320) (iarr_u16_of (fun _ : Z => 0) 792 288) (iarr_u32_of (fun _ : Z => 0) 1368 1444)
       1 (-1) 0 b wr w.
Lemma init_st2A_eq : forall g b wr w, A_i2ModelA.init_st2A g b wr w = ist2A b wr w.
Proof. intros g b wr w. reflexivity. Qed.

Local Ltac uncons H C a :=
  apply rw_cells_cons2A in H; destruct H as (C & H); cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.

Local Ltac w8 C := let H := fresh in pose proof (CellBridge.rw_cells_C8_cell psegsAUS _ _ _ C) as H;
                   rewrite unsigned_lit in H by lia; exact H.
Local Ltac w4 C v := let H := fresh in pose proof (CellBridge.rw_cells_C4_cell psegsAUS _ _ _ C) as H;
                     rewrite unsigned_lit in H by lia; apply (cell_eqm32A _ _ _ v H); reflexivity.

Local Ltac w4n C v := let H := fresh in pose proof (CellBridge.rw_cells_C4_cell psegsAUS _ _ _ C) as H;
                      apply (cell_eqm32A _ _ _ v H); reflexivity.

Lemma init_rep2A : forall (mb m' : mem) S pv b (g : Z -> Z) (iwr iw : Z),
  0 <= iwr < 2^31 -> 0 <= iw < 2^31 ->
  rw_cells psegsAUS mb S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_fresh pv iwr iw) ->
  (forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160 \/ S + 168 <= x < S + 7160
             \/ S + 7168 <= x < S + 7176 -> m' (wa x) = mb (wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state1 m' pv S iwr ->
  rw_cells psegsAUS m' (S + 20) [C4 (Z_to_bv 64 iwr)] ->
  rw_cells psegsAUS m' (S + 64) [C4 (Z_to_bv 64 iw); C4 (Z_to_bv 64 iw); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                              C4 (Z_to_bv 64 0)] ->
  rw_cells psegsAUS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
  ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A m' S (ISLayout.ISP pv 0)
    (iset_head (A_i2ModelA.init_st2A g b iwr iw) 0)
  /\ MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 168) 2 2 320 (arr_get (is_lens (A_i2ModelA.init_st2A g b iwr iw)))
  /\ MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 808) 2 2 288 (arr_get (is_work (A_i2ModelA.init_st2A g b iwr iw)))
  /\ MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 1384) 4 4 1444 (arr_get (is_codes (A_i2ModelA.init_st2A g b iwr iw)))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA (A_i2ModelA.init_st2A g b iwr iw).
Proof.
  intros mb m' S pv b g iwr iw IWRR IWR B AG S0 SH PVR K1 C20 K64 W88.

  assert (JZ : forall (o n f : Z) (w : nat),
            cell_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_fresh pv iwr iw) (Z.to_nat o)
              = Some (CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))) ->
            0 <= o -> 0 <= n -> o <= f -> f + Z.of_nat w <= o + n -> o + n <= 7176 ->
            (forall x, S + f <= x < S + f + Z.of_nat w -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegsAUS m' (S + f) w 0).
  { intros o n f w C O0 N0 F0 F1 F2 Ag.
    eapply cell_agreeA; [| exact Ag| lia| lia].
    replace (S + f) with (S + Z.of_nat (Z.to_nat o + Z.to_nat (f - o))) by lia.
    eapply (zpiece_cellA mb S _ (Z.to_nat o) (Z.to_nat n) (Z.to_nat (f - o)) w B C); [lia| exact S0| lia]. }
  Ltac jzA JZ AG o n := apply (JZ o n); [reflexivity| lia| lia| lia| lia| lia
                                        | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply AG; lia].

  destruct K1 as (K0 & K24 & K48 & K96 & K120 & K160 & K7160).
  uncons K0 c0 (S + 8). uncons K0 c8 (S + 12). uncons K0 c12 (S + 16).
  uncons K24 c24 (S + 28). uncons K24 c28 (S + 32).
  uncons K48 c48 (S + 56).
  uncons K96 c96 (S + 104).
  uncons K120 c120 (S + 128).
  uncons K7160 c7160 (S + 7164).
  uncons K64 c64 (S + 68). uncons K64 c68 (S + 72). uncons K64 c72 (S + 76). uncons K64 c76 (S + 80).
  rewrite !init_st2A_eq.
  split; [|split; [|split; [|split]]].
  -
    unfold ist2A. cbn.
    split; [rewrite Z.add_0_r; w8 c0|].
    split; [w4 c8 HEAD|]. split; [w4 c12 0|]. split; [w4 K0 iwr|]. split; [w4 c24 0|].
    split; [w4n c28 (-1)|]. split; [w4 K24 32768|].
    split; [jzA JZ AG 24 40|].
    split; [w8 c48|]. split; [w8 K48|]. split; [w4 c68 iw|]. split; [w4 c72 0|].
    split; [w4 c76 0|]. split; [w4 K64 0|]. split; [w8 W88|]. split; [w8 c96|]. split; [w4 K96 0|].
    split; [jzA JZ AG 72 96|]. split; [jzA JZ AG 72 96|]. split; [jzA JZ AG 72 96|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 c120|]. split; [rewrite Z.mul_0_r, Z.add_0_r; w8 K120|].
    split; [jzA JZ AG 72 96|]. split; [jzA JZ AG 72 96|]. split; [jzA JZ AG 72 96|].
    split; [jzA JZ AG 72 96|]. split; [jzA JZ AG 72 96|]. split; [jzA JZ AG 72 96|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 K160|].
    split; [w4 c7160 1|]. split; [w4n K7160 (-1)|].
    split; [jzA JZ AG 7160 16|].
    split; [w4 C20 iwr|]. split; [w4 c64 iw| exact I].
  -
    intros i Hi. unfold ist2A; cbn [is_lens]. rewrite arr16_zeroA.
    replace (S + 168 + 2 * i) with (S + (168 + 2 * i)) by lia. jzA JZ AG 168 640.
  - intros i Hi. unfold ist2A; cbn [is_work]. rewrite arr16_zeroA.
    replace (S + 808 + 2 * i) with (S + (808 + 2 * i)) by lia. jzA JZ AG 808 576.
  - intros i Hi. unfold ist2A; cbn [is_codes]. rewrite arr32_zeroA.
    replace (S + 1384 + 4 * i) with (S + (1384 + 4 * i)) by lia.
    destruct (Z_lt_le_dec i 722) as [HL|HG]; [jzA JZ AG 1384 2888| jzA JZ AG 4272 2888].
  -
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA, ist2A.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    unfold HEAD, SYNC.
    repeat match goal with |- _ /\ _ => split end; try
      first [ lia
            | intros i Hi; first [rewrite arr16_zeroA| rewrite arr32_zeroA]; lia
            | intros i Hi; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len_make in Hi; lia
            | intros i Hi; cbn in Hi; lia
            | cbn; lia ].
Qed.

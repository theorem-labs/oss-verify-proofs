(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  2 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the representation kit for the whole call's proof (A_isyncA),
   the ASan twins of U's DU/Zi/ZiResetU + ZiSyncLemU memory lemmas, on ZiRepA / ISLayout over the ASan segments:
   - fupdWA / isl_fupdWA: the state struct's scalars after writes to a list of ranges, each field either kept (off the
     writes) or read back from a cell at the new memory (ZiResetU.fupdW's);
   - zsrepA_updA: the z_stream after its cursors and counters are written, the rest kept;
   - srep_infA_at_updA: the representation at new witnesses' cells (ZiResetU.srep_inf_at_updW's), the arrays and the
     window kept, the shadow given at the new memory;
   - the twin side: the ranges and the placement facts of the -3 and the reset exits' states;
   - small cell reshapes the composition needs (CB 8 as a word, CB 4 as four bytes, the frame's shadow literals).
   The model lemmas stay in DP/Zi/ZiSyncLemP (image-free, cited by name; since            only A_isyncA cites
   them). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
Local Notation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(** ** the scalar list after writes to a list of ranges Wr (ZiResetU.fupdW on the ASan segments) *)
Fixpoint fupdWA (Wr : list (Z * Z)) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ disjoint_from Wr (A + o) (Z.of_nat w)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupdWA Wr m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdWA : forall (m m' : mem) Wr A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> outside Wr x -> m' (Mem.wa x) = m (Mem.wa x)) ->
  fupdWA Wr m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' Wr A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (ZiRepLawsA.cell_keepK psegs m m'); [lia| lia| | exact C].
    intros x Hx. apply AG; [lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Lemma isl_fupdWA : forall (m m' : mem) Wr S p s s',
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S p s -> 0 <= S -> S + 7176 <= 2^64 ->
  (forall x, S <= x < S + 7176 -> outside Wr x -> m' (Mem.wa x) = m (Mem.wa x)) ->
  fupdWA Wr m' S ISLayout.isl_layout (ISLayout.isl_vals ZiRepA.LENFIX_A ZiRepA.DISTFIX_A s p S)
    (ISLayout.isl_vals ZiRepA.LENFIX_A ZiRepA.DISTFIX_A s' p S) ->
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m' S p s'.
Proof.
  intros m m' Wr S p s s' SC S0 S1 AG HU. unfold ISLayout.isl_scalars in *.
  exact (fields_fupdWA m m' Wr S _ _ _ 7176 SC ISLayout.isl_layout_within AG HU S0 S1).
Qed.

(** discharge a computed fupdWA: unchanged fields by disjointness, written ones by the given cells *)
Ltac fupdW_goA Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.

(** a 4-byte cell is its value mod 2^32 (ZiUpdU.cell_eqm32 on the ASan segments) *)
Lemma cell_eqm32A : forall (m : mem) a v v', MemRel.cell psegs m a 4 v -> v mod 2^32 = v' mod 2^32 ->
  MemRel.cell psegs m a 4 v'.
Proof.
  intros m a v v' C E. unfold MemRel.cell in *. rewrite C. f_equal.
  rewrite <- (Mem.Z_to_le_bytes_mod 4 v 32) by (cbn; lia). rewrite <- (Mem.Z_to_le_bytes_mod 4 v' 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** a C4 cell of a word read as the int it holds *)
Lemma c4_cellA : forall (m : mem) a v, rw_cells psegs m a [C4 (wz v)] -> -2^31 <= v < 2^32 -> MemRel.cell psegs m a 4 v.
Proof.
  intros m a v H Hv. apply CellBridge.rw_cells_C4_cell in H. eapply cell_eqm32A; [exact H|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^32 * 2^32).
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma c8_cellA : forall (m : mem) a v, rw_cells psegs m a [C8 (wz v)] -> 0 <= v < 2^64 -> MemRel.cell psegs m a 8 v.
Proof.
  intros m a v H Hv. apply CellBridge.rw_cells_C8_cell in H. rewrite unsigned_lit in H by lia. exact H.
Qed.

(** ** the z_stream after its cursors and counters are written (ZiResetU.zsrep_upd + U's tail law, on zsrepA) *)
Lemma zsrepA_updA : forall mok za zf (m m' : mem) pv S z z'' (ni ai : word),
  ZRepA.zsrepA mok za zf m pv S z ->
  (forall x, pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 96 \/ pv + 104 <= x < pv + 112 ->
             m' (Mem.wa x) = m (Mem.wa x)) ->
  rw_cells psegs m' pv [C8 ni] -> rw_cells psegs m' (pv + 8) [C4 ai] ->
  rw_cells psegs m' (pv + 16) [C8 (wz (zs_total_in z''))] ->
  rw_cells psegs m' (pv + 40) [C8 (wz (zs_total_out z''))] ->
  (exists ma, mok (zs_msg z'') ma /\ rw_cells psegs m' (pv + 48) [C8 (wz ma)]) ->
  rw_cells psegs m' (pv + 96) [C8 (wz (zs_adler z''))] ->
  zs_data_type z'' = zs_data_type z ->
  0 <= zs_total_in z'' < 2^64 -> 0 <= zs_total_out z'' < 2^64 -> 0 <= zs_adler z'' < 2^64 ->
  ZRepA.zsrepA mok za zf m' pv S z''.
Proof.
  intros mok za zf m m' pv S z z'' ni ai ZS AG CNI CAI TI TO MS AD DT R1 R2 R3.
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & CDT & _ & _ & (ni0 & ai0 & no & ao & rs & _ & _ & CNO & CAO & CRS)
                  & _ & _ & _ & RDT & PV0 & PV8 & PVH).
  assert (K : forall off cs, rw_cells psegs m (pv + off) cs ->
             (24 <= off /\ off + Z.of_nat (cells_size cs) <= 40) \/ (56 <= off /\ off + Z.of_nat (cells_size cs) <= 96)
             \/ (104 <= off /\ off + Z.of_nat (cells_size cs) <= 112) ->
             rw_cells psegs m' (pv + off) cs).
  { intros off cs H O. eapply ZiRepLawsA.rw_cells_keepK; [exact H|]. intros x Hx. apply AG. lia. }
  unfold ZRepA.zsrepA. rewrite DT.
  split; [apply K; [exact CST| cbn; lia]|]. split; [apply K; [exact CZA| cbn; lia]|].
  split; [apply K; [exact CZF| cbn; lia]|]. split; [apply K; [exact COP| cbn; lia]|].
  split; [exact TI|]. split; [exact TO|]. split; [apply K; [exact CDT| cbn; lia]|].
  split; [exact AD|]. split; [exact MS|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [change (pv + 0x0) with (pv + 0); rewrite Z.add_0_r; exact CNI|].
    split; [exact CAI|].
    split; [apply K; [exact CNO| cbn; lia]|]. split; [apply K; [exact CAO| cbn; lia]| apply K; [exact CRS| cbn; lia]]. }
  repeat split; lia.
Qed.

(** ** the representation at the same witnesses after writes to its scalars and the z_stream: the arrays and the
    window kept, the scalars / z_stream / shadow given at the new memory (ZiResetU.srep_inf_at_updW's) *)
Lemma srep_infA_at_updA : forall (m m' : mem) L HA pv z z' s s2 S W h h',
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s S W h ->
  ZiRepLawsA.agree_on m m' (S + 168) (S + 7160) ->
  (W <> 0 -> ZiRepLawsA.agree_on m m' W (W + arr_len (is_window s))) ->
  wmono psegs m m' ->
  ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m' pv S z' -> ZRepA.gzh_addrA HA (is_head s2) h' ->
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m' S (ISLayout.ISP pv W) (iset_head s2 h') ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s ->
  ZiRepA.isk_rangesA s2 -> ZiRepA.isk_invA s2 S W pv -> ZiRepA.isk_shA m' s2 S W pv ->
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m' L HA pv z' s2 S W h'.
Proof.
  intros m m' L HA pv z z' s s2 S W h h' SAt AS AW WM ZS' GZ SC2 ELN EWK ECD EWN ESB EWB RG2 IV2 SH2.
  destruct SAt as (ZS & _ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH).
  pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH1.
  refine (conj ZS' (conj GZ (conj SC2 (conj _ (conj _ (conj _ (conj _ (conj RG2 (conj _ (conj _ (conj _
            (conj IV2 SH2)))))))))))).
  - rewrite ELN. eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact LE].
  - rewrite EWK. eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact WK].
  - rewrite ECD. eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact CO].
  - rewrite EWN. intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
    eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| | exact (WI NW)].
    replace (W + 1 * arr_len (is_window s)) with (W + arr_len (is_window s)) by lia. exact (AW NW).
  - unfold ZiRepA.isk_blocksA in *. rewrite ESB, EWB, EWN. exact BL.
  - unfold ZiRepA.isk_wrA in *. rewrite EWN. destruct WR as (WS & WW & WP).
    split; [exact (wr_at_transport psegs m m' S _ WS WM)|].
    split; [intros NW; exact (wr_at_transport psegs m m' W _ (WW NW) WM)| exact (wr_at_transport psegs m m' pv 112 WP WM)].
  - unfold ZiRepA.isk_apartA in *. rewrite EWN. exact AP.
Qed.

(** ** the twin side *)
(** a new have keeps the ranges when it fits 32 bits *)
Lemma isk_rangesA_haveI : forall s g, ZiRepA.isk_rangesA s -> 0 <= g < 2^32 -> ZiRepA.isk_rangesA (iset_have s g).
Proof. intros s g R Hg. destruct s. unfold ZiRepA.isk_rangesA in *. cbn in *. intuition. Qed.

(** the drain's state (outside SYNC): SYNC, the whole bytes shifted out of hold (nothing left: hold < 2^bits), bits 0 *)
Lemma isk_rangesA_drainI : forall s g, ZiRepA.isk_rangesA s -> 0 <= g < 2^32 ->
  ZiRepA.isk_rangesA (iset_have (iset_bits (iset_hold (iset_mode s SYNC) (Z.shiftr (is_hold s) (is_bits s))) 0) g).
Proof.
  intros s g R Hg.
  assert (HB : 0 <= is_hold s /\ is_hold s < 2 ^ is_bits s /\ 0 <= is_bits s) by (unfold ZiRepA.isk_rangesA in R; tauto).
  assert (H0 : Z.shiftr (is_hold s) (is_bits s) = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
  rewrite H0. clear H0 HB. destruct s. unfold ZiRepA.isk_rangesA in *. cbn in *. unfold HEAD, SYNC in *.
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiResetU.conj_map2 R.
Qed.

(*                    the two lemmas on inflateSync's found-exit state (isk_rangesA_syncI, isk_invA_syncI) moved to
   their one citer, A_isyncA: they read DP/Zi/ZiSyncLemP (the model lemmas of inflateSync, being restated for zlib
   1.4), and this kit is also the cell kit of the pure calls, inflatePrime, inflateGetDictionary and the resets,
   which must not wait behind inflateSync. No statement changed. *)

(** ** cell reshapes *)
(** eight bytes as one word cell (A_cstrWA.rw_cells_CB8_C8A's) *)
Lemma rw_cells_CB8_C8I : forall m A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply Shadow.le8_of_bytes. exact HL.
Qed.

(** four bytes as four byte cells *)
Lemma cb4_c1I : forall m A bs, rw_cells psegs m A [CB 4 bs] ->
  exists c0 c1 c2 c3, rw_cells psegs m A [C1 c0; C1 c1; C1 c2; C1 c3].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  destruct bs as [|x0 [|x1 [|x2 [|x3 [|x4 bs]]]]]; cbn [length] in HL; try discriminate HL.
  exists x0, x1, x2, x3.
  eapply InitMem.rw_cells_recast; [exact H| cbn; repeat split; exact I| reflexivity| reflexivity].
Qed.

(** an 8-byte junk cell as a word inside a cell list (AsanW/F_printf_core_common.cb8_c8_in on psegs) *)
Lemma cb8_c8_inI : forall m A pre post bs, rw_cells psegs m A (pre ++ CB 8 bs :: post) ->
  rw_cells psegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite Shadow.le8_of_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Ltac c8ifyI H := lazymatch type of H with rw_cells _ ?m ?A ?cs =>
  let rec go pre l := lazymatch l with
     | CB 8 ?b :: ?post => apply (cb8_c8_inI m A pre post b) in H; cbn [app] in H
     | ?c :: ?l' => go constr:(pre ++ [c]) l'
     | [] => idtac end in
  go constr:(@nil cell) cs end.

(** the entry's spill area (112 junk bytes, then the frame's address) as 14 words *)
Lemma spillI : forall m SB J (w : word), rw_cells psegs m SB [CB 112 J; C8 w] ->
  exists j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : word,
    rw_cells psegs m SB [C8 j0; C8 j1; C8 j2; C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12;
                         C8 j13; C8 w].
Proof.
  intros m SB J w H.
  apply (rw_cells_split_CB psegs m SB [] 112 J [C8 w]
           [8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat]) in H;
    [| reflexivity].
  cbn [app mk_CB_cells] in H.
  do 14 c8ifyI H.
  do 14 eexists. exact H.
Qed.

(** the frame's cells: its first and last words, and the 4-byte buffer at F + 32 inside the 32 junk bytes *)
Lemma frame_endsI : forall m F (a b c d : word) jk, rw_cells psegs m F [C8 a; C8 b; C8 c; CB 32 jk; C8 d] ->
  rw_cells psegs m F [C8 a] /\ rw_cells psegs m (F + 56) [C8 d].
Proof.
  intros m F a b c d jk H.
  apply (proj1 (Startup_kit.rw_cells_app psegs m F [C8 a] [C8 b; C8 c; CB 32 jk; C8 d])) in H. destruct H as [H0 H].
  split; [exact H0|].
  apply (proj1 (Startup_kit.rw_cells_app psegs m _ [C8 b; C8 c; CB 32 jk] [C8 d])) in H. destruct H as [_ H].
  cbn [cells_size csize Nat.add] in H. replace (F + Z.of_nat 8 + Z.of_nat 48) with (F + 56) in H by lia. exact H.
Qed.

Lemma frame_bufI : forall m F (a b c d : word) jk, rw_cells psegs m F [C8 a; C8 b; C8 c; CB 32 jk; C8 d] ->
  exists c0 c1 c2 c3, rw_cells psegs m (F + 32) [C1 c0; C1 c1; C1 c2; C1 c3].
Proof.
  intros m F a b c d jk H.
  apply (rw_cells_split_CB psegs m F [C8 a; C8 b; C8 c] 32 jk [C8 d] [8%nat; 4%nat; 20%nat]) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H.
  apply (proj1 (Startup_kit.rw_cells_app psegs m F [C8 a; C8 b; C8 c; CB 8 (firstn 8 jk)] _)) in H.
  destruct H as [_ H]. cbn [cells_size csize Nat.add] in H.
  apply (proj1 (Startup_kit.rw_cells_app psegs m _ [CB 4 (firstn 4 (skipn 8 jk))] _)) in H. destruct H as [H _].
  replace (F + Z.of_nat 32) with (F + 32) in H by lia. exact (cb4_c1I m (F + 32) _ H).
Qed.

(*                    frame_shA_eqI / frame_shA_ofI (inflateSync's fake frame's shadow, over A_isyncDrainA) moved to
   their one citer, A_isyncA, with the two found-exit lemmas above: A_isyncDrainA reads DP/Zi/ZiSyncLemP too. *)

(** an E1 cell inside a writable range is an rw cell (A_ighA's) *)
Lemma wr_at_subI : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (W0 & W1 & W) L1 L2 L3. split; [lia|]. split; [lia|]. intros i Hi.
  replace (A' + i) with (A + (A' - A + i)) by lia. apply W. lia.
Qed.
Lemma cell_rw_C8I : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (wz v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subI; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4I : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (wz v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subI; [exact W| lia| lia| lia].
Qed.

(** the z_stream's 112 bytes have 14 shadow bytes, the state's 7176 have 897 *)
Lemma nshz112I : forall P, 0 <= P -> P mod 8 = 0 -> Z.of_nat (nshz P 112) = 14.
Proof.
  intros P P0 P8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** munches compose over the union of their ranges *)
Lemma outside_appI : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H; cbn [app outside] in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.
Lemma munch_appI : forall W1 W2 (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 M1 M2 x Hx. destruct (outside_appI W1 W2 _ Hx) as [A B]. rewrite (M2 x B). exact (M1 x A).
Qed.

(** the stack only needs its bytes mapped: above the image, writability is presence *)
Lemma stk_wmonoI : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' -> AddrAU.img_hi <= lo ->
  stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) WM LI. split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (S2 a Ha) as [Hw _]. pose proof (WM _ Hw) as Hw'. split; [exact Hw'|].
  rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
  rewrite ref_wview_overlay in Hw' by (rewrite wa_unsigned by lia; lia).
  destruct (m' (wa a)) as [b|] eqn:E; [exists b; reflexivity| congruence].
Qed.

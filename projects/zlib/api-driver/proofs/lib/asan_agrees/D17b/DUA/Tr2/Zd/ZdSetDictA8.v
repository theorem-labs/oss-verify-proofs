(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA8.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA8.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: none).      (proof only,                   ): the 60-field sweep `do 60 (destruct k ..)` as four
   `do 15` sentences, the same tactic body (as ZdSetDictA2 / A3 edition 2). Same names. *)
(*              (ASan deflate, deflateSetDictionary's whole call): the representation after CLEAR_HASH and the
   strstart / block_start / insert := 0 stores (the wrap == 0, dictionary >= w_size path, U's ZdParamsU.srep_clear with
   ZdSetDictSrU.srep_set_szero, ASan): the E1 scalars after the four stores (dsl_clrA), head's cells from the bytes
   __asan_memset zeroed and the last cell the walk stored (cells_zeroA, cell_of_rw2A), and srep_clrA through
   ZdSetDictA3.srep_updA. Also the model's cut on this path (cut_clrA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdSetDictA1 ZdSetDictA3 ZdSetDictA4 A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdReset2U.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrA.d_static_l_desc.
#[local] Abbreviation SD := AddrA.d_static_d_desc.
#[local] Abbreviation SB := AddrA.d_static_bl_desc.

(** the state after CLEAR_HASH and the three stores, as        's sd_cut builds it *)
Definition clrX (X : deflate_state) : deflate_state :=
  set_insert (set_block_start (set_strstart (clear_hash (set_wrap X 0)) 0) 0) 0.

Lemma cut_clrA : forall X z1 (d : list Z), ds_w_size X <= zlength d ->
  ZdSetDictA4.sd_cutX X z1 0 d = (clrX (set_strm X (cstrm_of_call (mkZCall [] 0 z1))),
                                  zskipn (zlength d - ds_w_size X) d).
Proof.
  intros X z1 d H. unfold ZdSetDictA4.sd_cutX, ZdDeqDictU4.sd_cut, clrX.
  change (ds_w_size (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0)) with (ds_w_size X).
  replace (ds_w_size X <=? zlength d) with true by (symmetry; apply Z.leb_le; exact H).
  reflexivity.
Qed.

(** ** cells *)

Lemma rw_of_cell2A : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 2 v -> MemRel.mapped m a 2 -> 0 <= a ->
  a + 2 <= 2 ^ 64 -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CellBridge.cell_ro_cells_C2 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply A_ckitF.wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma cell_of_rw2A : forall (m : mem) a v, rw_cells psegs m a [C2 (Z_to_bv 64 v)] -> MemRel.cell Segs6a.s6a_segs m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r, CellBridge.le2_Z_to_bv in B.
  unfold MemRel.cell. pose proof (bytes_at_rdn psegs m a (Z_to_le_bytes 2 v) 0 2 B ltac:(rewrite length_Z_to_le_bytes; lia))
    as R.
  change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r, skipn_O in R.
  rewrite firstn_all2 in R by (rewrite length_Z_to_le_bytes; lia). exact R.
Qed.

Lemma fs_repeatA : forall (b : byte) j N, (j + 2 <= N)%nat -> firstn 2 (skipn j (repeat b N)) = [b; b].
Proof.
  intros b j. induction j as [|j IH]; intros N H.
  - destruct N as [|[|N]]; [lia | lia | reflexivity].
  - destruct N as [|N]; [lia|]. cbn [repeat skipn]. apply IH. lia.
Qed.

Lemma cells_zeroA : forall (m : mem) D k, 0 <= k -> 0 <= D -> D + 2 * k <= 2 ^ 64 ->
  rw_cells psegs m D [CB (Z.to_nat (2 * k)) (repeat (MemFill.ms_bb 0) (Z.to_nat (2 * k)))] ->
  MemRel.cells Segs6a.s6a_segs m D 2 2 k (fun _ => 0).
Proof.
  intros m D k K0 D0 D1 ((_ & B) & _) i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  unfold MemRel.cell.
  pose proof (bytes_at_rdn psegs m D _ (Z.to_nat (2 * i)) 2 B ltac:(rewrite repeat_length; lia)) as R.
  rewrite Z2Nat.id in R by lia.
  rewrite fs_repeatA in R by lia.
  replace [MemFill.ms_bb 0; MemFill.ms_bb 0] with (Z_to_le_bytes 2 0) in R
    by (cbn; repeat first [reflexivity | (apply bv_eq; reflexivity) | f_equal]).
  exact R.
Qed.

(** ** the E1 scalars after wrap, block_start, strstart and insert := 0 (head is no scalar) *)

Lemma dsl_clrA : forall (m m' : mem) S p X W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p X -> munch W m m' ->
  disjoint_from W S 48 -> disjoint_from W (S + 52) 100 -> disjoint_from W (S + 160) 12 ->
  disjoint_from W (S + 176) 5756 -> disjoint_from W (S + 5936) 24 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 152) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 172) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 5932) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (clrX X).
Proof.
  intros m m' S p X W H MU D1 D2 D3 D4 D5 S0 SH C48 C152 C172 C5932 C5960.
  apply ZdDeflRepA.rw4_cellA in C48. apply ZdDeflRepA.rw8_cellA in C152.
  apply ZdDeflRepA.rw4_cellA in C172. apply ZdDeflRepA.rw4_cellA in C5932.
  apply ZdDeflRepA.rw4_cellA in C5960.
  unfold dsl_scalars, clrX, clear_hash in *.
  eapply ZdSetDictA1.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  (*             (    , proof only): the 11-15 `do 60` sweep as 4 sentences of `do 15`, the same tactic body (one goal is left after each iteration) *)
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C172 | exact C5932 | exact C5960
                 | apply (ZdSetDictA3.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdSetDictA3.disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 52) 100 _ _ D2); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 160) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 176) 5756 _ _ D4); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C172 | exact C5932 | exact C5960
                 | apply (ZdSetDictA3.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdSetDictA3.disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 52) 100 _ _ D2); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 160) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 176) 5756 _ _ D4); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C172 | exact C5932 | exact C5960
                 | apply (ZdSetDictA3.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdSetDictA3.disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 52) 100 _ _ D2); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 160) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 176) 5756 _ _ D4); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C172 | exact C5932 | exact C5960
                 | apply (ZdSetDictA3.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdSetDictA3.disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 52) 100 _ _ D2); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 160) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 176) 5756 _ _ D4); cbn; clear; lia)
                           | (apply (ZdSetDictA3.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** ** srep_defA_at after CLEAR_HASH and the stores; head's cells, the stream and the shadow from the caller *)

Lemma srep_clrA : forall za zf hdr (m m' : mem) L HA pv z X S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W S 48 -> disjoint_from W (S + 52) 100 -> disjoint_from W (S + 160) 12 ->
  disjoint_from W (S + 176) 5756 -> disjoint_from W (S + 5936) 24 ->
  disjoint_from W (p_window p) (arr_len (ds_window X)) -> disjoint_from W (p_prev p) (2 * arr_len (ds_prev X)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf X)) ->
  ZdRepA.dsk_shA m' (clrX X) S p -> ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z ->
  rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 152) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 172) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 5932) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
  MemRel.cell Segs6a.s6a_segs m' (p_head p + 2 * (ds_hash_size X - 1)) 2 0 ->
  MemRel.cells Segs6a.s6a_segs m' (p_head p) 2 2 (ds_hash_size X - 1) (fun _ => 0) ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (clrX X) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z X S p gh W SA MU WM D1 D2 D3 D4 D5 DW DP DB SH' ZS' C48 C152 C172 C5932 C5960 CL CR.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & _ & EWIN & LW & LP & LH & _ & _).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  assert (HS1 : 1 <= ds_hash_size X) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (ELH : arr_len (ds_head (clrX X)) = arr_len (ds_head X)).
  { unfold clrX, clear_hash. cbn [ds_head set_slid set_head set_insert set_block_start set_strstart set_wrap].
    rewrite arr_len_fill, arr_len_set. reflexivity. }
  apply (ZdSetDictA3.srep_updA za zf hdr m m' L HA pv z z X (clrX X) S p gh W SA MU WM DW DP DB
           ltac:(apply (ZdSetDictA3.disj_subA W (S + 176) 5756 _ _ D4); clear; lia) SH' ZS').
  - exact (dsl_clrA m m' S p (set_gzhead X gh) W SC MU D1 D2 D3 D4 D5 ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             C48 C152 C172 C5932 C5960).
  - unfold DS6a.ds6a_headA, MemRel.cells. rewrite ELH, LH. intros i Hi.
    unfold clrX, clear_hash. cbn [ds_head ds_hash_size set_slid set_head set_insert set_block_start set_strstart set_wrap].
    rewrite (ZdReset2U.clear_head_get (ds_head X) (ds_hash_size X) i) by (clear - LH HS1 Hi; lia).
    destruct (Z.lt_ge_cases i (ds_hash_size X - 1)) as [Hl|Hg].
    + exact (CR i ltac:(clear - Hi Hl; lia)).
    + replace i with (ds_hash_size X - 1) by (clear - Hi Hg; lia). exact CL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact ELH.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros mm H. exact H.
  - exact TL.
  - destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
    split; [cbn [ds_wrap set_wrap set_insert set_block_start set_strstart clrX clear_hash set_slid set_head]; clear; lia|].
    split; [cbn [ds_strstart set_wrap set_insert set_block_start set_strstart clrX clear_hash set_slid set_head]; clear; lia|].
    exact (conj R6 (conj R7 R8)).
  - unfold ZdRepA.dsizesA in *. rewrite ELH. exact DZ.
  - exact BY.
  - unfold ZdRepA.dsk_invA in *. rewrite ELH.
    destruct DI as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & DI).
    split; [cbn [ds_wrap set_wrap set_insert set_block_start set_strstart clrX clear_hash set_slid set_head]; clear; lia|].
    split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
    split; [cbn [ds_strstart set_wrap set_insert set_block_start set_strstart clrX clear_hash set_slid set_head]; clear; lia|].
    split; [exact I8|].
    split; [change (0 <= ds_window_size X); clear - I7 I9; lia|].
    destruct DI as (J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8 & J9 & J10 & J11 & J12 & J13 & J14 & J15 & J16 & J17 & J18 & J19
                    & J20 & J21 & J22 & J23 & J24).
    refine (conj J1 (conj J2 (conj J3 (conj J4 (conj J5 (conj J6 (conj J7 (conj J8 (conj J9 (conj J10 (conj J11 (conj J12
      (conj J13 (conj J14 (conj J15 (conj J16 (conj J17 (conj J18 (conj J19 (conj J20 (conj J21 (conj J22
      (conj J23 _))))))))))))))))))))))).
    change (0 <= 0 <= 0). clear; lia.
Qed.

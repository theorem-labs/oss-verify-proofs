(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA3.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA3.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: none). EDITION 2, SUPERSEDES                                  (proof only):     , the 60-field sweep `do 60 (destruct k ..)`
   as four `do 15` sentences, the same tactic body (                  ). Same names. *)
(*              (ASan deflate, deflateSetDictionary's whole call): ZdRepA's srep_defA_at across the head's stores, the
   ASan twin of        's                    on U's ZdUpdU kit: cells and arrays across a munch (cell_munchA,
   cells_munchA), the z_stream after its cursors and adler are stored (zsrep_storeA), the E1 scalars after wrap := 0
   (dsl_wrap0A), srep_defA_at under a stream change (srep_set_strmA), the generic update (srep_updA, U's srep_at_upd:
   new scalars / head / stream / shadow from the caller, the rest across the munch) and the wrap := 0 step of the head
   (srep_w0A; its write set misses the shadow band). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdSetDictA1 ZdSetDictA2 A_ckitF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrA.d_static_l_desc.
#[local] Abbreviation SD := AddrA.d_static_d_desc.
#[local] Abbreviation SB := AddrA.d_static_bl_desc.

(** ** cells and arrays across a munch *)

Lemma disj_frA : forall W a n, disjoint_from W a n -> MemRel.disj_franges (ZdSetDictA2.fr_of W) a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H x Hx Hin; cbn [ZdSetDictA2.fr_of MemRel.in_franges disjoint_from] in *;
    [exact Hin|].
  destruct H as [H1 H2]. destruct Hin as [Hin|Hin]; [lia | exact (IH a n H2 x Hx Hin)].
Qed.

Lemma disj_subA : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros a n a' n' H H1 H2; cbn [disjoint_from] in *; [exact I|].
  destruct H as [H3 H4]. split; [lia | exact (IH a n a' n' H4 H1 H2)].
Qed.

Lemma cell_munchA : forall segs W (m m' : mem) a w v,
  MemRel.cell segs m a w v -> munch W m m' -> disjoint_from W a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  MemRel.cell segs m' a w v.
Proof.
  intros segs W m m' a w v C MU D H0 H1.
  exact (MemRel.cell_agree_out segs _ m m' a w v (ZdSetDictA2.munch_agreeA W m m' MU) (disj_frA W a _ D) H0 H1 C).
Qed.

Lemma cells_munchA : forall segs W (m m' : mem) P st w n f,
  MemRel.cells segs m P st w n f -> munch W m m' -> disjoint_from W P (st * n) -> Z.of_nat w <= st -> 0 <= P ->
  P + st * n <= 2 ^ 64 -> MemRel.cells segs m' P st w n f.
Proof.
  intros segs W m m' P st w n f C MU D Hw H0 H1.
  exact (MemRel.cells_agree_out segs _ m m' P st w n f (ZdSetDictA2.munch_agreeA W m m' MU) (disj_frA W P _ D) Hw H0 H1 C).
Qed.

(** ** the z_stream after its cursors and its adler are stored *)

Lemma zs_set_adler_idA : forall z, zs_set_adler (zs_adler z) z = z.
Proof. intros []. reflexivity. Qed.

Lemma zsrep_storeA : forall mok za zf (m m' : mem) pv S z W (a b : word) ad,
  ZRepA.zsrepA mok za zf m pv S z -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (pv + 12) 84 -> disjoint_from W (pv + 104) 8 ->
  rw_cells psegs m' pv [C8 a; C4 b] -> rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 ad)] -> 0 <= ad < 2 ^ 64 ->
  ZRepA.zsrepA mok za zf m' pv S (zs_set_adler ad z).
Proof.
  intros mok za zf m m' pv S z W a b ad ZS MU WM D1 D2 CUR AD ADR.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & EMA & CMS)
                  & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS) & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  apply A_ckitF.rw_split1 in CUR as [CN CA].
  unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg zs_set_adler].
  split; [eapply rw_cells_transport; [exact CST | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZA | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZF | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact COP | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTI | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTO | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CDT | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [exact AD|].
  split; [exists ma0; split; [exact EMA | eapply rw_cells_transport;
                                [exact CMS | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]]|].
  split.
  { exists a, b, no, ao, rs.
    split; [rewrite Z.add_0_r; exact CN|].
    split; [eapply A_ckitF.rw_at_eq; [| exact CA]; cbn; lia|].
    split; [eapply rw_cells_transport; [exact CNO | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAO | exact MU | exact WM | apply (disj_subA W _ _ _ _ D1); cbn; lia]|].
    eapply rw_cells_transport; [exact CRS | exact MU | exact WM | apply (disj_subA W _ _ _ _ D2); cbn; lia]. }
  exact (conj R1 (conj R2 (conj ADR (conj R4 (conj PV0 (conj PV8 PVH)))))).
Qed.

(** ** the E1 scalars after wrap := 0 *)

Lemma dsl_wrap0A : forall (m m' : mem) S p X W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p X -> munch W m m' ->
  disjoint_from W S 48 -> disjoint_from W (S + 52) 5916 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_wrap X 0).
Proof.
  intros m m' S p X W H MU D1 D2 S0 SH C48.
  apply ZdDeflRepA.rw4_cellA in C48.
  unfold dsl_scalars in *.
  eapply ZdSetDictA1.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  (*             (    , proof only): the 11-15 `do 60` sweep as 4 sentences of `do 15`, the same tactic body (one goal is left after each iteration) *)
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48
                 | apply (cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (disj_subA W (S + 52) 5916 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48
                 | apply (cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (disj_subA W (S + 52) 5916 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48
                 | apply (cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (disj_subA W (S + 52) 5916 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48
                 | apply (cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (disj_subA W S 48 _ _ D1); cbn; clear; lia)
                           | (apply (disj_subA W (S + 52) 5916 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** ** srep_defA_at under a change of the model's stream (it reads no stream field) *)

Lemma srep_set_strmA : forall za zf hdr (m : mem) L HA pv z X S p gh c,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z (set_strm X c) S p gh.
Proof. intros za zf hdr m L HA pv z X S p gh c H. exact H. Qed.

(** ** the generic update (U's ZdUpdU.srep_at_upd): the caller gives the new stream, scalars, head cells and zero
    shadow; window, prev, the pending buffer and the tree arrays are kept across the munch *)

Lemma srep_updA : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  disjoint_from W (S + 212) 5669 ->
  ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' gh) ->
  DS6a.ds6a_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds ->
  ds_pending_buf ds' = ds_pending_buf ds -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  (forall mm, DS6a.ds6a_arrays mm S ds -> DS6a.ds6a_arrays mm S ds') ->
  TreeModel.tree_lens ds' -> ZdRepA.dsk_rangesA ds' -> ZdRepA.dsizesA ds' -> ZdRepA.dsk_bytesA ds' ->
  ZdRepA.dsk_invA ds' S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DB DT SH' ZS' SC' HD' EG EW EP EB EH
         ES EWB EPB EHB EBB ARC TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & _ & _ & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite EG; exact GZ|].
  split; [exact SC'|].
  split; [apply ARC; exact (ZdSetDictA1.arrays_agreeA _ m m' S ds AR (ZdSetDictA2.munch_agreeA W m m' MU)
                              (disj_frA W _ _ DT) ltac:(clear - S0; lia) ltac:(clear - S47; unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47; lia))|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                         | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split; [exact HD'|].
  split.
  { unfold DS6a.ds6a_pendA in *. rewrite EB.
    eapply cells_munchA; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | clear; lia | clear - BIH; lia
                         | clear - B47; lia]. }
  split.
  { unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split; [unfold ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.

(** ** the head's wrap := 0, with the stream's new cursors (and adler) given by the caller *)

Lemma srep_w0A : forall za zf hdr (m m' : mem) L HA pv z z' X S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W S 48 -> disjoint_from W (S + 52) 5916 ->
  disjoint_from W (p_window p) (arr_len (ds_window X)) -> disjoint_from W (p_prev p) (2 * arr_len (ds_prev X)) ->
  disjoint_from W (p_head p) (2 * arr_len (ds_head X)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf X)) ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' (set_wrap X 0) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' X S p gh W SA MU WM D1 D2 DW DP DH DB BAND ZS' C48.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & HIH & H47 & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  apply (srep_updA za zf hdr m m' L HA pv z z' X (set_wrap X 0) S p gh W SA MU WM DW DP DB
           ltac:(apply (disj_subA W (S + 52) 5916 _ _ D2); clear; lia)
           (ZdSetDictA2.dsk_shA_munchA m m' W X (set_wrap X 0) S p SH MU BAND DI DZ eq_refl eq_refl eq_refl eq_refl)
           ZS').
  - exact (dsl_wrap0A m m' S p (set_gzhead X gh) W SC MU D1 D2 ltac:(clear - S0; lia) ltac:(clear - S47; lia) C48).
  - change (DS6a.ds6a_headA m' p X). unfold DS6a.ds6a_headA in *.
    eapply cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros mm H. exact H.
  - exact TL.
  - destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [cbn [ds_wrap set_wrap]; clear; lia|]. exact (conj R5 (conj R6 (conj R7 R8))).
  - exact DZ.
  - exact BY.
  - destruct DI as (I1 & DI). split; [cbn [ds_wrap set_wrap]; clear; lia | exact DI].
Qed.

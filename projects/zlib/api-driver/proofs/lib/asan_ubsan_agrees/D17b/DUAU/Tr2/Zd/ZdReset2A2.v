(*                      (                  helper line;                          ): D17b/DUAU/Tr2/Zd/ZdReset2A2.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/ZdReset2A2.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. Speed edits (proof only): its do 60 as six do 10; each marked inline by a `               ` comment. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (ASan deflate, deflateReset's whole call, part 2): the representation after lm_init (U's ZdReset2U
   dr_lm_part's srep step, on ASan, as ZdSetDictA8.srep_clrA for CLEAR_HASH): dsl_lmA, the E1 scalars after lm_init's
   stores (window_size, ins_h, the match block S + 152 .. S + 212, insert), in the setter form ZdReset2A1.lm_set14;
   srep_lmA through ZdLiftKitA.srep_updA (head from the zeroed bytes, the rest by transport); dr_dropA, adrA_lm's write
   set without the stack window's shadow (zero before and after).
   zlib 1.4 (                 ): lm_init14 (ZdReset2A1.lm_set14) also stores matches := 0 (S + 5928) and the walk
   zeroes the word at S + 5960 (no scalar of the representation lies there yet); the frame is 48 bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drStmt.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrAU.d_static_l_desc.
#[local] Abbreviation SD := AddrAU.d_static_d_desc.
#[local] Abbreviation SB := AddrAU.d_static_bl_desc.

(** ** the E1 scalars after lm_init's stores *)

Lemma dsl_lmA : forall (m m' : mem) S p Y gh W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead Y gh) -> munch W m m' ->
  disjoint_from W S 104 -> disjoint_from W (S + 112) 16 -> disjoint_from W (S + 132) 20 ->
  disjoint_from W (S + 212) 5716 -> disjoint_from W (S + 5936) 24 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 104) 8 (2 * ds_w_size Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 128) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 152) 8 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 160) 4 2 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 164) 4 (ds_prev_match Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 168) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 172) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 176) 4 (ds_match_start Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 180) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 184) 4 2 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 188) 4 (cfgA_chain (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 192) 4 (cfgA_lazy (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 196) 4 (ds_level Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 200) 4 (ds_strategy Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 204) 4 (cfgA_good (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 208) 4 (cfgA_nice (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5928) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 5932) 4 0 ->
  (*                  , the 67-field record: lm_init's CLEAR_HASH ends `s->slid = 0` (DSLayout's cell 59) *)
  MemRel.cell Segs6a.s6a_segs m' (S + 5960) 4 0 ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (ZdReset2A1.lm_set14 Y) gh).
Proof.
  intros m m' S p Y gh W H MU D1 D2 D3 D4 D5 S0 SH C104 C128 C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200
    C204 C208 C5928 C5932 C5960.
  unfold dsl_scalars, ZdReset2A1.lm_set14, clear_hash in *.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  (*                (proof only): the 11-15 `do 60` as six sentences of 10 (5.1 s user as one; 2.6 s for a 20) *)
  do 10 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 104 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 112) 16 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 132) 20 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 10 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 104 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 112) 16 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 132) 20 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 10 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 104 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 112) 16 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 132) 20 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 10 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 104 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 112) 16 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 132) 20 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 10 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 104 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 112) 16 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 132) 20 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 10 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 104 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 112) 16 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 132) 20 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5936) 24 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** ** srep_defA_at after lm_init: head's cells, the stream and the shadow from the caller *)

Lemma srep_lmA : forall za zf hdr (m m' : mem) L HA pv z Y S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W S 104 -> disjoint_from W (S + 112) 16 -> disjoint_from W (S + 132) 20 ->
  disjoint_from W (S + 212) 5716 -> disjoint_from W (S + 5936) 24 ->
  disjoint_from W (p_window p) (arr_len (ds_window Y)) -> disjoint_from W (p_prev p) (2 * arr_len (ds_prev Y)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf Y)) ->
  ZdRepA.dsk_shA m' (ZdReset2A1.lm_set14 Y) S p -> ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z ->
  MemRel.cell Segs6a.s6a_segs m' (S + 104) 8 (2 * ds_w_size Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 128) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 152) 8 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 160) 4 2 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 164) 4 (ds_prev_match Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 168) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 172) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 176) 4 (ds_match_start Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 180) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 184) 4 2 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 188) 4 (cfgA_chain (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 192) 4 (cfgA_lazy (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 196) 4 (ds_level Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 200) 4 (ds_strategy Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 204) 4 (cfgA_good (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 208) 4 (cfgA_nice (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5928) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 5932) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5960) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (p_head p + 2 * (ds_hash_size Y - 1)) 2 0 ->
  MemRel.cells Segs6a.s6a_segs m' (p_head p) 2 2 (ds_hash_size Y - 1) (fun _ => 0) ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (ZdReset2A1.lm_set14 Y) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh W SA MU WM D1 D2 D3 D4 D5 DW DP DB SH' ZS' C104 C128 C152 C160 C164 C168
    C172 C176 C180 C184 C188 C192 C196 C200 C204 C208 C5928 C5932 C5960 CL CR.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & _ & EWIN & LW & LP & LH & _ & _).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  assert (HS1 : 1 <= ds_hash_size Y) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (EHD : ds_head (ZdReset2A1.lm_set14 Y)
                = arr_fill (arr_set (ds_head Y) (ds_hash_size Y - 1) NIL) 0 (ds_hash_size Y - 1) 0) by reflexivity.
  assert (ELH : arr_len (ds_head (ZdReset2A1.lm_set14 Y)) = arr_len (ds_head Y))
    by (rewrite EHD, arr_len_fill, arr_len_set; reflexivity).
  destruct (ZdReset2A1.lm_fin_invA Y S p RG DZ BY DI) as (RG' & DZ' & BY' & DI').
  apply (ZdLiftKitA.srep_updA za zf hdr m m' L HA pv z z Y (ZdReset2A1.lm_set14 Y) S p gh W SA MU WM DW DP DB
           ltac:(apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); clear; lia) SH' ZS').
  - exact (dsl_lmA m m' S p Y gh W SC MU D1 D2 D3 D4 D5 ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             C104 C128 C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208 C5928 C5932 C5960).
  - unfold DS6a.ds6a_headA, MemRel.cells. rewrite ELH, LH. intros i Hi. rewrite EHD.
    rewrite (ZdReset2A1.clear_head_getA (ds_head Y) (ds_hash_size Y) i) by (clear - LH HS1 Hi; lia).
    destruct (Z.lt_ge_cases i (ds_hash_size Y - 1)) as [Hl|Hg].
    + exact (CR i ltac:(clear - Hi Hl; lia)).
    + replace i with (ds_hash_size Y - 1) by (clear - Hi Hg; lia). exact CL.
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
  - exact RG'.
  - exact DZ'.
  - exact BY'.
  - exact DI'.
Qed.

(** ** adrA_lm's write set without the stack window's shadow *)

Lemma dr_dropA : forall (m m1 : mem) sp S hd hs,
  munch [(sp - 48 - Callee6a.AM_STK, sp); (shadow_of (sp - 48 - Callee6a.AM_STK), shadow_of (sp - 48));
         (S + 104, S + 112); (S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964);
         (hd, hd + 2 * hs)] m m1 ->
  shz0 psegs m (sp - 48 - 4096) 4096 -> shz0 psegs m1 (sp - 48 - 4096) 4096 ->
  sp mod 16 = 0 -> HIGHMEM_LO <= sp - 48 - 4096 -> sp <= 2 ^ 47 ->
  munch [(sp - 48 - 4096, sp); (S + 104, S + 112); (S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936);
         (S + 5960, S + 5964); (hd, hd + 2 * hs)] m m1.
Proof.
  intros m m1 sp S hd hs MU Z0 Z1 H16 HL H47. unfold Callee6a.AM_STK in MU.
  assert (H0 : 0 <= sp - 48 - 4096) by (unfold HIGHMEM_LO in HL; lia).
  assert (NW : Z.of_nat (nshz (sp - 48 - 4096) 4096) = 512 /\ shadow_of (sp - 48) = shadow_of (sp - 48 - 4096) + 512).
  { unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  destruct NW as (NW & EW).
  apply (ZdLiftKitA.munch_drop_shA _ m m1 (sp - 48 - 4096) 4096); [| exact Z0 | exact Z1 | exact H0 | lia | lia].
  eapply munch_weaken; [| exact MU]. intros x Hx.
  unfold ZdLiftKitA.sh_ivl in Hx. rewrite NW in Hx. rewrite EW.
  cbn [app outside] in Hx |- *.
  destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _).
  repeat split; assumption.
Qed.

(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsA8.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:      speed (                   NOREORDER SPLIT=4): each of the five do 60 fields_updA loops is four do 15 sentences, same tactic (a85: 3.44 / 2.33 / 2.23 s); BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (ASan deflateParams, part 8,           ): srep_defA_at across deflateParams_switch's stores, the ASan
   twin of                's srep_set_row / srep_set_strategy / srep_set_matches0 / srep_slide / srep_clear, in
   ZdReset2A2's style (the E1 scalars by ZdLiftKitA.fields_updA, the rest by ZdLiftKitA.srep_updA):
   [dsl_rowA] / [srep_rowA] the match block S + 152 .. S + 212 with the level's row and the strategy (apa_setA then
   apa_finA); [dsl_stratA] / [srep_stratA] the strategy alone (apa_finA); [dsl_m0A] / [srep_m0A] matches := 0
   (apa_m0A); [srep_upd2A] srep_updA with prev rewritten too; [srep_slideA] head[] and prev[] slid (slide_hashA);
   [srep_clearA] CLEAR_HASH (apa_clearA, then __asan_memset). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateInvHash.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdReset2A1 A_drStmt ZdParamsA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
(*                    no U text here any more. dp_row / slide_loop_get come from DUA/Zd/ZdParamsKitA (word for word),
   the cfg accessors are A_drStmt's cfgA_* and clear_head_get is ZdReset2A1's copy, so this text does not wait for
   U's deflateParams / deflateReset walks (DU/Zd/ZdParamsRawU, ZdReset2U) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrA.d_static_l_desc.
#[local] Abbreviation SD := AddrA.d_static_d_desc.
#[local] Abbreviation SB := AddrA.d_static_bl_desc.

(** ** the E1 scalars after the switch's stores *)

Local Ltac ms_fields W S m m' C MU D1 D2 S0 SH :=
  apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
  [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
          | (apply (ZdLiftKitA.disj_subA W (S + 212) 5756 _ _ D2); cbn; clear; lia) ]
  | clear - S0; lia | clear - S0 SH; cbn; lia ].

(** the match block with the level's row and the strategy (apa_setA's six stores, apa_finA's strategy) *)
Lemma dsl_rowA : forall (m m' : mem) S p Y gh W nl st,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead Y gh) -> munch W m m' ->
  disjoint_from W S 152 -> disjoint_from W (S + 212) 5756 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 152) 8 (ds_block_start Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 160) 4 (ds_match_length Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 164) 4 (ds_prev_match Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 168) 4 (ds_match_available Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 172) 4 (ds_strstart Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 176) 4 (ds_match_start Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 180) 4 (ds_lookahead Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 184) 4 (ds_prev_length Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 188) 4 (A_drStmt.cfgA_chain nl) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 192) 4 (A_drStmt.cfgA_lazy nl) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 196) 4 nl -> MemRel.cell Segs6a.s6a_segs m' (S + 200) 4 st ->
  MemRel.cell Segs6a.s6a_segs m' (S + 204) 4 (A_drStmt.cfgA_good nl) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 208) 4 (A_drStmt.cfgA_nice nl) ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (set_strategy (ZdParamsKitA.dp_rowA Y nl) st) gh).
Proof.
  intros m m' S p Y gh W nl st H MU D1 D2 S0 SH C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208.
  unfold dsl_scalars, ZdParamsKitA.dp_rowA in *.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** the match block with the strategy alone (apa_finA) *)
Lemma dsl_stratA : forall (m m' : mem) S p Y gh W st,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead Y gh) -> munch W m m' ->
  disjoint_from W S 152 -> disjoint_from W (S + 212) 5756 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 152) 8 (ds_block_start Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 160) 4 (ds_match_length Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 164) 4 (ds_prev_match Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 168) 4 (ds_match_available Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 172) 4 (ds_strstart Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 176) 4 (ds_match_start Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 180) 4 (ds_lookahead Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 184) 4 (ds_prev_length Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 188) 4 (ds_max_chain_length Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 192) 4 (ds_max_lazy_match Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 196) 4 (ds_level Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 200) 4 st ->
  MemRel.cell Segs6a.s6a_segs m' (S + 204) 4 (ds_good_match Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 208) 4 (ds_nice_match Y) ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (set_strategy Y st) gh).
Proof.
  intros m m' S p Y gh W st H MU D1 D2 S0 SH C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208.
  unfold dsl_scalars in *.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | ms_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** matches := 0 (apa_m0A) *)
Lemma dsl_m0A : forall (m m' : mem) S p Y gh W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead Y gh) -> munch W m m' ->
  disjoint_from W S 5928 -> disjoint_from W (S + 5932) 36 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5928) 4 0 ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (set_matches Y 0) gh).
Proof.
  intros m m' S p Y gh W H MU D1 D2 S0 SH C5928.
  unfold dsl_scalars in *.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 5928 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 5928 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 5928 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 5928 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** zlib 1.4 (                 , the 67-field record): slide_hash ends `s->slid = 1` and CLEAR_HASH `s->slid = 0`
    (the 4-byte cell S + 5960, DSLayout's cell 59). head[] / prev[] are no scalars, so the scalar list of
    slide_hash Y / clear_hash Y is Y's with the slid entry replaced *)
Local Ltac slid_fields W S m m' C MU D1 D2 S0 SH :=
  apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
  [ first [ (apply (ZdLiftKitA.disj_subA W S 5960 _ _ D1); cbn; clear; lia)
          | (apply (ZdLiftKitA.disj_subA W (S + 5964) 4 _ _ D2); cbn; clear; lia) ]
  | clear - S0; lia | clear - S0 SH; cbn; lia ].

Lemma dsl_slideA : forall (m m' : mem) S p Y gh W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead Y gh) -> munch W m m' ->
  disjoint_from W S 5960 -> disjoint_from W (S + 5964) 4 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5960) 4 1 ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (slide_hash Y) gh).
Proof.
  intros m m' S p Y gh W H MU D1 D2 S0 SH C5960.
  unfold dsl_scalars in *. unfold slide_hash. cbv zeta.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

Lemma dsl_clearA : forall (m m' : mem) S p Y gh W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead Y gh) -> munch W m m' ->
  disjoint_from W S 5960 -> disjoint_from W (S + 5964) 4 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5960) 4 0 ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (clear_hash Y) gh).
Proof.
  intros m m' S p Y gh W H MU D1 D2 S0 SH C5960.
  unfold dsl_scalars in *. unfold clear_hash. cbv zeta.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ assumption | slid_fields W S m m' C MU D1 D2 S0 SH ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** ** srep_defA_at across the switch's scalar stores (ZdLiftKitA.srep_updA; ZdReset2A2.srep_lmA's shape) *)

Local Notation wz z := (Z_to_bv 64 z).

(** the match block written with the level's row and the strategy (apa_setA, then apa_finA) *)
Lemma srep_rowA : forall za zf hdr (m m' : mem) L HA pv z Y S p gh nl st,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh -> munch [(S + 152, S + 212)] m m' -> wmono psegs m m' ->
  0 <= nl <= 9 ->
  rw_cells psegs m' (S + 152)
    (A_drStmt.drA_ms (wz (ds_block_start Y)) (wz (ds_match_length Y)) (wz (ds_prev_match Y))
       (wz (ds_match_available Y)) (wz (ds_strstart Y)) (wz (ds_match_start Y)) (wz (ds_lookahead Y))
       (wz (ds_prev_length Y)) (wz (A_drStmt.cfgA_chain nl)) (wz (A_drStmt.cfgA_lazy nl)) (wz nl) (wz st)
       (wz (A_drStmt.cfgA_good nl)) (wz (A_drStmt.cfgA_nice nl))) ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (set_strategy (ZdParamsKitA.dp_rowA Y nl) st) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh nl st SA MU WM NLR CM.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0. change ZdRepA.DS_SIZE_A with 5968 in AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
  apply Forall_cons_iff in AV as [AVS _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVS, ASW, ASP, ASH, ASB.
  destruct (ZdReset2A1.drA_ms_cellsA m' S _ _ _ _ _ _ _ _ _ _ _ _ _ _ CM)
    as (C152 & C160 & C164 & C168 & C172 & C176 & C180 & C184 & C188 & C192 & C196 & C200 & C204 & C208).
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 152, S + 212)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  apply (ZdLiftKitA.srep_updA za zf hdr m m' L HA pv z z Y (set_strategy (ZdParamsKitA.dp_rowA Y nl) st) S p gh _ SA MU WM
           ltac:(cbn [disjoint_from]; split; [clear - ASW; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASP; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASB; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
           (ZdLiftKitA.dsk_shA_munchA m m' _ Y _ S p SH MU BAND DI DZ eq_refl eq_refl eq_refl eq_refl)
           (ZdLiftKitA.zsrep_munchA _ za zf _ m m' pv S z ZS MU WM
              ltac:(cbn [disjoint_from]; split; [clear - AVS; lia | exact I]))).
  - exact (dsl_rowA m m' S p Y gh _ nl st SC MU ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
             ltac:(cbn [disjoint_from]; split; [clear; lia | exact I]) ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208).
  - change (DS6a.ds6a_headA m' p Y). unfold DS6a.ds6a_headA in *.
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | cbn [disjoint_from]; split; [clear - ASH; lia | exact I]
                                     | clear; lia | clear - HIH; lia | clear - H47; lia].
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
    assert (L8 : -2^31 <= nl < 2^31) by (clear - NLR; lia).
    exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 L8))))))).
  - exact DZ.
  - exact BY.
  - destruct DI as (I1 & I2 & DI'). exact (conj I1 (conj NLR DI')).
Qed.

(** the match block written with the strategy alone (apa_finA) *)
Lemma srep_stratA : forall za zf hdr (m m' : mem) L HA pv z Y S p gh st,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh -> munch [(S + 152, S + 212)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + 152)
    (A_drStmt.drA_ms (wz (ds_block_start Y)) (wz (ds_match_length Y)) (wz (ds_prev_match Y))
       (wz (ds_match_available Y)) (wz (ds_strstart Y)) (wz (ds_match_start Y)) (wz (ds_lookahead Y))
       (wz (ds_prev_length Y)) (wz (ds_max_chain_length Y)) (wz (ds_max_lazy_match Y)) (wz (ds_level Y)) (wz st)
       (wz (ds_good_match Y)) (wz (ds_nice_match Y))) ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (set_strategy Y st) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh st SA MU WM CM.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0. change ZdRepA.DS_SIZE_A with 5968 in AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
  apply Forall_cons_iff in AV as [AVS _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVS, ASW, ASP, ASH, ASB.
  destruct (ZdReset2A1.drA_ms_cellsA m' S _ _ _ _ _ _ _ _ _ _ _ _ _ _ CM)
    as (C152 & C160 & C164 & C168 & C172 & C176 & C180 & C184 & C188 & C192 & C196 & C200 & C204 & C208).
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 152, S + 212)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  apply (ZdLiftKitA.srep_updA za zf hdr m m' L HA pv z z Y (set_strategy Y st) S p gh _ SA MU WM
           ltac:(cbn [disjoint_from]; split; [clear - ASW; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASP; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASB; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
           (ZdLiftKitA.dsk_shA_munchA m m' _ Y _ S p SH MU BAND DI DZ eq_refl eq_refl eq_refl eq_refl)
           (ZdLiftKitA.zsrep_munchA _ za zf _ m m' pv S z ZS MU WM
              ltac:(cbn [disjoint_from]; split; [clear - AVS; lia | exact I]))).
  - exact (dsl_stratA m m' S p Y gh _ st SC MU ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
             ltac:(cbn [disjoint_from]; split; [clear; lia | exact I]) ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208).
  - change (DS6a.ds6a_headA m' p Y). unfold DS6a.ds6a_headA in *.
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | cbn [disjoint_from]; split; [clear - ASH; lia | exact I]
                                     | clear; lia | clear - HIH; lia | clear - H47; lia].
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
  - exact RG.
  - exact DZ.
  - exact BY.
  - exact DI.
Qed.

(** matches := 0 (apa_m0A) *)
Lemma srep_m0A : forall za zf hdr (m m' : mem) L HA pv z Y S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh -> munch [(S + 5928, S + 5932)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + 5928) [C4 (wz 0)] ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (set_matches Y 0) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh SA MU WM CMT.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0. change ZdRepA.DS_SIZE_A with 5968 in AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
  apply Forall_cons_iff in AV as [AVS _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVS, ASW, ASP, ASH, ASB.
  apply ZdDeflRepA.rw4_cellA in CMT.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 5928, S + 5932)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  apply (ZdLiftKitA.srep_updA za zf hdr m m' L HA pv z z Y (set_matches Y 0) S p gh _ SA MU WM
           ltac:(cbn [disjoint_from]; split; [clear - ASW; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASP; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASB; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
           (ZdLiftKitA.dsk_shA_munchA m m' _ Y _ S p SH MU BAND DI DZ eq_refl eq_refl eq_refl eq_refl)
           (ZdLiftKitA.zsrep_munchA _ za zf _ m m' pv S z ZS MU WM
              ltac:(cbn [disjoint_from]; split; [clear - AVS; lia | exact I]))).
  - exact (dsl_m0A m m' S p Y gh _ SC MU ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
             ltac:(cbn [disjoint_from]; split; [clear; lia | exact I]) ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             CMT).
  - change (DS6a.ds6a_headA m' p Y). unfold DS6a.ds6a_headA in *.
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | cbn [disjoint_from]; split; [clear - ASH; lia | exact I]
                                     | clear; lia | clear - HIH; lia | clear - H47; lia].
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
  - exact RG.
  - exact DZ.
  - exact BY.
  - exact DI.
Qed.

(** ** head[] and prev[] rewritten: srep_updA with prev from the caller too (U's ZdParamsU.srep_at_upd3) *)
Lemma srep_upd2A : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  disjoint_from W (S + 212) 5669 ->
  ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' gh) ->
  DS6a.ds6a_prevA m' p ds' -> DS6a.ds6a_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> arr_len (ds_prev ds') = arr_len (ds_prev ds) ->
  ds_pending_buf ds' = ds_pending_buf ds -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  (forall mm, DS6a.ds6a_arrays mm S ds -> DS6a.ds6a_arrays mm S ds') ->
  TreeModel.tree_lens ds' -> ZdRepA.dsk_rangesA ds' -> ZdRepA.dsizesA ds' -> ZdRepA.dsk_bytesA ds' ->
  ZdRepA.dsk_invA ds' S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DB DT SH' ZS' SC' PA' HD' EG EW EP EB EH
         ES EWB EPB EHB EBB ARC TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & _ & _ & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite EG; exact GZ|].
  split; [exact SC'|].
  split; [apply ARC; exact (ZdLiftKitA.arrays_agreeA _ m m' S ds AR (ZdLiftKitA.munch_agreeA W m m' MU)
                              (ZdLiftKitA.disj_frA W _ _ DT) ltac:(clear - S0; lia)
                              ltac:(clear - S47; unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47; lia))|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split; [exact PA'|]. split; [exact HD'|].
  split.
  { unfold DS6a.ds6a_pendA in *. rewrite EB.
    eapply ZdLiftKitA.cells_munchA; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | clear; lia | clear - BIH; lia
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

(** slide_hash (slide_hashA's post: head[] and prev[] slid; W may hold slide_hash's frame too).
                     , zlib 1.4: W also holds the slid cell (S + 5960, S + 5964), which reads 1 after it *)
Lemma srep_slideA : forall za zf hdr (m m' : mem) L HA pv z Y S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S 5960 -> disjoint_from W (S + 5964) 4 ->
  disjoint_from W (p_window p) (arr_len (ds_window Y)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf Y)) ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  (forall i, 0 <= i < arr_len (ds_head Y) -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < arr_len (ds_prev Y) -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  MemRel.cells psegs m' (p_head p) 2 2 (ds_hash_size Y)
    (fun i => ZdParamsA7.slidA (ds_w_size Y) (arr_get (ds_head Y) i)) ->
  MemRel.cells psegs m' (p_prev p) 2 2 (ds_w_size Y)
    (fun i => ZdParamsA7.slidA (ds_w_size Y) (arr_get (ds_prev Y) i)) ->
  rw_cells psegs m' (S + 5960) [C4 (wz 1)] ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (slide_hash Y) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh W SA MU WM DV DS DS2 DW DB BAND RH RP CH CP CSL.
  apply ZdDeflRepA.rw4_cellA in CSL.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  pose proof DZ as (WBR & HBR & EWS & _ & EHS & _ & _ & _ & _ & _ & EPL & EHL & _ & _).
  assert (WS0 : 0 < ds_w_size Y) by (rewrite EWS; apply Z.pow_pos_nonneg; clear - WBR; lia).
  assert (ELP : arr_len (ds_prev (slide_hash Y)) = arr_len (ds_prev Y))
    by (unfold slide_hash; cbv zeta; cbn [ds_prev set_prev set_slid]; apply DeflateInvHash.slide_hash_loop_len).
  assert (ELH : arr_len (ds_head (slide_hash Y)) = arr_len (ds_head Y))
    by (unfold slide_hash; cbv zeta; cbn [ds_head set_prev set_head set_slid];
        apply DeflateInvHash.slide_hash_loop_len).
  apply (srep_upd2A za zf hdr m m' L HA pv z z Y (slide_hash Y) S p gh W SA MU WM DW DB
           ltac:(apply (ZdLiftKitA.disj_subA W S 5960 _ _ DS); clear; lia)
           (ZdLiftKitA.dsk_shA_munchA m m' W Y (slide_hash Y) S p SH MU BAND DI DZ eq_refl ELP ELH eq_refl)
           (ZdLiftKitA.zsrep_munchA _ za zf W m m' pv S z ZS MU WM DV)).
  - exact (dsl_slideA m m' S p Y gh W SC MU DS DS2 ltac:(clear - S0; lia) ltac:(clear - S47; lia) CSL).
  - unfold DS6a.ds6a_prevA, MemRel.cells. rewrite ELP. intros i Hi.
    unfold slide_hash. cbv zeta. cbn [ds_prev set_prev set_slid].
    rewrite (ZdParamsKitA.slide_loop_getA (ds_prev Y) (ds_w_size Y)) by first [clear - EPL WS0 Hi; lia | exact RP].
    apply CP. clear - EPL Hi. lia.
  - unfold DS6a.ds6a_headA, MemRel.cells. rewrite ELH. intros i Hi.
    unfold slide_hash. cbv zeta. cbn [ds_head set_prev set_head set_slid].
    rewrite (ZdParamsKitA.slide_loop_getA (ds_head Y) (ds_hash_size Y)) by first [clear - EHL WS0 Hi; lia | exact RH].
    apply CH. clear - EHL Hi. lia.
  - reflexivity.
  - reflexivity.
  - exact ELP.
  - reflexivity.
  - exact ELH.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros mm H. exact H.
  - exact TL.
  - exact RG.
  - unfold ZdRepA.dsizesA in *. rewrite ELP, ELH. exact DZ.
  - exact BY.
  - unfold ZdRepA.dsk_invA in *. rewrite ELP, ELH. exact DI.
Qed.

(** CLEAR_HASH: head[hash_size - 1] = 0 and the rest zeroed (apa_clearA, then __asan_memset), and at zlib 1.4
    `s->slid = 0` (apa_slid0A): W also holds the slid cell (S + 5960, S + 5964), which reads 0 after it *)
Lemma srep_clearA : forall za zf hdr (m m' : mem) L HA pv z Y S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S 5960 -> disjoint_from W (S + 5964) 4 ->
  disjoint_from W (p_window p) (arr_len (ds_window Y)) -> disjoint_from W (p_prev p) (2 * arr_len (ds_prev Y)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf Y)) ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  MemRel.cell Segs6a.s6a_segs m' (p_head p + 2 * (ds_hash_size Y - 1)) 2 0 ->
  MemRel.cells Segs6a.s6a_segs m' (p_head p) 2 2 (ds_hash_size Y - 1) (fun _ => 0) ->
  rw_cells psegs m' (S + 5960) [C4 (wz 0)] ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (clear_hash Y) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh W SA MU WM DV DS DS2 DW DP DB BAND CL CR CSL.
  apply ZdDeflRepA.rw4_cellA in CSL.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & _ & _ & _ & _ & LH & _ & _).
  assert (HS1 : 1 <= ds_hash_size Y) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (EHD : ds_head (clear_hash Y) = arr_fill (arr_set (ds_head Y) (ds_hash_size Y - 1) NIL) 0 (ds_hash_size Y - 1) 0)
    by reflexivity.
  assert (ELH : arr_len (ds_head (clear_hash Y)) = arr_len (ds_head Y)) by (rewrite EHD, arr_len_fill, arr_len_set; reflexivity).
  apply (ZdLiftKitA.srep_updA za zf hdr m m' L HA pv z z Y (clear_hash Y) S p gh W SA MU WM DW DP DB
           ltac:(apply (ZdLiftKitA.disj_subA W S 5960 _ _ DS); clear; lia)
           (ZdLiftKitA.dsk_shA_munchA m m' W Y (clear_hash Y) S p SH MU BAND DI DZ eq_refl eq_refl ELH eq_refl)
           (ZdLiftKitA.zsrep_munchA _ za zf W m m' pv S z ZS MU WM DV)).
  - exact (dsl_clearA m m' S p Y gh W SC MU DS DS2 ltac:(clear - S0; lia) ltac:(clear - S47; lia) CSL).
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
  - exact RG.
  - unfold ZdRepA.dsizesA in *. rewrite ELH. exact DZ.
  - exact BY.
  - unfold ZdRepA.dsk_invA in *. rewrite ELH. exact DI.
Qed.

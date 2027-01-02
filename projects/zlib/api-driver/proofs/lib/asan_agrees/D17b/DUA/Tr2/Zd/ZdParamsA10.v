(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsA10.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows: the 11-15 image's shadow range literal (declines_a1) -> rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo), the form of the published ZdParamsA2; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 09dbd94a46235c7e0e3120ca78d358bd *)
(*              (ASan deflateParams, part 10,           ): the switch's tails over the representation, U's
   ZdParamsU dp_same_srep / dp_set_srep / dp_fin_srep on this image: [dp_tail0A] + 0x44c (the strategy, the
   return; srep_stratA), [dp_tailA] + 0x374 (the level's row, then dp_tail0A's walk; srep_rowA), [dp_m0A] + 0x360
   (matches := 0, then dp_tailA; srep_m0A). Each ends in a continuation at the return with Z_OK. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA A_ckitF A_drStmt ZdReset2A1 ZdParamsA1 ZdParamsA4 ZdParamsA5 ZdParamsA8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsKitA.   (*         dp_rowA, no U text *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** matches as a cell (DSLayout's field 54) *)
Lemma ds6a_matchesA : forall (m : mem) S p ds, DS6a.ds6a_scalars m S p ds ->
  MemRel.cell Segs6a.s6a_segs m (S + 5928) 4 (ds_matches ds).
Proof. intros m S p ds H. exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.

(** the configuration table's facts across a write set above the image that misses the shadow band *)
Lemma dcfg_munchA : forall (m m' : mem) W, DeflPremA.dcfg_okA m -> munch W m m' ->
  (forall x, 0 <= x < AddrA.img_hi -> outside W x) -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  DeflPremA.dcfg_okA m'.
Proof.
  intros m m' W (RR & SZC) MU LOW BAND. split.
  - intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
    rewrite (MU (Mem.wa i)); [exact (RR i ltac:(unfold ABase.ARELRO_LO, ABase.ARELRO_HI; clear - Hi; lia))|].
    rewrite Mem.wa_unsigned by (clear - Hi; lia). apply LOW. clear - Hi. lia.
  - unfold DeflPremA.CFG_TBL_A in *.
    exact (A_u32.shz0_munch psegs W m m' AddrA.d_configuration_table 160 ltac:(vm_compute; discriminate)
             ltac:(vm_compute; discriminate) ltac:(clear; lia) BAND SZC MU).
Qed.

Section Walk.
Context {rc : runConstT}.

(** + 0x44c with the state represented: the strategy, the return *)
Lemma dp_tail0A : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f : word)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 96 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 96 ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (sp - 96) 96 -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  (S + 5968 <= lo \/ sp <= S) -> stk psegs m lo (sp - 96) -> mem_inv psegs m ->
  ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f ->
  -2 ^ 31 <= st < 2 ^ 31 ->
  (forall m' : mem, munch [(S + 152, S + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
     ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (set_strategy Y st) S p gh ->
     Q (MS (mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) x11 (Z_to_bv 64 st) x13 x14 x15 x16 x17
               x18f x19f x20f x21f x22f x23f x24f x25f x26 x27 x28 x29 x30 x31) F (ret_pc x1f) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x9 x10 x11 (Z_to_bv 64 st) x13 x14
             x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200))) x22 x23 x24 x25
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x46c)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x1 x3 x4 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    SA LO SP16 SPH SPL RIMG RSTK RS RSS SSTK ST MI FR STR K.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _).
  change ZdRepA.DS_SIZE_A with 5968 in S47, SAM.
  destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SZS & _). change ZdRepA.DS_SIZE_A with 5968 in SZS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ZdReset2A1.drA_ms_rwA m S p Y gh SC MS ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS.
  apply (ZdParamsA4.apa_finA RNG F fc sp lo S st Q m j _ _ _ _ _ _ _ _ _ _ _ _ _ _
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
           x1 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x9 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           LO SP16 SPH SPL RIMG RSTK RS RSS S0 S8 SAM SIH SSTK ST MI FR CMS SZS STR).
  intros m' MU WM MI' ST' CM'.
  apply K; [exact MU | exact WM | exact MI' | exact ST' |].
  exact (ZdParamsA8.srep_stratA za zf hdr m m' L HA pv z Y S p gh st SA MU WM CM').
Qed.

(** + 0x374 with the state represented: the level's row, the strategy, the return *)
Lemma dp_tailA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f : word)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 96 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 96 ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (sp - 96) 96 -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
  (S + 5968 <= lo \/ sp <= S) -> stk psegs m lo (sp - 96) -> mem_inv psegs m ->
  ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f -> DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall (m' : mem) (y11 y13 y14 : word),
     munch [(S + 152, S + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
     ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (set_strategy (ZdParamsKitA.dp_rowA Y nl) st) S p gh ->
     Q (MS (mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) y13 y14 x15 x16 x17
               x18f x19f x20f x21f x22f x23f x24f x25f x26 x27 x28 x29 x30 x31) F (ret_pc x1f) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) x10 (Z_to_bv 64 nl)
             (Z_to_bv 64 st) x13 x14 x15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196))) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x394)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x27 x28 x29 x30 x31
    SA LO SP16 SPH SPL RIMG RSTK RS RSS RCS SSTK ST MI FR DCF NLR STR K.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _).
  change ZdRepA.DS_SIZE_A with 5968 in S47, SAM.
  destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SZS & _). change ZdRepA.DS_SIZE_A with 5968 in SZS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ZdReset2A1.drA_ms_rwA m S p Y gh SC MS ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS.
  destruct DCF as (RR & SZC).
  pose proof (ZdReset2A1.cfg_rowA m nl RR NLR) as CR.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 152, S + 212)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  apply (ZdParamsA4.apa_setA RNG F fc S nl st Q m _ _ _ _ _ _ _ _ _ _ _ _ _ _
           x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x10 x13 x14 x15 x16 x17 x19
           (Z_to_bv 64 (shadow_of (S + 200))) x23 x24 x25 x26 x27 x28 x29 x30 x31
           RIMG RS RSS RCS S0 S8 SAM SIH MI CMS CR SZS SZC NLR).
  intros m1 z10 z11 z13 z14 MU1 WM1 MI1 CM1.
  pose proof (stk_transport_disjoint psegs _ m m1 lo (sp - 96) ST MU1 WM1
                ltac:(cbn [disjoint_from]; split; [clear - SSTK LO; lia | exact I])) as ST1.
  unfold ZdParamsA1.apaA_frame in FR.
  pose proof (rw_cells_transport psegs _ m m1 _ _ FR MU1 WM1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LO; lia | exact I])) as FR1.
  pose proof (A_u32.shz0_munch psegs _ m m1 S 5968 ltac:(clear - S0; lia) ltac:(clear - S47; lia) ltac:(clear; lia)
                BAND SZS MU1) as SZS1.
  apply (ZdParamsA4.apa_finA RNG F fc sp lo S st Q m1 j _ _ _ _ _ _ _ _ _ _ _ _ _ _
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
           x1 x3 x4 x5 x6 x7 z10 z11 z13 z14 x15 x16 x17 (Z_to_bv 64 S) (Z_to_bv 64 (S + 196)) x19
           (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 196))) x23 x24 x25 x26 x27 x28 x29 x30 x31
           LO SP16 SPH SPL RIMG RSTK RS RSS S0 S8 SAM SIH SSTK ST1 MI1 FR1 CM1 SZS1 STR).
  intros m2 MU2 WM2 MI2 ST2 CM2.
  assert (MU : munch [(S + 152, S + 212)] m m2) by exact (munch_trans _ m m1 m2 MU1 MU2).
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WM.
  apply (K m2 z11 z13 z14 MU WM MI2 ST2).
  exact (ZdParamsA8.srep_rowA za zf hdr m m2 L HA pv z Y S p gh nl st SA MU WM NLR CM2).
Qed.

(** + 0x388 with the state represented: matches := 0, then dp_tailA.
                     , zlib 1.4 image: the matches store is at [a1115] = + 0x388 with level / strategy already back in
    a1 / a2 (1.3.1: + 0x360 with the two moves from s8 / s9 inside); s8 / s9 are free here *)
Lemma dp_m0A : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f : word)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 96 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 96 ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (sp - 96) 96 -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
  (S + 5968 <= lo \/ sp <= S) -> stk psegs m lo (sp - 96) -> mem_inv psegs m ->
  ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f -> DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall (m' : mem) (y11 y13 y14 : word),
     munch [(S + 5928, S + 5932); (S + 152, S + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo sp ->
     ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (set_strategy (ZdParamsKitA.dp_rowA (set_matches Y 0) nl) st) S p gh ->
     Q (MS (mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) y13 y14 x15 x16 x17
               x18f x19f x20f x21f x22f x23f x24f x25f x26 x27 x28 x29 x30 x31) F (ret_pc x1f) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) x10 (Z_to_bv 64 nl)
             (Z_to_bv 64 st) x13 x14 x15
             x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 (shadow_of (S + 5928)))
             x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x388)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31
    SA LO SP16 SPH SPL RIMG RSTK RS RSS RCS SSTK ST MI FR DCF NLR STR K.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _).
  change ZdRepA.DS_SIZE_A with 5968 in S47, SAM.
  destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SZS & _). change ZdRepA.DS_SIZE_A with 5968 in SZS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (CM : rw_cells psegs m (S + 5928) [C4 (Z_to_bv 64 (ds_matches Y))]).
  { apply A_ckitF.rw_of_cell4; [exact (ds6a_matchesA m S p _ SC) | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - S47; lia]. }
  apply (ZdParamsA5.apa_m0A RNG F fc S nl st Q m (Z_to_bv 64 (ds_matches Y))
           x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x10 x13 x14 x15 x16 x17
           (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196)))
           x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS S0 S8 SAM MI CM SZS).
  intros m1 MU1 WM1 MI1 CM1.
  pose proof (ZdParamsA8.srep_m0A za zf hdr m m1 L HA pv z Y S p gh SA MU1 WM1 CM1) as SA1.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 5928, S + 5932)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  pose proof (stk_transport_disjoint psegs _ m m1 lo (sp - 96) ST MU1 WM1
                ltac:(cbn [disjoint_from]; split; [clear - SSTK LO; lia | exact I])) as ST1.
  unfold ZdParamsA1.apaA_frame in FR.
  pose proof (rw_cells_transport psegs _ m m1 _ _ FR MU1 WM1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LO; lia | exact I])) as FR1.
  pose proof (dcfg_munchA m m1 _ DCF MU1
                ltac:(intros x Hx; cbn [outside]; clear - Hx SIH; split; [lia | exact I]) BAND) as DCF1.
  apply (dp_tailA RNG F fc za zf hdr m1 L HA pv z (set_matches Y 0) S p gh lo sp nl st j Q
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
           x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x13 x14 x15 x16 x17 (Z_to_bv 64 (S + 5928))
           (Z_to_bv 64 (shadow_of (S + 5928))) x24 x25 x26 x27 x28 x29 x30 x31
           SA1 LO SP16 SPH SPL RIMG RSTK RS RSS RCS SSTK ST1 MI1 FR1 DCF1 NLR STR).
  intros m2 y11 y13 y14 MU2 WM2 MI2 ST2 SA2.
  apply (K m2 y11 y13 y14); [| exact (wmono_trans psegs m m1 m2 WM1 WM2) | exact MI2 | exact ST2 | exact SA2].
  apply (munch_trans _ m m1 m2).
  - eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
  - eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto.
Qed.

End Walk.

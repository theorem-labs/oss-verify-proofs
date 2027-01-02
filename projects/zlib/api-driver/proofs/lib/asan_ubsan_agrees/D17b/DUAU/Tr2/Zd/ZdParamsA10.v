(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA10.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA10.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: FIXED the 11-15 image-range hex literals (           ). Hand edits after the port (                       , then                       to            's A2 forms;     11-15 literals retarget_r5 leaves, to AU names): 4 x Z_to_bv 64 18446744073708690975; 4 x Z_to_bv 64       ; 2 x RNG                  . Symbol plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/ZdParamsA10.v (on             's word           relayed by
   team-lead: the class "half-moved pair", a numeral computed from a moved address is a hand's). BASE: the moved copy in
   trial tree tdl, md5                                   ONLY CHANGE: every 4 standing(s) of 18446744073708687359 (= 2^64 - 1 -       , the
   bitwise NOT of the PATCHED configuration_table        : the register of UBSan's `not a3,a2` row-pointer wrap check)
   -> 18446744073708690975 (= 2^64 - 1 -       , the NOT of         = AddrAU.d_configuration_table at 17b; the same
   registers already hold       ). Found by the tp3 build of ZdParamsA2 (l.209: the continuation's x24 read
   18446744073708687359, the machine's 18446744073708690975). *)
(* BOTH-image text Both/DUA/Zd/ZdParamsA10.v (unit-d (               ),           ;             's                this
   text is unit-d's). The both walk of DUA/Zd/ZdParamsA10.v (template md5         ) on the both deflateParams
   (       ; both listing l.99331-     ), over        's re-stated Both/DUA/Zd/ZdParamsA4 (apa_setA, apa_finA) and
   ZdParamsA5 (apa_m0A). THE THREE HEADS ARE RE-STATED to the both code:
   - the frame is ZdParamsA1.apaA_frame's 112 bytes with thirteen saves (ASan 96, eleven): `lo + 112 <= sp`,
     `rng RNG (sp - 112) 112`, `stk .. (sp - 112)`, and x26f / x27f restored at the return;
   - the image footprint is          (ASan         ) and the image shadow        bytes (ASan       );
   - [dp_tail0A] at + 0x4cc (ASan + 0x46c): S + 200 in s1 = x9 (ASan s0 = x8) and its shadow in s5; the return has
     a3 = 0 too (x13);
   - [dp_tailA] at + 0x3f8 (ASan + 0x394): S in s0 = x8 (ASan s1 = x9), S + 200 in s1, s7 =        (the configuration
     table) and s8 = its `not` (ASan: x23 / x24 open); the continuation no longer takes y13 (a3 = 0 at the return);
   - [dp_m0A] at + 0x3e4 (ASan + 0x388): as dp_tailA's entry, plus S + 5928 in s3 and its shadow in s9 (ASan s7), level /
     strategy in s10 / s11 (ASan: already in a1 / a2; the both code moves them there after this point).
   No premise is added or dropped. The proofs are the template's, with the both registers. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsKitA.   (*         dp_rowA, no U text *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** matches as a cell (DSLayout's field 54) *)
Lemma ds6a_matchesA : forall (m : mem) S p ds, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DS6a.ds6a_scalars m S p ds ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (S + 5928) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_matches ds).
Proof. intros m S p ds H. exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.

(** the configuration table's facts across a write set above the image that misses the shadow band *)
Lemma dcfg_munchA : forall (m m' : mem) W, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  (forall x, 0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m'.
Proof.
  intros m m' W (RR & SZC) MU LOW BAND. split.
  - intros i Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in Hi.
    rewrite (MU (Mem.wa i)); [exact (RR i ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
                                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI;
                                                clear - Hi; lia))|].
    rewrite Mem.wa_unsigned by (clear - Hi; lia). apply LOW. clear - Hi. lia.
  - unfold DeflPremA.CFG_TBL_A in *.
    exact (A_u32.shz0_munch psegs W m m' AddrAU.d_configuration_table 160 ltac:(vm_compute; discriminate)
             ltac:(vm_compute; discriminate) ltac:(clear; lia) BAND SZC MU).
Qed.

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** + 0x4cc with the state represented: the strategy, the return.
    both (l.99389-     ): lb shadow(S + 200) via s5 ; bnez ; li a3,0 ; sw a2,0(s1) ; j + 0xc8 (the common exit) *)
Lemma dp_tail0A : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f : word)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 112 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 112) 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  (S + 5968 <= lo \/ sp <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f ->
  -2 ^ 31 <= st < 2 ^ 31 ->
  (forall m' : mem, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 152, S + 212)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strategy Y st) S p gh ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) x11 (Z_to_bv 64 st) (Z_to_bv 64 0) x14 x15 x16
               x17 x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1f) fc None m'
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (S + 200)) x10 x11 (Z_to_bv 64 st) x13 x14
             x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) x22 x23 x24 x25
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x4cc)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f
    x27f x1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    SA LO SP16 SPH SPL RIMG RSTK RS RSS SSTK ST MI FR STR K.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _).
  change ZdRepA.DS_SIZE_A with 5968 in S47, SAM.
  destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SZS & _). change ZdRepA.DS_SIZE_A with 5968 in SZS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ZdReset2A1.drA_ms_rwA m S p Y gh SC MS ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS.
  apply (ZdParamsA4.apa_finA RNG F fc sp lo S st Q m j _ _ _ _ _ _ _ _ _ _ _ _ _ _
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
           x1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           LO SP16 SPH SPL RIMG RSTK RS RSS S0 S8 SAM SIH SSTK ST MI FR CMS SZS STR).
  intros m' MU WM MI' ST' CM'.
  apply K; [exact MU | exact WM | exact MI' | exact ST' |].
  exact (ZdParamsA8.srep_stratA za zf hdr m m' L HA pv z Y S p gh st SA MU WM CM').
Qed.

(** + 0x3f8 with the state represented: the level's row, the strategy, the return.
    both: S in s0, S + 196 in s2 and its shadow in s6, S + 200 in s1 and its shadow in s5, s7 =        (the
    configuration table) and s8 = its `not` (       's apa_setA / apa_finA) *)
Lemma dp_tailA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f : word)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 112 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 112) 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8) ->
  (S + 5968 <= lo \/ sp <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall (m' : mem) (y11 y14 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 152, S + 212)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strategy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsKitA.dp_rowA Y nl) st) S p gh ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) (Z_to_bv 64 0) y14 x15 x16
               x17 x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1f) fc None m'
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 (Z_to_bv 64 nl)
             (Z_to_bv 64 st) x13 x14 x15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
             (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3f8)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x26f x27f x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31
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
  unfold DeflPremA.CFG_TBL_A in SZC.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 152, S + 212)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  apply (ZdParamsA4.apa_setA RNG F fc S nl st Q m _ _ _ _ _ _ _ _ _ _ _ _ _ _
           x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x10 x13 x14 x15 x16 x17 x19
           (Z_to_bv 64 (shadow_of (S + 200))) x25 x26 x27 x28 x29 x30 x31
           RIMG RS RSS RCS S0 S8 SAM SIH MI CMS CR SZS SZC NLR).
  intros m1 z10 z11 z13 z14 MU1 WM1 MI1 CM1.
  pose proof (stk_transport_disjoint psegs _ m m1 lo (sp - 112) ST MU1 WM1
                ltac:(cbn [disjoint_from]; split; [clear - SSTK LO; lia | exact I])) as ST1.
  unfold ZdParamsA1.apaA_frame in FR.
  pose proof (rw_cells_transport psegs _ m m1 _ _ FR MU1 WM1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LO; lia | exact I])) as FR1.
  pose proof (A_u32.shz0_munch psegs _ m m1 S 5968 ltac:(clear - S0; lia) ltac:(clear - S47; lia) ltac:(clear; lia)
                BAND SZS MU1) as SZS1.
  apply (ZdParamsA4.apa_finA RNG F fc sp lo S st Q m1 j _ _ _ _ _ _ _ _ _ _ _ _ _ _
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
           x1 x3 x4 x5 x6 x7 (Z_to_bv 64 S) z10 z11 z13 z14 x15 x16 x17 (Z_to_bv 64 (S + 196)) x19
           (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table)
           (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31
           LO SP16 SPH SPL RIMG RSTK RS RSS S0 S8 SAM SIH SSTK ST1 MI1 FR1 CM1 SZS1 STR).
  intros m2 MU2 WM2 MI2 ST2 CM2.
  assert (MU : munch [(S + 152, S + 212)] m m2) by exact (munch_trans _ m m1 m2 MU1 MU2).
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WM.
  apply (K m2 z11 z14 MU WM MI2 ST2).
  exact (ZdParamsA8.srep_rowA za zf hdr m m2 L HA pv z Y S p gh nl st SA MU WM NLR CM2).
Qed.

(** + 0x3e4 with the state represented: matches := 0, then dp_tailA.
    both (l.99331-     ): lb shadow(S + 5928) via s9 ; mv a2,s11 ; mv a1,s10 ; bnez ; sw zero,0(s3) (       's
    apa_m0A); the template's 1.4 note: the store is at + 0x388 there, with level / strategy already in a1 / a2 *)
Lemma dp_m0A : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f : word)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 112 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 112) 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8) ->
  (S + 5968 <= lo \/ sp <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall (m' : mem) (y11 y14 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 5928, S + 5932); (S + 152, S + 212)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strategy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsKitA.dp_rowA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_matches Y 0) nl) st) S p gh ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) (Z_to_bv 64 0) y14 x15 x16
               x17 x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1f) fc None m'
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 x11 x12 x13 x14
             x15 x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
             (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5928)))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3e4)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x26f x27f x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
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
           x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x10 x11 x12 x13 x14 x15 x16 x17
           (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196)))
           (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x28 x29 x30 x31 RIMG RS RSS S0 S8 SAM MI CM SZS).
  intros m1 MU1 WM1 MI1 CM1.
  pose proof (ZdParamsA8.srep_m0A za zf hdr m m1 L HA pv z Y S p gh SA MU1 WM1 CM1) as SA1.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 5928, S + 5932)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  pose proof (stk_transport_disjoint psegs _ m m1 lo (sp - 112) ST MU1 WM1
                ltac:(cbn [disjoint_from]; split; [clear - SSTK LO; lia | exact I])) as ST1.
  unfold ZdParamsA1.apaA_frame in FR.
  pose proof (rw_cells_transport psegs _ m m1 _ _ FR MU1 WM1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - SSTK LO; lia | exact I])) as FR1.
  pose proof (dcfg_munchA m m1 _ DCF MU1
                ltac:(intros x Hx; cbn [outside]; clear - Hx SIH; split; [lia | exact I]) BAND) as DCF1.
  apply (dp_tailA RNG F fc za zf hdr m1 L HA pv z (set_matches Y 0) S p gh lo sp nl st j Q
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
           x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x13 x14 x15 x16 x17 (Z_to_bv 64 (S + 5928))
           (Z_to_bv 64 (shadow_of (S + 5928))) (Z_to_bv 64 nl) (Z_to_bv 64 st) x28 x29 x30 x31
           SA1 LO SP16 SPH SPL RIMG RSTK RS RSS RCS SSTK ST1 MI1 FR1 DCF1 NLR STR).
  intros m2 y11 y14 MU2 WM2 MI2 ST2 SA2.
  apply (K m2 y11 y14); [| exact (wmono_trans psegs m m1 m2 WM1 WM2) | exact MI2 | exact ST2 | exact SA2].
  apply (munch_trans _ m m1 m2).
  - eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
  - eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto.
Qed.

End Walk.

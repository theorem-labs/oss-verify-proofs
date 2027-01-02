(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA13.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA13.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: FIXED the 11-15 image-range hex literals (           ). Hand edits after the port (                       , then                       to            's A2 forms;     11-15 literals retarget_r5 leaves, to AU names): 3 x Z_to_bv 64 18446744073708690975; 3 x Z_to_bv 64       ; 1 x RNG                  . Symbol plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/ZdParamsA13.v (on             's word           relayed by
   team-lead: the class "half-moved pair", a numeral computed from a moved address is a hand's). BASE: the moved copy in
   trial tree tdl, md5                                   ONLY CHANGE: every 3 standing(s) of 18446744073708687359 (= 2^64 - 1 -       , the
   bitwise NOT of the PATCHED configuration_table        : the register of UBSan's `not a3,a2` row-pointer wrap check)
   -> 18446744073708690975 (= 2^64 - 1 -       , the NOT of         = AddrAU.d_configuration_table at 17b; the same
   registers already hold       ). Found by the tp3 build of ZdParamsA2 (l.209: the continuation's x24 read
   18446744073708687359, the machine's 18446744073708690975). *)
(* BOTH-image text Both/DUA/Zd/ZdParamsA13.v (unit-d (               ),           ;       's group G6, marker
                                                   ): the both port of DUA/Zd/ZdParamsA13.v. dp_swA is RE-STATED
   ([                     ]): entry + 0x228 (the both ZdParamsA3.apa_levA); frame 112 and thirteen saved words;
            /       ; x8 = S, x9 = S + 200, x22 = shadow (S + 196), x23 / x24 = the configuration table and its `not`
   at entry; x13 = 0 and x26f / x27f restored at the return. The four exits are my ZdParamsA10.dp_tail0A / dp_tailA,
          's ZdParamsA11.dp_slideA and my ZdParamsA12.dp_clearA, in their both forms. Heads and uses outside the proofs
   in whole paths. The comments below are the template's. *)
(* reloc14 aed9530e2d6c47babed0bf2b473a00a6 *)
(*              (ASan deflateParams, part 13,           ): the whole switch over the representation, U's
   ZdParamsU.dp_sw110 / dp_sw_srep / dp_same_sw on this image: [dp_swA] + 0x1e8 (ZdParamsA3.apa_levA's four exits:
   the level unchanged, ZdParamsA10.dp_tail0A; the row, dp_tailA; slide_hash, ZdParamsA11.dp_slideA; CLEAR_HASH,
   ZdParamsA12.dp_clearA) to the return, the state at DeflateParams.deflateParams_switch (ZdParamsModelU.dp_switch_eq). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateParams.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsModelU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** + 0x1e8 with the state represented: the switch, the strategy, the return *)
Lemma dp_swA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f : word)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 112 + 4096 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y)) ->
  (S + 5968 <= lo \/ sp <= S) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p) ->
  (pv + 112 <= lo \/ sp <= pv) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) i < 65536) ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y) i < 65536) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_matches Y <= 2 ->
  (forall (m' : mem) (y5 y6 y7 y11 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     (*                  , zlib 1.4: slide_hash and CLEAR_HASH also store s->slid, the cell (S + 5960, S + 5964) *)
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size Y); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size Y);
            (S + 5960, S + 5964); (S + 5928, S + 5932); (S + 152, S + 212); (lo, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateParams.deflateParams_switch Y nl st) S p gh ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1f (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) (Z_to_bv 64 0) y14 y15 y16
               y17 x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1f) fc None m'
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 (Z_to_bv 64 nl)
             (Z_to_bv 64 st) x13 x14 x15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
             (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x228)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x26f x27f x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31
    SA LO SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SLP SSTK HSTK PSTK VSTK WSTK BSTK ST SSK MI RT FR DCF NLR STR RH RP MTR K.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & LVR & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _).
  change ZdRepA.DS_SIZE_A with 5968 in S47, SAM.
  pose proof DZ as (_ & HBr & _ & _ & EHS & _).
  destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SZS & _). change ZdRepA.DS_SIZE_A with 5968 in SZS.
  assert (HS1 : 1 <= ds_hash_size Y)
    by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ZdReset2A1.drA_ms_rwA m S p Y gh SC MS ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS.
  assert (CMT : rw_cells psegs m (S + 5928) [C4 (Z_to_bv 64 (ds_matches Y))]).
  { apply A_ckitF.rw_of_cell4; [exact (ZdParamsA10.ds6a_matchesA m S p _ SC)
                              | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - S47; lia]. }
  pose proof (rng_sub RNG lo (sp - lo) (sp - 112) 112 RSTK ltac:(clear - LO; lia) ltac:(clear - LO; lia)) as RFR.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.dp_switch_eq in K.
  (* both (unit-d): the both apa_levA (+ 0x228): s0 = S, s1 = S + 200; s7 / s8 = the configuration table and its
     `not` are kept to every exit *)
  apply (ZdParamsA3.apa_levA RNG F fc S nl st (ds_level Y) (ds_matches Y) Q m _ _ _ _ _ _ _ _ _ _ _ _ _
           x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x10 x13 x14 x15 x16 x17 x19
           (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table))
           x25 x26 x27 x28 x29 x30 x31
           RIMG RS RSS S0 S8 S47 CMS CMT SZS ltac:(clear - LVR; lia) ltac:(clear - MTR; lia) NLR).
  - (* the level unchanged: + 0x4cc *)
    intros EL. rewrite (proj2 (Z.eqb_eq _ _) EL) in K.
    apply (ZdParamsA10.dp_tail0A RNG F fc za zf hdr m L HA pv z Y S p gh lo sp st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
             x1 x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (ds_level Y)) (Z_to_bv 64 nl) x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 196)))
             (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31
             SA ltac:(clear - LO; lia) SP16 SPH ltac:(clear - LO LOH; lia) RIMG RFR RS RSS SSTK ST MI FR STR).
    intros m' MU WM MI' ST' SA'.
    apply (K m' x5 x6 x7 (Z_to_bv 64 nl) x14 x15 x16 x17 x28 x29 x30 x31);
      [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (_ & _ & _ & _ & H5 & _). exact (conj H5 I).
  - (* the row: + 0x3f8 on both *)
    intros y10 y19 y25 NE HN. rewrite (proj2 (Z.eqb_neq _ _) NE) in K.
    replace ((ds_level Y =? 0) && negb (ds_matches Y =? 0)) with false in K
      by (destruct HN as [HN|HN]; [rewrite (proj2 (Z.eqb_neq _ _) HN); reflexivity
                                  | rewrite HN; cbn [Z.eqb negb]; destruct (ds_level Y =? 0); reflexivity]).
    apply (ZdParamsA10.dp_tailA RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
             x1 x3 x4 x5 x6 x7 y10 x13 x14 x15 x16 x17 y19 y25 x26 x27 x28 x29 x30 x31
             SA ltac:(clear - LO; lia) SP16 SPH ltac:(clear - LO LOH; lia) RIMG RFR RS RSS RCS SSTK ST MI FR DCF NLR STR).
    intros m' y11 y14 MU WM MI' ST' SA'.
    apply (K m' x5 x6 x7 y11 y14 x15 x16 x17 x28 x29 x30 x31); [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (_ & _ & _ & _ & H5 & _). exact (conj H5 I).
  - (* matches 1: slide_hash *)
    intros NE L0 M1. rewrite (proj2 (Z.eqb_neq _ _) NE) in K. rewrite L0, M1 in K.
    (* both (unit-d):        's both dp_slideA (          ): the frame's 16-byte callee window, y5 / y6 fresh *)
    apply (ZdParamsA11.dp_slideA RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
             x3 x4 x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31
             SA ltac:(clear - LO; lia) SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SLP SSTK HSTK PSTK VSTK WSTK BSTK
             ST MI RT FR DCF NLR STR RH RP).
    intros m' y5 y6 y11 y14 y15 y16 y17 MU WM MI' ST' SA'.
    apply (K m' y5 y6 x7 y11 y14 y15 y16 y17 x28 x29 x30 x31); [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & _).
    split; [exact H1|]. split; [exact H2|]. split; [clear - H6 LO; lia|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5 | exact I].
  - (* CLEAR_HASH *)
    intros NE L0 M0 M1. rewrite (proj2 (Z.eqb_neq _ _) NE) in K. rewrite L0 in K.
    rewrite (proj2 (Z.eqb_neq _ _) M0), (proj2 (Z.eqb_neq _ _) M1) in K.
    apply (ZdParamsA12.dp_clearA RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
             x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (ds_matches Y)) (Z_to_bv 64 1) x14 x15 x16 x17 x26 x27
             x28 x29 x30 x31
             SA LO SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SSTK HSTK PSTK VSTK WSTK BSTK ST SSK MI RT FR DCF NLR STR).
    intros m' y5 y6 y7 y11 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI' ST' SA'.
    apply (K m' y5 y6 y7 y11 y14 y15 y16 y17 y28 y29 y30 y31); [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & _).
    split; [clear - H1 HS1; lia|]. split; [clear - H1 HS1; lia|]. split; [clear - H6 LO; lia|].
    split; [exact H3|]. split; [exact H4|]. split; [exact H5 | exact I].
Qed.

End Walk.

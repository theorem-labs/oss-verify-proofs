(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA12.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA12.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: FIXED the 11-15 image-range hex literals (           ). Hand edits after the port (                       , then                       to            's A2 forms;     11-15 literals retarget_r5 leaves, to AU names): 4 x Z_to_bv 64 18446744073708690975; 4 x Z_to_bv 64       ; 1 x RNG                  . Symbol plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/ZdParamsA12.v (on             's word           relayed by
   team-lead: the class "half-moved pair", a numeral computed from a moved address is a hand's). BASE: the moved copy in
   trial tree tdl, md5                                   ONLY CHANGE: every 4 standing(s) of 18446744073708687359 (= 2^64 - 1 -       , the
   bitwise NOT of the PATCHED configuration_table        : the register of UBSan's `not a3,a2` row-pointer wrap check)
   -> 18446744073708690975 (= 2^64 - 1 -       , the NOT of         = AddrAU.d_configuration_table at 17b; the same
   registers already hold       ). Found by the tp3 build of ZdParamsA2 (l.209: the continuation's x24 read
   18446744073708687359, the machine's 18446744073708690975). *)
(* BOTH-image text Both/DUA/Zd/ZdParamsA12.v (unit-d (               ),           ;       's group G6, marker
                                                   ): the both port of DUA/Zd/ZdParamsA12.v. dp_clearA is RE-STATED
   ([                     ], ruled YES by                       ): entry + 0x344; frame 112 and thirteen saved words;
            /       ; x8 = S, x9 = S + 200, x23 / x24 = the configuration table and its `not`, x25 = shadow (S + 5928)
   at entry; x13 = 0 and x26f / x27f restored at the return. The proof composes the both ZdParamsA5.apa_clearA (+ 0x344,
   four fresh words a3 .. a6), the memset (ra = + 0x3cc), ZdParamsA5.apa_slid0A (+ 0x3cc -> + 0x3e4, no level /
   strategy, one fresh word) and my laid ZdParamsA10.dp_m0A (+ 0x3e4). Heads and uses outside the proofs in whole
   paths. The comments below are the template's. *)
(* reloc14 23f319a6f09e8205df1607232bbfcaa3 *)
(*              (ASan deflateParams, part 12,           ): the switch's CLEAR_HASH path over the representation, U's
   ZdParamsU.dp_sw_srep (matches <> 0, 1) on this image: [dp_clearA] + 0x2f4, head[hash_size - 1] = 0
   (ZdParamsA5.apa_clearA), __asan_memset(head, 0, 2 * (hash_size - 1)) (A_dkitF.amsR; its stack window's shadow
   dropped from the write set, as ZdReset2A2.dr_dropA), back at + 0x360, then ZdParamsA10.dp_m0A; the state after
   CLEAR_HASH by ZdParamsA8.srep_clearA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsKitA.   (*         dp_rowA, no U text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** the CLEAR_HASH path: + 0x2fc, the memset (ra = + 0x368), `s->slid = 0` (ZdParamsA5.apa_slid0A), then dp_m0A
    (+ 0x388) over clear_hash's state.                  , zlib 1.4 image: the offsets moved (1.3.1: + 0x2f4 / + 0x360)
    and CLEAR_HASH gained the slid store, so the write set holds (S + 5960, S + 5964) too *)
Lemma dp_clearA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f : word)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 112 + 4096 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y)) ->
  (S + 5968 <= lo \/ sp <= S) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p) ->
  (pv + 112 <= lo \/ sp <= pv) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y11 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size Y - 1), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size Y);
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
            (S + 5960, S + 5964); (S + 5928, S + 5932); (S + 152, S + 212)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strategy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsKitA.dp_rowA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_matches (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.clear_hash Y) 0) nl) st) S p gh ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1f (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) (Z_to_bv 64 0) y14 y15 y16
               y17 x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1f) fc None m'
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 (Z_to_bv 64 nl)
             (Z_to_bv 64 st) x13 x14 x15 x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
             (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5928)))
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x344)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x26f x27f x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31
    SA LO SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SSTK HSTK PSTK VSTK WSTK BSTK ST SSK MI RT FR DCF NLR STR K.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM & P16 & PIH & P47
                    & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & _ & _).
  change ZdRepA.DS_SIZE_A with 5968 in S47, SAM.
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & _ & _ & _ & LP & LH & _ & _).
  destruct WR as (WRS & _ & WRP & WRH & _ & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SZS & _ & SZP & SZH & _). change ZdRepA.DS_SIZE_A with 5968 in SZS.
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0. change ZdRepA.DS_SIZE_A with 5968 in AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & AW & AP' & AH & _).
  apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  apply Forall_cons_iff in AW as [AWP AW]. apply Forall_cons_iff in AW as [AWH AW].
  apply Forall_cons_iff in AW as [AWB _].
  apply Forall_cons_iff in AP' as [APH AP']. apply Forall_cons_iff in AP' as [APB _].
  apply Forall_cons_iff in AH as [AHB _].
  cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB, AWP, AWH, AWB, APH, APB, AHB.
  rewrite LH in H47, HAM, ASH, APH, AVH, AWH, AHB, HSTK, SLH, SZH, WRH.
  unfold Callee6a.AM_STK in SSK. unfold HIGHMEM_LO in LOH.
  assert (HS8 : 256 <= ds_hash_size Y <= 65536)
    by (rewrite EHS; split; [change 256 with (2 ^ 8) | change 65536 with (2 ^ 16)]; apply Z.pow_le_mono_r; lia).
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (MH : MemRel.mapped m (p_head p) (2 * ds_hash_size Y))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRH | right; exact HIH]).
  (* the cells CLEAR_HASH reads and its first store *)
  pose proof (DS6a.ds6a_head _ _ _ _ SC) as CHp. pose proof (DS6a.ds6a_ins_h _ _ _ _ SC) as CIH.
  pose proof (DS6a.ds6a_hash_size _ _ _ _ SC) as CHS.
  cbn [ds_ins_h ds_hash_size set_gzhead] in CIH, CHS.
  assert (CHD : rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 (p_head p)); C4 (Z_to_bv 64 (ds_ins_h Y));
                                            C4 (Z_to_bv 64 (ds_hash_size Y))]).
  { apply A_ckitF.rw_cons;
      [apply A_ckitF.rw_of_cell8; [exact CHp | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                 | clear - S0; lia | clear - S47; lia]|].
    cbn [csize]. apply A_ckitF.rw_cons.
    - eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact CIH | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - S47; lia]];
        clear; lia.
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact CHS | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - S47; lia]];
        clear; lia. }
  assert (CHL : rw_cells psegs m (p_head p + 2 * (ds_hash_size Y - 1))
                  [C2 (Z_to_bv 64 (arr_get (ds_head Y) (ds_hash_size Y - 1)))]).
  { unfold DS6a.ds6a_headA, MemRel.cells in HD. rewrite LH in HD.
    apply ZdLiftKitA.rw_of_cell2A;
      [exact (HD (ds_hash_size Y - 1) ltac:(clear - HS8; lia))
      | eapply A_ckitF.mapped_sub'; [exact MH | clear - HS8; lia | clear - HS8; lia]
      | clear - HIH HS8; lia | clear - H47 HS8; lia]. }
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLH ltac:(clear - HS8; lia)) as (_ & _ & RH0 & WH0).
  pose proof (ZdParamsA11.wsr_shadowA RNG _ _ WH0 ltac:(clear - HIH; lia) ltac:(clear - HS8; lia) ltac:(clear - H47; lia))
    as RHS.
  (* + 0x2f4: head[hash_size - 1] = 0, on to the memset *)
  apply (ZdParamsA5.apa_clearA RNG F fc S (p_head p) (ds_hash_size Y) nl st Q m (Z_to_bv 64 (ds_ins_h Y))
           (Z_to_bv 64 (arr_get (ds_head Y) (ds_hash_size Y - 1)))
           x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x10 x13 x14 x15 x16 x17
           (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 (shadow_of (S + 200)))
           (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table))
           (Z_to_bv 64 (shadow_of (S + 5928))) x26 x27 x28 x29 x30 x31
           RIMG RS RSS RH0 RHS S0 S8 SAM ltac:(clear - HIH; lia) ltac:(clear - H16; Z.div_mod_to_equations; lia) HAM
           ltac:(clear - ASH; lia) MI CHD CHL SZS SZH HS8).
  (* both (unit-d): the both apa_clearA hands four fresh words a3 .. a6 to the memset's entry *)
  intros m1 a3 a4 a5 a6 MU1 WM1 MI1 CL1.
  (* the memset's premises on m1 *)
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y)] x).
  { intros x Hx. cbn [outside]. clear - Hx HAM HS8. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  pose proof (ZdLiftKitA.slice_munchA RNG m m1 _ _ _ SLH MU1 WM1 BAND1) as SLH1.
  destruct (SLH1 (p_head p) (2 * (ds_hash_size Y - 1)) ltac:(clear; lia) ltac:(clear - HS8; lia) ltac:(clear - HS8; lia))
    as (SZD & AWD & RD & WSD).
  pose proof (A_dkitF.rt_cellsA_hiW _ m m1 RT MU1 WM1 ltac:(repeat constructor; cbn [fst]; clear - HIH HS8; lia)) as RT1.
  assert (SS1 : shz0 psegs m1 (sp - 112 - 4096) 4096)
    by exact (A_u32.shz0_munch psegs _ m m1 (sp - 112 - 4096) 4096 ltac:(clear - LO LOH; lia) ltac:(clear - LO SPH; lia)
                ltac:(clear; lia) BAND1 SSK MU1).
  pose proof (A_dkitF.stk_wmonoA m m1 lo (sp - 112) ST ltac:(clear - LOH; lia) WM1) as ST1.
  pose proof (ZdDeflRepA.mapped_of_stkA m1 lo (sp - 112) (sp - 112 - 4096) 4096 ST1 ltac:(clear - LO; lia) ltac:(clear; lia)
                ltac:(clear - LOH; lia)) as MW1.
  pose proof (wr_at_transport psegs m m1 _ _ WRH WM1) as WRH1.
  assert (MH1 : MemRel.mapped m1 (p_head p) (2 * ds_hash_size Y))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRH1 | right; exact HIH]).
  destruct (AsanMemset6a.am_rwc_of_mapped m1 (p_head p) (2 * (ds_hash_size Y - 1))
              ltac:(eapply A_ckitF.mapped_sub'; [exact MH1 | clear; lia | clear - HS8; lia])
              ltac:(clear - HIH; lia) ltac:(clear - HS8; lia) ltac:(clear - H47 HS8; lia)) as (jh & CHB1).
  (* __asan_memset(head, 0, 2 * (hash_size - 1)) *)
  (* both (unit-d): ra = + 0x3cc; s0 = S, s1 = S + 200, s7 / s8 the configuration table and its `not`,
     s9 = shadow (S + 5928), s10 / s11 = level / strategy *)
  apply (A_dkitF.amsR AsanCalleeR6a.asan_memset_run6aR_ok RNG Q m1 F fc
           (Z_to_bv 64 (AddrAU.f_deflateParams + 0x3cc)) (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7
           (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) a3 a4 a5 a6 x17
           (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200)))
           (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table))
           (Z_to_bv 64 (shadow_of (S + 5928))) (Z_to_bv 64 nl) (Z_to_bv 64 st)
           x28 x29 x30 x31 (sp - 112) (p_head p) 0 (2 * (ds_hash_size Y - 1)) jh
           eq_refl ltac:(clear - LO LOH SPH; lia) ltac:(clear - HIH; lia) ltac:(clear - H47 HS8; lia)
           ltac:(clear - HS8; lia) ltac:(clear; lia) CHB1 (fun _ => conj SZD AWD) RT1 MI1
           ltac:(unfold Callee6a.AM_STK, HIGHMEM_LO; clear - LO LOH; lia) ltac:(clear - SPH; lia) SS1
           ltac:(unfold Callee6a.AM_STK; exact MW1)
           ltac:(unfold Callee6a.AM_STK; clear - HSTK LO HS8; lia) RIMG
           (rng_sub RNG lo (sp - lo) (sp - 112 - Callee6a.AM_STK) Callee6a.AM_STK RSTK
              ltac:(unfold Callee6a.AM_STK; clear - LO; lia) ltac:(unfold Callee6a.AM_STK; clear - LO; lia))
           RD (fun _ => WSD)).
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 DC MU2 WM2 SS2 MI2.
  unfold Callee6a.AM_STK in MU2, SS2.
  rewrite (ret_pc_even (AddrAU.f_deflateParams + 0x3cc)) by (clear; lia).
  (* the write set without the memset's stack window's shadow *)
  assert (MU2' : munch [(p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112)] m1 m2).
  { apply (ZdLiftKitA.munch_drop_shA _ m1 m2 (sp - 112 - 4096) 4096);
      [exact MU2 | exact SS1 | exact SS2 | clear - LO LOH; lia | clear - LO SPH; lia | clear; lia]. }
  assert (MU : munch [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                      (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112)] m m2).
  { apply (munch_trans _ m m1 m2).
    - eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (H1 & _). exact (conj H1 I).
    - eapply munch_weaken; [| exact MU2']. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (_ & H2 & H3 & _). exact (conj H2 (conj H3 I)). }
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WM.
  (* head[] after the memset *)
  pose proof (rw_cells_transport psegs _ m1 m2 _ _ CL1 MU2' WM2
                ltac:(cbn [disjoint_from]; split; [cbn; clear; lia|];
                      split; [cbn; clear - HSTK LO HS8; lia | exact I])) as CL2.
  pose proof (ZdLiftKitA.cells_zeroA m2 (p_head p) (ds_hash_size Y - 1) ltac:(clear - HS8; lia)
                ltac:(clear - HIH; lia) ltac:(clear - H47 HS8; lia) DC) as CR2.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                     (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112)] x).
  { intros x Hx. cbn [outside]. clear - Hx HAM HS8 LO LOH. unfold amem_rng, SHB, HIGHMEM_LO in *.
    split; [lia|]. split; [lia|]. split; [lia | exact I]. }
  (* zlib 1.4, + 0x368: s->slid = 0 (the cell S + 5960, DSLayout's cell 59), level / strategy back in a1 / a2 *)
  assert (CSL : rw_cells psegs m (S + 5960) [C4 (Z_to_bv 64 (ds_slid Y))]).
  { apply A_ckitF.rw_of_cell4;
      [ exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 59 5960 4%nat _ SC eq_refl eq_refl)
      | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - S47; lia ]. }
  pose proof (rw_cells_transport psegs _ m m2 _ _ CSL MU WM
                ltac:(cbn [disjoint_from]; split; [cbn; clear - ASH HS8; lia|];
                      split; [cbn; clear - ASH HS8; lia | split; [cbn; clear - SSTK LO; lia | exact I]])) as CSL2.
  pose proof (A_u32.shz0_munch psegs _ m m2 S 5968 ltac:(clear - S0; lia) ltac:(clear - S47; lia) ltac:(clear; lia)
                BAND SZS MU) as SZS2.
  (* both (unit-d): the both apa_slid0A (+ 0x3cc -> + 0x3e4) takes no level / strategy (they stay in s10 / s11) and
     hands one fresh word y11 *)
  apply (ZdParamsA5.apa_slid0A RNG F fc S Q m2 (Z_to_bv 64 (ds_slid Y))
           (Z_to_bv 64 (AddrAU.f_deflateParams + 0x3cc)) (Z_to_bv 64 (sp - 112)) x3 x4 t0' t1' t2' (Z_to_bv 64 (S + 200))
           (Z_to_bv 64 (p_head p)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (S + 196))
           (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table)
           (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) (Z_to_bv 64 (shadow_of (S + 5928))) (Z_to_bv 64 nl) (Z_to_bv 64 st)
           t3' t4' t5' t6'
           RIMG RS RSS S0 S8 SAM MI2 CSL2 SZS2).
  intros m3 y11 MU3 WM3 MI3 CS3.
  assert (MUA : munch [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                       (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                       (S + 5960, S + 5964)] m m3).
  { apply (munch_trans _ m m2 m3).
    - eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (H1 & H2 & H3 & _). exact (conj H1 (conj H2 (conj H3 I))).
    - eapply munch_weaken; [| exact MU3]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (_ & _ & _ & H4 & _). exact (conj H4 I). }
  pose proof (wmono_trans psegs m m2 m3 WM WM3) as WMA.
  (* head[] after CLEAR_HASH *)
  pose proof (rw_cells_transport psegs _ m2 m3 _ _ CL2 MU3 WM3
                ltac:(cbn [disjoint_from]; split; [cbn; clear - ASH HS8; lia | exact I])) as CL3.
  apply ZdLiftKitA.cell_of_rw2A in CL3.
  assert (CR3 : MemRel.cells Segs6a.s6a_segs m3 (p_head p) 2 2 (ds_hash_size Y - 1) (fun _ => 0)).
  { eapply ZdLiftKitA.cells_munchA;
      [ exact CR2 | exact MU3 | cbn [disjoint_from]; split; [clear - ASH HS8; lia | exact I]
      | clear; lia | clear - HIH; lia | clear - H47 HS8; lia ]. }
  (* the state after CLEAR_HASH *)
  assert (DV : disjoint_from [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                              (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                              (S + 5960, S + 5964)] pv 112).
  { cbn [disjoint_from]. split; [clear - AVH HS8; lia|]. split; [clear - AVH HS8; lia|].
    split; [clear - VSTK LO; lia|]. split; [clear - AVS; lia | exact I]. }
  assert (DS : disjoint_from [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                              (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                              (S + 5960, S + 5964)] S 5960).
  { cbn [disjoint_from]. split; [clear - ASH HS8; lia|]. split; [clear - ASH HS8; lia|].
    split; [clear - SSTK LO; lia|]. split; [clear; lia | exact I]. }
  assert (DS2 : disjoint_from [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                               (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                               (S + 5960, S + 5964)] (S + 5964) 4).
  { cbn [disjoint_from]. split; [clear - ASH HS8; lia|]. split; [clear - ASH HS8; lia|].
    split; [clear - SSTK LO; lia|]. split; [clear; lia | exact I]. }
  assert (DW : disjoint_from [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                              (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                              (S + 5960, S + 5964)]
                 (p_window p) (arr_len (ds_window Y))).
  { cbn [disjoint_from]. split; [clear - AWH HS8; lia|]. split; [clear - AWH HS8; lia|].
    split; [clear - WSTK LO; lia|]. split; [clear - ASW; lia | exact I]. }
  assert (DP : disjoint_from [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                              (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                              (S + 5960, S + 5964)]
                 (p_prev p) (2 * arr_len (ds_prev Y))).
  { cbn [disjoint_from]. split; [clear - APH HS8; lia|]. split; [clear - APH HS8; lia|].
    split; [clear - PSTK LO; lia|]. split; [clear - ASP; lia | exact I]. }
  assert (DB : disjoint_from [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                              (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                              (S + 5960, S + 5964)]
                 (p_pending_buf p) (arr_len (ds_pending_buf Y))).
  { cbn [disjoint_from]. split; [clear - AHB HS8; lia|]. split; [clear - AHB HS8; lia|].
    split; [clear - BSTK LO; lia|]. split; [clear - ASB; lia | exact I]. }
  assert (BAND4 : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(p_head p + 2 * (ds_hash_size Y - 1), p_head p + 2 * ds_hash_size Y);
                     (p_head p, p_head p + 2 * (ds_hash_size Y - 1)); (sp - 112 - 4096, sp - 112);
                     (S + 5960, S + 5964)] x).
  { intros x Hx. cbn [outside]. clear - Hx HAM SAM HS8 LO LOH. unfold amem_rng, SHB, HIGHMEM_LO in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia | exact I]. }
  pose proof (ZdParamsA8.srep_clearA za zf hdr m m3 L HA pv z Y S p gh _ SA MUA WMA DV DS DS2 DW DP DB BAND4 CL3 CR3
                CS3) as SA3.
  pose proof (A_dkitF.stk_wmonoA m1 m2 lo (sp - 112) ST1 ltac:(clear - LOH; lia) WM2) as ST2.
  pose proof (A_dkitF.stk_wmonoA m2 m3 lo (sp - 112) ST2 ltac:(clear - LOH; lia) WM3) as ST3.
  unfold ZdParamsA1.apaA_frame in FR.
  pose proof (rw_cells_transport psegs _ m m3 _ _ FR MUA WMA
                ltac:(cbn [disjoint_from]; split; [cbn; clear - HSTK LO HS8; lia|];
                      split; [cbn; clear - HSTK LO HS8; lia|];
                      split; [cbn; clear; lia | split; [cbn; clear - SSTK LO; lia | exact I]])) as FR3.
  pose proof (ZdParamsA10.dcfg_munchA m m3 _ DCF MUA
                ltac:(intros x Hx; cbn [outside]; clear - Hx HIH SIH HS8 LO LOH;
                      split; [lia|]; split; [lia|]; split; [lia | split; [lia | exact I]]) BAND4) as DCF3.
  (* + 0x388 on clear_hash's state *)
  (* both (unit-d): + 0x3e4 (my both dp_m0A) on clear_hash's state; x10 = S + 5960, x11 = y11, x12 = a2' are open
     there, level / strategy stay in s10 / s11 *)
  apply (ZdParamsA10.dp_m0A RNG F fc za zf hdr m3 L HA pv z (clear_hash Y) S p gh lo sp nl st j Q
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
           (Z_to_bv 64 (AddrAU.f_deflateParams + 0x3cc)) x3 x4 t0' t1' t2' (Z_to_bv 64 (S + 5960))
           y11 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           SA3 ltac:(clear - LO; lia) SP16 SPH ltac:(unfold HIGHMEM_LO; clear - LO LOH; lia) RIMG
           (rng_sub RNG lo (sp - lo) (sp - 112) 112 RSTK ltac:(clear - LO; lia) ltac:(clear - LO; lia))
           RS RSS RCS SSTK ST3 MI3 FR3 DCF3 NLR STR).
  intros m4 y11' y14 MU4 WM4 MI4 ST4 SA4.
  apply (K m4 t0' t1' t2' y11' y14 a5' a6' a7' t3' t4' t5' t6');
    [| exact (wmono_trans psegs m m3 m4 WMA WM4) | exact MI4 | exact ST4 | exact SA4].
  apply (munch_trans _ m m3 m4).
  - eapply munch_weaken; [| exact MUA]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & H3 & H4 & _). exact (conj H1 (conj H2 (conj H3 (conj H4 I)))).
  - eapply munch_weaken; [| exact MU4]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (_ & _ & _ & _ & H5 & H6 & _). exact (conj H5 (conj H6 I)).
Qed.

End Walk.

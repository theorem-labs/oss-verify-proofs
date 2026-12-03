(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA11.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA11.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: FIXED the 11-15 image-range hex literals (           ). Hand edits after the port (                       , then                       to            's A2 forms;     11-15 literals retarget_r5 leaves, to AU names): 2 x Z_to_bv 64 18446744073708690975; 2 x Z_to_bv 64       ; 1 x RNG                  . Symbol plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/ZdParamsA11.v (on             's word           relayed by
   team-lead: the class "half-moved pair", a numeral computed from a moved address is a hand's). BASE: the moved copy in
   trial tree tdl, md5                                   ONLY CHANGE: every 2 standing(s) of 18446744073708687359 (= 2^64 - 1 -       , the
   bitwise NOT of the PATCHED configuration_table        : the register of UBSan's `not a3,a2` row-pointer wrap check)
   -> 18446744073708690975 (= 2^64 - 1 -       , the NOT of         = AddrAU.d_configuration_table at 17b; the same
   registers already hold       ). Found by the tp3 build of ZdParamsA2 (l.209: the continuation's x24 read
   18446744073708687359, the machine's 18446744073708690975). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/ZdParamsA11.v (template md5         ) on the both
   deflateParams (       ; both listing l.99234-     : `li a3,1 ; bne a0,a3 ; mv s10,a1 ; mv s11,a2 ; mv a0,s0 ;
   jal slide_hash ; j + 0x3e4`), over my laid Both ZdParamsA7.slide_hashA and unit-d's Both ZdParamsA8.srep_slideA /
   ZdParamsA10.dp_m0A. ONE HEAD IS RE-STATED, [dp_slideA]:
   - the frame is ZdParamsA1.apaA_frame's 112 bytes with thirteen saves (ASan 96, eleven), x26f / x27f among them;
   - the image footprint is          (ASan         ) and the image shadow        bytes (ASan       );
   - the call returns to + 0x278 (ASan + 0x23c); after it ONE jump to + 0x3e4 (ASan: `mv a1,s9 ; mv a2,s8 ; j`);
   - the both registers at the call: S in s0 = x8 and S + 200 in s1 = x9 (ASan: swapped); s7 =        (the
     configuration table) and s8 = its `not`; s9 = shadow (S + 5928) (ASan s7); level / strategy in s10 / s11 (ASan:
     s9 / s8);
   - the continuation takes t0 / t1 (y5 / y6): the both slide_hash uses them (my laid ZdParamsA7.slide_postA);
     a3 = 0 at the return (unit-d's dp_m0A).
   [wsr_shadowA] is kept as written. *)
(* reloc14 32015f1a5b7ac169c78d64827cb7c006 *)
(*              (ASan deflateParams, part 11,           ): the switch's slide_hash path over the representation, U's
   ZdParamsU.dp_sw_srep (matches 1) on this image: [dp_slideA] the call of slide_hash (ZdParamsA7.slide_hashA, back at
   + 0x23c), `j + 0x360`, then ZdParamsA10.dp_m0A; the state after slide_hash by ZdParamsA8.srep_slideA.
   [wsr_shadowA]: a 64-aligned shadow window holds the slice's own shadow bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA10.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsKitA.   (*         dp_rowA, no U text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the slice's own shadow bytes inside its 64-aligned shadow window *)
Lemma wsr_shadowA : forall RNG P n, CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n W P0 N0 PH. unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in W.
  apply (rng_sub RNG _ _ _ _ W); unfold shadow_of, nshz, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8.
  all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8.
  - clear W. Z.div_mod_to_equations. lia.
  - rewrite Z2Nat.id by (clear W; Z.div_mod_to_equations; lia). clear W. Z.div_mod_to_equations. lia.
Qed.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section Walk.
Context {rc : runConstT}.

(** BOTH: the slide_hash path: the call (ra = + 0x278), `j + 0x3e4`, then dp_m0A over slide_hash's state. The call
    block keeps level in s10 and strategy in s11 (both l.99236-     ); slide_hash writes the slid cell (S + 5960,
    S + 5964) and uses t0 / t1 *)
Lemma dp_slideA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f : word)
    (x3 x4 x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 112 + 16 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y)) ->
  (S + 5968 <= lo \/ sp <= S) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p) ->
  (pv + 112 <= lo \/ sp <= pv) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf Y) <= lo \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) i < 65536) ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev Y) i < 65536) ->
  (forall (m' : mem) (y5 y6 y11 y14 y15 y16 y17 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size Y); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size Y); (sp - 112 - 16, sp - 112);
            (S + 5960, S + 5964); (S + 5928, S + 5932); (S + 152, S + 212)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strategy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsKitA.dp_rowA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_matches (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.slide_hash Y) 0) nl) st) S p gh ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1f (Z_to_bv 64 sp) x3 x4 y5 y6 x7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) (Z_to_bv 64 0) y14 y15 y16 y17
               x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1f) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x278)) (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7
             (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) (Z_to_bv 64 nl) (Z_to_bv 64 st) (Z_to_bv 64 1) x14
             x15 x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table)
             (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5928)))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_slide_hash) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x26f x27f x3 x4 x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31
    SA LO SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SLP SSTK HSTK PSTK VSTK WSTK BSTK ST MI RT FR DCF NLR STR RH RP K.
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
  rewrite LP in P47, PAM, ASP, APH, AVP, AWP, APB, PSTK, SLP, SZP, WRP.
  assert (WS9 : 512 <= ds_w_size Y <= 32768)
    by (rewrite EWS; split; [change 512 with (2 ^ 9) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size Y <= 65536)
    by (rewrite EHS; split; [change 256 with (2 ^ 8) | change 65536 with (2 ^ 16)]; apply Z.pow_le_mono_r; lia).
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  (* the struct's cells slide_hash reads *)
  pose proof (DS6a.ds6a_w_size _ _ _ _ SC) as CW. pose proof (DS6a.ds6a_hash_size _ _ _ _ SC) as CH.
  pose proof (DS6a.ds6a_head _ _ _ _ SC) as CHD. pose proof (DS6a.ds6a_prev _ _ _ _ SC) as CPV.
  cbn [ds_w_size ds_hash_size set_gzhead] in CW, CH.
  assert (CWS : ro_cells psegs m (S + 80) [C4 (Z_to_bv 64 (ds_w_size Y))])
    by exact (proj1 (A_ckitF.rw_of_cell4 m _ _ CW ltac:(eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia])
                       ltac:(clear - S0; lia) ltac:(clear - S47; lia))).
  assert (CHS : ro_cells psegs m (S + 132) [C4 (Z_to_bv 64 (ds_hash_size Y))])
    by exact (proj1 (A_ckitF.rw_of_cell4 m _ _ CH ltac:(eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia])
                       ltac:(clear - S0; lia) ltac:(clear - S47; lia))).
  assert (CPH : ro_cells psegs m (S + 112) [C8 (Z_to_bv 64 (p_prev p)); C8 (Z_to_bv 64 (p_head p))]).
  { apply proj1 with (B := Mem.wr_at psegs m (S + 112) (Z.of_nat (cells_size [C8 (Z_to_bv 64 (p_prev p));
                                                                              C8 (Z_to_bv 64 (p_head p))]))).
    apply A_ckitF.rw_cons;
      [apply A_ckitF.rw_of_cell8; [exact CPV | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                 | clear - S0; lia | clear - S47; lia]|].
    cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell8;
      [exact CHD | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - S47; lia]];
      clear; lia. }
  (* the arrays' cells, slices and footprint *)
  assert (HC : MemRel.cells psegs m (p_head p) 2 2 (ds_hash_size Y) (arr_get (ds_head Y))).
  { unfold DS6a.ds6a_headA in HD. rewrite LH in HD. exact HD. }
  assert (PC : MemRel.cells psegs m (p_prev p) 2 2 (ds_w_size Y) (arr_get (ds_prev Y))).
  { unfold DS6a.ds6a_prevA in PA. rewrite LP in PA. exact PA. }
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLH ltac:(clear - HS8; lia)) as (_ & _ & RH0 & WH0).
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLP ltac:(clear - WS9; lia)) as (_ & _ & RP0 & WP0).
  pose proof (wsr_shadowA RNG _ _ WH0 ltac:(clear - HIH; lia) ltac:(clear - HS8; lia) ltac:(clear - H47; lia)) as RHS.
  pose proof (wsr_shadowA RNG _ _ WP0 ltac:(clear - PIH; lia) ltac:(clear - WS9; lia) ltac:(clear - P47; lia)) as RPS.
  (* both: slide_hash's 16-byte frame lies below the 112-byte frame *)
  pose proof (rng_sub RNG lo (sp - lo) (sp - 112 - 16) 16 RSTK ltac:(clear - LO; lia) ltac:(clear - LO; lia)) as RFR.
  (* zlib 1.4: the slid cell slide_hash writes (DSLayout's cell 59) *)
  assert (CSL : rw_cells psegs m (S + 5960) [C4 (Z_to_bv 64 (ds_slid Y))]).
  { apply A_ckitF.rw_of_cell4;
      [ exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 59 5960 4%nat _ SC eq_refl eq_refl)
      | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - S47; lia ]. }
  (* slide_hash (both: s0 = S, s1 = S + 200, s7 / s8 the configuration table and its `not`, s9 = shadow (S + 5928),
     s10 / s11 = level / strategy) *)
  eapply evtF_cut.
  { apply (ZdParamsA7.slide_hashA RNG m F fc (Z_to_bv 64 (AddrAU.f_deflateParams + 0x278)) x3 x4 x5 x6 x7
             (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) (Z_to_bv 64 nl) (Z_to_bv 64 st) (Z_to_bv 64 1) x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200)))
             (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table))
             (Z_to_bv 64 (shadow_of (S + 5928))) (Z_to_bv 64 nl) (Z_to_bv 64 st)
             x28 x29 x30 x31 lo (sp - 112) S (ds_w_size Y) (ds_hash_size Y) (p_head p) (p_prev p)
             (arr_get (ds_head Y)) (arr_get (ds_prev Y)) (Z_to_bv 64 (ds_slid Y))
             RIMG RFR RS RSS RH0 RHS RP0 RPS
             ltac:(clear - LO; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia) LOH ltac:(clear - SPH; lia)
             ST MI RT ltac:(clear - SSTK; lia) S0 S8 SAM CWS ltac:(clear - WS9; lia) CPH CHS HS8
             ltac:(clear - HIH; lia) ltac:(clear - H16; Z.div_mod_to_equations; lia) HAM
             ltac:(clear - PIH; lia) ltac:(clear - P16; Z.div_mod_to_equations; lia) PAM
             ltac:(clear - APH; lia) ltac:(clear - ASH; lia) ltac:(clear - ASP; lia)
             ltac:(clear - HSTK; lia) ltac:(clear - PSTK; lia) SZS SZH SZP
             HC ltac:(intros i Hi; apply RH; rewrite LH; exact Hi) WRH
             PC ltac:(intros i Hi; apply RP; rewrite LP; exact Hi) WRP CSL). }
  intros ms1 (c0 & c1 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & m1 & E1 & MU1 & WM1 & MI1 & ST1 & HC1 & PC1 & CS1).
  subst ms1.
  rewrite (ret_pc_even (AddrAU.f_deflateParams + 0x278)) by (clear; lia).
  (* both: j + 0x3e4 *)
  zstep.
  (* the state after slide_hash *)
  assert (DV : disjoint_from [(p_head p, p_head p + 2 * ds_hash_size Y); (p_prev p, p_prev p + 2 * ds_w_size Y);
                              (sp - 112 - 16, sp - 112); (S + 5960, S + 5964)] pv 112).
  { cbn [disjoint_from]. split; [clear - AVH; lia|]. split; [clear - AVP; lia|].
    split; [clear - VSTK LO; lia|]. split; [clear - AVS; lia | exact I]. }
  assert (DS : disjoint_from [(p_head p, p_head p + 2 * ds_hash_size Y); (p_prev p, p_prev p + 2 * ds_w_size Y);
                              (sp - 112 - 16, sp - 112); (S + 5960, S + 5964)] S 5960).
  { cbn [disjoint_from]. split; [clear - ASH; lia|]. split; [clear - ASP; lia|].
    split; [clear - SSTK LO; lia|]. split; [clear; lia | exact I]. }
  assert (DS2 : disjoint_from [(p_head p, p_head p + 2 * ds_hash_size Y); (p_prev p, p_prev p + 2 * ds_w_size Y);
                               (sp - 112 - 16, sp - 112); (S + 5960, S + 5964)] (S + 5964) 4).
  { cbn [disjoint_from]. split; [clear - ASH; lia|]. split; [clear - ASP; lia|].
    split; [clear - SSTK LO; lia|]. split; [clear; lia | exact I]. }
  assert (DW : disjoint_from [(p_head p, p_head p + 2 * ds_hash_size Y); (p_prev p, p_prev p + 2 * ds_w_size Y);
                              (sp - 112 - 16, sp - 112); (S + 5960, S + 5964)] (p_window p) (arr_len (ds_window Y))).
  { cbn [disjoint_from]. split; [clear - AWH; lia|]. split; [clear - AWP; lia|].
    split; [clear - WSTK LO; lia|]. split; [clear - ASW; lia | exact I]. }
  assert (DB : disjoint_from [(p_head p, p_head p + 2 * ds_hash_size Y); (p_prev p, p_prev p + 2 * ds_w_size Y);
                              (sp - 112 - 16, sp - 112); (S + 5960, S + 5964)]
                             (p_pending_buf p) (arr_len (ds_pending_buf Y))).
  { cbn [disjoint_from]. split; [clear - AHB; lia|]. split; [clear - APB; lia|].
    split; [clear - BSTK LO; lia|]. split; [clear - ASB; lia | exact I]. }
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(p_head p, p_head p + 2 * ds_hash_size Y); (p_prev p, p_prev p + 2 * ds_w_size Y);
                     (sp - 112 - 16, sp - 112); (S + 5960, S + 5964)] x).
  { intros x Hx. cbn [outside]. clear - Hx HAM PAM SAM LO LOH. unfold amem_rng, SHB, HIGHMEM_LO in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia | exact I]. }
  pose proof (ZdParamsA8.srep_slideA za zf hdr m m1 L HA pv z Y S p gh _ SA MU1 WM1 DV DS DS2 DW DB BAND RH RP HC1 PC1
                CS1) as SA1.
  unfold ZdParamsA1.apaA_frame in FR.
  pose proof (rw_cells_transport psegs _ m m1 _ _ FR MU1 WM1
                ltac:(cbn [disjoint_from]; split; [cbn; clear - HSTK LO; lia|];
                      split; [cbn; clear - PSTK LO; lia|];
                      split; [cbn; clear; lia | split; [cbn; clear - SSTK LO; lia | exact I]])) as FR1.
  pose proof (ZdParamsA10.dcfg_munchA m m1 _ DCF MU1
                ltac:(intros x Hx; cbn [outside]; clear - Hx HIH PIH SIH LO LOH; unfold HIGHMEM_LO in LOH;
                      split; [lia|]; split; [lia|]; split; [lia | split; [lia | exact I]]) BAND) as DCF1.
  (* + 0x3e4 on slide_hash's state *)
  apply (ZdParamsA10.dp_m0A RNG F fc za zf hdr m1 L HA pv z (slide_hash Y) S p gh lo sp nl st j Q
           x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f
           (Z_to_bv 64 (AddrAU.f_deflateParams + 0x278)) x3 x4 c0 c1 x7 b0 b1 b2 b3 b4 b5 b6 b7 x28 x29 x30 x31
           SA1 ltac:(clear - LO; lia) SP16 SPH ltac:(clear - LO LOH; lia) RIMG
           (rng_sub RNG lo (sp - lo) (sp - 112) 112 RSTK ltac:(clear - LO; lia) ltac:(clear - LO; lia))
           RS RSS RCS SSTK ST1 MI1 FR1 DCF1 NLR STR).
  intros m2 y11 y14 MU2 WM2 MI2 ST2 SA2.
  apply (K m2 c0 c1 y11 y14 b5 b6 b7); [| exact (wmono_trans psegs m m1 m2 WM1 WM2) | exact MI2 | exact ST2 | exact SA2].
  apply (munch_trans _ m m1 m2).
  - eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & H3 & H4 & _). exact (conj H1 (conj H2 (conj H3 (conj H4 I)))).
  - eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (_ & _ & _ & _ & H5 & H6 & _). exact (conj H5 (conj H6 I)).
Qed.

End Walk.

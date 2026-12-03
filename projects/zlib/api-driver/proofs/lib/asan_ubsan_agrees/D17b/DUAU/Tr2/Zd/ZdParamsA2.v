(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA2.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA2.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams is EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build. port_r4: DROPPED REQUIRE
   Sp.A_tr_IA (GONE on AU). Taken back from my helper             (hand-back          ) at its edited draft md5
                                     Hand edits after the port:            's                 over my port:
   A_tr_IA.ro_CB_relroA -> ZdReset2A1.RelroR15.ro_CB_relroA (+ Require ZdReset2A1); 5 x A_drStmt.cfg_tab_bytesA (17b pointers)
   -> ZdReset2A1.cfg_tab_bytesAU; the     11-15 literals by AddrAU names (configuration_table x5, its NOT x2 as
   (18446744073709551615 - AddrAU.d_configuration_table), cfg_shc8's table shadow as ((AddrAU.d_configuration_table + 8) / 8 +
   2147450880), the image shadow footprint as rng RNG (ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8));
       record sent to                        Symbol plus offset only.
          (proof only, cfg_funcA_ro): ro_CB_relroA's two bound goals unfold ABase.ARELRO_LO / ARELRO_HI before lia, and the
   ten-level byte split is one sentence per level (         's ZdReset2A1.cfg_rowA form,     ). *)
(*                        (helper of             , claim                      ): AU edits on             's Both-route port: A_tr_IA (GONE on AU) ->          's ZdReset2A1.RelroR15.ro_CB_relroA; the configuration table read against ZdReset2A1.cfg_tab_bytesAU (the placed A_drStmt.cfg_tab_bytesA holds the 17b pointers); VALUE CORRECTION (11-15 image -> AU image,    ): the decimal configuration_table address, its NOT, its shadow (+ 8) and the image's shadow range in apa_cmpA's premise, written by AddrAU names. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/ZdParamsA2.v (on             's word           relayed by
   team-lead: the class "half-moved pair", a numeral computed from a moved address is a hand's). BASE: the moved copy in
   trial tree tdl, md5                                   ONLY CHANGE: every 2 standing(s) of 18446744073708687359 (= 2^64 - 1 -       , the
   bitwise NOT of the PATCHED configuration_table        : the register of UBSan's `not a3,a2` row-pointer wrap check)
   -> 18446744073708690975 (= 2^64 - 1 -       , the NOT of         = AddrAU.d_configuration_table at 17b; the same
   registers already hold       ). Found by the tp3 build of ZdParamsA2 (l.209: the continuation's x24 read
   18446744073708687359, the machine's 18446744073708690975). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/ZdParamsA2.v (template md5         ), after b5's both
   ZdParamsA1 / ZdParamsA1W (2ecbb018: the head ends at + 0x164 with a0 = pv, a1 = the level, a2 = strategy, a4 =
   pv + 56, s4 = SHB). Both listing of deflateParams l.99171-      (FNDIFF r1: 253 of 414 equal). THE BOTH CODE READS
   IN ANOTHER ORDER: at + 0x164 it loads the state into s0 (null and alignment checks), reads s->level through s2 / s6
   (UBSan: s->level < 10, else unimp), takes configuration_table into s7 and its `not` into s8 (UBSan: the row's
   pointer does not wrap), loads configuration_table[s->level].func into a4, and only then reads s->strategy (s1 = S +
   200, s5 its shadow) and compares it (`bne -> + 0x208`); then configuration_table[level].func (`beq -> + 0x228`).
   So THREE HEADS ARE RE-STATED (whole paths):
   - [cfg_shc8]: the both table at         (shadow           ): row l's function pointer's shadow is            + 2 l;
   - [apa_cmpA]: starts at + 0x164 (ASan + 0x144); its two ends are + 0x228 (ASan + 0x1e8) and + 0x208 (ASan + 0x1c8),
     each with s0 = S, s1 = S + 200, s2 = S + 196, s5 / s6 their shadows, s7 = configuration_table, s8 = its `not`,
     a3 / a4 / a5 the walk's (ASan: s0 = S + 200, s1 = S, s6 = (S + 196) >> 3, a0 / a4 / a5 the walk's);
   - [apa_lfA]: starts at + 0x208 with s0 = S (ASan: + 0x1c8, s1 = S); last_flush is read into a3 (ASan: a0): -2 goes
     on to + 0x228, anything else to + 0x290 (ASan: + 0x1e8 / + 0x25c) with a3 = last_flush and a4 = -2.
   No premise is added or dropped (the level bound is the template's `0 <= lv0 <= 9`); the image's footprint is the
   both one (        , ZdParamsA1.apaA_fp's; its shadow        bytes). The lemmas keep the template's names. *)
(* reloc14 37ab991a136316e5db3e8903ee081a6d *)
(*              (ASan deflateParams, the raw walks, part 2,           ): from + 0x144 to the flush decision, ZdPrimeA1's
   recipe over ZdParamsA1's frame: [apa_lfA] + 0x1c8, last_flush == -2 (no flush, on to + 0x1e8) or not (the flush,
   + 0x254); [apa_cmpA] + 0x144, strategy == s->strategy and configuration_table[s->level].func ==
   configuration_table[level].func (on to + 0x1e8), else + 0x1c8. The function pointers are read through the unwritten
   RELRO page ([cfg_funcA_ro], ZdReset2A1.cfg_rowA's recipe). U: DU/Zd/ZdParamsRawU.dp_args. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A1.   (*            RelroR15.ro_CB_relroA (A_tr_IA is GONE on AU), cfg_tab_bytesAU (the AU table bytes) *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** configuration_table[l].func through the unwritten RELRO page *)
Definition cfg_fcellA (l : Z) : list cell := [C8 (Z_to_bv 64 (DeflPremA.cfg_funcA l))].

Lemma cfg_funcA_ro : forall (m : mem) l, DeflPremA.relro_noneA m -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrAU.d_configuration_table + (16 * l + 8)) (cfg_fcellA l).
Proof.
  intros m l HR Hl.
  assert (RT : ro_cells psegs m AddrAU.d_configuration_table [CB 160 ZdReset2A1.cfg_tab_bytesAU]).
  { apply (ZdReset2A1.RelroR15.ro_CB_relroA m); [| vm_compute; reflexivity | unfold ABase.ARELRO_LO; lia | unfold ABase.ARELRO_HI; lia].
    intros i Hi. apply HR. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *. lia. }
  destruct RT as (_ & B). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  assert (SPL : ZdReset2A1.cfg_tab_bytesAU = firstn (Z.to_nat (16 * l + 8)) ZdReset2A1.cfg_tab_bytesAU
                                          ++ cells_bytes (cfg_fcellA l)
                                          ++ skipn (Z.to_nat (16 * l + 8) + 8) ZdReset2A1.cfg_tab_bytesAU).
  { assert (HIN : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
    (*              (proof only,          's ZdReset2A1.cfg_rowA      form): the ten levels one sentence each *)
    destruct HIN as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]). }
  rewrite SPL in B. apply Mem.bytes_at_app in B as [_ B]. apply Mem.bytes_at_app in B as [B _].
  rewrite firstn_length_le in B by (unfold ZdReset2A1.cfg_tab_bytesAU; cbn [length]; lia).
  rewrite Z2Nat.id in B by lia.
  split; [cbn; tauto | exact B].
Qed.

Lemma cfg_funcA_range : forall l, 0 < DeflPremA.cfg_funcA l < 2 ^ 31.
Proof. intros l. unfold DeflPremA.cfg_funcA. destruct (l =? 0); [| destruct (l <=? 3)]; vm_compute; split; reflexivity. Qed.

Lemma eqb_lit_eqA : forall x, bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 x) = true.
Proof. intros x. unfold bv_eqb. apply Z.eqb_refl. Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
(*              (proof only): cfg_shc8's table shadow base as one numeral, as the 11-15 text's literal stood, so zstep's
   load-address match against shz_rd's read is numeral + linear term again (computed here, never written) *)
Local Ltac cfg_lit :=
  let w := eval vm_compute in ((AddrAU.d_configuration_table + 8) / 8 + 2147450880) in
  change ((AddrAU.d_configuration_table + 8) / 8 + 2147450880) with w.

Section Walk.
Context {rc : runConstT}.

(** BOTH image, + 0x208: last_flush; -2 goes on to + 0x228 (no flush), anything else to + 0x290 (the flush). The state
    is in s0 (ASan: + 0x1c8, s1; last_flush read into a0, the ends + 0x1e8 / + 0x25c) *)
Lemma apa_lfA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp S lf : Z) (Q : machine_state -> Prop)
    (m : mem) (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 76) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 lf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> -2 ^ 31 <= lf < 2 ^ 31 ->
  (forall y14 : word, lf = -2 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 (Z_to_bv 64 (-2)) y14 x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x228)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  (lf <> -2 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 (Z_to_bv 64 lf) (Z_to_bv 64 (-2)) x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x290)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880)
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x208)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp S lf Q m x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 RIMG RS RSS S0 S8 S47 CLF SZS LFR KS KF.
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* + 0x208: add a3,s0,76 ; srl a4,a3,3 ; add a4,a4,s4 ; lb shadow(S + 76) ; bnez ; lw a3 = last_flush ; li a4,-2 ;
     bne a3,a4 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. sx0.
  zstep. if_false. zstep. rewrite (sx32_small lf) by lia. zstep. zstep.
  destruct (Z.eq_dec lf (-2)) as [EL|EL].
  - subst lf. rewrite eqb_lit_eqA. cbn [negb]. apply KS. reflexivity.
  - rewrite (ZdParamsA1.eqb_lit_neqA lf (-2)) by lia. cbn [negb]. apply KF. exact EL.
Qed.

(** the function pointer's shadow byte: row l, offset 8 (the second granule of the row). BOTH image: the table at
           , its shadow at            (ASan:        ,           ) *)
Lemma cfg_shc8 : forall cb l, cb = AddrAU.d_configuration_table + 16 * l -> 0 <= l <= 9 -> (cb + 8) ≫ 3 + 2147450880 = ((AddrAU.d_configuration_table + 8) / 8 + 2147450880) + 2 * l.
Proof.
  intros cb l -> Hl. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** BOTH image, + 0x164: the state (null and alignment checks), s->level (UBSan: below 10) and
    configuration_table[s->level].func, then strategy == s->strategy and the two levels' functions equal go on to
    + 0x228, else + 0x208 (ASan: + 0x144, strategy first; the ends + 0x1e8 / + 0x1c8) *)
Lemma apa_cmpA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (pv S lvl strategy st0 lv0 za zf : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 -> 0 < pv -> pv mod 8 = 0 -> pv + 112 <= 2 ^ 47 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 152) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv0) (Z_to_bv 64 st0) gm nm) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_configuration_table 160 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA m ->
  0 <= lv0 <= 9 -> 0 <= lvl <= 9 -> 0 <= strategy <= 4 -> -2 ^ 31 <= st0 < 2 ^ 31 ->
  (forall y13 y14 y15 : word, strategy = st0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.cfg_funcA lv0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.cfg_funcA lvl ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                y13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
                (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x228)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  (forall y13 y14 y15 : word, strategy <> st0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.cfg_funcA lv0 <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.cfg_funcA lvl ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                y13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
                (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x208)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 (Z_to_bv 64 (pv + 56)) x15 x16 x17
             x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x164)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc pv S lvl strategy st0 lv0 za zf Q m bs ml pm ma ss msx la pl mc mlz gm nm x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23
    x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RCS RPV PV0 PV8 PV47 S0 S8 S47 ZS CLS SZS SZC HR LV0 LVL STR ST0 KE KC.
  unfold A_drStmt.drA_ms in CLS.
  (* both: the fact the inserted alignment check closes on (`state & 7`) *)
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrAU.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS |- *. unfold SHB in SZS, SZC, RSS, RCS |- *.
  let v := eval vm_compute in (Z.shiftr AddrAU.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrAU.d_configuration_table 3 + 2147450880) with v in SZC.
  (*              (proof only): the image shadow's footprint (RCS) as two numerals, as the 11-15 premise's literals stood,
     so the table shadow byte's range goal is linear for lia (lia does not read Z.shiftr; computed here, never written) *)
  let a := eval vm_compute in (Z.shiftr AddrAU.img_lo 3 + 2147450880) in
    change (Z.shiftr AddrAU.img_lo 3 + 2147450880) with a in RCS.
  let n := eval vm_compute in ((AddrAU.img_hi - AddrAU.img_lo) / 8) in
    change ((AddrAU.img_hi - AddrAU.img_lo) / 8) with n in RCS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  pose proof (cfg_funcA_ro m lv0 HR LV0) as R0. pose proof (cfg_funcA_ro m lvl HR LVL) as R1.
  unfold cfg_fcellA in R0, R1.
  pose proof (cfg_funcA_range lv0) as F0. pose proof (cfg_funcA_range lvl) as F1.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* + 0x164: ld s0,0(a4) = S ; beqz s0 -> unimp ; and a3,s0,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
  (* + 0x174: add s2,s0,196 ; srl s6,s2,3 ; add s6,s6,s4 ; lb a3 = shadow(S + 196) ; bnez ; lw a3 = s->level ;
     li a4,10 ; bgeu a3,a4 -> unimp *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small lv0) by lia. zstep. zstep. brF_f KTc. clear KTc.
  (* + 0x194: sll a3,a3,4 ; auipc a4 ; add s7,a4,820 = configuration_table ; not s8,s7 ; bltu s8,a3 -> unimp *)
  zstep. rewrite (shl4_mul lv0) by lia. zstep. zstep. zstep. zstep. brF_f KTd. clear KTd.
  (* + 0x1a8: add a3,s7,a3 ; add a3,a3,8 ; srl a4,a3,3 ; add a4,a4,s4 ; lbu a4 = shadow(cfg + 16 lv0 + 8) ; bnez *)
  zstep. remember (AddrAU.d_configuration_table + 16 * lv0) as cb0 eqn:Ecb0 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb0 lv0 Ecb0) by lia. cfg_lit. sh_rd SZC (2 * lv0 + 1). zstep. zstep. if_false.
  replace (AddrAU.d_configuration_table + (16 * lv0 + 8)) with (cb0 + 8) in R0 by (rewrite Ecb0; lia).
  (* + 0x1c0: add s1,s0,200 ; srl s5,s1,3 ; add s5,s5,s4 ; lb a5 = shadow(S + 200) ; ld a4 = cfg[s->level].func ;
     bnez a5 ; lw a3 = s->strategy ; bne a2,a3 (-> + 0x208) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 200) 25. sh_rd SZS 25. zstep. sx0. zstep. zstep. if_false.
  zstep. rewrite (sx32_small st0) by lia. zstep.
  (* s5 / s6 back to the statement's shadow form *)
  sh_back ESVS SVS S (S + 200) 25. sh_back ESVS SVS S (S + 196) 24.
  destruct (Z.eq_dec strategy st0) as [ES|ES].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA strategy st0) by lia. cbn [negb]. apply KC. left. exact ES. }
  subst st0. rewrite eqb_lit_eqA. cbn [negb].
  (* + 0x1e0: sll a3,a1,4 ; bltu s8,a3 -> unimp ; add a3,s7,a3 ; add a3,a3,8 ; srl a5,a3,3 ; add a5,a5,s4 ;
     lbu a5 = shadow(cfg + 16 lvl + 8) ; bnez *)
  zstep. rewrite (shl4_mul lvl) by lia. zstep. brF_f KTe. clear KTe.
  zstep. remember (AddrAU.d_configuration_table + 16 * lvl) as cb1 eqn:Ecb1 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb1 lvl Ecb1) by lia. cfg_lit. sh_rd SZC (2 * lvl + 1). zstep. zstep. if_false.
  (* + 0x200: ld a3 = cfg[level].func ; beq a4,a3 (-> + 0x228) *)
  replace (AddrAU.d_configuration_table + (16 * lvl + 8)) with (cb1 + 8) in R1 by (rewrite Ecb1; lia).
  zstep. zstep.
  destruct (Z.eq_dec (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) as [EF|EF].
  - rewrite EF, eqb_lit_eqA. apply KE; [reflexivity | exact EF].
  - rewrite (ZdParamsA1.eqb_lit_neqA (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) by lia.
    apply KC. right. exact EF.
Qed.

End Walk.

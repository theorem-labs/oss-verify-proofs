(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA4.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA4.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: FIXED the 11-15 image-range hex literals (           ). Hand edits after the port (                       , then                       to            's A2 forms;     11-15 literals retarget_r5 leaves, to AU names): 2 x Z_to_bv 64 18446744073708690975; 2 x Z_to_bv 64       ; 1 x (       + 16 * lvl); 1 x RNG                  ; 1 x assert (DJC : S + 5968 <=            \/            <= S). Symbol plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (               ),           , edition r1 of D17b/Both/DUA/Zd/ZdParamsA4.v (on             's word           relayed by
   team-lead: the class "half-moved pair", a numeral computed from a moved address is a hand's). BASE: my edition r0 as laid in
   trial tree tdl, md5                                   ONLY CHANGE: every 2 standing(s) of 18446744073708687359 (= 2^64 - 1 -       , the
   bitwise NOT of the PATCHED configuration_table        : the register of UBSan's `not a3,a2` row-pointer wrap check)
   -> 18446744073708690975 (= 2^64 - 1 -       , the NOT of         = AddrAU.d_configuration_table at 17b; the same
   registers already hold       ). Found by the tp3 build of ZdParamsA2 (l.209: the continuation's x24 read
   18446744073708687359, the machine's 18446744073708690975). *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/ZdParamsA4.v (row owner        ; on             's
   word           relayed by            the class "half-moved pair", a numeral computed from a moved address is a hand's).
   BASE: the moved copy in trial tree tdl, md5                                   ONLY CHANGE: l.92 of the base, the
   configuration table's shadow span in `assert (DJC : S + 5968 <=            \/            <= S)`:            ->
              and            ->            (       / 8 + 2147450880 and + 20;        =         = the table at 17b).
   The comment at l.91 of the base still names the patched numbers. *)
(*                    (      's cut): the BOTH walk of DUA/Zd/ZdParamsA4.v (template md5         ), on the both
   deflateParams (both listing l.99336-     ), after my both ZdParamsA2 (            the both registers s0 = S,
   s2 = S + 196, s6 its shadow, s7 = configuration_table, s8 = its `not`). TWO HEADS ARE RE-STATED (whole paths):
   - [apa_setA]: starts at + 0x3f8 (ASan + 0x394) with S in s0 (ASan s1) and s7 / s8 the table and its `not`; the
     level is stored right after its shadow check, before the row's pointer check (`bltu s8,a0 -> unimp`, UBSan);
     the row's u16 fields are read through a0 / a1 / a3; it ends at + 0x4cc (ASan + 0x46c) with the same s registers;
   - [apa_finA]: starts at + 0x4cc with S + 200 in s1 (ASan s0) and its shadow in s5; it stores strategy, sets a3 := 0
     and jumps to the common exit + 0xc8 (`mv a0,a3`, the 13 restores of the 112-byte frame ZdParamsA1.apaA_frame,
     ASan: li a0,0 and the 11 restores of 96 bytes); so a3 = 0 too at the return, and s10 / s11 come back.
   No premise is added or dropped; the image's footprint is the both one (        , its shadow       ). The lemmas
   keep the template's names; the step comments are the both code's. *)
(* reloc14 e26ce8f792623c6ac8cad858dfd0cbf0 *)
(*              (ASan deflateParams, the raw walks, part 4,           ): the stores, ZdPrimeA1's recipe over
   ZdParamsA1's frame and A_drF's configuration-row reads: [apa_setA] + 0x374, s->level = level and the level's
   configuration_table row (max_lazy_match, good_match, nice_match, max_chain_length), on to + 0x44c; [apa_finA] + 0x44c,
   s->strategy = strategy and the return of Z_OK through the epilogue. U: DU/Zd/ZdParamsRawU.dp_set / dp_same. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
(*              (proof only): A_dkitF.cfg_shc_d / cfg_shc_0's table shadow base (shadow_of AddrAU.d_configuration_table on
   AU) as one numeral, the form SZC's base has, so zstep's load-address match against shz_rd's read is numeral + linear term
   (computed here, never written) *)
Local Ltac cfg_lit :=
  let w := eval vm_compute in (shadow_of AddrAU.d_configuration_table) in
  change (shadow_of AddrAU.d_configuration_table) with w.

Section Walk.
Context {rc : runConstT}.

(** BOTH image, + 0x3f8 .. + 0x4cc: the level and its configuration_table row; S in s0, the table in s7 and its `not`
    in s8 (ASan, zlib 1.4: + 0x394 .. + 0x46c, S in s1) *)
Lemma apa_setA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x19 x21 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ((AddrAU.img_hi - AddrAU.img_lo) / 8) ->
  0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 152) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz lv st gm nm) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_configuration_table + 16 * lvl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_row lvl) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_configuration_table 160 -> 0 <= lvl <= 9 ->
  (forall (m' : mem) (z10 z11 z13 z14 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 152, S + 212)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 152)
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms bs ml pm ma ss msx la pl (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_chain lvl)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_lazy lvl)) (Z_to_bv 64 lvl) st
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_good lvl)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_nice lvl))) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 z10 z11 (Z_to_bv 64 strategy) z13 z14 x15 x16 x17
                (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
                (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x4cc)) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
             (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3f8)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc S lvl strategy Q m bs ml pm ma ss msx la pl mc mlz lv st gm nm x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15
    x16 x17 x19 x21 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RCS S0 S8 SM SI MI CM CR SZS SZC LVR K.
  unfold drA_ms, cfgA_row in *.
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrAU.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS, K |- *. unfold SHB in SZS, SZC, RSS, RCS, K |- *.
  let v := eval vm_compute in (Z.shiftr AddrAU.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrAU.d_configuration_table 3 + 2147450880) with v in SZC.
  (*              (proof only): the image shadow's footprint (RCS) as two numerals, as the 11-15 premise's literals stood,
     so the table shadow bytes' range goals are linear for lia (lia does not read Z.shiftr; computed here, never written) *)
  let a := eval vm_compute in (Z.shiftr AddrAU.img_lo 3 + 2147450880) in
    change (Z.shiftr AddrAU.img_lo 3 + 2147450880) with a in RCS.
  let n := eval vm_compute in ((AddrAU.img_hi - AddrAU.img_lo) / 8) in
    change ((AddrAU.img_hi - AddrAU.img_lo) / 8) with n in RCS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S)
    by (clear - SM SVSB; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  (* both: the table's shadow at            ..            *)
  let v := eval vm_compute in (Z.shiftr AddrAU.d_configuration_table 3 + 2147450880) in
  assert (DJC : S + 5968 <= v \/ v + 20 <= S)
    by (clear - SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  assert (E196 : Z.shiftr (S + 196) 3 + 2147450880 = SVS + 24)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  rewrite E196 in K |- *.
  pose proof (munch_refl [(S + 152, S + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x3f8: lb a0,0(s6) = shadow(S + 196) ; bnez ; sll a0,a1,4 ; sw a1,0(s2) -> level ; bltu s8,a0 -> unimp *)
  sh_rd SZS 24. zstep. sx0. zstep. if_false.
  zstep. rewrite (shl4_mul lvl) by lia. zstep. zstep. brF_f KTa. clear KTa.
  (* + 0x40c: add a0,s7,a0 = cfg + 16 lvl ; add a1,a0,2 ; srl a3,a1,3 ; add a3,a3,s4 ;
     lb a3 = shadow(cfg + 16 lvl + 2) ; bnez *)
  zstep. remember (AddrAU.d_configuration_table + 16 * lvl) as cb eqn:Ecb in *. zstep. zstep. zstep.
  rewrite (cfg_shc_d cb lvl 2 Ecb) by lia. cfg_lit. sh_rd SZC (2 * lvl). zstep. sx0. zstep. if_false.
  (* + 0x424: add a3,s0,192 ; srl a4,a3,3 ; add a4,a4,s4 ; lb a4 = shadow(S + 192) ; lhu a1 = max_lazy ; bnez a4 ;
     sw a1,192(s0) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 192) 24. sh_rd SZS 24. zstep. sx0. zstep. zstep. if_false. zstep.
  (* + 0x444: srl a1,a0,3 ; add a1,a1,s4 ; lb a1 = shadow(cfg + 16 lvl) ; bnez *)
  zstep. zstep. rewrite (cfg_shc_0 cb lvl Ecb) by lia. cfg_lit. sh_rd SZC (2 * lvl). zstep. sx0. zstep. if_false.
  (* + 0x454: add a1,s0,204 ; srl a3,a1,3 ; add a3,a3,s4 ; lb a4,0(a3) = shadow(S + 204) ; lhu a3 = good ; bnez a4 ;
     sw a3,204(s0) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 204) 25. sh_rd SZS 25. zstep. sx0. zstep. zstep. if_false. zstep.
  (* + 0x470: add a1,a0,4 ; srl a3,a1,3 ; add a3,a3,s4 ; lb a3 = shadow(cfg + 16 lvl + 4) ; bnez *)
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lvl 4 Ecb) by lia. cfg_lit. sh_rd SZC (2 * lvl). zstep. sx0. zstep. if_false.
  (* + 0x484: add a3,s0,208 ; srl a4,a3,3 ; add a4,a4,s4 ; lb a4 = shadow(S + 208) ; lhu a1 = nice ; bnez a4 ;
     sw a1,208(s0) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 208) 26. sh_rd SZS 26. zstep. sx0. zstep. zstep. if_false. zstep.
  (* + 0x4a0: add a0,a0,6 ; srl a1,a0,3 ; add a1,a1,s4 ; lb a1 = shadow(cfg + 16 lvl + 6) ; bnez *)
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lvl 6 Ecb) by lia. cfg_lit. sh_rd SZC (2 * lvl). zstep. sx0. zstep. if_false.
  (* + 0x4b4: add a1,s0,188 ; srl a3,a1,3 ; add a3,a3,s4 ; lb a3 = shadow(S + 188) ; lhu a0 = chain ; bnez a3 ;
     sw a0,0(a1) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 188) 23. sh_rd SZS 23. zstep. sx0. zstep. zstep. if_false. zstep.
  pose proof (A_drF.cfgA_bounds lvl LVR) as (BG & BL & BN & BC).
  rewrite (zx16_small (cfgA_good lvl)), (zx16_small (cfgA_lazy lvl)), (zx16_small (cfgA_nice lvl)),
    (zx16_small (cfgA_chain lvl)) in CM by lia.
  eapply K; [exact MU | exact WM | exact MI | exact CM].
Qed.

(** BOTH image, + 0x4cc: s->strategy = strategy through s1 = S + 200 and its shadow in s5, a3 := 0, then the common exit
    + 0xc8 (`mv a0,a3`, the 13 restores of the 112-byte frame) with Z_OK (ASan, zlib 1.4: + 0x46c, S + 200 in s0,
    li a0,0, the 11 restores of 96 bytes) *)
Lemma apa_finA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo S strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (j : list byte) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f : word)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  lo + 112 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 112) 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S -> (S + 5968 <= lo \/ sp <= S) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 152) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz lv st gm nm) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> -2 ^ 31 <= strategy < 2 ^ 31 ->
  (forall m' : mem,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 152, S + 212)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 152) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz lv (Z_to_bv 64 strategy) gm nm) ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) x11 (Z_to_bv 64 strategy) (Z_to_bv 64 0) x14 x15 x16 x17
               x18f x19f x20f x21f x22f x23f x24f x25f x26f x27f x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1f) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (S + 200)) x10 x11 (Z_to_bv 64 strategy) x13 x14
             x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 200))) x22 x23 x24 x25
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x4cc)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo S strategy Q m j bs ml pm ma ss msx la pl mc mlz lv st gm nm x1f x8f x9f x18f x19f x20f x21f x22f
    x23f x24f x25f x26f x27f x1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 LO SP16 SPH SPL RIMG RSTK RS RSS S0 S8 SM SI SA ST MI FR CM SZS STR K.
  unfold drA_ms, ZdParamsA1.apaA_frame in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS |- *. unfold SHB in SZS, RSS |- *.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S)
    by (clear - SM SVSB; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  pose proof (munch_refl [(S + 152, S + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x4cc: lb a0,0(s5) = shadow(S + 200) ; bnez ; li a3,0 ; sw a2,0(s1) -> strategy ; j + 0xc8 *)
  sh_atx ESVS SVS S (S + 200) 25. sh_rd SZS 25. zstep. sx0.
  zstep. if_false. zstep. zstep. zstep.
  (* + 0xc8: mv a0,a3 ; the 13 restores ; add sp,112 ; ret *)
  do 15 zstep. release_frame FR ST sp. zstep. apply evtF_done.
  try (match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact CM].
Qed.

End Walk.

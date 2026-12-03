(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA3.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA3.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build. port_r4: no
   WARN / NAME / GONE line; retarget_r5: FIXED the 11-15 image-range hex literals (           ); decscan / addr_scan 0 (seg-
   P_S11_X's scan,       ). Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/ZdParamsA3.v (template md5         ), on the both
   deflateParams (both listing l.99220-     ), after my both ZdParamsA2 (            + 0x228 with S in s0, s2 = S + 196,
   s6 = its shadow WITH the base already added). [apa_levA] IS RE-STATED (whole paths): it starts at + 0x228 (ASan, zlib
   1.4: + 0x1e8, with s6 = (S + 196) >> 3 and the base added there) with S in s0 (ASan s1), and its four ends are
   - s->level == level: + 0x4cc (ASan + 0x46c), a0 = s->level;
   - s->level <> 0 or matches == 0: + 0x3f8 (ASan + 0x394), a0 / s3 / s9 the walk's (ASan a0 / s3 / s7);
   - matches == 1: slide_hash's entry with ra = + 0x278 (ASan + 0x23c), a0 = S, a3 = 1, s3 = S + 5928, s9 = its shadow
     (ASan s7), level / strategy saved in s10 / s11 (ASan: s9 / s8);
   - else CLEAR_HASH: + 0x344 (ASan + 0x2fc), a0 = matches, a3 = 1, s3 / s9 as above.
   The other s registers pass through as they were. No premise is added or dropped; the image's footprint is the both
   one (        ). The lemma keeps the template's name; the step comments are the both code's. *)
(* reloc14 506a72976f6fe8384b41a7f8952e8d9a *)
(*              (ASan deflateParams, the raw walks, part 3,           ): the level switch, ZdPrimeA1's recipe over
   ZdParamsA1's frame: [apa_levA] + 0x1e8, s->level == level (on to + 0x44c), s->level <> 0 or matches == 0 (on to
   + 0x374), matches == 1 (the call of slide_hash, back at + 0x23c), else CLEAR_HASH (+ 0x2f4). U:
   DU/Zd/ZdParamsRawU.dp_sw0 / dp_sw. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA2.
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

Section Walk.
Context {rc : runConstT}.

(** BOTH image, + 0x228: the level switch's tests (ASan, zlib 1.4: + 0x1e8). S in s0, s6 = the shadow of S + 196 *)
Lemma apa_levA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy lv1 mt : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz st gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 152) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv1) st gm nm) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 5928) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 mt)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> -2 ^ 31 <= lv1 < 2 ^ 31 -> -2 ^ 31 <= mt < 2 ^ 31 -> 0 <= lvl <= 9 ->
  (* s->level == level: on to the strategy store *)
  (lv1 = lvl ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 lv1) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14
                x15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x4cc)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  (* the level row: s->level <> 0, or matches == 0 *)
  (forall y10 y19 y25 : word, lv1 <> lvl -> (lv1 <> 0 \/ mt = 0) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14
                x15 x16 x17 (Z_to_bv 64 (S + 196)) y19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
                x23 x24 y25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x3f8)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  (* matches == 1: slide_hash(s), back at + 0x278 *)
  (lv1 <> lvl -> lv1 = 0 -> mt = 1 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x278)) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 S)
                (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) (Z_to_bv 64 1) x14 x15 x16 x17 (Z_to_bv 64 (S + 196))
                (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
                x23 x24 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5928))) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x28 x29 x30 x31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_slide_hash) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  (* else CLEAR_HASH *)
  (lv1 <> lvl -> lv1 = 0 -> mt <> 0 -> mt <> 1 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 mt) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                (Z_to_bv 64 1) x14 x15 x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 (S + 5928)) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196))) x23 x24 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5928))) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x344)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 196)))
             x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateParams + 0x228)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc S lvl strategy lv1 mt Q m bs ml pm ma ss msx la pl mc mlz st gm nm x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14
    x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS S0 S8 S47 CLV CMT SZS LV1 MTR LVL KS KL KH KC.
  unfold A_drStmt.drA_ms in CLV.
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS |- *. unfold SHB in SZS, RSS |- *.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (E196 : Z.shiftr (S + 196) 3 + 2147450880 = SVS + 24)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  assert (E5928 : Z.shiftr (S + 5928) 3 + 2147450880 = SVS + 741)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  unfold shadow_of, SHB in KS, KL, KH, KC. rewrite ?E196, ?E5928 in KS, KL, KH, KC.
  rewrite E196.
  (* + 0x228: lb a0,0(s6) = shadow(S + 196) ; bnez ; lw a0 = s->level ; beq a0,a1 (-> + 0x4cc) *)
  sh_rd SZS 24. zstep. sx0. zstep. if_false. zstep. rewrite (sx32_small lv1) by lia. zstep.
  destruct (Z.eq_dec lv1 lvl) as [EL|EL].
  { subst lv1. rewrite ZdParamsA2.eqb_lit_eqA. apply KS. reflexivity. }
  rewrite (ZdParamsA1.eqb_lit_neqA lv1 lvl) by lia.
  (* + 0x238: bnez a0 (-> + 0x3f8) *)
  zstep.
  destruct (Z.eq_dec lv1 0) as [E0|E0].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA lv1 0) by lia. cbn [negb]. apply KL; [exact EL | left; exact E0]. }
  subst lv1. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  (* + 0x23c: lui a0,1 ; addw s3,a0,1832 ; add s3,s0,s3 = S + 5928 ; srl s9,s3,3 ; add s9,s9,s4 ;
     lb a0 = shadow(S + 5928) ; bnez ; lw a0 = matches ; beqz (-> + 0x3f8) *)
  zstep. zstep. zstep. zstep. zstep. rewrite E5928. sh_rd SZS 741. zstep. sx0.
  zstep. if_false. zstep. rewrite (sx32_small mt) by lia. zstep.
  destruct (Z.eq_dec mt 0) as [M0|M0].
  { subst mt. rewrite ZdParamsA2.eqb_lit_eqA. apply KL; [exact EL | right; reflexivity]. }
  rewrite (ZdParamsA1.eqb_lit_neqA mt 0) by lia.
  (* + 0x260: li a3,1 ; bne a0,a3 (-> + 0x344) *)
  zstep. zstep.
  destruct (Z.eq_dec mt 1) as [M1|M1].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA mt 1) by lia. cbn [negb].
      first [apply KC; [exact EL | reflexivity | exact M0 | exact M1]
            | rewrite <- E5928; apply KC; [exact EL | reflexivity | exact M0 | exact M1]]. }
  subst mt. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  (* + 0x268: mv s10,a1 ; mv s11,a2 ; mv a0,s0 ; jal slide_hash *)
  zstep. zstep. zstep. zstep.
  first [apply KH; [exact EL | reflexivity | reflexivity] | rewrite <- E5928; apply KH; [exact EL | reflexivity | reflexivity]].
Qed.

End Walk.

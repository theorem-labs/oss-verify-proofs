(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsA6.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 73dbf0e6f208974cd5dd7e04832627c9 *)
(*              (ASan deflateParams, the raw walks, part 6,           ): the flush, ZdPrimeA1's recipe:
   [apa_callA] + 0x254, the call of deflate(strm, Z_BLOCK) (back at + 0x268); [apa_retA] + 0x268, Z_STREAM_ERROR from
   deflate returns it (+ 0xb4), avail_in <> 0 or (strstart - block_start) + lookahead <> 0 returns Z_BUF_ERROR (+ 0xb4),
   else on to the level switch (+ 0x1e8). U: DU/Zd/ZdParamsRawU.dp_post. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsA1 ZdParamsA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

(** strstart - block_start against - lookahead, as the 64-bit words bne compares *)
Lemma sub_neg_eqA : forall ss bs la, 0 <= ss < 2 ^ 32 -> -2 ^ 62 <= bs < 2 ^ 62 -> 0 <= la < 2 ^ 32 ->
  bv_eqb (Z_to_bv 64 (ss - bs)) (Z_to_bv 64 (- la)) = (ss - bs + la =? 0).
Proof.
  intros ss bs la Hs Hb Hl. unfold bv_eqb. rewrite !unsigned_lit_wrap.
  destruct (Z.eqb_spec (ss - bs + la) 0) as [E|E].
  - apply Z.eqb_eq. replace (ss - bs) with (- la) by lia. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Section Walk.
Context {rc : runConstT}.

(** the call of deflate(strm, Z_BLOCK).                  , zlib 1.4 image (deflateParams at [a1115]): the block is
    at [a1115] = + 0x25c (1.3.1: + 0x254) and deflate's return address is [a1115] = + 0x270 (1.3.1: + 0x268); the
    instructions of both pieces are the same *)
Lemma apa_callA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (pv lvl strategy : Z)
    (Q : machine_state -> Prop) (m : mem)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 (AddrA.f_deflateParams + 0x270)) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 5)
             (Z_to_bv 64 strategy) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 pv) x20 x21 x22 (Z_to_bv 64 lvl)
             (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrA.f_deflate) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x25c)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc pv lvl strategy Q m x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31 RIMG K.
  (* mv s7,a1 ; li a1,5 ; mv a0,s3 ; mv s8,a2 ; jal deflate *)
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** + 0x270 (1.4): back from deflate with a0 = rc *)
Lemma apa_retA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (pv S lvl strategy drc ai : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG pv 112 -> rng RNG (shadow_of pv) 14 -> rng RNG S 5968 ->
  rng RNG (shadow_of S) 746 ->
  0 < pv -> pv mod 8 = 0 -> amem_rng pv 112 -> 0 < S -> S mod 8 = 0 -> amem_rng S 5968 ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 ai)] ->
  rw_cells psegs m (S + 152)
    (drA_ms (Z_to_bv 64 bs) (Z_to_bv 64 ml) (Z_to_bv 64 pm) (Z_to_bv 64 ma) (Z_to_bv 64 ss) (Z_to_bv 64 msx)
            (Z_to_bv 64 la) (Z_to_bv 64 pl) (Z_to_bv 64 mc) (Z_to_bv 64 mlz) (Z_to_bv 64 lv) (Z_to_bv 64 st)
            (Z_to_bv 64 gm) (Z_to_bv 64 nm)) ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
  -2 ^ 31 <= drc < 2 ^ 31 -> -2 ^ 31 <= ai < 2 ^ 31 -> 0 <= ss < 2 ^ 31 -> -2 ^ 62 <= bs < 2 ^ 62 -> 0 <= la < 2 ^ 31 ->
  (* deflate said Z_STREAM_ERROR *)
  (forall y11 y12 y13 : word, drc = -2 ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) y11 y12 y13 x14 x15 x16 x17
                (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (Z.shiftr (S + 196) 3))
                (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0xb4)) fc None m (seg_rom psegs))) ->
  (* input left, or the window not drained: Z_BUF_ERROR *)
  (forall y13 y14 y15 y16 : word, drc <> -2 -> (ai <> 0 \/ ss - bs + la <> 0) ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 (-5)) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) y13 y14
                y15 y16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (Z.shiftr (S + 196) 3)) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0xb4)) fc None m (seg_rom psegs))) ->
  (* on to the level switch *)
  (forall y10 y13 y14 y15 y16 : word, drc <> -2 -> ai = 0 -> ss - bs + la = 0 ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) y13 y14
                y15 y16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (Z.shiftr (S + 196) 3)) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x1e8)) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 drc) x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (Z.shiftr (S + 196) 3))
             (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x270)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc pv S lvl strategy drc ai Q m bs ml pm ma ss msx la pl mc mlz lv st gm nm x1 x2 x3 x4 x5 x6 x7 x8 x11 x12
    x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 RIMG RPV RPVS RS RSS PV0 PV8 PVM S0 S8 SM CAI CM SZP SZS RCR AIR
    SSR BSR LAR KE2 KE5 KOK.
  unfold drA_ms in CM.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* mv a3,a0 ; li a0,-2 ; beq a3,a0 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec drc (-2)) as [E2|E2].
  { subst drc. rewrite ZdParamsA2.eqb_lit_eqA. apply KE2. reflexivity. }
  rewrite (ZdParamsA1.eqb_lit_neqA drc (-2)) by lia.
  (* mv a1,s7 ; mv a2,s8 ; add a0,s3,8 ; srl ; add ; lb shadow(pv + 8) ; bnez ; lw avail_in ; li a0,-5 ; bnez *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small ai) by lia. zstep. zstep.
  destruct (Z.eq_dec ai 0) as [A0|A0].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA ai 0) by lia. cbn [negb]. apply KE5; [exact E2 | left; exact A0]. }
  subst ai. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  (* add a3,s1,172 ; srl ; add ; lb shadow(S + 172) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a3,s1,152 ; srl ; add ; lbu shadow(S + 152) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS 19. zstep. zstep. if_false.
  (* add a3,s1,180 ; srl ; add ; lb shadow(S + 180) ; ld block_start ; lwu strstart ; bnez ; lwu lookahead ; sub ; neg ;
     bne *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
  replace (bv_unsigned (zx32 (Z_to_bv 64 la))) with la
    by (unfold zx32; rewrite (unsigned_lit la) by (clear - LAR; lia); rewrite (Z.mod_small la) by (clear - LAR; lia);
        rewrite unsigned_lit by (clear - LAR; lia); reflexivity).
  (*                    this tree's stepper leaves the difference as
     `bv_unsigned (zx32 (Z_to_bv 64 ss)) - Z.land bs (2^64 - 1)` against `0 - la` (read from a print, c80; the
     1.3.1 walk had `ss mod 2^32 + - Z.land bs ..` against `0 + - la`) *)
  replace (bv_unsigned (zx32 (Z_to_bv 64 ss))) with ss
    by (unfold zx32; rewrite (unsigned_lit ss) by (clear - SSR; lia); rewrite (Z.mod_small ss) by (clear - SSR; lia);
        rewrite unsigned_lit by (clear - SSR; lia); reflexivity).
  replace (Z_to_bv 64 (ss - Z.land bs 18446744073709551615)) with (Z_to_bv 64 (ss - bs))
    by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
        clear - SSR BSR; Z.div_mod_to_equations; lia).
  rewrite ?Z.sub_0_l.
  rewrite sub_neg_eqA by lia.
  destruct (Z.eqb_spec (ss - bs + la) 0) as [EZ|EZ]; cbn [negb].
  - (* j + 0x1e8 *)
    zstep. apply KOK; [exact E2 | reflexivity | exact EZ].
  - apply KE5; [exact E2 | right; exact EZ].
Qed.

End Walk.

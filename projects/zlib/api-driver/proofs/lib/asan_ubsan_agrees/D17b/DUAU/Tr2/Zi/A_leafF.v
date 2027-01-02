(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   EDITS (             ,                     ): the tramp_alloc statics are AddrAU.d_tramp_* (as            's             row); absolute 11-15 addresses in comments dropped (each comment names its function).
   DROP (             ,                    ), as the green ASan r2 twin                         (its header (1)): ava_wrap_0, ava_wrap_1, aumA_ok, acuA_ok, aspA_ok and avaA_ok are marked dropped in place: the r2 A_leafStmt does not state them, and the four functions they walk are not linked in the r2 pins (R4). amkA_ok, aghA_ok and every helper kept word for word.
   SPEED (             ,                       ,      proof only): amkA_ok's value goals are cleared to their facts before the case split, the green ASan twin's line (its l.229-231; 65.4 s user before, in my round b3).
   SPEED 2 (             ,                        ,      proof only, the green ASan twin's edits): disjunctive geometry facts hidden per stretch (local hide / unhide); HPR; clear lists on the SVHB / shz0 lias; leaf_check in three parts (leaf_check_f / _a / _b), three sentences. *)
(* BOTH-image text Both/DUA/Zi/A_leafF.v (unit-d (               ),           ;             's cut
                                     ): the both re-walk of DUA/Zi/A_leafF.v (template reloc14         ) against
         's Both/DUA/Zi/A_leafStmt (statements as the template's, but aghA takes `0 < hp` and `hp mod 8 = 0`: b5's
                               section 2). Read on the both listing (U/zi/fndiff/FNDIFF-inflate{CodesUsed, Undermine,
   SyncPoint, Mark, Validate, GetHeader}        ). In every leaf function the both inflateStateCheck adds UBSan's
   alignment checks to `unimp`: strm & 7 after the NULL test, state & 7 after the first state read, the mode test as
   `li 32 ; bgeu`, and on the second state read state == 0 and state & 7 (`leaf_chk3`, except in inflateValidate,
   where they come inside the body); inflateGetHeader checks the header pointer the same way before head->done; the
   both inflateValidate's body is re-walked (its checks and stores come in another order). Everything closes on the
   statement's premises: no new premise. Steps marked "both" differ from the template; the other comments are the
   template's and describe the ASan image. *)
(* pc-inflate (ASan inflate API ring,           item 2): the walks of DUA/Zi/A_leafStmt, the leaf API functions on the
   set-16 dsl ASan image in the footprint form. Each walk: the preamble, `leaf_check` (inflateStateCheck in the 16-byte
   frame, instruction for instruction the same in every leaf function: only the registers differ, which the stepper does
   not care about), then the function's own body. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_leafStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
(* r2 (    , as the ASan twin): the stores' side conditions are lia over every disjunctive geometry fact in context (2^k case
   splits); the walks hide the ones a stretch does not use (as ZdGetDictA1 does) *)
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(** inflateStateCheck in a leaf function, entry to the second read of state, with the preamble's names: ST the stack,
    E / X / Z0 the strm's shadow (ESVP / SVP / SZP), E2 / X2 / Z2 the state's (ESVS / SVS / SZS), p / b the strm / the
    state, md the mode. The error returns are refuted from the live stream.
    r2 (    , as the ASan twin): in three parts, called as three sentences (one call was 7.4 s user in aghA_ok) *)
Local Ltac leaf_check_f ST p b :=
  let K0 := fresh "K" in let KTa := fresh "KT" in
  let PV7 := fresh "PV7" in let S7 := fresh "S7" in
  (* both: the facts UBSan's inserted alignment checks close on *)
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 p ltac:(lia) ltac:(assumption)) as PV7;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 b ltac:(lia) ltac:(assumption)) as S7;
  (* add sp,sp,-16 ; sd ra,8(sp) ; mv ,a0 ; li a0,err ; beqz *)
  zstep; carve_frame 16%nat ST; zstep; zstep; zstep; zstep; brF_f K0; clear K0;
  (* both: and ,p,7 ; bnez -> unimp *)
  zstep; zstep; brF_f KTa; clear KTa.
Local Ltac leaf_check_a E X Z0 p :=
  let K1 := fresh "K" in let K2 := fresh "K" in
  (* auipc ; ld GOT ; ld SHB ; add ,p,64 ; srl ; add ; lbu shadow(p + 64) ; bnez ; ld zalloc ; beqz *)
  zstep; zstep; zstep; zstep; zstep; zstep; sh_atx E X p (p + 64) 8; sh_rd Z0 8;
  zstep; zstep; if_false; zstep; zstep; brF_f K1; clear K1;
  (* add ,p,72 ; srl ; add ; lbu shadow(p + 72) ; bnez ; ld zfree ; beqz *)
  zstep; zstep; zstep; sh_atx E X p (p + 72) 9; sh_rd Z0 9; zstep; zstep; if_false; zstep; zstep; brF_f K2; clear K2.
Local Ltac leaf_check_b E X Z0 E2 X2 Z2 p b md :=
  let K3 := fresh "K" in let K4 := fresh "K" in let K5 := fresh "K" in let KTb := fresh "KT" in
  (* add ,p,56 ; srl ; add ; lbu shadow(p + 56) ; bnez ; ld state ; beqz *)
  zstep; zstep; zstep; sh_atx E X p (p + 56) 7; sh_rd Z0 7; zstep; zstep; if_false; zstep; zstep; brF_f K3; clear K3;
  (* both: and ,b,7 ; bnez -> unimp *)
  zstep; zstep; brF_f KTb; clear KTb;
  (* srl ,b,3 ; add ; lbu shadow(b) ; bnez ; ld state->strm ; beq (taken) *)
  zstep; zstep; replace (Z.shiftr b 3 + 2147450880) with (X2 + 0) by (unfold id in E2; rewrite E2; lia);
  sh_rd Z2 0; zstep; zstep; if_false; zstep; zstep; brF_t K4; clear K4;
  (* add ,b,8 ; srl ; add ; lb shadow(b + 8) ; bnez ; lw mode ; lui ; addi ; addw ; li 31 ; bltu (both: li 32 ; bgeu) *)
  zstep; zstep; zstep; sh_atx E2 X2 b (b + 8) 1; sh_rd Z2 1; zstep;
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep; zstep; zstep; zstep; zstep; zstep;
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendF.mode_chk md) by lia; brF_f K5; clear K5;
  (* lbu shadow(p + 56) again ; bnez ; ld state *)
  sh_rd Z0 7; zstep; zstep; if_false; zstep.

(** both: on the second read of the state, state == 0 and state & 7 to `unimp` (beqz ; and ,7 ; bnez), closed on the
    live stream's state (0 < S, S 8-aligned: `S0`, and S7 from leaf_check) *)
Local Ltac leaf_chk3 :=
  let KTc := fresh "KT" in let KTd := fresh "KT" in
  zstep; brF_f KTc; clear KTc; zstep; zstep; brF_f KTd; clear KTd.

(** and a1,a1,-5 on a 32-bit unsigned value: clears bit 2 *)
Lemma land_lnot4 : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551611 = Z.land x (Z.lnot 4).
Proof.
  intros x H. change 18446744073709551611 with (Z.land (Z.lnot 4) (Z.ones 64)).
  rewrite (Z.land_comm (Z.lnot 4) (Z.ones 64)), Z.land_assoc.
  rewrite (Z.land_ones x 64) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

(** lw of a signed int, as an unsigned word *)
Lemma sx32_signed : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 x)) = x mod 2 ^ 64.
Proof.
  intros x H. unfold sx32. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  Z.div_mod_to_equations. lia.
Qed.

(** lw of an unsigned 32-bit field (inflateMark's length and was), as an unsigned word: values from 2^31 come back
    sign-extended *)
Lemma sx32_u32 : forall x, 0 <= x < 2 ^ 32 -> bv_unsigned (sx32 (Z_to_bv 64 x)) = (x - 2 ^ 32 * (x / 2 ^ 31)) mod 2 ^ 64.
Proof.
  intros x H. unfold sx32. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  Z.div_mod_to_equations. lia.
Qed.

(** a 4-byte cell seen as its low byte and the other three (lbu of a 32-bit field) *)
Lemma rw_cells_C4_lo : forall (m : word -> option byte) A z, rw_cells psegs m A [C4 (Z_to_bv 64 z)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 z); CB 3 (Z_to_le_bytes 3 (Z.shiftr z 8))].
Proof.
  intros m A z [[WF BA] WR]. split; [split|].
  - cbn [cells_wf cell_wf]. rewrite length_Z_to_le_bytes. tauto.
  - cbn [cells_bytes cbytes app] in BA |- *. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.le4_Z_to_bv in BA.
    cbn [Z_to_le_bytes] in BA |- *. exact BA.
  - cbn [cells_size csize Nat.add] in WR |- *. exact WR.
Qed.
Lemma land_lo8_2 : forall x, Z.land (x mod 256) 2 = Z.land x 2.
Proof.
  intros x. change 256 with (2 ^ 8). rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma land2_bound : forall x, 0 <= Z.land x 2 <= 2.
Proof.
  intros x. replace (Z.land x 2) with (Z.land (x mod 4) 2)
    by (change 4 with (2 ^ 2); rewrite <- Z.land_ones by lia; rewrite <- Z.land_assoc; reflexivity).
  pose proof (Z.mod_pos_bound x 4 ltac:(lia)) as H.
  assert (H' : x mod 4 = 0 \/ x mod 4 = 1 \/ x mod 4 = 2 \/ x mod 4 = 3) by lia.
  destruct H' as [E|[E|[E|E]]]; rewrite E;
    [ change (Z.land 0 2) with 0 | change (Z.land 1 2) with 0 | change (Z.land 2 2) with 2 | change (Z.land 3 2) with 2 ];
    lia.
Qed.

(* r2 (as A_leafStmt r2: inflateUndermine / inflateCodesUsed / inflateSyncPoint / inflateValidate not linked in the r2 pins): ava_wrap_0 dropped *)
(* r2 (as A_leafStmt r2: inflateUndermine / inflateCodesUsed / inflateSyncPoint / inflateValidate not linked in the r2 pins): ava_wrap_1 dropped *)

Section Walk.
Context {rc : runConstT}.

(* r2 (as A_leafStmt r2: inflateUndermine / inflateCodesUsed / inflateSyncPoint / inflateValidate not linked in the r2 pins): aumA_ok dropped *)

(* r2 (as A_leafStmt r2: inflateUndermine / inflateCodesUsed / inflateSyncPoint / inflateValidate not linked in the r2 pins): acuA_ok dropped *)

(* r2 (as A_leafStmt r2: inflateUndermine / inflateCodesUsed / inflateSyncPoint / inflateValidate not linked in the r2 pins): aspA_ok dropped *)

(** the leaf preamble, written out per lemma (it names hypotheses the walk then uses) *)
(* r2 (as A_leafStmt r2: inflateUndermine / inflateCodesUsed / inflateSyncPoint / inflateValidate not linked in the r2 pins): avaA_ok dropped *)

Lemma amkA_ok : amkA.
Proof.
  unfold amkA.
  intros RNG F fc sp lo pv S Q m zah zfh mode back was len
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT LIVE LC BW LR WAR BR K.
  destruct LIVE as (ZS & SC & SZP & SZS & ZA & ZF & MR).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IMK in *. unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* r2 (    , as the ASan twin): the only store is the frame's: it needs PVA / SST, not the          memory or pv-vs-S
     cases *)
  hide PVM. hide SM. hide SPV.
  (* the continuation with the result as any word equal to the statement's *)
  assert (K' : forall (m' : word -> option byte) (a1 a2 a3 a4 a5 a6 a7 v : word),
             v = Z_to_bv 64 (back * 65536 + amk_low mode len was) ->
             munch [(sp - 16, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' lo sp ->
             Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 v a1 a2 a3 a4 a5 a6 a7
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs)))
    by (intros; subst; apply K; assumption).
  clear K.
  leaf_check_f ST pv S.
  leaf_check_a ESVP SVP SZP pv.
  leaf_check_b ESVP SVP SZP ESVS SVS SZS pv S mode.
  leaf_chk3.
  (* lui a0,2 ; addw ; add a0 = S + 7164 ; srl ; add ; lb shadow(S + 7164) ; bnez *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 7164) 895. sh_rd SZS 895. zstep.
  rewrite ?(sxb_small 0) by lia. zstep. if_false.
  (* add a1,a3,8 ; srl ; add ; lb a5 = shadow(S + 8) ; lw a2 = back ; bnez a5 ; lw a1 = mode ; lui a5,4 ; addw a6 = MATCH ;
     beq a1,a6 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2F.sx32_small mode) by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KM; zify_cond KM end.
  (* MATCH: add a0,a0,4 ; srl ; add ; lb shadow(S + 7168) ; bnez ; add a1,a3,92 ; srl ; add ; lb a3 = shadow(S + 108) ;
     lw a0 = was ; bnez a3 ; lw a1 = length ; subw ; j *)
  1: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 7168) 896; sh_rd SZS 896; zstep; rewrite ?(sxb_small 0) by lia;
      zstep; if_false; zstep; zstep; zstep; sh_atx ESVS SVS S (S + 108) 13; sh_rd SZS 13; zstep;
      rewrite ?(sxb_small 0) by lia; zstep; zstep; if_false; zstep; zstep; zstep).
  (* not MATCH: addw a0 = COPY ; bne a1,a0 *)
  2: (zstep; zstep; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2F.sx32_small mode) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KC; zify_cond KC end).
  (* not COPY either: li a0,0 *)
  2: zstep.
  (* COPY: add a0,a3,92 ; srl ; add ; lb shadow(S + 108) ; bnez ; lw a0 = length ; j *)
  3: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 108) 13; sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
      zstep; if_false; zstep; zstep).
  (* all three at the shared exit: sll a2,a2,16 ; sll a0,a0,32 ; srl a0,a0,32 ; add ; ld ra ; add sp ; ret *)
  all: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FR ST sp; zstep; apply evtF_done).
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
         eapply K'; [ | exact MU | exact WM | exact MI
                    | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU; cbn [outside]; repeat split; try exact I; lia
                    | exact ST ]
       end.
  (* the value: (back << 16) + the low term, mod 2^64 *)
  all: apply Z_to_bv_eqm; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2F.sx32_small mode) in KM by lia; try (rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2F.sx32_small mode) in KC by lia).
  all: rewrite ?(sx32_signed back) by lia; rewrite ?(sx32_u32 len) by lia; rewrite ?(sx32_u32 was) by lia.
  all: rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 16) with 65536; unfold amk_low.
  (* r2 (    , as the ASan twin): the value goals need only the ranges and the branch facts *)
  all: first [ clear - KM KC LR WAR BR MR | clear - KM LR WAR BR MR ].
  all: destruct (Z.eqb_spec mode 16195); destruct (Z.eqb_spec mode 16204); try lia.
  all: unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32)%Z with (2^32)%Z;
       change (2 ^ 32 `div` 2)%Z with (2^31)%Z; Z.div_mod_to_equations; lia.
Qed.

Lemma aghA_ok : aghA.
Proof.
  unfold aghA.
  intros RNG F fc sp lo pv S hp Q m zah zfh mode wrap head done
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT LIVE WC WRR HC DC DSH HP0 HP8 HPM HPI HPS HPV HPSS RHD RHDS KB KG.
  destruct LIVE as (ZS & SC & SZP & SZS & ZA & ZF & MR).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IGH in *. unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HPM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, DSH, RHDS |- *. unfold SHB in SZP, SZS, RPVS, RSS, DSH, RHDS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVHB : 2147450880 <= Z.shiftr (hp + 72) 3 + 2147450880 /\ Z.shiftr (hp + 72) 3 + 2147450880 + 1 <= 17594333495296)
    by (clear - HP0 HPM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* r2 (    , as the ASan twin): hp + 72's range without HPM's          case split (as PVR / SR), for the address steps
     while HPM is hidden *)
  assert (HPR : 0 <= hp + 72 /\ hp + 76 <= 2 ^ 47) by (clear - HP0 HPM; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 16, sp)] m) as MU1.
  pose proof (munch_refl [(sp - 16, sp); (S + 56, S + 64); (hp + 72, hp + 76)] m) as MU2.
  pose proof (wmono_refl psegs m) as WM.
  (* r2 (    , as the ASan twin): the frame store keeps the pv / S / done cells by PVA / SST / HPS; the rest out of lia's
     sight *)
  hide PVM. hide SM. hide HPM. hide SPV. hide HPV. hide HPSS.
  leaf_check_f ST pv S.
  leaf_check_a ESVP SVP SZP pv.
  leaf_check_b ESVP SVP SZP ESVS SVS SZS pv S mode.
  leaf_chk3.
  (* add a2,a3,16 ; srl ; add ; lb shadow(S + 16) ; bnez ; lbu a2 = wrap's low byte ; and a2,a2,2 ; beqz a2 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. apply rw_cells_C4_lo in WC. zstep. zstep. zstep.
  replace (bv_unsigned (Z_to_bv 8 wrap)) with (wrap mod 256) by (rewrite Z_to_bv_unsigned; reflexivity).
  rewrite land_lo8_2. pose proof (land2_bound wrap) as L2.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KH; zify_cond KH end.
  (* wrap & 2 = 0: ld ra ; add sp,sp,16 ; ret with a0 = -2 *)
  1: (zstep; zstep; release_frame FR ST sp; zstep; apply evtF_done;
      lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
        apply KB; [ clear - KH L2; lia | exact MU1 | exact WM | exact MI
                  | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU1; cbn [outside]; repeat split; try exact I; lia
                  | exact ST ] end).
  (* gzip wrap: add a0,a3,48 ; srl ; add ; lbu shadow(S + 56) ; bnez ; sd a1 -> state->head ; add a1,a1,72 ; srl ; add ;
     lb shadow(head + 72) ; bnez ; li a0,0 ; sw zero -> head->done ; ld ra ; add sp ; ret *)
  clear MU1.
  (* r2 (    , as the ASan twin): the store to S + 56 keeps the frame, pv, done and shadow cells by SST / SPV / HPSS / SM *)
  unhide SPV. unhide SM. unhide HPSS. hide PVA. hide HPS.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 56) 7. sh_rd SZS 7. zstep. zstep. if_false. zstep.
  (* both: beqz a1 -> unimp ; and a0,a1,7 ; bnez -> unimp (the header pointer: 0 < hp, hp 8-aligned) *)
  pose proof (land7_mod8 hp ltac:(lia) HP8) as HP7.
  zstep. brF_f KTe. clear KTe. zstep. zstep. brF_f KTf. clear KTf.
  zstep. zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDH : ov_read_bytes psegs mm (wa (Z.shiftr (hp + 72) 3 + 2147450880)) 1 = Some [Z_to_bv 8 0])
      by (unfold u8ro in DSH; pose proof (bytes_at_read psegs mm _ _ 0 1 DSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  (* r2 (    , as the ASan twin): the store to hp + 72 keeps the frame, pv, S and shadow cells by HPS / HPV / HPSS / HPM *)
  unhide HPS. unhide HPV. unhide HPM. hide SPV. hide SM. hide SST.
  zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. zstep.
  zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    apply KG; [ clear - KH L2; lia | exact MU2 | exact WM | exact MI
              | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; repeat split; try exact I; lia
              | exact ST
              | refine (conj ZS (conj SC (conj _ (conj _ (conj ZA (conj ZF MR))))))
              | exact HC | exact DC ]
  end.
  - unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
      unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP.
  - unfold shz0; rewrite (nshz_al S 7176) by (clear - S8 S0; Z.div_mod_to_equations; lia); change (Z.to_nat (7176 / 8)) with 897%nat;
      unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS.
Qed.
End Walk.

(*           EDITS (            ):      speed, proof only: the continuation premises let-folded; the two shadow-atom bounds over PVR / SR alone; the leaves' sh_back one per goal and call; the w >= 48 path one step per sentence *)
(*                    ONE PART of DUA/Zi/A_i2F.v          (the walks of inflateInit2_ on the dsl ASan image), cut
   out by                    with no proof line changed, so that the parts build in parallel and none sits
   near the box's per-text cap (the whole text: 462 s in the twin, the cap's 1200 s on the box in round m68).
   THIS PART: the set-up stores, ai2_sS2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.   (* amsR, shz0_transport, win_nshzG, .. (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_iinitStmt A_irStmt A_ir2Stmt A_ir2F A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_i2Fk A_i2Fb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.

(** the shared epilogue from [a1115]: mv a0,a4 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac i2_ret FR ST sp := zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done.

Section Walk.
Context {rc : runConstT}.

(** [sh_back E X B a k]: the inverse of sh_atx, everywhere: X + k back to the shadow address of [a] *)
Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).

(** zlib 1.4: + 0x15c (back from __asan_memset) to the zfree hook's entry (windowBits refused) or to inflateReset's
    entry (accepted): strm->state, state->strm, mode, the windowBits reading and the four stores over the zeroed
    grant's pieces [ai2_pieces0 b8] *)
Lemma ai2_sS2 : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop)
    (m : (word -> option byte)) (st zah zfh opq : Z) (b8 jk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31 : word),
  ai2A_geo sp lo pv -> ai2A_fp RNG sp pv -> ai2A_state RNG sp pv S ->
  stk psegs m lo (sp - 112) -> mem_inv psegs m ->
  ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  rw_cells psegs m (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegs m pv 112 ->
  0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> - 2 ^ 31 <= w < 2 ^ 31 ->
  rw_cells psegs m S (ai2_pieces0 b8) -> shz0 psegs m S II_STATE_SIZE ->
  (~ ir2_ok w ->
   forall (m' : (word -> option byte)) (a3 a4 a5 a6 a7 : word),
     munch [(pv + 56, pv + 64); (S, S + II_STATE_SIZE)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (sp - 112) ->
     ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
     rw_cells psegs m' (pv + 48) (aii_strm 0 S zah zfh opq) -> shz0 psegs m' pv 112 ->
     rw_cells psegs m' S (ai2_zstate pv) -> shz0 psegs m' S II_STATE_SIZE ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_I2_RA_ZF) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80))
                (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) a3 a4 a5 a6 a7
                (Z_to_bv 64 S) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 SHB)
                (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
                (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 64)))
                (Z_to_bv 64 w) y28 y29 y30 y31)
           F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs))) ->
  (ir2_ok w ->
   forall (m' : (word -> option byte)) (a1 a2 a3 a4 a5 a6 a7 : word),
     munch [(pv + 56, pv + 64); (S, S + II_STATE_SIZE)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (sp - 112) ->
     ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
     rw_cells psegs m' (pv + 48) (aii_strm 0 S zah zfh opq) -> shz0 psegs m' pv 112 ->
     rw_cells psegs m' S (ai2_fresh pv (ir2_wrap w) (ir2_bits w)) -> shz0 psegs m' S II_STATE_SIZE ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_I2_RA_IR) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80))
                (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 S) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 SHB)
                (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
                (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 64)))
                (Z_to_bv 64 w) y28 y29 y30 y31)
           F (Z_to_bv 64 A_IR) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
             (Z_to_bv 64 (S + 8)) y11 y12 y13 y14 y15 y16 y17
             (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 SHB)
             (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80))) y25
             (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 w) y28 y29 y30 y31)
        F (Z_to_bv 64 A_I2_RA_MS) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S w Q m st zah zfh opq b8 jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
    GEO FP SPL8 ST MI FR ZS SZP ZA ZF ZFE ZO WR SB SZS KB KG.
  (*                speed, proof only: the continuation premises let-folded (zstep walks the context on every store) *)
  let T := type of KB in pose (KBT := T); change KBT in KB. let T := type of KG in pose (KGT := T); change KGT in KG.
  pose proof GEO as GEO0. pose proof FP as FP0. pose proof SPL8 as SPL80.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SPL8 as (S0 & S8 & SM & SI & SST & SPV & RS & RSS & RWIN).
  (* the tail aside, at m *)
  change (ai2_pieces0 b8) with ([CB 8 b8; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 40; ai2_z 4; ai2_z 4; ai2_z 96]
                                ++ ai2_tail) in SB.
  destruct (i2_tail_cut m S _ SB eq_refl) as [SBH SBT]. clear SB. rename SBH into SB.
  change (id (rw_cells psegs m (S + 168) ai2_tail)) in SBT.
  unfold A_I2_RA_MS, A_I2_RA_ZF, A_I2_RA_IR, II_STATE_SIZE, ai2A_frame, aii_strm, ai2_zstate, ai2_fresh, ai2_z in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl) in SZP.
  rewrite (nshz_al8 S 7176 S0 S8 eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  change (7176 / 8) with 897 in RSS.
  (*                speed, proof only: the two shadow-atom bounds from PVR / SR alone (clear first; 9.2 / 8.3 s u over the
     whole context in the cz12 profile) *)
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* the registers holding shadow addresses, at their atoms *)
  replace (Z.shiftr (pv + 64) 3 + 2147450880) with (SVP + 8)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; symmetry; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (Z.shiftr (pv + 72) 3 + 2147450880) with (SVP + 9)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; symmetry; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (Z.shiftr (pv + 80) 3 + 2147450880) with (SVP + 10)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; symmetry; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  (* the stores' own write set (the head); widened to the statement's at the leaves *)
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* mv a0,s3 ; add s3,s3,56 ; srl s9 ; add s9 ; lbu shadow(pv + 56) ; bnez ; sd s2 -> strm->state *)
  zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false.
  zstep.
  (* srl a1,s2,3 ; add ; lbu shadow(S) ; bnez ; mv a2,s11 ; sd a0 -> state->strm *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep.
  (* srl a1,s5,3 ; add ; lb shadow(S + 8) ; bnez ; lui ; add ; sw -> mode *)
  zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep.
  (* lbu shadow(pv + 64) via s10 ; bnez ; ld zalloc ; li s4,-2 ; beqz ; lbu shadow(pv + 72) via s7 ; bnez ; ld zfree ;
     beqz *)
  sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. brF_f K1. clear K1.
  sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* THE windowBits READING (A_ir2F's): bltz a2 *)
  zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KN; zify_cond KN end.
  (* w < 0: li a1,-15 ; bltu a2,a1 *)
  1: (assert (WN : w < 0) by (clear - KN WR; Z.div_mod_to_equations; lia); clear KN; zstep; zstep;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K15; zify_cond K15 end).
  1: (assert (NOK : ~ ir2_ok w) by (apply ir2_neg_bad; [exact WN| left; clear - K15 WN WR; Z.div_mod_to_equations; lia]);
      clear K15).
  (* -15 <= w < 0: li a3,0 ; negw a2,a2 ; and a1,a2,-8 ; li a4,8 ; bne a1,a4 *)
  2: (assert (W15 : -15 <= w) by (clear - K15 WN WR; Z.div_mod_to_equations; lia); clear K15;
      assert (EB : ir2_bits w = - w) by (unfold ir2_bits; rewrite (proj2 (Z.ltb_lt w 0)) by lia; reflexivity);
      zstep;
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (ir2_wrap w))
        by (unfold ir2_wrap; rewrite (proj2 (Z.ltb_lt w 0)) by lia; reflexivity);
      zstep; rewrite (negw_small w) by lia; rewrite <- EB;
      zstep; zstep; zstep;
      rewrite ?(Z.mod_small (ir2_bits w)) by lia; rewrite (land_m8u (ir2_bits w)) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KB8; zify_cond KB8 end).
  2: (assert (NOK : ~ ir2_ok w) by (apply ir2_neg_bad; [exact WN| right; clear - KB8 WN W15 EB; Z.div_mod_to_equations; lia]);
      clear KB8).
  3: (assert (OKW : ir2_ok w) by (split; [lia| right; clear - KB8 WN W15 EB; Z.div_mod_to_equations; lia]);
      assert (BR : 0 <= ir2_bits w <= 15) by lia; clear KB8 EB W15 WN).
  (* w >= 0: li a1,48 ; srlw a3,a2,4 ; bgeu a2,a1 *)
  4: (assert (WP : 0 <= w) by (clear - KN WR; Z.div_mod_to_equations; lia); clear KN;
      zstep; zstep; zstep; rewrite (srlw4 w) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K48; zify_cond K48 end).
  (* w >= 48: add a3,5 ; bnez a2 ; and a1,a2,-8 ; li a4,8 ; bne (taken): refused *)
  (*                speed, proof only: this path one step per sentence *)
  4: pose proof (ir2_big_bad w K48) as NOK.
  4: zstep. 4: zstep. 4: brF_t KZ. 4: clear KZ. 4: zstep. 4: zstep. 4: zstep.
  4: brF_t_by KB8 ltac:(rewrite ?(Z.mod_small w) in KB8 by lia; rewrite ?(land_m8u w) in KB8 by lia;
                        clear - KB8 K48 WR; Z.div_mod_to_equations; lia).
  4: clear KB8 K48 WP.
  (* w < 48: and a2,a2,15 ; add a3,5 ; bnez a2 *)
  5: (assert (EB : ir2_bits w = Z.land w 15)
        by (unfold ir2_bits; rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_lt w 48)) by lia; reflexivity);
      assert (EW : ir2_wrap w = Z.shiftr w 4 + 5) by (unfold ir2_wrap; rewrite (proj2 (Z.ltb_ge w 0)) by lia; reflexivity);
      assert (BR : 0 <= ir2_bits w <= 15) by (rewrite EB, land_15; pose proof (Z.mod_pos_bound w 16 ltac:(lia)); lia);
      zstep; rewrite <- EB; zstep; rewrite <- EW; zstep;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KZ; zify_cond KZ end).
  (* bits <> 0: and a1,a2,-8 ; li a4,8 ; bne a1,a4 *)
  5: (zstep; zstep; zstep; rewrite ?(Z.mod_small (ir2_bits w)) by lia; rewrite (land_m8u (ir2_bits w)) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KB8; zify_cond KB8 end).
  5: (assert (NOK : ~ ir2_ok w)
        by (intros [_ [OK2|OK2]]; clear - OK2 KZ KB8 BR; Z.div_mod_to_equations; lia);
      clear KZ KB8 EB EW K48 WP).
  6: (assert (OKW : ir2_ok w) by (split; [lia| right; clear - KZ KB8 BR; Z.div_mod_to_equations; lia]);
      clear KZ KB8 EB EW K48 WP).
  (* bits = 0: j [a1115] *)
  7: (assert (OKW : ir2_ok w) by (split; [lia| left; clear - KZ BR; Z.div_mod_to_equations; lia]);
      clear KZ EB EW K48 WP; zstep).
  (* refused ([a1115]): lbu shadow(pv + 72) via s7 ; bnez ; lbu shadow(pv + 80) via s8 ; bnez ; ld a2 = zfree ;
     ld a0 = opaque ; mv a1,s2 ; jalr a2: Kbad *)
  (* every leaf: the shadow registers back at their addresses, the two shadow facts re-folded at the leaf's memory *)
  (*                speed, proof only: the four sh_back on each of the 7 leaves, one per sentence (as one `all:` sentence:
     9.3 s u in the cz12 profile) *)
  1: sh_back ESVP SVP pv (pv + 56) 7. 1: sh_back ESVP SVP pv (pv + 64) 8. 1: sh_back ESVP SVP pv (pv + 72) 9. 1: sh_back ESVP SVP pv (pv + 80) 10.
  2: sh_back ESVP SVP pv (pv + 56) 7. 2: sh_back ESVP SVP pv (pv + 64) 8. 2: sh_back ESVP SVP pv (pv + 72) 9. 2: sh_back ESVP SVP pv (pv + 80) 10.
  3: sh_back ESVP SVP pv (pv + 56) 7. 3: sh_back ESVP SVP pv (pv + 64) 8. 3: sh_back ESVP SVP pv (pv + 72) 9. 3: sh_back ESVP SVP pv (pv + 80) 10.
  4: sh_back ESVP SVP pv (pv + 56) 7. 4: sh_back ESVP SVP pv (pv + 64) 8. 4: sh_back ESVP SVP pv (pv + 72) 9. 4: sh_back ESVP SVP pv (pv + 80) 10.
  5: sh_back ESVP SVP pv (pv + 56) 7. 5: sh_back ESVP SVP pv (pv + 64) 8. 5: sh_back ESVP SVP pv (pv + 72) 9. 5: sh_back ESVP SVP pv (pv + 80) 10.
  6: sh_back ESVP SVP pv (pv + 56) 7. 6: sh_back ESVP SVP pv (pv + 64) 8. 6: sh_back ESVP SVP pv (pv + 72) 9. 6: sh_back ESVP SVP pv (pv + 80) 10.
  7: sh_back ESVP SVP pv (pv + 56) 7. 7: sh_back ESVP SVP pv (pv + 64) 8. 7: sh_back ESVP SVP pv (pv + 72) 9. 7: sh_back ESVP SVP pv (pv + 80) 10.
  all: idtac.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
         assert (SZPf : shz0 psegs mf pv 112)
           by (unfold shz0; rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
         assert (SZSf : shz0 psegs mf S 7176)
           by (unfold shz0; rewrite (nshz_al8 S 7176 S0 S8 eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
               unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS)
       end.
  (* every leaf: the tail at the leaf's memory; the write set as the statement has it *)
  all: unfold id in SBT.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
         assert (SBTf : rw_cells psegs mf (S + 168) ai2_tail)
           by (eapply (i2_tail_keep _ m mf S SBT MU WM); cbn [disjoint_from]; repeat split; try exact I; lia);
         assert (MUc : munch [(pv + 56, pv + 64); (S, S + 7176)] m mf)
           by (eapply munch_weaken; [| exact MU]; unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx;
               intuition lia)
       end.
  (* refused ([a1115]): ai2_rej to the zfree hook's entry: Kbad *)
  all: let pr := eval vm_compute in (AddrA.f_inflateInit2_ + 0x288) in
       lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pr) _ _ _ _) =>
           eapply (ai2_rej RNG F fc sp lo pv S Q _ S zah zfh opq);
             [ exact GEO0 | exact FP0 | exact MI | exact ZS | exact SZPf | exact ZF | exact ZFE | ];
           eapply KB; [ exact NOK | exact MUc | exact WM | exact MI | exact ST | exact FR | exact ZS | exact SZPf
                      | exact (i2_tail_glue _ _ _ SB SBTf eq_refl) | exact SZSf ]
       | _ => idtac
       end.
  (* accepted ([a1115]): ai2_acc (the four stores, jal inflateReset): Kgo *)
  all: let pa := eval vm_compute in (AddrA.f_inflateInit2_ + 0x21c) in
       lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pa) _ _ _ _) =>
           eapply (ai2_acc RNG F fc sp lo pv S (ir2_wrap w) (ir2_bits w) Q _ S zah zfh opq jk);
             [ exact GEO0 | exact FP0 | exact SPL80 | exact ST | exact MI | exact FR | exact ZS | exact SZPf
             | exact (i2_tail_glue _ _ _ SB SBTf eq_refl) | exact SZSf | ];
           intros m' b1 b3 b4 MU' WM' MI' ST' FR' ZS' SZP' SB' SZS';
           eapply KG; [ exact OKW
                      | eapply munch_trans; [exact MUc|]; eapply munch_weaken; [| exact MU'];
                        unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia
                      | exact (wmono_trans psegs _ _ _ WM WM') | exact MI' | exact ST' | exact FR' | exact ZS' | exact SZP'
                      | exact SB' | exact SZS' ]
       | _ => idtac
       end.
Qed.
End Walk.

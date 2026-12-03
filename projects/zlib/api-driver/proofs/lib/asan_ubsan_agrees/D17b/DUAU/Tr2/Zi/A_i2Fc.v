(*           EDITS (             AU edition by the Both route,                   ):      speed, proof only: the two shadow-atom bounds over PVR / SR alone (clear first, as the DUA edition); the continuation premise let-folded *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i2Fc.v (mmap-port (               ),           ; ZI-12, unit-d's twelve): the both
   RE-WALK of DUA/Zi/A_i2Fc.v. The ASan part held ai2_sS2 (the set-up stores with the inlined windowBits reading);
   the both inflateInit2_ leaves the windowBits reading to inflateReset2, so this part is the walk from + 0x150
   (back from __asan_memset, B l.112748) to inflateReset2's entry (`jal` at + 0x1ac, B l.112771): strm->state := S,
   state->strm := strm, mode := HEAD, each store shadow-checked, and UBSan's `S & 7` trap. [ai2_sB] is used once,
   by ai2A_zaS_ok (Both/DUA/Zi/A_i2Fd). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Fk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.

(** [sh_back E X B a k]: the inverse of sh_atx, everywhere: X + k back to the shadow address of [a] *)
Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).

Section Walk.
Context {rc : runConstT}.

(** + 0x150 (back from __asan_memset(S, 0, 7176)) to inflateReset2's entry: mv a0,s8 ; add s2,s8,56 ; srl s8 ;
    add s8 ; lbu shadow(pv + 56) ; bnez ; and a2,s3,7 ; sd s3,0(s2) (strm->state := S) ; bnez a2 -> unimp ;
    srl a2,s3,3 ; add ; lbu shadow(S) ; bnez ; mv a1,s4 ; sd a0,0(s3) (state->strm := pv) ; add a2,s3,8 ; srl a3 ;
    add a3 ; lb shadow(S + 8) ; bnez ; lui a3,4 ; add a3,a3,-204 ; sw a3,0(a2) (mode := HEAD) ; jal inflateReset2
    (B l.112748-      ), over the zeroed grant's pieces [ai2_zpiecesB] *)
Lemma ai2_sB : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop)
    (m : mem) (st zah zfh opq : Z)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 : word)
    (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2A_geo sp lo pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2A_fp RNG sp pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2A_state RNG sp pv S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 80) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2A_frame sp m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iinitStmt.aii_strm 0 st zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Fk.ai2_zpiecesB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iinitStmt.II_STATE_SIZE ->
  (forall (m' : mem),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(pv + 56, pv + 64); (S, S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iinitStmt.II_STATE_SIZE)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 80) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2A_frame sp m' x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iinitStmt.aii_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_zstate pv) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iinitStmt.II_STATE_SIZE ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.A_I2_RA_IR) (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80))
                (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 16180)
                y14 y15 y16 y17
                (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 S) (Z_to_bv 64 w) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 56))) y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateReset2) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
             y10 y11 y12 y13 y14 y15 y16 y17
             y18 (Z_to_bv 64 S) (Z_to_bv 64 w) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (Z_to_bv 64 pv)
             y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.A_I2_RA_MS) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S w Q m st zah zfh opq x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31
    GEO FP SPL8 ST MI FR ZS SZP SB SZS K.
  (*                speed, proof only: the continuation premise let-folded (zstep walks the context on every store) *)
  let T := type of K in pose (KT := T); change KT in K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SPL8 as (S0 & S8 & SM & SI & SST & SPV & RS & RSS & RWIN).
  (* the tail aside, at m *)
  change ai2_zpiecesB with ([ai2_z 8; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 40; ai2_z 4; ai2_z 4; ai2_z 96]
                            ++ ai2_tail) in SB.
  destruct (i2_tail_cut m S _ SB eq_refl) as [SBH SBT]. clear SB. rename SBH into SB.
  change (id (rw_cells psegs m (S + 168) ai2_tail)) in SBT.
  unfold A_I2_RA_MS, A_I2_RA_IR, II_STATE_SIZE, ai2A_frame, aii_strm, ai2_zstate, ai2_z in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold shz0 in SZP, SZS. rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl) in SZP.
  rewrite (nshz_al8 S 7176 S0 S8 eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  change (7176 / 8) with 897 in RSS.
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
  (* the stores' own write set (the head); widened to the statement's at the end *)
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* mv a0,s8 ; add s2,s8,56 ; srl s8,s2,3 ; add s8,s8,s5 ; lbu a1 = shadow(pv + 56) ; bnez *)
  zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false.
  (* and a2,s3,7 ; sd s3,0(s2) (strm->state := S) ; bnez a2 -> unimp (the state 8-aligned) *)
  zstep. zstep. zstep. brF_f KA. clear KA.
  (* srl a2,s3,3 ; add a2,a2,s5 ; lbu a2 = shadow(S) ; bnez ; mv a1,s4 ; sd a0,0(s3) (state->strm := pv) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep.
  (* add a2,s3,8 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3 = shadow(S + 8) ; bnez ; lui a3,4 ; add a3,a3,-204 ;
     sw a3,0(a2) (mode := HEAD) ; jal inflateReset2 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep. zstep.
  (* the shadow register back at its address, the two shadow facts re-folded at the final memory *)
  sh_back ESVP SVP pv (pv + 56) 7.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZPf : shz0 psegs mf pv 112)
      by (unfold shz0; rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegs mf S 7176)
      by (unfold shz0; rewrite (nshz_al8 S 7176 S0 S8 eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS)
  end.
  (* the tail at the final memory; the write set as the statement has it *)
  unfold id in SBT.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SBTf : rw_cells psegs mf (S + 168) ai2_tail)
      by (eapply (i2_tail_keep _ m mf S SBT MU WM); cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (MUc : munch [(pv + 56, pv + 64); (S, S + 7176)] m mf)
      by (eapply munch_weaken; [| exact MU]; unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx;
          intuition lia)
  end.
  eapply K; [ exact MUc | exact WM | exact MI | exact ST | exact FR | exact ZS | exact SZPf
            | exact (i2_tail_glue _ _ _ SB SBTf eq_refl) | exact SZSf ].
Qed.
End Walk.

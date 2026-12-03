(*           EDITS (            ):      speed, proof only: the two shadow-atom bounds by lia over PVR / SR alone (clear first); in ai2_acc the continuation premise let-folded and the strm cells hidden across the four stores *)
(*                    ONE PART of DUA/Zi/A_i2F.v          (the walks of inflateInit2_ on the dsl ASan image), cut
   out by                    with no proof line changed, so that the parts build in parallel and none sits
   near the box's per-text cap (the whole text: 462 s in the twin, the cap's 1200 s on the box in round m68).
   THIS PART: the two windowBits legs, ai2_rej and ai2_acc. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_i2Fk.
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

(*                speed, proof only: carry a hidden cell fact across a run of stores once (Lib/Frame rw_cells_transport) *)
Local Ltac retr1 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | rw_cells ?segs m0 ?A ?cs =>
      let H' := fresh "H" in
      pose proof (rw_cells_transport segs W m0 m1 A cs H MU WM
                    ltac:(cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia)) as H';
      clear H; rename H' into H
  end end.

Section Walk.
Context {rc : runConstT}.

(** [sh_back E X B a k]: the inverse of sh_atx, everywhere: X + k back to the shadow address of [a] *)
Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).

(** zlib 1.4: the refused windowBits' leg, [a1115] (+ 0x288) to the zfree hook's entry: lbu shadow(pv + 72) via s7 ;
    bnez ; lbu shadow(pv + 80) via s8 ; bnez ; ld a2 = zfree ; ld a0 = opaque ; mv a1,s2 ; jalr a2. Nothing is written.
    Walked once; ai2_sS2's four refused leaves use it. *)
Lemma ai2_rej : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : (word -> option byte)) (st zah zfh opq : Z)
    (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y25 y26 y27 y28 y29 y30 y31 : word),
  ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
  mem_inv psegs m ->
  rw_cells psegs m (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegs m pv 112 ->
  0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 ->
  evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 A_I2_RA_ZF) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
             (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) y13 y14 y15 y16 y17
             (Z_to_bv 64 S) y19 y20 y21 y22 (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
             y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 zfh) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
             y10 y11 y12 y13 y14 y15 y16 y17
             (Z_to_bv 64 S) y19 y20 y21 y22 (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
             y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 (AddrA.f_inflateInit2_ + 0x288)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m st zah zfh opq
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y25 y26 y27 y28 y29 y30 y31
    GEO FP MI ZS SZP ZF ZFE K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I2_RA_ZF, aii_strm in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl) in SZP.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, K |- *. unfold SHB in SZP, RPVS, K |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 80) 10.
  sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
  replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]).
  sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 80) 10.
  exact K.
Qed.

(** zlib 1.4: the accepted windowBits' leg, [a1115] (+ 0x21c) to inflateReset's entry, with a3 = the wrap and a2 = the
    bits: add a1,s2,16 ; srl ; add ; lb shadow(S + 16) ; bnez ; sw a3 -> wrap ; add a1,s2,20 ; .. ; sw a3 -> reqwrap ;
    add a1,s2,68 ; .. ; sw a2 -> wbits ; add a1,s2,64 ; .. ; sw a2 -> reqbits ; jal inflateReset. Walked once;
    ai2_sS2's three accepted leaves use it. *)
Lemma ai2_acc : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S wr bits : Z)
    (Q : machine_state -> Prop) (m : (word -> option byte)) (st zah zfh opq : Z) (jk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y14 y15 y16 y17 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  ai2A_geo sp lo pv -> ai2A_fp RNG sp pv -> ai2A_state RNG sp pv S ->
  stk psegs m lo (sp - 112) -> mem_inv psegs m ->
  ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  rw_cells psegs m (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegs m pv 112 ->
  rw_cells psegs m S (ai2_zstate pv) -> shz0 psegs m S II_STATE_SIZE ->
  (forall (m' : (word -> option byte)) (a1 a3 a4 : word),
     munch [(S + 16, S + 24); (S + 64, S + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (sp - 112) ->
     ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
     rw_cells psegs m' (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegs m' pv 112 ->
     rw_cells psegs m' S (ai2_fresh pv wr bits) -> shz0 psegs m' S II_STATE_SIZE ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_I2_RA_IR) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 y10 a1 (Z_to_bv 64 bits) a3 a4
                y15 y16 y17 (Z_to_bv 64 S) y19 y20 y21 (Z_to_bv 64 SHB) y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 A_IR) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 y10 y11 (Z_to_bv 64 bits) (Z_to_bv 64 wr) y14
             y15 y16 y17 (Z_to_bv 64 S) y19 y20 y21 (Z_to_bv 64 SHB) y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 (AddrA.f_inflateInit2_ + 0x21c)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S wr bits Q m st zah zfh opq jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y14 y15 y16 y17 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP SPL8 ST MI FR ZS SZP SB SZS K.
  (*                speed, proof only: the continuation premise let-folded (zstep walks the context on every store) *)
  let T := type of K in pose (KT := T); change KT in K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SPL8 as (S0 & S8 & SM & SI & SST & SPV & RS & RSS & RWIN).
  (* the tail aside, at m *)
  change (ai2_zstate pv) with ([C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180); ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 40;
                                ai2_z 4; ai2_z 4; ai2_z 96] ++ ai2_tail) in SB.
  destruct (i2_tail_cut m S _ SB eq_refl) as [SBH SBT]. clear SB. rename SBH into SB.
  change (id (rw_cells psegs m (S + 168) ai2_tail)) in SBT.
  unfold A_I2_RA_IR, II_STATE_SIZE, ai2A_frame, aii_strm, ai2_zstate, ai2_fresh, ai2_z in *.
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
  (*                speed, proof only: the two shadow-atom bounds from PVR / SR alone (clear first; 3.7 / 3.1 s u over the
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
  pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  hide ZS.   (*            the four stores below write only the state; the strm cells carried across them once *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 20) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  retr1 ZS MU WM.
  zstep.
  (* the tail at the last memory, the two glued *)
  unfold id in SBT.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SBTf : rw_cells psegs mf (S + 168) ai2_tail)
      by (eapply (i2_tail_keep _ m mf S SBT MU WM); cbn [disjoint_from]; repeat split; try exact I; lia)
  end.
  eapply K; [ exact MU | exact WM | exact MI | exact ST | exact FR | exact ZS | | exact (i2_tail_glue _ _ _ SB SBTf eq_refl) | ].
  - unfold shz0; rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
      unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP.
  - unfold shz0; rewrite (nshz_al8 S 7176 S0 S8 eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
      unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS.
Qed.
End Walk.

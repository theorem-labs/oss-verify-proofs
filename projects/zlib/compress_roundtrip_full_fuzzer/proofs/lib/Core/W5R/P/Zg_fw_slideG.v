(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Zg_fw_slideG — fill_window's slide stage at every deflateInit2 geometry (mmap-port,           ; geometry
      pin sample, layer (ii);           s3: restated over layer (i), beside Zg_fw_slide, which is unchanged)

    Zg_fw_slide's [fwg_slide_stage] with the window size [WS] and hash size [HS] symbolic: the context is
    [fw_ctxG L WS HS LB], the invariant [FWINVG], the model [fw_wf WS HS X]; the slide condition is
    [WS + (WS - 262) <= strstart], the window copy is [WS - more] bytes, the registers that held 32768 and 32506 hold
    [wz WS] and [wz (WS - 262)], and slide_hash's loops run over [HS] head and [WS] prev entries.  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_fw_slide.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_fw_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_fw_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_fw_slideG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ms_machG : forall W v, 0 <= W < 2 ^ 31 ->
  le4 (wz (bv_swrap 32 (bv_unsigned (sx32 (wz v)) - W))) = le4 (wz (wrap32 (v - W))).
Proof.
  intros W v HW. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned, wrap32_mod.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul N.sub N.of_nat Pos.of_succ_nat].
  Z.div_mod_to_equations. lia.
Qed.

(** slide_hash's pointer arithmetic at a symbolic count [n]: p = A + 2n - 2 (the last entry) and the loop's end
    A - 2, the latter computed by the compiler as (A + 2n) - zext32(n - 1) * 2 - 4. *)
Lemma sh_p2 : forall A n, 0 <= n < 2 ^ 31 -> A + Z.shiftl n 1 + -2 = A + 2 * (n - 1).
Proof. intros A n Hn. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma sh_zext2 : forall n, 0 <= n < 2 ^ 32 -> Z.shiftr (Z.shiftl n 32 mod 18446744073709551616) 31 = 2 * n.
Proof.
  intros n Hn. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648.
  rewrite Z.mod_small by lia. Z.div_mod_to_equations. lia.
Qed.

Lemma sh_end2 : forall A n, 0 <= A -> A + 2 * n < 2 ^ 64 -> 1 <= n < 2 ^ 31 ->
  (A + Z.shiftl n 1) mod 18446744073709551616 - Z.shiftr (Z.shiftl (n + -1) 32 mod 18446744073709551616) 31 + -4 = A - 2.
Proof.
  intros A n HA HB Hn. rewrite sh_zext2 by lia. rewrite Z.shiftl_mul_pow2 by lia.
  change (2 ^ 64) with 18446744073709551616 in HB. change (2 ^ 1) with 2.
  rewrite Z.mod_small by lia. lia.
Qed.

(** The prev loop's end, computed as A + (2n - zext32(n - 1) * 2) - 4. *)
Lemma sh_d2 : forall n, 1 <= n < 2 ^ 31 ->
  Z.shiftl n 1 mod 18446744073709551616 - Z.shiftr (Z.shiftl (n + -1) 32 mod 18446744073709551616) 31 = 2.
Proof.
  intros n Hn. rewrite sh_zext2 by lia. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  rewrite Z.mod_small by lia. lia.
Qed.

Section SLIDEG.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctxG L WS HS LB inp nout lo r me.

Lemma fwg_slide_stageG : forall (X : deflate_state) (more : Z) (Q : machine_state -> Prop)
    (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y27 y28 y29 y30 y31 : word) (m : mem),
  FWINVG L WS HS LB inp lo r fj me X m -> fw_wf WS HS X ->
  WS + (WS - 262) <= ds_strstart X -> more = 2 * WS - ds_lookahead X - ds_strstart X ->
  (forall (mA : mem) (v1 v5 v6 v7 v10 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
     FWINVG L WS HS LB inp lo r fj me (fw_slide X WS more) mA ->
     evt psegs Q (MS (mkR v1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) v5 v6 v7 (wz (dl_As L)) y9 v10 (wz (ds_strstart X - WS)) v12 v13 v14 v15 v16 v17
                      (wz (WS + more)) y19 (wz (dl_As L + 5932)) (wz WS) (wz 3) (wz 2) (wz 261) (wz (WS - 262)) (wz 1) y27 v28 v29 v30 v31)
                  F (wz Z_FW_READ) fc None mA (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (wz more) y19 (wz (dl_As L + 5932)) (wz WS) (wz 3) (wz 2) (wz 261) (wz (WS - 262)) (wz 1) y27 y28 y29 y30 y31)
               F (wz Z_FW_SLIDE) fc None m (seg_rom psegs)).
Proof using L WS HS LB inp nout lo r fj F fc me CTX.
  intros until m. intros INV FW SS EM K. unfold Z_FW_SLIDE.
  destruct INV as (DR & SZ & DIN & FR & STK & MU & WM & MI). unfold fw_WG in MU. unfold fw_frame in FR.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY0 BEL IO DIN0]. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST].
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl _ Whs Whsr Whl _ _ Wins Wlook Wsl Wms _ _ _ _ _ _ _ _ _ _ Wpb Whb _].
  pose proof (dlay_alignG _ _ _ _ LAY0) as (AL1 & AL2 & AP2 & AH2 & AL5).
  lay_openG LAY0. pose proof BEL as BEL'. below_openG BEL'.
  open_DSTG ST. clear LAY. open_A GA. open_D GD.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Aw L, dl_Aw L + 2 * WS)] m) as MUf.
  pose proof (wmono_refl psegs m) as WMf.

  unfold dwinG in Gwin. rewrite Wws in Gwin.
  pose proof (av8_zlength (ds_window X) (2 * WS) ltac:(lia)) as LW.
  pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat WS) (Z.to_nat (WS - more)) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  destruct (u8arr_split3 _ (dl_Aw L) _ 0%nat (Z.to_nat (WS - more)) Gwin ltac:(rewrite av8_length; lia)) as (_ & O2 & O3). clear Gwin LW.
  cbn [skipn] in O2. replace (dl_Aw L + Z.of_nat 0) with (dl_Aw L) in O2 by lia.
  remember (firstn (Z.to_nat (WS - more)) (skipn (Z.to_nat WS) (av8 (ds_window X) (2 * WS)))) as src eqn:Esrc.
  assert (Lsrc : length src = Z.to_nat (WS - more)) by (rewrite Esrc, length_firstn, length_skipn, av8_length; lia).
  replace (Z.of_nat (Z.to_nat WS)) with WS in SRC by lia.
  remember (skipn (0 + Z.to_nat (WS - more)) (av8 (ds_window X) (2 * WS))) as w3 eqn:Ew3.
  assert (LO3 : Z.of_nat (length w3) = 2 * WS - (WS - more)) by (rewrite Ew3, length_skipn, av8_length; lia).
  replace (dl_Aw L + Z.of_nat 0 + Z.of_nat (Z.to_nat (WS - more))) with (dl_Aw L + (WS - more)) in O3 by lia.
  zs. zs. zs. zs. zs. rewrite ?Z.mod_small by lia.

  zstep.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (memcpy_Z (dl_Aw L) (dl_Aw L + WS) (WS - more));
                      [exact SRC| exact Lsrc| exact O2| lia| eassumption| lia| lia| lia]
                    | clear O2 SRC; post_call segs mm ] end.
  name_mem mc.
  pose proof (u8arr_join2z mc (dl_Aw L) src w3 (WS - more) ltac:(lia) PC O3) as WIN. clear PC O3 POST LO3.
  subst src w3. replace (0 + Z.to_nat (WS - more))%nat with (Z.to_nat (WS - more)) in WIN by lia.
  rewrite <- (av8_blit_down (ds_window X) (2 * WS) WS (WS - more)) in WIN by lia.
  pose proof (arr_len_blit (ds_window X) 0 (ds_window X) WS (WS - more)) as LNW. rewrite Wwl in LNW.
  remember (arr_blit (ds_window X) 0 (ds_window X) WS (WS - more)) as w' eqn:Ew'.
  pose proof (av8_zlength w' (2 * WS) ltac:(lia)) as LWF.

  zs. zs. zs. zs. zs. zs. zs.
  zs. zs. zs.

  pose proof (eq_refl (ins_clampG X WS)) as ECL. unfold ins_clampG in ECL at 1.
  destruct (Z.ltb_spec (ds_strstart X - WS) (ds_insert X)) as [CL|CL];
    [ zstep; br_false; zs | zstep; br_true ].
  all: rename ECL into EIC.
  all: rewrite EIC in GD.

  all: zs; zs; zs; rewrite Whs, Wws; do 9 zstep.
  all: rewrite (sh_p2 (dl_Ah L) HS) by lia; rewrite (sh_end2 (dl_Ah L) HS) by lia.
  all: name_mem mA; tr_groupsG MUf WMf; clear MUf WMf.
  all: pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_As L + 5881, dl_As L + 5968)] mA) as MUf;
       pose proof (wmono_refl psegs mA) as WMf.
  all: unfold dheadG, dprevG, u16arr in Ghead, Gprev; rewrite Whs in Ghead; rewrite Wws in Gprev.
  all: pose proof (av16_zlength (ds_head X) HS ltac:(lia)) as L16h0; pose proof (av16_zlength (ds_prev X) WS ltac:(lia)) as L16p0.
  all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (shloop_hG (Z.to_nat (HS - 1)) HS (ds_head X) (dl_Ah L) HS WS);
                      [lia| lia| lia| exact Ghead| exact Whl| exact Whb| assumption| lia| lia]
                    | clear Ghead; post_call segs mm ] end.
  all: rename POST into HEAD; remember (slide_hash_loop (Z.to_nat HS) (ds_head X) HS WS) as hd eqn:Ehd.
  all: assert (LNH : arr_len hd = HS) by (rewrite Ehd, slide_hash_loop_len; exact Whl).
  all: pose proof (av16_zlength hd HS ltac:(lia)) as L16h.

  all: do 10 zstep.
  all: rewrite (sh_p2 (dl_Ap L) WS) by lia; rewrite (sh_d2 WS) by lia.
  all: replace (wz (dl_Ap L + 2 + -4)) with (wz (dl_Ap L - 2)) by (f_equal; lia).
  all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (shloop_pG (Z.to_nat (WS - 1)) WS (ds_prev X) (dl_Ap L) WS WS);
                      [lia| lia| lia| exact Gprev| exact Wpl| exact Wpb| assumption| lia| lia]
                    | clear Gprev; post_call segs mm ] end.
  all: rename POST into PREV; remember (slide_hash_loop (Z.to_nat WS) (ds_prev X) WS WS) as pv eqn:Epv.
  all: assert (LNP : arr_len pv = WS) by (rewrite Epv, slide_hash_loop_len; exact Wpl).
  all: pose proof (av16_zlength pv WS ltac:(lia)) as L16p.
  (* 1.4: sw s10,28(s4) stores slid = 1 (s10 = 1, s4 = s + 5932) into dsD's junk cell h4, then the addw *)
  all: zs; zs; name_mem mF; tr_groupsG MUf WMf.
  all: apply K.
  all: rewrite (fw_slide_eqgG X WS HS more ltac:(lia) Wws Whs ltac:(lia) ltac:(lia)); rewrite <- Ehd, <- Epv.
  all: split; [split; [exact ZS|]|].
  1,3: constructor;
       [ exists hA1, hA2, hA3, hA4, hA5; unfold fw_slide4G, dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac];
         apply ms_machG; lia
       | exact GB| exact GC
       | do 5 eexists; unfold fw_slide4G, dsD_cells; dsred; close_cells GD
       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
       | unfold dwinG, fw_slide4G; dsred; rewrite Wws, <- Ew'; exact WIN
       | unfold dprevG, u16arr, fw_slide4G; dsred; rewrite Wws; exact PREV
       | unfold dheadG, u16arr, fw_slide4G; dsred; rewrite Whs; exact HEAD
       | exact Gpend
       | destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
         constructor; unfold fw_slide4G; dsred;
         [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9
         | rewrite Wws, <- Ew'; lia | rewrite Wws; exact LNP | rewrite Whs; exact LNH | exact l13]
       | unfold fw_slide4G; dsred; rewrite Wws, Whs, SZl; exact LAY0
       | exact GEO ].
  all: split; [exact SZ|].
  all: split; [exact (fw_dinG L WS HS LB inp nout lo r me CTX mF MU)|]; split; [exact FR|]; split; [exact STK|];
       split; [exact MU|]; split; [exact WM| assumption].
Qed.
End SLIDEG.

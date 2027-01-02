(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_fw_slideG — U G copy of                     at every deflateInit2 geometry, zlib 1.4 (                  ,           s1: the 1.4 UBSan fill_window slide walk at the G geometry).  REPLACE of        's 11-09 1.3.1 G edition           its helpers and geometry steps are kept; the walk is the 1.4 base's (                            ,             's hand walk) with the window, head and prev sizes as WS / HS; the statement takes the 1.4 forms where the base's do (the fj junk slot of the 1.4 FWINVG, the frame at sp - 96, s7 = 261, s8 = WS - 262, s9 = 1). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_fw_slideG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_gpureG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma sgl_land63 : forall x, 0 <= x < 9223372036854775808 -> Z.land x 9223372036854775808 = 0.
Proof.
  intros x H. change (Z.land x (2^63) = 0). apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec n 63) as [->|Hne].
  - assert (Hl : Z.log2 x < 63).
    { destruct (Z.eq_dec x 0) as [->|Hx]. { cbn. lia. } apply Z.log2_lt_pow2; lia. }
    rewrite (Z.bits_above_log2 x 63 ) by lia. reflexivity.
  - rewrite Z.pow2_bits_false by (intro e; apply Hne; symmetry; exact e). apply Bool.andb_false_r.
Qed.

Lemma sgl_xor63 : forall x, 0 <= x < 9223372036854775808 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. rewrite Z.lxor_lor by (apply sgl_land63; lia).
  pose proof (Z.add_lor_land x (9223372036854775808)) as E. rewrite (sgl_land63 x H) in E. lia.
Qed.

Lemma sgl_xor63h : forall c, 9223372036854775808 <= c < 18446744073709551616 -> Z.lxor c 9223372036854775808 = c - 9223372036854775808.
Proof.
  intros c H.
  assert (E : Z.lxor (c - 9223372036854775808) 9223372036854775808 = c) by (rewrite sgl_xor63 by lia; lia).
  assert (F2 : Z.lxor (Z.lxor (c - 9223372036854775808) 9223372036854775808) 9223372036854775808 = c - 9223372036854775808)
    by (rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r; reflexivity).
  rewrite E in F2. exact F2.
Qed.

Lemma bs_guardG : forall W bs, 0 < W < 2 ^ 31 -> - 2 ^ 62 <= bs < 2 ^ 62 ->
  Z.b2z (Z.lxor ((bs mod 18446744073709551616 - W) mod 18446744073709551616) 9223372036854775808
         <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808) = 1.
Proof.
  intros W bs HW Hb. change (2^31) with 2147483648 in HW. change (2^62) with 4611686018427387904 in Hb.
  assert (Hp : forall P Q, P < Q -> Z.b2z (P <? Q) = 1) by (intros P Q H; rewrite (proj2 (Z.ltb_lt P Q) H); reflexivity).
  apply Hp.
  destruct (Z.leb_spec 0 bs) as [B|B].
  - rewrite (Z.mod_small bs) by lia. destruct (Z.leb_spec W bs) as [C|C].
    + rewrite (Z.mod_small (bs - W)) by lia. rewrite !sgl_xor63 by lia. lia.
    + replace ((bs - W) mod 18446744073709551616) with (bs - W + 18446744073709551616) by (Z.div_mod_to_equations; lia).
      rewrite sgl_xor63h by lia. rewrite sgl_xor63 by lia. lia.
  - replace (bs mod 18446744073709551616) with (bs + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    rewrite (Z.mod_small (bs + 18446744073709551616 - W)) by lia.
    rewrite !sgl_xor63h by lia. lia.
Qed.

Ltac bsg_tac WS BS :=
  rewrite (bs_guardG WS BS) by lia;
  rewrite (sgl_xor63 WS) by lia;
  rewrite (proj2 (Z.ltb_lt 9223372036854775808 (WS + 9223372036854775808))) by lia;
  change (Z.b2z true) with 1; change (bv_eqb (wz 1) (wz 1)) with true; cbn [negb]; cbv iota.

Ltac nguard :=
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb (wz (Z.lxor (Z.b2z (Z.ltb 0 ?a)) (Z.b2z (Z.ltb ?b 1)))) (wz 0) then _ else _) _ _ _ _) =>
    rewrite (xor_guard a b) by lia; change (bv_eqb (wz 1) (wz 0)) with false; cbv iota end.

Ltac nguard2 :=
  lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_eqb (wz (Z.land ?a 1)) (wz 0)) then _ else _) _ _ _ _) =>
    rewrite (land1_mod2 a) by lia; change (bv_eqb (wz 0) (wz 0)) with true; cbn [negb]; cbv iota end.

Lemma ms_machG : forall W v, 0 <= W < 2 ^ 31 ->
  le4 (wz (bv_swrap 32 (bv_unsigned (sx32 (wz v)) - W))) = le4 (wz (wrap32 (v - W))).
Proof.
  intros W v HW. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned, wrap32_mod.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul N.sub N.of_nat Pos.of_succ_nat].
  Z.div_mod_to_equations. lia.
Qed.


(* The 1.4 base's bv_ltu helpers (geometry-free), suffixed G. *)
Lemma LTU_decG : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

Lemma LTUN_topG : forall a k, 0 <= a -> 0 <= k -> a + k < 2^64 -> bv_ltu (Z_to_bv 64 (a + k)) (Z_to_bv 64 a) = false.
Proof. intros a k Ha Hk H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. Qed.

Lemma LTU_shG : forall h A, 0 <= h -> 0 <= A -> 2*h + A < 2^64 -> bv_ltu (Z_to_bv 64 (Z.shiftl h 1 + A)) (Z_to_bv 64 A) = false.
Proof. intros h A Hh HA Hb. replace (Z.shiftl h 1 + A) with (A + 2*h) by (rewrite Z.shiftl_mul_pow2 by lia; cbn [Z.pow]; lia). apply LTUN_topG; lia. Qed.

Section SLIDE.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctxG L WS HS LB inp nout lo r me.

Lemma fwg_slide_stageG : forall (X : deflate_state) (more : Z) (Q : machine_state -> Prop)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y28 y29 y30 y31 : word) (m : mem),
  FWINVG L WS HS LB inp lo r fj me X m -> fw_wf WS HS X ->
  (WS + (WS - 262)) <= ds_strstart X -> more = (2 * WS) - ds_lookahead X - ds_strstart X ->
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall (mA : mem) (v1 v5 v6 v7 v10 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
     FWINVG L WS HS LB inp lo r fj me (fw_slide X WS more) mA ->
     evt usegs Q (MS (mkR v1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) v5 v6 v7 (wz (dl_As L)) (wz (WS + more)) v10 (wz (ds_strstart X - WS)) v12 v13 v14 v15 v16 v17
                      (wz (dl_As L + 5932)) (wz WS) (wz 3) (wz 32) y22 (wz 261) (wz (WS - 262)) (wz 1) (r_s10 r) (r_s11 r) v28 v29 v30 v31)
                  F (wz Z_FW_READ) fc None mA (seg_rom usegs))) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz more) y10 y11 y12 y13 y14 y15 y16 y17
                   (wz (dl_As L + 5932)) (wz WS) (wz 3) (wz 32) y22 (wz 261) (wz (WS - 262)) (wz 1) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
               F (wz Z_FW_SLIDE) fc None m (seg_rom usegs)).
(*                    (1.4): the 1.4 UBSan register roles (            's base note, prologue        ..       ):
   s7 = 261, s8 = w_size - 262, s9 = 1, none written again before the epilogue; y23 stays a binder so positions do not
   move.  Between Z_FW_SLIDE and Z_FW_READ the 1.4 code runs the inserted `sw s9,28(s2)` (s->slid = 1 at s + 5960): that
   cell is dsD junk, so FWINVG of the slid state still holds after it. *)
Proof using All.
  intros until m. intros INV FW SS EM BSR K. unfold Z_FW_SLIDE.
  Ltac ubx := lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb (wz (Z.lxor (Z.b2z (Z.ltb ?a ?b)) (Z.b2z (Z.ltb ?c ?d)))) _ then _ else _) _ _ _ _) => destruct (Z.ltb a b) eqn:?H1; destruct (Z.ltb c d) eqn:?H2; cbn [Z.b2z Z.lxor]; repeat match goal with H : Z.ltb _ _ = _ |- _ => first [apply Z.ltb_lt in H | apply Z.ltb_ge in H] end end.
  assert (XOR63 : forall x, 0 <= x < 2^64 -> Z.lxor x 9223372036854775808 = if x <? 9223372036854775808 then x + 9223372036854775808 else x - 9223372036854775808).
  { intros x Hx. destruct (x <? 9223372036854775808) eqn:E.
    - apply Z.ltb_lt in E. rewrite sgl_xor63 by lia. reflexivity.
    - apply Z.ltb_ge in E. rewrite sgl_xor63h by lia. reflexivity. }
  assert (SXW : forall x, 0 <= x < 2^31 -> sx32 (Z_to_bv 64 x) = Z_to_bv 64 x).
  { intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
    assert (SW : forall z, bv_swrap 32 z = (z + 2147483648) mod 4294967296 - 2147483648) by reflexivity.
    rewrite SW.
    change (2^64)%Z with 18446744073709551616%Z. Z.div_mod_to_equations. nia. }
  Ltac ck := repeat (try zs; try br_false; try (zstep; br_false)).
  assert (LTUN : forall a k, 0 <= a -> 0 <= k -> a + k < 2^64 -> bv_ltu (Z_to_bv 64 (a + k)) (Z_to_bv 64 a) = false).
  { intros a k Ha Hk H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
  destruct INV as (DR & SZ & DIN & FR & STK & MU & WM & MI). unfold fw_WG in MU. unfold fw_frame in FR.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY0 BEL IO DIN0]. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST].
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl _ Whs Whsr Whl _ _ Wins Wlook Wsl Wms _ _ _ _ _ _ _ _ _ _ Wpb Whb _].
  pose proof (dlay_alignG _ _ _ _ LAY0) as (AL1 & AL2 & AP2 & AH2 & AL5).
  pose proof (lgo_h _ _ _ _ LAY0) as BHh. pose proof (lgo_p _ _ _ _ LAY0) as BPp.
  assert (AHe : dl_Ah L mod 2 = 0) by (clear - BHh; unfold blk_ok in BHh; lia).
  assert (APe : dl_Ap L mod 2 = 0) by (clear - BPp; unfold blk_ok in BPp; lia).
  lay_openG LAY0. pose proof BEL as BEL'. below_openG BEL'.
  open_DSTG ST. clear LAY. open_A GA. open_D GD.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Aw L, dl_Aw L + 2 * WS)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.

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
  ck. ubx. all: try (exfalso; lia). all: try br_false. zs. zs. zs. rewrite ?Z.mod_small by lia.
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
  assert (WSb : 0 < WS < 2 ^ 31) by lia.
  zstep. bsg_tac WS (ds_block_start X).
  pose proof (eq_refl (ins_clampG X WS)) as ECL. unfold ins_clampG in ECL at 1.
  destruct (Z.ltb_spec (ds_strstart X - WS) (ds_insert X)) as [CL|CL];
    [ zs; zs; zs; br_false; zs | zs; zs; zs; br_true ].
  all: rename ECL into EIC.
  all: rewrite EIC in GD.
  all: pose proof (lgo_h _ _ _ _ LAY0) as (_ & AhM & _). all: pose proof (lgo_p _ _ _ _ LAY0) as (_ & ApM & _).
  all: assert (Hs1 : Z.shiftl HS 1 = 2 * HS) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  all: zs; zs; zs; rewrite ?Whs; try rewrite Wws.
  Ltac ltsh := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (Z.shiftl ?h 1 + ?A)) (wz ?A) then _ else _) _ _ _ _) =>
    rewrite (LTU_shG h A ltac:(lia) ltac:(lia) ltac:(lia)); cbv iota end.
  all: repeat ((let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_fill_window + 0x124)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p1) _ _ _ _) => fail | _ => first [zstep | nguard | nguard2 | ltsh | br_false] end)).
  all: rewrite Wws; rewrite zx32_wz by lia; rewrite Hs1; rewrite (Z.add_comm (2 * HS) (dl_Ah L)).
  all: name_mem mA; tr_groupsG MUf WMf; clear MUf WMf.
  all: pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_As L + 5881, dl_As L + 5968)] mA) as MUf;
       pose proof (wmono_refl usegs mA) as WMf.
  all: unfold dheadG, dprevG, u16arr in Ghead, Gprev; rewrite Whs in Ghead; rewrite Wws in Gprev.
  all: pose proof (av16_zlength (ds_head X) HS ltac:(lia)) as L16h0; pose proof (av16_zlength (ds_prev X) WS ltac:(lia)) as L16p0.
  all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (shloop_hG (Z.to_nat (HS - 1)) HS (ds_head X) (dl_Ah L) HS WS);
                      [lia| lia| lia| lia| exact Ghead| exact Whl| exact Whb| assumption| lia| lia]
                    | clear Ghead; post_call segs mm ] end.
  all: rename POST into HEAD; remember (slide_hash_loop (Z.to_nat HS) (ds_head X) HS WS) as hd eqn:Ehd.
  all: assert (LNH : arr_len hd = HS) by (rewrite Ehd, slide_hash_loop_len; exact Whl).
  all: pose proof (av16_zlength hd HS ltac:(lia)) as L16h.

  all: assert (Hw1 : Z.shiftl WS 1 = 2 * WS) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  all: repeat ((let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_fill_window + 0x17c)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p2) _ _ _ _) => fail | _ => first [zstep | nguard | nguard2 | ltsh | br_false] end)).
  all: rewrite Hw1; rewrite (Z.add_comm (2 * WS) (dl_Ap L)).
  all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (shloop_pG (Z.to_nat (WS - 1)) WS (ds_prev X) (dl_Ap L) WS WS);
                      [lia| lia| lia| lia| exact Gprev| exact Wpl| exact Wpb| assumption| lia| lia]
                    | clear Gprev; post_call segs mm ] end.
  all: rename POST into PREV; remember (slide_hash_loop (Z.to_nat WS) (ds_prev X) WS WS) as pv eqn:Epv.
  all: assert (LNP : arr_len pv = WS) by (rewrite Epv, slide_hash_loop_len; exact Wpl).
  all: pose proof (av16_zlength pv WS ltac:(lia)) as L16p.
  (* 1.4: Z_SH2X is the inserted `sw s9,28(s2)` (s->slid = 1, the dsD junk cell at s + 5960), then `addw s1,s3,s1`. *)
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
End SLIDE.

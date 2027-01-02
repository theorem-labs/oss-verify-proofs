(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_tr_kit Z_defl_iface Z_slow_model Z_fw_model Z_fw_kit Z_ukit Z_fw_slide Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_lmatch.
(* kr_t_Zg_fw_slide: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition fw_frame_u (r : sregs) (fj : list byte) : list cell :=
  [CB 8 fj; C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r);
   C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition FWINV_U (L : dlay) (inp : list Z) (lo : Z) (r : sregs) (fj : list byte) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ din m L inp
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -96) (fw_frame_u r fj)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -96)
  /\ munch (fw_W L lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Lemma LTU_dec : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

Lemma LTUN_top : forall a k, 0 <= a -> 0 <= k -> a + k < 2^64 -> bv_ltu (Z_to_bv 64 (a + k)) (Z_to_bv 64 a) = false.
Proof. intros a k Ha Hk H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. Qed.
Lemma LTU_sh : forall h A, 0 <= h -> 0 <= A -> 2*h + A < 2^64 -> bv_ltu (Z_to_bv 64 (Z.shiftl h 1 + A)) (Z_to_bv 64 A) = false.
Proof. intros h A Hh HA Hb. replace (Z.shiftl h 1 + A) with (A + 2*h) by (rewrite Z.shiftl_mul_pow2 by lia; cbn [Z.pow]; lia). apply LTUN_top; lia. Qed.

Section SLIDE.
Variables (L : dlay) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctx L inp nout lo r me.

Lemma fwg_slide_stage : forall (X : deflate_state) (more : Z) (Q : machine_state -> Prop)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y28 y29 y30 y31 : word) (m : mem),
  FWINV_U L inp lo r fj me X m -> fw_wf 32768 32768 X ->
  65274 <= ds_strstart X -> more = 65536 - ds_lookahead X - ds_strstart X ->
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall (mA : mem) (v1 v5 v6 v7 v10 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
     FWINV_U L inp lo r fj me (fw_slide X 32768 more) mA ->
     evt usegs Q (MS (mkR v1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) v5 v6 v7 (wz (dl_As L)) (wz (32768 + more)) v10 (wz (ds_strstart X - 32768)) v12 v13 v14 v15 v16 v17
                      (wz (dl_As L + 5932)) (wz 32768) (wz 3) (wz 32) y22 (wz 261) (wz 32506) (wz 1) (r_s10 r) (r_s11 r) v28 v29 v30 v31)
                  F (wz Z_FW_READ) fc None mA (seg_rom usegs))) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz more) y10 y11 y12 y13 y14 y15 y16 y17
                   (wz (dl_As L + 5932)) (wz 32768) (wz 3) (wz 32) y22 (wz 261) (wz 32506) (wz 1) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
               F (wz Z_FW_SLIDE) fc None m (seg_rom usegs)).
Proof using CTX nout.
  intros until m. intros INV FW SS EM BS K. unfold Z_FW_SLIDE.
  Ltac ubx := lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb (wz (Z.lxor (Z.b2z (Z.ltb ?a ?b)) (Z.b2z (Z.ltb ?c ?d)))) _ then _ else _) _ _ _ _) => destruct (Z.ltb a b) eqn:?H1; destruct (Z.ltb c d) eqn:?H2; cbn [Z.b2z Z.lxor]; repeat match goal with H : Z.ltb _ _ = _ |- _ => first [apply Z.ltb_lt in H | apply Z.ltb_ge in H] end end.
  assert (XOR63 : forall x, 0 <= x < 2^64 -> Z.lxor x 9223372036854775808 = if x <? 9223372036854775808 then x + 9223372036854775808 else x - 9223372036854775808).
  { intros x Hx. destruct (x <? 9223372036854775808) eqn:E.
    - apply Z.ltb_lt in E. rewrite sg_lx by lia. reflexivity.
    - apply Z.ltb_ge in E.
      assert (Hx' : x = Z.lxor (x - 9223372036854775808) 9223372036854775808) by (rewrite sg_lx by lia; lia).
      assert (E2 : Z.lxor (Z.lxor (x - 9223372036854775808) 9223372036854775808) 9223372036854775808 = x - 9223372036854775808) by (rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r; reflexivity).
      rewrite <- Hx' in E2. exact E2. }
  assert (SXW : forall x, 0 <= x < 2^31 -> sx32 (Z_to_bv 64 x) = Z_to_bv 64 x).
  { intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
    assert (SW : forall z, bv_swrap 32 z = (z + 2147483648) mod 4294967296 - 2147483648) by reflexivity.
    rewrite SW.
    change (2^64)%Z with 18446744073709551616%Z. Z.div_mod_to_equations. nia. }
  Ltac ck := repeat (try zs; try br_false; try (zstep; br_false)).
  assert (LTUN : forall a k, 0 <= a -> 0 <= k -> a + k < 2^64 -> bv_ltu (Z_to_bv 64 (a + k)) (Z_to_bv 64 a) = false).
  { intros a k Ha Hk H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
  destruct INV as (DR & DIN & FR & STK & MU & WM & MI). unfold fw_W in MU.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY0 BEL IO DIN0]. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. pose proof (lo_h _ LAY) as BHh; unfold blk_ok in BHh. pose proof (lo_p _ LAY) as BPp; unfold blk_ok in BPp. assert (AHe : dl_Ah L mod 2 = 0) by (clear - BHh; unfold blk_ok in BHh; lia). assert (APe : dl_Ap L mod 2 = 0) by (clear - BPp; unfold blk_ok in BPp; lia). assert (APb : 0 <= dl_Ap L /\ dl_Ap L + 65536 < 2^62) by (clear - BPp; unfold blk_ok in BPp; lia). pose proof BEL as BEL'. below_open BEL'.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ _ _ _ _ _ _ _ _ _ Wpb Whb _].
  open_DST ST. open_A GA. open_D GD.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Aw L, dl_Aw L + 65536)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  open_win Gwin.
  pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat 32768) (Z.to_nat (32768 - more)) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  destruct (u8arr_split3 _ (dl_Aw L) _ 0%nat (Z.to_nat (32768 - more)) Gwin ltac:(rewrite av8_length; lia)) as (_ & O2 & O3). clear Gwin LW.
  cbn [skipn] in O2. replace (dl_Aw L + Z.of_nat 0) with (dl_Aw L) in O2 by lia.
  remember (firstn (Z.to_nat (32768 - more)) (skipn (Z.to_nat 32768) (av8 (ds_window X) 65536))) as src eqn:Esrc.
  assert (Lsrc : length src = Z.to_nat (32768 - more)) by (rewrite Esrc, length_firstn, length_skipn, av8_length; lia).
  replace (Z.of_nat (Z.to_nat 32768)) with 32768 in SRC by lia.
  remember (skipn (0 + Z.to_nat (32768 - more)) (av8 (ds_window X) 65536)) as w3 eqn:Ew3.
  assert (LO3 : Z.of_nat (length w3) = 65536 - (32768 - more)) by (rewrite Ew3, length_skipn, av8_length; lia).
  replace (dl_Aw L + Z.of_nat 0 + Z.of_nat (Z.to_nat (32768 - more))) with (dl_Aw L + (32768 - more)) in O3 by lia.
  ck. ubx. all: try (exfalso; lia). all: try br_false. zs. zs. zs. rewrite ?Z.mod_small by lia.
  zstep.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (memcpy_Z (dl_Aw L) (dl_Aw L + 32768) (32768 - more));
                      [exact SRC| exact Lsrc| exact O2| lia| eassumption| lia| lia| lia]
                    | clear O2 SRC; post_call segs mm ] end.
  name_mem mc.
  pose proof (u8arr_join2z mc (dl_Aw L) src w3 (32768 - more) ltac:(lia) PC O3) as WIN. clear PC O3 POST LO3.
  subst src w3. replace (0 + Z.to_nat (32768 - more))%nat with (Z.to_nat (32768 - more)) in WIN by lia.
  rewrite <- (av8_blit_down (ds_window X) 65536 32768 (32768 - more)) in WIN by lia.
  pose proof (arr_len_blit (ds_window X) 0 (ds_window X) 32768 (32768 - more)) as LNW. rewrite Wwl in LNW.
  remember (arr_blit (ds_window X) 0 (ds_window X) 32768 (32768 - more)) as w' eqn:Ew'.
  pose proof (av8_zlength w' 65536 ltac:(lia)) as LWF.
  zs. zs. zs. zs. zs. zs. zs.
  zs. zs. zs.
  pose proof (eq_refl (ins_clamp X)) as ECL. unfold ins_clamp in ECL at 1.
  destruct (Z.ltb_spec (ds_strstart X - 32768) (ds_insert X)) as [CL|CL];
    [ zstep; try rewrite (XOR63 ((ds_block_start X mod 18446744073709551616 - 32768) mod 18446744073709551616) ltac:(lia)), (XOR63 (ds_block_start X mod 18446744073709551616) ltac:(lia));
      repeat match goal with |- context [Z.ltb ?a ?b] => let H := fresh "H" in destruct (Z.ltb a b) eqn:H end
    | zstep; try rewrite (XOR63 ((ds_block_start X mod 18446744073709551616 - 32768) mod 18446744073709551616) ltac:(lia)), (XOR63 (ds_block_start X mod 18446744073709551616) ltac:(lia));
      repeat match goal with |- context [Z.ltb ?a ?b] => let H := fresh "H" in destruct (Z.ltb a b) eqn:H end ].
  all: repeat match goal with H : Z.ltb _ _ = _ |- _ => first [apply Z.ltb_lt in H | apply Z.ltb_ge in H] end.
  Ltac zclosed := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in replace c with v by reflexivity end; cbv iota.
  all: try (exfalso; lia).
  all: try zclosed.
  all: try br_false.
  zstep. zstep. zstep.
  Ltac ltb_fix := repeat match goal with |- context [Z.ltb ?a ?b] => first [ rewrite (proj2 (Z.ltb_lt a b) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge a b) ltac:(lia)) ] end.
  all: try rewrite SXW by lia.
  pose proof GD as GDx. unfold rw_cells in GDx. destruct GDx as [GDc GDw].
  all: rename ECL into EIC.
  all: try (exfalso; revert H0; repeat match goal with |- context [if Z.ltb ?a ?b then _ else _] => destruct (Z.ltb a b) eqn:?E end; intros; repeat match goal with E : Z.ltb _ _ = _ |- _ => first [apply Z.ltb_lt in E | apply Z.ltb_ge in E] end; lia).
  Ltac dec_if := first [ (lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz ?a) (wz ?b) then _ else _) _ _ _ _) => try (rewrite Z.shiftl_mul_pow2 by lia); cbn [Z.pow]; lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz ?a2) (wz ?b2) then _ else _) _ _ _ _) => rewrite (LTU_dec a2 b2 ltac:(lia) ltac:(lia)) end; ltb_fix; cbn [negb]; cbv iota end)
    | (lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_eqb (wz (Z.land ?a 1)) (wz 0)) then _ else _) _ _ _ _) => rewrite (land1_mod2 a ltac:(lia)); (lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in replace c with v by reflexivity end); cbv iota end)
    |  (lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) => destruct (bv_ltu x y) eqn:?Eb; cbn [negb]; cbv iota end)
    | (lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (Z.shiftl ?h 1 + ?A)) (wz ?A) then _ else _) _ _ _ _) => rewrite (LTU_sh h A ltac:(lia) ltac:(lia) ltac:(lia)); cbv iota end)
    | (lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb (wz (Z.lxor (Z.b2z (Z.ltb ?a ?b)) (Z.b2z (Z.ltb ?c ?d)))) _ then _ else _) _ _ _ _) => ubx; try (repeat match goal with H : context [Z.shiftl _ _] |- _ => rewrite Z.shiftl_mul_pow2 in H by lia end); try (exfalso; lia); try (lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in replace c with v by reflexivity end; cbv iota) end) ].
  all: repeat dec_if.
  Ltac zcl := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in lazymatch v with true => idtac | false => idtac end; replace c with v by reflexivity; cbv iota end.
  Ltac goto := repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 93148) _ _ _ _) => fail | _ => try rewrite (land1_mod2 (dl_Ah L) ltac:(assumption)); first [ zcl | zs ]; repeat dec_if end).
  all: goto.
  all: rewrite ?Whs, ?Wws.
  all: try (exfalso; lia).
  all: replace (wz (dl_Ah L + 65534)) with (wz (dl_Ah L + 2 * (32768 - 1))) by (f_equal; lia).
  all: replace (wz (dl_Ah L + 65536 - 65534 + -4)) with (wz (dl_Ah L - 2)) by (f_equal; lia).
  all: name_mem mA; tr_groups MUf WMf; clear MUf WMf.
  all: pose proof (munch_refl [(dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536); (dl_As L + 5881, dl_As L + 5968)] mA) as MUf; pose proof (wmono_refl usegs mA) as WMf.
  all: open_u16 Ghead; open_u16 Gprev.
  all: assert (AH2 : 2 <= dl_Ah L) by (pose proof (lo_h _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  all: assert (AP2 : 2 <= dl_Ap L) by (pose proof (lo_p _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  all: try rewrite ?Whs, ?Wws.
  all: try replace (wz (32768 * 2 + dl_Ah L)) with (wz (dl_Ah L + 2 * 32768)) by (f_equal; lia).
  all: try rewrite ?Whs, ?Wws, ?Wws.
  all: try replace (wz (32768 * 2 + dl_Ah L)) with (wz (dl_Ah L + 2 * 32768)) by (f_equal; lia).
  all: try rewrite (land1_mod2 (dl_Ah L) ltac:(assumption)).
  all: lazymatch goal with |- evt _ _ (MS _ _ ?pc0 _ _ _ _) => let c := eval cbv in pc0 in idtac "PCX" c end.
  all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (shloop_h (Z.to_nat 32767) 32768 (ds_head X) (dl_Ah L)); [lia| lia| exact Ghead| exact Whl| exact Whb| assumption| lia| lia]
                    | clear Ghead; post_call segs mm ] end.
  all: rename POST into HEAD; remember (slide_hash_loop (Z.to_nat 32768) (ds_head X) 32768 32768) as hd eqn:Ehd.
  all: assert (LNH : arr_len hd = 32768) by (rewrite Ehd, slide_hash_loop_len; exact Whl).
  all: pose proof (av16_zlength hd 32768 ltac:(lia)) as L16h.
  Ltac ltc2 := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (?k + ?a)) (wz ?a) then _ else _) _ _ _ _) => rewrite (Z.add_comm k a); rewrite (LTUN_top a k ltac:(lia) ltac:(lia) ltac:(lia)); cbv iota end.
  Ltac goto2 := repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 93236) _ _ _ _) => fail | _ => try rewrite (land1_mod2 (dl_Ap L) ltac:(assumption)); first [ zcl | ltc2 | zs ]; repeat dec_if end).
  all: goto2.
  all: replace (wz (dl_Ap L + 65534)) with (wz (dl_Ap L + 2 * (32768 - 1))) by (f_equal; lia).
  all: replace (wz (dl_Ap L + -2)) with (wz (dl_Ap L - 2)) by (f_equal; lia).
  all: try replace (wz (65536 + dl_Ap L)) with (wz (dl_Ap L + 2 * 32768)) by (f_equal; lia).
  all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (shloop_p (Z.to_nat 32767) 32768 (ds_prev X) (dl_Ap L)); [lia| lia| exact Gprev| exact Wpl| exact Wpb| assumption| lia| lia]
                    | clear Gprev; post_call segs mm ] end.
  all: rename POST into PREV; remember (slide_hash_loop (Z.to_nat 32768) (ds_prev X) 32768 32768) as pv eqn:Epv.
  all: assert (LNP : arr_len pv = 32768) by (rewrite Epv, slide_hash_loop_len; exact Wpl).
  all: pose proof (av16_zlength pv 32768 ltac:(lia)) as L16p.
  all: zs; zs; name_mem mF; tr_groups MUf WMf.
  all: apply K.
  all: rewrite (fw_slide_eqg X more ltac:(lia) Wws Whs ltac:(lia)); rewrite <- Ehd, <- Epv.
  all: try (assert (EQi : ins_clamp X = ds_insert X) by (unfold ins_clamp; destruct (Z.ltb_spec (ds_strstart X - 32768) (ds_insert X)); lia); rewrite EQi).
  all: split; [split; [exact ZS|]|].
  all: first [ (constructor;
       [ exists hA1, hA2, hA3, hA4, hA5; unfold fw_slide4, dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac]; apply ms_mach
       | exact GB| exact GC
       | do 5 eexists; unfold fw_slide4, dsD_cells; dsred; close_cells GD
       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
       | unfold dwin, fw_slide4; dsred; rewrite <- Ew'; exact WIN
       | unfold dprev, u16arr, fw_slide4; dsred; exact PREV
       | unfold dhead, u16arr, fw_slide4; dsred; exact HEAD
       | exact Gpend
       | destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
         constructor; unfold fw_slide4; dsred; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9| rewrite <- Ew'; lia |exact LNP|exact LNH|exact l13]
       | exact LAY ]) | (split; [exact (fw_din L inp nout lo r me CTX mF MU)|]; split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption]) ].
  all: try (repeat match goal with H : bv_ltu (wz _) (wz _) = _ |- _ => rewrite LTU_dec in H by lia; first [apply Z.ltb_lt in H | apply Z.ltb_ge in H] end).
  all: try (first [ (unfold ins_clamp; destruct (Z.ltb_spec (ds_strstart X - 32768) (ds_insert X)); first [reflexivity | (exfalso; lia) | (f_equal; f_equal; lia)]) | (exfalso; lia) | (f_equal; f_equal; lia) ]).
Qed.
End SLIDE.

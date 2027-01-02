(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* w5u-carry (       ): U/Z_fw_high.v, source md5                                 , mover md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_memset.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_fw_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Z_fw_high: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac join_x8 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?B (Some _) ?C) ?x4 ?D) ?x2 ?E)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode B (Some v) C) x4 D) x2 E)) F (wz pcj) fc None m rom))
  end.

(* 1.4 UBSan frame (fill_window, in.dis/new.dis): 96 bytes; the 8 bytes at sp+0 are the fj local,
   s9..s0 and ra are saved at 8..88 (s9 new), so the frame cells are fj then s9 .. s0, ra. *)
Definition fw_frame_u (r : sregs) (fj : list byte) : list cell :=
  [CB 8 fj; C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r);
   C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

(* FWINV at the UBSan 1.4 frame (sp-96). (              the frozen kit's FWINV, f7 Z_fw_kit, is now at sp-96 too, with
   the same body; this copy is kept because other files name FWINV_U.) *)
Definition FWINV_U (L : dlay) (inp : list Z) (lo : Z) (r : sregs) (fj : list byte) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ din m L inp
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -96) (fw_frame_u r fj)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -96)
  /\ munch (fw_W L lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Section HIGH.
Variables (L : dlay) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctx L inp nout lo r me.

Lemma fw_high : forall (X : deflate_state)
    (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y28 y29 y30 y31 : word) (m : mem),
  FWINV_U L inp lo r fj me X m -> fw_wf 32768 32768 X ->
  evt usegs (fw_post_gen r F fc L (fill_window_high X) inp lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz (dl_As L + 5932)) y19
             y20 y21 y22 y23 y24 (wz 1) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_FW_HIGH) fc None m (seg_rom usegs)).
(*                         (hand): s9 (x25) is 1 here, not the caller's s9. The 1.4 UBSan fill_window saves s9 and sets
   `li s9,1` in its prologue (       ; s9 is the value stored into s->slid at        ); nothing else writes s9 before
   the epilogue restores it from the frame. The 1.3.1 build saved only ra, s0..s8, so the draft kept s9 = r_s9 r. *)
Proof using CTX nout.
  intros until m. intros (DR & DIN & FR & STK & MU & WM & MI) FW. unfold Z_FW_HIGH. unfold fw_W in MU.
  assert (FWI : FWINV L inp lo r fj me X m).
  { unfold FWINV. exact (conj DR (conj DIN (conj FR (conj STK (conj MU (conj WM MI)))))). }
  destruct CTX as [LOsp SP16 LAY0 BEL IO DIN0]. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. pose proof BEL as BEL'. below_open BEL'.
  destruct FW as [Wws _ Wwl Wwsz _ _ _ _ _ _ _ Wins Wlook Wsl _ _ Whw _ _ _ _ _ _ _ _ _ _ _].
  open_DST ST. open_A GA. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968); (dl_Aw L, dl_Aw L + DS_WIN)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  unfold Z_FW_EPI.
  zs. zs.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  {   rewrite (fwh_none X) by lia. apply (fw_epi L inp nout lo r fj F fc me CTX X). exact FWI. }
  zs. zs. zs.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  -
    zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    {   rewrite (fwh_c X) by (unfold WIN_INIT, MAX_MATCH; lia). apply (fw_epi L inp nout lo r fj F fc me CTX X). exact FWI. }
    zs. zs.
    zstep. if_cases Kc1; zify_cond Kc1; rewrite ?unsigned_lit in Kc1 by lia.
    { exfalso; lia. }
    zs. zs. zs.
    zstep. if_cases Kc2; zify_cond Kc2; rewrite ?unsigned_lit in Kc2 by lia.
    { exfalso.
      assert (E1 : (0 <? dl_Aw L) = true) by (apply Z.ltb_lt; lia).
      assert (E2 : (ds_high_water X + dl_Aw L <? 1) = false) by (apply Z.ltb_ge; lia).
      rewrite E1, E2 in Kc2. vm_compute in Kc2. discriminate Kc2. }
    zs. zs.
    assert (IB : fwh_init_b X = (if ds_window_size X - ds_high_water X <? ds_lookahead X + ds_strstart X + 258 - ds_high_water X
                                 then ds_window_size X - ds_high_water X else ds_lookahead X + ds_strstart X + 258 - ds_high_water X)).
    { unfold fwh_init_b, WIN_INIT, MAX_MATCH. cbv zeta. rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)). reflexivity. }
    zstep. eapply (evt_cut usegs (fun ms' => ms' = _)).
    { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
      - replace (wz (ds_lookahead X + ds_strstart X + 258 - ds_high_water X)) with (wz (fwh_init_b X))
          by (f_equal; rewrite IB; destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_lookahead X + ds_strstart X + 258 - ds_high_water X)); lia).
        apply evt_done. reflexivity.
      - zstep. apply evt_done.
        replace (wz (ds_window_size X - ds_high_water X)) with (wz (fwh_init_b X))
          by (f_equal; rewrite IB; destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_lookahead X + ds_strstart X + 258 - ds_high_water X)); lia).
        reflexivity. }
    intros ms' ->.
    assert (RIB : 0 <= fwh_init_b X /\ ds_high_water X + fwh_init_b X <= ds_window_size X) by (rewrite IB; destruct (ds_window_size X - ds_high_water X <? ds_lookahead X + ds_strstart X + 258 - ds_high_water X) eqn:E4; cbn; [apply Z.ltb_lt in E4 | apply Z.ltb_ge in E4]; lia).
    clear IB. assert (RI1 : 0 <= fwh_init_b X) by lia. assert (RI2 : ds_high_water X + fwh_init_b X <= 65536) by lia. assert (RI3 : 0 <= ds_high_water X) by lia.
    zs. zs. zs. rewrite ?Z.mod_small by lia.
    open_win Gwin.
    destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat (ds_high_water X)) (Z.to_nat (fwh_init_b X)) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
    assert (LO1 : length (firstn (Z.to_nat (ds_high_water X)) (av8 (ds_window X) 65536)) = Z.to_nat (ds_high_water X)) by (rewrite length_firstn, av8_length; lia).
    assert (LO3 : length (skipn (Z.to_nat (ds_high_water X) + Z.to_nat (fwh_init_b X)) (av8 (ds_window X) 65536)) = (Z.to_nat 65536 - Z.to_nat (ds_high_water X) - Z.to_nat (fwh_init_b X))%nat)
      by (rewrite length_skipn, av8_length; lia).
    replace (dl_Aw L + Z.of_nat (Z.to_nat (ds_high_water X))) with (ds_high_water X + dl_Aw L) in O2 by lia.
    zstep.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := ds_high_water X + dl_Aw L) (C := 0) (N := fwh_init_b X); [exact O2| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
    name_mem mc.
    replace (ds_high_water X + dl_Aw L) with (dl_Aw L + Z.of_nat (Z.to_nat (ds_high_water X))) in POST by lia.
    pose proof (u8arr_join3k mc (dl_Aw L) _ _ _ _ _ LO1 O1 POST O3) as WIN. clear O1 POST O3 LO1 LO3.
    change (Z_to_bv 8 (0 mod 256)) with (Z_to_bv 8 0) in WIN.
    replace (Z.to_nat (ds_high_water X) + Z.to_nat (fwh_init_b X))%nat with (Z.to_nat (ds_high_water X + fwh_init_b X)) in WIN by lia.
    rewrite <- (av8_fill0 (ds_window X) 65536 (ds_high_water X) (fwh_init_b X)) in WIN by lia.
    assert (LWF : Z.of_nat (length (av8 (arr_fill (ds_window X) (ds_high_water X) (fwh_init_b X) 0) 65536)) = 65536) by (rewrite av8_length; lia).
    zs. zs. zs.
    name_mem mF. tr_groups MUf WMf.
    rewrite (fwh_b X) by (unfold WIN_INIT, MAX_MATCH; lia).
    apply (fw_epi L inp nout lo r fj F fc me CTX). split; [split|].
    + unfold dzs. dsred. exact ZS.
    + constructor.
      * do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
      * exact GB. * exact GC.
      * do 5 eexists. unfold dsD_cells. dsred. close_cells GD.
      * exact Glt. * exact Gdt. * exact Gbt. * exact Gblc. * exact Gheap. * exact Gdep.
      * unfold dwin. dsred. exact WIN.
      * exact Gprev. * exact Ghead. * exact Gpend.
      * destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
        constructor; dsred; rewrite ?arr_len_fill; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact l10|exact l11|exact l12|exact l13].
      * exact LAY.
    + split; [exact (fw_din L inp nout lo r me CTX mF MU)|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
  -
    zs. zs.
    zstep. if_cases Kd1; zify_cond Kd1; rewrite ?unsigned_lit in Kd1 by lia.
    { exfalso; lia. }
    zstep. if_cases Kd2; zify_cond Kd2; rewrite ?unsigned_lit in Kd2 by lia.
    { exfalso; lia. }
    zstep. if_cases Kd3; zify_cond Kd3; rewrite ?unsigned_lit in Kd3 by lia.
    { exfalso; lia. }
    zs. zs.
    assert (IA : fwh_init_a X = (if 258 <? ds_window_size X - (ds_lookahead X + ds_strstart X) then 258 else ds_window_size X - (ds_lookahead X + ds_strstart X))).
    { unfold fwh_init_a, WIN_INIT, MAX_MATCH. cbv zeta. rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)). reflexivity. }
    zstep. eapply (evt_cut usegs (fun ms' => ms' = _)).
    { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
      - replace (wz (ds_window_size X - (ds_lookahead X + ds_strstart X))) with (wz (fwh_init_a X))
          by (f_equal; rewrite IA; destruct (Z.ltb_spec 258 (ds_window_size X - (ds_lookahead X + ds_strstart X))); lia).
        apply evt_done. reflexivity.
      - zstep. apply evt_done.
        replace (wz 258) with (wz (fwh_init_a X))
          by (f_equal; rewrite IA; destruct (Z.ltb_spec 258 (ds_window_size X - (ds_lookahead X + ds_strstart X))); lia).
        reflexivity. }
    intros ms' ->.
    assert (RIA : 0 <= fwh_init_a X /\ ds_lookahead X + ds_strstart X + fwh_init_a X <= ds_window_size X)
      by (rewrite IA; destruct (Z.ltb_spec 258 (ds_window_size X - (ds_lookahead X + ds_strstart X))); lia).
    clear IA. assert (RI1 : 0 <= fwh_init_a X) by lia. assert (RI2 : ds_lookahead X + ds_strstart X + fwh_init_a X <= 65536) by lia.
    assert (RI3 : 0 <= ds_lookahead X + ds_strstart X) by lia.
    zs. zs.
    open_win Gwin.
    destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat (ds_lookahead X + ds_strstart X)) (Z.to_nat (fwh_init_a X)) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
    assert (LO1 : length (firstn (Z.to_nat (ds_lookahead X + ds_strstart X)) (av8 (ds_window X) 65536)) = Z.to_nat (ds_lookahead X + ds_strstart X)) by (rewrite length_firstn, av8_length; lia).
    assert (LO3 : length (skipn (Z.to_nat (ds_lookahead X + ds_strstart X) + Z.to_nat (fwh_init_a X)) (av8 (ds_window X) 65536))
                  = (Z.to_nat 65536 - Z.to_nat (ds_lookahead X + ds_strstart X) - Z.to_nat (fwh_init_a X))%nat)
      by (rewrite length_skipn, av8_length; lia).
    replace (dl_Aw L + Z.of_nat (Z.to_nat (ds_lookahead X + ds_strstart X))) with (ds_lookahead X + ds_strstart X + dl_Aw L) in O2 by lia.
    zstep.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := ds_lookahead X + ds_strstart X + dl_Aw L) (C := 0) (N := fwh_init_a X); [exact O2| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
    name_mem mc.
    replace (ds_lookahead X + ds_strstart X + dl_Aw L) with (dl_Aw L + Z.of_nat (Z.to_nat (ds_lookahead X + ds_strstart X))) in POST by lia.
    pose proof (u8arr_join3k mc (dl_Aw L) _ _ _ _ _ LO1 O1 POST O3) as WIN. clear O1 POST O3 LO1 LO3.
    change (Z_to_bv 8 (0 mod 256)) with (Z_to_bv 8 0) in WIN.
    replace (Z.to_nat (ds_lookahead X + ds_strstart X) + Z.to_nat (fwh_init_a X))%nat with (Z.to_nat ((ds_strstart X + ds_lookahead X) + fwh_init_a X)) in WIN by lia.
    replace (Z.to_nat (ds_lookahead X + ds_strstart X)) with (Z.to_nat (ds_strstart X + ds_lookahead X)) in WIN by lia.
    rewrite <- (av8_fill0 (ds_window X) 65536 (ds_strstart X + ds_lookahead X) (fwh_init_a X)) in WIN by lia.
    assert (LWF : Z.of_nat (length (av8 (arr_fill (ds_window X) (ds_strstart X + ds_lookahead X) (fwh_init_a X) 0) 65536)) = 65536) by (rewrite av8_length; lia).
    zs. zs. zs.
    name_mem mF. tr_groups MUf WMf.
    rewrite (fwh_a X) by (unfold WIN_INIT, MAX_MATCH; lia).
    apply (fw_epi L inp nout lo r fj F fc me CTX). split; [split|].
    + unfold dzs. dsred. exact ZS.
    + constructor.
      * do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
      * exact GB. * exact GC.
      * do 5 eexists. unfold dsD_cells. dsred. close_cells GD.
      * exact Glt. * exact Gdt. * exact Gbt. * exact Gblc. * exact Gheap. * exact Gdep.
      * unfold dwin. dsred. exact WIN.
      * exact Gprev. * exact Ghead. * exact Gpend.
      * destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
        constructor; dsred; rewrite ?arr_len_fill; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact l10|exact l11|exact l12|exact l13].
      * exact LAY.
    + split; [exact (fw_din L inp nout lo r me CTX mF MU)|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.
End HIGH.

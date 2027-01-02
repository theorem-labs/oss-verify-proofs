(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         geometry unit g-Z_slow_dist2G: prove each frozen W5R/P/ZGS_slow.v statement below (mmap-port template r2; the old
   script of W5R/P/Z_slow_dist2.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                      md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_slow_dist2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt a3df5c9b0b6f9762fc100c81c2ebf0eb *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefFlushBlk13
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2
  ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (
  applier): winner W5R/P/Z_dkitG.v *)

Ltac close_lensGs LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; FillWinModel.dsred; rewrite ?arr_len_set;
  [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

Lemma rod_dist_code_rt : forall m, mem_inv psegs m -> bytes_at psegs m 72328 (av8 dist_code_a 512).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity]. Qed.

Lemma slow_dexitG : slow_dexit_stmtG.
Proof.
  unfold slow_dexit_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q Xf sn se
    y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 m SI Rsn Rse KH0 KA0.
  destruct SI as (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  do 4 zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : SINVG L WS HS LB flush rest0 lo r me (exit_st Xf) mB).
  { split; [split|].
    - exact ZS.
    - unfold exit_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
    - split; [exact SZ|].
      split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 KB). exact SI'.
  - unfold KAG in KA0. replace (wz (ds_strstart Xf + 1)) with (wz (ds_strstart (exit_st Xf))) by reflexivity.
    eapply (KA0 KB). exact SI'.
Qed.

Lemma slow_insG : slow_ins_stmtG.
Proof.
  unfold slow_ins_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX n Q X mi v11 v12
    HI PLn N1 N258 SSn MI0 MI2 KEXIT.
  revert Q X mi v11 v12 HI PLn N1 N258 SSn MI0 MI2 KEXIT.
  induction n as [|n IH]; intros Q X mi v11 v12 HI PLn N1 N258 SSn MI0 MI2 KEXIT; [lia|].
  unfold KINSG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct (ILI_stepG WS HS X mi HI) as (HI' & ESS' & EPL').
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & HH).
  pose proof CTX as CTX0. destruct CTX0 as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.

  assert (FIN : forall (a1 a5 a6 a7 a15 a16 a17 a18 a19 a25 a28 a29 a30 a31 : word) (mm : mem),
    SINVG L WS HS LB flush rest0 lo r me (insl_st X mi) mm ->
    evt psegs Q (MS (slowR L r a1 a5 a6 a7 (wz flush) (wz (ds_strstart X + 1 + 1)) v11 v12 (wz mi) (wz (ds_prev_length X - 1 + -1)) a15 a16 a17 a18 a19 a25 a28 a29 a30 a31)
                    F (wz 0x1a808) fc None mm (seg_rom psegs))).
  { intros until mm. intros SI'. unfold slowR. zstep.
    if_cases KX; zify_cond KX.
    -
      assert (N0 : n = 0%nat) by (rewrite PLn in KX; Z.div_mod_to_equations; lia).
      subst n. rewrite (slow_insert_last X mi PLn) in KEXIT. unfold slowR in KEXIT.
      replace (wz (ds_strstart X + 2)) with (wz (ds_strstart (insl_st X mi) + 1)) by (rewrite ESS'; f_equal; lia).
      eapply KEXIT. exact SI'.
    -
      assert (N1' : (1 <= n)%nat) by (rewrite PLn in KX; Z.div_mod_to_equations; lia).
      destruct n as [|n']; [lia|].
      rewrite (slow_insert_more n' X mi PLn) in KEXIT.
      replace (wz (ds_strstart X + 2)) with (wz (ds_strstart (insl_st X mi) + 1)) by (rewrite ESS'; f_equal; lia).
      replace (wz (ds_prev_length X - 1 + -1)) with (wz (ds_prev_length (insl_st X mi) - 1)) by (rewrite EPL'; f_equal; lia).
      eapply (IH Q (insl_st X mi) mi v11 v12 HI'); [rewrite EPL', PLn; lia| lia| lia| rewrite ESS'; lia| exact MI0| exact MI2| exact KEXIT| exact SI']. }
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mA) as MUf.
  pose proof (wmono_refl psegs mA) as WMf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUs.
  zs. zstep.
  if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
  -
    do 3 zs. name_mem mB. clear MUf.
    tr_groupsG MUs WMf.
    eapply FIN.
    unfold insl_st. replace (ds_strstart X + 1 <=? mi) with false by (symmetry; apply Z.leb_gt; lia).
    split; [split|].
    + exact ZS.
    + constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
    + split; [exact SZ|].
      split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUs WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
  -
    name_mem mS.
    assert (GwinS : dwinG mS L X) by (apply (dwinG_munch mA mS L X _ Gwin MUs WMf); [lia | cbn [disjoint_from]; slia]).
    assert (GprevS : dprevG mS L X) by (apply (dprevG_munch mA mS L X _ Gprev MUs WMf); [lia | cbn [disjoint_from]; slia]).
    assert (GheadS : dheadG mS L X) by (apply (dheadG_munch mA mS L X _ Ghead MUs WMf); [lia | cbn [disjoint_from]; slia]).
    clear Gwin Gprev Ghead MUs. rename GwinS into Gwin. rename GprevS into Gprev. rename GheadS into Ghead.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mS) as MUg.
    pose proof (wmono_refl psegs mS) as WMg.
    open_u16G Gprev. open_u16G Ghead.
    pose proof (lng_prev _ LENS) as Lprev. pose proof (lng_head _ LENS) as Lhead.
    do 8 zs. rewrite ?Z.mod_small by lia.
    zs.
    ld8 Gwin (ds_window X) (2 * ds_w_size X) (dl_Aw L) (ds_strstart X + 3) ltac:(apply Rwb; lia).
    zs. zs. zs. zs. zs. zs.
    rewrite (hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) by lia.
    pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3)) ltac:(lia)) as Rhv.
    remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) as h eqn:Eh.
    zs. zs. rewrite (shl32_shr31 h) by lia. zs.
    pose proof (u16arr_read psegs _ (dl_Ah L) (av16 (ds_head X) (ds_hash_size X)) h (wz (arr_get (ds_head X) h)) (wa (dl_Ah L + 2 * h)) Ghead
                  (av16_nth (ds_head X) (ds_hash_size X) h ltac:(lia)) ltac:(lia) eq_refl) as RD.
    zs. clear RD.
    pose proof (Rhb h ltac:(lia)) as Rhh.
    zs. zs.
    rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
    pose proof (LmatchModel.land_upper_both (ds_strstart X + 1) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land (ds_strstart X + 1) (ds_w_mask X)) as pi eqn:Epi.
    zs.
    st16 Gprev (ds_prev X) (ds_w_size X) (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(apply le2_sx16_wz; exact Rhh).
    st16 Ghead (ds_head X) (ds_hash_size X) (dl_Ah L) h (wrap16 (ds_strstart X + 1)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
    do 4 zs. name_mem mB.
    tr_groupsG MUf WMf. tr_groupsG MUg WMg.
    eapply FIN.
    unfold insl_st. replace (ds_strstart X + 1 <=? mi) with true by (symmetry; apply Z.leb_le; lia).
    subst h pi. replace (ds_strstart X + 3) with (ds_strstart X + 1 + 2) in * by lia.
    split; [split|].
    + exact ZS.
    + unfold RefDeflSlow2.ins_str. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensGs LENS | exact LAY1 | exact GEO].
    + split; [exact SZ|].
      split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma d_code_idx : forall dd, d_code dd = arr_get dist_code_a (if dd <? 256 then dd else 256 + Z.shiftr dd 7).
Proof. intros dd. unfold d_code. destruct (dd <? 256); reflexivity. Qed.

Lemma slow_tdist2G : slow_tdist2_stmtG.
Proof.
  unfold slow_tdist2_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q S dd w12
    y1 y5 y6 y7 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 m SI EDD Rdd Rss Rla Rpl PLLA RSL Rsn Rse Rdfc HK.
  destruct SI as (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  apply box in EDD. pose proof CTX as CTX1.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD. open_ct Gdt.
  pose proof (lng_dtf _ LENS) as Ldtf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zs. zstep.
  eapply (evt_cut psegs (fun ms' => ms' = _)).
  { if_cases KDD; zify_cond KDD; rewrite ?unsigned_lit in KDD by lia.
    -
      zs. zs. rewrite (unbox _ EDD).
      replace (wz dd) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) at 1 by (replace (dd <? 256) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      apply evt_done. reflexivity.
    - zs. zs. zs. zs.
      replace (Z.land ((dd ≫ 7 + 256) mod 18446744073709551616) 65535) with (if dd <? 256 then dd else 256 + Z.shiftr dd 7).
      2:{ replace (dd <? 256) with false by (symmetry; apply Z.ltb_ge; lia).
          change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
          rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. change (2^64) with 18446744073709551616. change (2^16) with 65536.
          Z.div_mod_to_equations. lia. }
      apply evt_done. reflexivity. }
  intros ms' ->.
  assert (Rdci : 0 <= (if dd <? 256 then dd else 256 + Z.shiftr dd 7) < 512).
  { destruct (Z.ltb_spec dd 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. Z.div_mod_to_equations. lia. }
  pose proof (d_code_idx dd) as EDC.
  remember (if dd <? 256 then dd else 256 + Z.shiftr dd 7) as dci eqn:Edci. clear Edci.
  assert (RLA0 : relro_clean mA) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX1); unfold slow_WG; exact MU).
  (* 1.4: _dist_code is file-static, addressed pc-relative (auipc + add): no GOT read *)
  zs. clear RLA0.
  do 4 zs.
  pose proof (rod_dist_code_rt _ MI) as TDC.
  ld8ro TDC dist_code_a 512 72328 dci dc Edc ltac:(pose proof (dist_code_range dci Rdci); lia).
  clear TDC. pose proof (dist_code_range dci Rdci) as Rdc30. rewrite <- Edc in Rdc30. rewrite <- EDC in Edc.
  do 5 zs.
  replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read psegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc S) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs. zs. zs.
  ct_store_fc Gdt (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc S) dc + 1))
    ltac:(first [apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).
  do 6 zs. name_mem mB.
  tr_groupsG MUf WMf.
  subst dc. unfold KINSG in HK. unfold slowR in HK.
  replace (wz (ds_strstart S + ds_lookahead S + -3)) with (wz (ds_strstart S + ds_lookahead S - 3)) by (f_equal; lia).
  replace (wz (ds_strstart S + 1)) with (wz (ds_strstart (dist2_st (sdist2 S (d_code dd))) + 1)) by reflexivity.
  replace (wz (ds_prev_length S + -3)) with (wz (ds_prev_length (dist2_st (sdist2 S (d_code dd))) - 1)) by (unfold dist2_st, sdist2; dsred; f_equal; lia).
  eapply HK.
  split; [split|].
  - exact ZS.
  - unfold dist2_st, sdist2. constructor;
      [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensGs LENS | exact LAY1 | exact GEO].
  - split; [exact SZ|].
    split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

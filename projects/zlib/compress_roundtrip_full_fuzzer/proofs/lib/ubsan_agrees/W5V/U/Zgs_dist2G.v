(** * W5V.U.Zgs_dist2G — U G copy of                   at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                   md5                                  *)
(*                   (u5/gfix30):             's generator output          (ho-dist3-walkc) + u5/splice/slowins.sed
   (slow_insG at G: ILIG WS HS / ILI_stepG, window bounds 2 * WS, prev / head at WS / HS, the G munch lemmas, the u16
   arrays reopened at WS / HS) + u5/splice/sinvsz.sed (SINVG's dszG conjunct in the 4 closers). *)
(* w5u-carry (       ): U/Zgs_dist2.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_cb1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zgs_dist1G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel LmatchModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_dist2: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma land1_modG : forall a : Z, 0 <= a -> Z.land a 1 = a mod 2.
Proof. intros a Ha. replace 1 with (Z.ones 1) by reflexivity. rewrite Z.land_ones by lia. reflexivity. Qed.

Section DIST2.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Definition KINSG (Q : machine_state -> Prop) (T : deflate_state) (mi : Z) (v11 v12 : word) : Prop :=
  forall (y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r fj me T m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart T + 1)) v11 v12 (wz mi) (wz (ds_prev_length T - 1)) y15 y16 y17 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x3c4)%Z)) fc None m' (seg_rom usegs)).





Lemma d_code_idxG : forall dd, d_code dd = arr_get dist_code_a (if dd <? 256 then dd else 256 + Z.shiftr dd 7).
Proof. intros dd. unfold d_code. destruct (dd <? 256); reflexivity. Qed.

Lemma slow_tdist2G : forall (Q : machine_state -> Prop) (S : deflate_state) (dd : Z)
    (y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r fj me S m ->
  0 <= dd < 32768 ->
  0 <= ds_strstart S <= 65536 -> 1 <= ds_lookahead S <= 65536 -> 3 <= ds_prev_length S <= 258 -> ds_prev_length S - 1 <= ds_lookahead S ->
  3 <= ds_strstart S + ds_lookahead S <= 65536 -> 0 <= ds_sym_next S < 2^18 -> 0 <= ds_sym_end S < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc S) i < 65536) ->
  KINSG Q (dist2_st (sdist2 S (d_code dd))) (ds_strstart S + ds_lookahead S - 3) (wz (ds_sym_next S)) (wz (ds_sym_end S)) ->
  evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart S)) (wz (ds_lookahead S)) (wz (symaddr Symbols.Ubsan.s__dist_code)) (wz dd) (wz (dd * 281474976710656)) y15 y16 y17 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x334)%Z)) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros until m. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) Rdd Rss Rla Rpl PLLA RSL Rsn Rse Rdfc HK. pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_ct Gdt.
  pose proof (lng_dtf _ LENS) as Ldtf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zstep.
  eapply (evt_cut usegs (fun ms' => ms' = _)).
  { if_cases KDD; zify_cond KDD; rewrite ?unsigned_lit in KDD by lia.
    - zs. zs.
      replace (bv_ltu (wz 18446744073709479287) (wz dd)) with false; [cbv iota | symmetry; br_norm; apply Z.ltb_ge; lia].
      replace (wz dd) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) at 1 by (replace (dd <? 256) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      apply evt_done. reflexivity.
    - assert (SH : (dd * 281474976710656) ≫ 55 = Z.shiftr dd 7).
      { rewrite Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia. change (2^55) with 36028797018963968. change (2^7) with 128.
        replace 36028797018963968 with (281474976710656 * 128) by reflexivity. rewrite Z.mul_comm. rewrite Z.div_mul_cancel_l by lia. reflexivity. }
      assert (Hs7 : 0 <= Z.shiftr dd 7 < 256) by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      zs. zs. zs. zs.
      replace (bv_ltu (wz 18446744073709479287) (wz ((dd * 281474976710656) ≫ 55 + 256))) with false; [cbv iota | symmetry; rewrite SH; br_norm; apply Z.ltb_ge; lia].
      rewrite SH.
      replace (wz (Z.shiftr dd 7 + 256)) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) by (replace (dd <? 256) with false by (symmetry; apply Z.ltb_ge; lia); rewrite Z.add_comm; reflexivity).
      apply evt_done. reflexivity. }
  intros ms' ->.
  assert (Rdci : 0 <= (if dd <? 256 then dd else 256 + Z.shiftr dd 7) < 512).
  { destruct (Z.ltb_spec dd 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. Z.div_mod_to_equations. lia. }
  pose proof (d_code_idxG dd) as EDC.
  remember (if dd <? 256 then dd else 256 + Z.shiftr dd 7) as dci eqn:Edci. clear Edci.
  zs.
  assert (MIB : mem_inv usegs _) by eassumption.
  pose proof (rod_dist_code _ MIB) as TDC. unfold Z_DIST_CODE in TDC.
  ld8ro TDC dist_code_a 512 (symaddr Symbols.Ubsan.s__dist_code) dci dc Edc ltac:(pose proof (dist_code_range dci Rdci); lia).
  clear TDC. pose proof (dist_code_range dci Rdci) as Rdc30. rewrite <- Edc in Rdc30. rewrite <- EDC in Edc.
  repeat first [br_false | zs].
  replace (bv_ltu (wz (18446744073709551615 - (dl_As L + 2504))) (wz (dc ≪ 2))) with false; [cbv iota | symmetry; br_norm; rewrite Z.shiftl_mul_pow2 by lia; rewrite unsigned_lit by lia; apply Z.ltb_ge; lia].
  repeat first [br_false | zs].
  replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc S) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs. zs. zs.
  ct_store_fc Gdt (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc S) dc + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).
  do 6 zs. name_mem mB.
  tr_groupsG MUf WMf.
  do 6 zs.
  subst dc. unfold KINSG in HK. unfold slowR in HK.
  try replace (wz (ds_strstart S + ds_lookahead S + -3)) with (wz (ds_strstart S + ds_lookahead S - 3)) by (f_equal; lia).
  try replace (wz (ds_strstart S + 1)) with (wz (ds_strstart (dist2_st (sdist2 S (d_code dd))) + 1)) by reflexivity.
  try replace (wz (ds_prev_length S + -3)) with (wz (ds_prev_length (dist2_st (sdist2 S (d_code dd))) - 1)) by (unfold dist2_st, sdist2; dsred; f_equal; lia).
  eapply HK.
  split; [split|].
  - exact ZS.
  -     unfold dist2_st, sdist2. constructor;
      [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
  - split; [first [exact SZ | (unfold dszG in *; dsred; exact SZ) | (unfold dszG in *; cbn; exact SZ)]|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.


Ltac at_pcZG p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.

Lemma slow_insG : forall (n : nat) (Q : machine_state -> Prop) (X : deflate_state) (mi : Z) (v11 v12 : word),
  ILIG WS HS X -> ds_prev_length X = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 -> ds_strstart X + Z.of_nat n + 1 <= 2 * WS -> 0 <= mi -> mi + 2 < 2 * WS ->
  (forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     SINVG L WS HS LB flush rest0 lo r fj me (deflate_slow_insert n X mi) m' ->
     evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart (deflate_slow_insert n X mi) + 1)) v11 v12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                     F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x5c4)%Z)) fc None m' (seg_rom usegs))) ->
  KINSG Q X mi v11 v12.
Proof using HFL CTX inp.
  induction n as [|n IH]; intros Q X mi v11 v12 HI PLn N1 N258 SSn MI0 MI2 KEXIT; [lia|].
  unfold KINSG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct (ILI_stepG WS HS X mi HI) as (HI' & ESS' & EPL').
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  pose proof CTX as CTX0. destruct CTX0 as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.

  assert (FIN : forall (a1 a5 a6 a7 a15 a16 a17  a28 a29 a30 a31 : word) (mm : mem),
    SINVG L WS HS LB flush rest0 lo r fj me (insl_st X mi) mm ->
    evt usegs Q (MS (slowR L flush r a1 a5 a6 a7 (wz (ds_strstart X + 1 + 1)) v11 v12 (wz mi) (wz (ds_prev_length X - 1 + -1)) a15 a16 a17  a28 a29 a30 a31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x3c0)%Z)) fc None mm (seg_rom usegs))).
  { intros until mm. intros SI'. unfold slowR.
    zstep.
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
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUs.
  zs. zs.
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
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
    + split; [first [exact SZ | (unfold dszG in *; dsred; exact SZ) | (unfold dszG in *; cbn; exact SZ)]|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUs WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
  -
    name_mem mS.
    assert (GwinS : dwinG mS L X) by (apply (dwinG_munch mA mS L X _ Gwin MUs WMf); [lia | cbn [disjoint_from]; slia]).
    assert (GprevS : dprevG mS L X) by (apply (dprevG_munch mA mS L X _ Gprev MUs WMf); [lia | cbn [disjoint_from]; slia]).
    assert (GheadS : dheadG mS L X) by (apply (dheadG_munch mA mS L X _ Ghead MUs WMf); [lia | cbn [disjoint_from]; slia]).
    clear Gwin Gprev Ghead MUs. rename GwinS into Gwin. rename GprevS into Gprev. rename GheadS into Ghead.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mS) as MUg. pose proof (wmono_refl usegs mS) as WMg.
    open_u16G Gprev. open_u16G Ghead. rewrite SZw0 in Gprev. rewrite SZh0 in Ghead.
    pose proof (av16_zlength (ds_prev X) WS ltac:(lia)) as LPv. pose proof (av16_zlength (ds_head X) HS ltac:(lia)) as LHv.
    pose proof (lng_prev _ LENS) as Lprev. pose proof (lng_head _ LENS) as Lhead.
    repeat first [br_false | zs].
    assert (Hw0 : 0 < dl_Aw L) by lia.
    assert (Hw1 : Z.b2z (0 <? dl_Aw L) = 1) by (replace (0 <? dl_Aw L) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    assert (Hw2 : Z.b2z (dl_Aw L + (ds_strstart X + 3) mod 4294967296 <? 1) = 0) by (replace (dl_Aw L + (ds_strstart X + 3) mod 4294967296 <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite Hw1, Hw2.
    br_false.
    repeat first [br_false | zs].
    rewrite ?Z.mod_small by lia.
    ld8 Gwin (ds_window X) (2 * ds_w_size X) (dl_Aw L) (ds_strstart X + 3) ltac:(apply Rwb; lia).
    zs. zs. zs. zs. zs. zs.
    rewrite (hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) by lia.
    pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3)) ltac:(lia)) as Rhv.
    remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) as h eqn:Eh.
    zs. zs. rewrite (shl32_shr31 h) by lia. zs.
    pose proof (u16arr_read usegs _ (dl_Ah L) (av16 (ds_head X) HS) h (wz (arr_get (ds_head X) h)) (wa (dl_Ah L + 2 * h)) Ghead
                  (av16_nth (ds_head X) HS h ltac:(lia)) ltac:(lia) eq_refl) as RD.
    zstep. br_false. zs.
    pose proof (Rhb h ltac:(lia)) as Rhh.
    zs. zs.
    try rewrite Z.shiftl_mul_pow2 by lia. try change (2^1) with 2. try rewrite (Z.mul_comm _ 2).
    pose proof (LmatchModel.land_upper_both (ds_strstart X + 1) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land (ds_strstart X + 1) (ds_w_mask X)) as pi eqn:Epi.
    zs.
    assert (HA0 : 0 < dl_Ah L) by lia.
    assert (HA1 : Z.b2z (0 <? dl_Ah L) = 1) by (replace (0 <? dl_Ah L) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    assert (HA2 : Z.b2z (dl_Ah L + 2 * h <? 1) = 0) by (replace (dl_Ah L + 2 * h <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite HA1, HA2.
    br_false.
    pose proof (lgo_h _ _ _ _ LAY) as HAh. unfold blk_ok in HAh.
    assert (HA3 : Z.land (dl_Ah L + 2 * h) 1 = 0) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2^1) with 2; lia).
    repeat first [rewrite HA3 | br_false | zs].
    assert (Hpi : 0 <= pi) by (rewrite Epi; apply Z.land_nonneg; right; lia).
    replace (bv_ltu (wz (dl_Ap L + Z.land (ds_strstart X + 1) (ds_w_mask X) ≪ 1)) (wz (dl_Ap L))) with false; [cbv iota | symmetry; br_norm; rewrite Z.shiftl_mul_pow2 by lia; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia].
    pose proof (lgo_p _ _ _ _ LAY) as HAp. unfold blk_ok in HAp.
    assert (Hl0 : 0 <= Z.land (ds_strstart X + 1) (ds_w_mask X)) by (apply Z.land_nonneg; left; lia).
    assert (HB1 : Z.b2z (0 <? dl_Ap L) = 1) by (replace (0 <? dl_Ap L) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    assert (HB2 : Z.b2z ((dl_Ap L + Z.land (ds_strstart X + 1) (ds_w_mask X) ≪ 1) mod 18446744073709551616 <? 1) = 0) by (rewrite Z.shiftl_mul_pow2 by lia; rewrite Z.mod_small by lia; match goal with |- context [Z.b2z (?a <? 1)] => assert (Hnz : 1 <= a) by lia; rewrite (proj2 (Z.ltb_ge a 1) Hnz) end; reflexivity).
    assert (HP : Z.land ((dl_Ap L + Z.land (ds_strstart X + 1) (ds_w_mask X) ≪ 1) mod 18446744073709551616) 1 = 0) by (rewrite <- Epi; rewrite land1_modG by lia; rewrite Z.shiftl_mul_pow2 by lia; try change (2^1) with 2; rewrite (Z.mod_small (dl_Ap L + pi * 2) 18446744073709551616) by lia; lia).
    repeat (tryif at_pcZG ((symaddr (Symbols.Ubsan.s_deflate_slow + 0x480)%Z)%Z) then fail else first [rewrite HB1 | rewrite HB2 | rewrite HP | br_false | zs]).
    ld16 Ghead (ds_head X) HS (dl_Ah L) h ltac:(apply Rhb; lia).
    try (cbv beta iota).
    rewrite Z.shiftl_mul_pow2 by lia. try change (2^1) with 2. rewrite <- Epi. rewrite (Z.mul_comm pi 2).
    st16 Gprev (ds_prev X) WS (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(reflexivity).
    zstep.
    pose proof (lgo_h _ _ _ _ LAY) as HAh0. unfold blk_ok in HAh0.
    replace (negb (bv_eqb (wz (dl_Ah L + 2 * h)) (wz 0))) with true by (rewrite bv_eqb_wz by lia; destruct (Z.eqb_spec (dl_Ah L + 2 * h) 0) as [E|E]; [lia | reflexivity]).
    cbv iota.
    st16 Ghead (ds_head X) HS (dl_Ah L) h (wrap16 (ds_strstart X + 1)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
    do 3 zs. name_mem mB.
    tr_groupsG MUf WMf. tr_groupsG MUg WMg.
    unfold slowR in FIN.
    replace (wz (ds_strstart X + 2)) with (wz (ds_strstart X + 1 + 1)) by (f_equal; lia).
    eapply (FIN y1 (wz 1) (wz 0) y7 (wz (dl_Ah L + 2 * h)) (wz (dl_Ap L + 2 * pi)) (wz (arr_get (ds_head X) h)) y28 y29 y30 y31 mB).
    unfold insl_st. replace (ds_strstart X + 1 <=? mi) with true by (symmetry; apply Z.leb_le; lia).
    subst h pi. replace (ds_strstart X + 3) with (ds_strstart X + 1 + 2) in * by lia.
    split; [split|].
    + exact ZS.
    + unfold RefDeflSlow2.ins_str. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| (unfold dprevG, u16arr; dsred; rewrite SZw0; exact Gprev)| (unfold dheadG, u16arr; dsred; rewrite SZh0; exact Ghead)| exact Gpend| close_lens_set LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
    + split; [first [exact SZ | (unfold dszG in *; dsred; exact SZ) | (unfold dszG in *; cbn; exact SZ)]|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Definition KAG (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x5d8)%Z)) fc None m' (seg_rom usegs)).

Lemma slow_dexitG : forall (Q : machine_state -> Prop) (Xf : deflate_state) (sn se : Z)
    (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r fj me Xf m -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_HEAD (exit_st Xf)) ->
  (sn = se -> KAG Q (exit_st Xf)) ->
  evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart Xf + 1)) (wz sn) (wz se) y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x5c4)%Z)) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros until m. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) Rsn Rse KH0 KA0. pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 4 zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : SINVG L WS HS LB flush rest0 lo r fj me (exit_st Xf) mB).
  { split; [split|].
    - exact ZS.
    - unfold exit_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
    - split; [first [exact SZ | (unfold dszG in *; dsred; exact SZ) | (unfold dszG in *; cbn; exact SZ)]|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 KB). exact SI'.
  - unfold KAG in KA0. replace (wz (ds_strstart Xf + 1)) with (wz (ds_strstart (exit_st Xf))) by reflexivity.
    eapply (KA0 KB). exact SI'.
Qed.
End DIST2.

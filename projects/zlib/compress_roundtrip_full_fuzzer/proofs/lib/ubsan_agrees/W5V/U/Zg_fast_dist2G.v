(** * W5V.U.Zg_fast_dist2G — U G copy of                       at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(*                   (gfix16,           s2): REGENERATED from the 1.4 base W5V/U/Zg_fast_dist2 (                   )
   with                                (       's u_geom_port,         ), then by hand: the lookahead bound is the
   window 2 * WS (the porter wrote 4 * LB), and the G state handling as the world G text has it (FINVG's dszG, the
   17-field record with GEO, lay_openG / io_openG).  The world's 1.3.1 G copy (r12         ) walked the 1.3.1 image. *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                       md5                                  *)
(* w5u-carry (       ): U/Zg_fast_dist2.v, source md5                                 , mover md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_fast_dist2: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).





Lemma shr55_ddG : forall dd, 0 <= dd < 32768 -> Z.shiftr (dd * 281474976710656) 55 = Z.shiftr dd 7.
Proof.
  intros dd H. rewrite !Z.shiftr_div_pow2 by lia. change (2^55) with 36028797018963968. change (2^7) with 128.
  Z.div_mod_to_equations. lia.
Qed.

Lemma d_code_idxfG : forall dd, d_code dd = arr_get dist_code_a (if dd <? 256 then dd else Z.shiftr dd 7 + 256).
Proof. intros dd. unfold d_code. destruct (dd <? 256); [reflexivity | rewrite Z.add_comm; reflexivity]. Qed.

Section FDIST2.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Definition KDECG (Q : machine_state -> Prop) (pc : Z) (T : deflate_state) (sn se : Z) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r fj me T m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz sn) (wz se) (wz (ds_match_length T)) y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

Lemma fast_tdist2G : forall (Q : machine_state -> Prop) (S : deflate_state) (dd : Z)
    (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r fj me S m ->
  0 <= dd < 32768 ->
  0 <= ds_match_length S <= 258 -> 0 <= ds_lookahead S <= 2 * WS -> ds_match_length S <= ds_lookahead S -> 0 <= ds_max_lazy_match S < 2^31 ->
  0 <= ds_sym_next S < 2^18 -> 0 <= ds_sym_end S < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc S) i < 65536) ->
  (ins_cond (tdist2 S (d_code dd)) = true -> KDECG Q Z_FAST_INS (tdist2 S (d_code dd)) (ds_sym_next S) (ds_sym_end S)) ->
  (ins_cond (tdist2 S (d_code dd)) = false -> KDECG Q Z_FAST_NOINS (tdist2 S (d_code dd)) (ds_sym_next S) (ds_sym_end S)) ->
  evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (symaddr Symbols.Ubsan.s__dist_code)) (wz dd) (wz (dd * 281474976710656)) y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x27c)%Z)) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros until m. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) Rdd Rml Rla MLLA Rlazy Rsn Rse Rdfc KI KN.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD. open_ct Gdt.
  pose proof (lng_dtf _ LENS) as Ldtf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zstep.
  eapply (evt_cut usegs (fun ms' => exists v11 : word, ms' =
     MS (fastR L flush r y1 y5 y6 y7 (wz (symaddr Symbols.Ubsan.s__dist_code)) (wz (if dd <? 256 then dd else Z.shiftr dd 7 + 256)) v11 (wz 255) y14 y15 y16 y17 y28 y29 y30 y31)
        F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x28c)%Z)) fc None mA (seg_rom usegs))).
  { if_cases KDD; zify_cond KDD; rewrite ?unsigned_lit in KDD by lia.
    - apply evt_done. eexists. replace (dd <? 256) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    - zs. zstep. rewrite shr55_ddG by lia. apply evt_done. eexists.
      replace (dd <? 256) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  intros ms' (v11 & ->). unfold fastR.
  pose proof (d_code_idxfG dd) as EDC.
  assert (Rdci : 0 <= (if dd <? 256 then dd else Z.shiftr dd 7 + 256) < 512).
  { destruct (dd <? 256) eqn:E.
    - apply Z.ltb_lt in E. lia.
    - apply Z.ltb_ge in E. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. Z.div_mod_to_equations. lia. }
  set (dci := if dd <? 256 then dd else Z.shiftr dd 7 + 256) in *. clearbody dci.
  zs. zstep. if_cases KT1; zify_cond KT1; rewrite ?unsigned_lit in KT1 by lia.
  { exfalso. lia. }
  { zs.
    pose proof (rod_dist_code _ MI) as TDC.
    ld8ro TDC dist_code_a 512 (symaddr Symbols.Ubsan.s__dist_code) dci dc Edc ltac:(pose proof (dist_code_range dci Rdci); lia).
    pose proof (dist_code_range dci Rdci) as Rdc30. rewrite <- Edc in Rdc30.
    zs. zstep. if_cases KT2; zify_cond KT2; rewrite ?unsigned_lit in KT2 by lia.
    { exfalso. lia. }
    { zs. zstep. if_cases KT3; zify_cond KT3. rewrite Z.shiftl_mul_pow2 in KT3 by lia.
      { exfalso. lia. }
      { zs. zs. zs.
        replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
        pose proof (u16arr_read usegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61) (2 * dc) (wz (arr_get (ds_dyn_dtree_fc S) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
        zs. clear RD.
        zs. zs. zs. zs.
        ct_store_fc Gdt (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc S) dc + 1))
          ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).
        zs. zs. name_mem mB.
        tr_groupsG MUf WMf.
        assert (Edd : d_code dd = dc) by (rewrite EDC; first [reflexivity | exact Edc | exact (eq_sym Edc)]).
        rewrite Edd in KI, KN.
        assert (SI' : FINVG L WS HS LB flush rest0 lo r fj me (tdist2 S dc) mB).
        { split; [split|].
          - exact ZS.
          - unfold tdist2. constructor;
              [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
              | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
              | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1 | exact GEO].
          - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
            split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
        unfold ins_cond, MIN_MATCH in KI, KN. unfold KDECG, fastR in KI, KN.
        replace (ds_match_length (tdist2 S dc)) with (ds_match_length S) in KI, KN by reflexivity.
        replace (ds_max_lazy_match (tdist2 S dc)) with (ds_max_lazy_match S) in KI, KN by reflexivity.
        replace (ds_lookahead (tdist2 S dc)) with (ds_lookahead S - ds_match_length S) in KI, KN by reflexivity.
        zstep. if_cases KC1; zify_cond KC1; rewrite ?unsigned_lit in KC1 by lia.
        { eapply KN; [| exact SI'].
          replace (ds_match_length S <=? ds_max_lazy_match S) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
        { zstep. if_cases KC2; zify_cond KC2; rewrite ?unsigned_lit in KC2 by lia.
          { eapply KN; [| exact SI'].
            replace (3 <=? ds_lookahead S - ds_match_length S) with false by (symmetry; apply Z.leb_gt; lia). apply andb_false_r. }
          { eapply KI; [| exact SI'].
            replace (ds_match_length S <=? ds_max_lazy_match S) with true by (symmetry; apply Z.leb_le; lia).
            replace (3 <=? ds_lookahead S - ds_match_length S) with true by (symmetry; apply Z.leb_le; lia). reflexivity. } } } } }
Qed.
End FDIST2.

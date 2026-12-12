(*         geometry unit g-Zg_fast_dist2G: prove each frozen W5R/P/ZGS_fast.v statement below (mmap-port template r2; the old
   script of W5R/P/Zg_fast_dist2.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                       md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_fast_dist2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 7bcea753e7f2c1f6b40acceb41e73b9d *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_lmatch.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_tr_rod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_defl_iface2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_fast_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_fast_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_fast_tail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_fast_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz asan_agrees.Z.DeflateBlk asan_agrees.Z.FillWinModel
  asan_agrees.Z.RefDeflFast1 asan_agrees.Z.RefDeflFastM asan_agrees.Z.RefDeflFast2 asan_agrees.Z.RefDeflFast3 asan_agrees.Z.RefDeflFast6 asan_agrees.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.ZGS_fast.

Lemma d_code_idxf : forall dd, d_code dd = arr_get dist_code_a (if dd <? 256 then dd else 256 + Z.shiftr dd 7).
Proof. intros dd. unfold d_code. destruct (dd <? 256); reflexivity. Qed.

Lemma fast_tdist2G : fast_tdist2_stmtG.
Proof.
  unfold fast_tdist2_stmtG.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX Q S dd w10 y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 m.
  intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI) EDD Rdd Rml Rla MLLA Rlazy Rsn Rse Rdfc KI KN.
  apply box in EDD.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD. open_ct Gdt.
  pose proof (lng_dtf _ LENS) as Ldtf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zs. zstep.
  eapply (evt_cut psegs (fun ms' => exists v11 : word, ms' =
     MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz 261)
             (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) v11 (wz 256) y13 y14 y15 y16 y17 y18 y19
             (wz Z_LENGTH_CODE) (wz (-1)) (wz (dl_As L + 212)) (wz (dl_As L + 5888)) (wz Z_DIST_CODE) (wz (dl_As L + 2504)) (wz 3) (wz 65535) y28 y29 y30 y31)
        F (wz (symaddr (Symbols.Plain.s_deflate_fast + 0x1e0)%Z)) fc None mA (seg_rom psegs))).
  { if_cases KDD; zify_cond KDD; rewrite ?unsigned_lit in KDD by lia.
    -
      zs. rewrite (unbox _ EDD).
      replace (wz dd) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) by (replace (dd <? 256) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      apply evt_done. eexists. reflexivity.
    - zs. zs. zs.
      replace (Z.land ((dd ≫ 7 + 256) mod 18446744073709551616) 65535) with (if dd <? 256 then dd else 256 + Z.shiftr dd 7).
      2:{ replace (dd <? 256) with false by (symmetry; apply Z.ltb_ge; lia).
          change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
          rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. change (2^64) with 18446744073709551616. change (2^16) with 65536.
          Z.div_mod_to_equations. lia. }
      apply evt_done. eexists. reflexivity. }
  intros ms' (v11 & ->).
  assert (Rdci : 0 <= (if dd <? 256 then dd else 256 + Z.shiftr dd 7) < 512).
  { destruct (Z.ltb_spec dd 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. Z.div_mod_to_equations. lia. }
  pose proof (d_code_idxf dd) as EDC.
  remember (if dd <? 256 then dd else 256 + Z.shiftr dd 7) as dci eqn:Edci. clear Edci.
  unfold Z_DIST_CODE.
  zs.
  pose proof (rod_dist_code _ MI) as TDC. unfold Z_DIST_CODE in TDC.
  ld8ro TDC dist_code_a 512 (symaddr Symbols.Plain.s__dist_code) dci dc Edc ltac:(pose proof (dist_code_range dci Rdci); lia).
  clear TDC. pose proof (dist_code_range dci Rdci) as Rdc30. rewrite <- Edc in Rdc30. rewrite <- EDC in Edc.
  (* 1.4: &dyn_dtree is in s9, no ld from the frame *)
  do 4 zs.
  replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read psegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc S) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs. zs. zs.
  ct_store_fc Gdt (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc S) dc + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).
  zs. zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : FINVG L WS HS LB flush rest0 lo r me (tdist2 S (d_code dd)) mB).
  { subst dc. split; [split|].
    - exact ZS.
    - unfold tdist2. constructor;
        [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1 | exact GEO].
    - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  unfold ins_cond, MIN_MATCH in KI, KN. unfold KDECG, fastR in KI, KN.
  replace (ds_match_length (tdist2 S (d_code dd))) with (ds_match_length S) in KI, KN by reflexivity.
  replace (ds_max_lazy_match (tdist2 S (d_code dd))) with (ds_max_lazy_match S) in KI, KN by reflexivity.
  replace (ds_lookahead (tdist2 S (d_code dd))) with (ds_lookahead S - ds_match_length S) in KI, KN by reflexivity.
  zstep. if_cases KC1; zify_cond KC1; rewrite ?unsigned_lit in KC1 by lia.
  -
    eapply KN; [| exact SI'].
    replace (ds_match_length S <=? ds_max_lazy_match S) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - zstep. if_cases KC2; zify_cond KC2; rewrite ?unsigned_lit in KC2 by lia.
    +
      eapply KN; [| exact SI'].
      replace (3 <=? ds_lookahead S - ds_match_length S) with false by (symmetry; apply Z.leb_gt; lia). apply andb_false_r.
    + eapply KI; [| exact SI'].
      replace (ds_match_length S <=? ds_max_lazy_match S) with true by (symmetry; apply Z.leb_le; lia).
      replace (3 <=? ds_lookahead S - ds_match_length S) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

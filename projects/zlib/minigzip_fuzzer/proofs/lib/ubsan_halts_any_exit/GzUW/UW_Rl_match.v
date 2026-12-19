
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_Rl_match — deflate_rle's match at distance 1 on gzio_fuzzer's patched UBSan link (0x219c8 .. 0x21af4)
    (U-B2 row 15,               , 2026-10-22)

    The U twin of the plain lineage's GzDA.Rl_match, entered with a1 = match_length ([RKMU]): the sym_buf bytes 1,
    0, match_length - 3, the dyn_ltree count of _length_code[len] + 257, the dyn_dtree count of _dist_code[0], then
    lookahead - match_length, strstart + match_length and match_length = 0: the state is [rdist2 (rdist1 X)].  The
    two tables' addresses come from the GOT ([U.Z_slow_kit.got_tables_cells], 0x302c0 / 0x302c8; the plain code
    keeps them in its frame), dyn_dtree's address and its complement from the frame (sp+8 / sp+16).  UBSan's checks
    go to the trap 0x21e00: the pointer steps ([uwalk]), _length_code's index ([~table < idx]), dyn_ltree's and
    dyn_dtree's bounds ([ltu_notb_falseR]) and dyn_dtree's array bound (dc <= 60).  sym_next == sym_end goes to the
    flush site 0x21bec with a0 = the new strstart, anything else back to the head. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit Z_ukit Z_tr_rod.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Rl_distm.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Rl_defs UW_Rl_kit UW_Rl_lit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RMATCH.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma rleU_match : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X <= 258 -> ds_match_length X <= ds_lookahead X ->
  ds_strstart X + ds_match_length X <= 65536 -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (ds_sym_next X + 3 <> ds_sym_end X -> RKU L flush rest0 lo r fj F fc me Q UR_HEAD (rdist2 (rdist1 X))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> RKAU L flush rest0 lo r fj F fc me Q (rdist2 (rdist1 X))) ->
  RKMU L flush rest0 lo r fj F fc me Q X.
Proof using CTX inp.
  intros Q X SV ML3 MLLA SSML WS LBS K1 K2. unfold RKMU. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  rename m' into m.
  (* the stores below keep the GOT's cells: every stream block is apart from them (blk_ok: below 0x10000 or above
     0x43000) *)
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAYg.
  assert (zgS : zsep (dl_As L + 5881) 71 196752 16 /\ zsep (dl_As L) 212 196752 16 /\ zsep (dl_As L + 212) 2292 196752 16
                /\ zsep (dl_As L + 2504) 244 196752 16 /\ zsep (dl_Ab L) 65536 196752 16).
  { destruct (lo_s _ LAYg) as (_ & _ & _ & Hs). destruct (lo_b _ LAYg) as (_ & _ & _ & Hb).
    unfold zsep. lia. }
  destruct zgS as (zg1 & zg2 & zg3 & zg4 & zg5).
  (* the same, unfolded, for the stores' lia side goals *)
  destruct (lo_s _ LAYg) as (_ & _ & _ & GsG). destruct (lo_b _ LAYg) as (_ & _ & _ & GbG). clear LAYg.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_pend Gpend. open_ct Glt. open_ct Gdt.
  pose proof (ln_pend _ LENS) as Lpend. pose proof (ln_ltf _ LENS) as Lltf. pose proof (ln_dtf _ LENS) as Ldtf.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleRU. unfold rleU_frame in FR. unfold slow_W in MU. unfold UR_MATCH.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 2504, dl_As L + 2748);
                          (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] mA) as MUf.
  pose proof (wmono_refl usegs mA) as WMf.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x204)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x204)%Z). rewrite ?Z.mod_small by lia.
  pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1)) ltac:(reflexivity).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x234)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x234)%Z).
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1))) 65536 (dl_Ab L)
    (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 (Z.shiftr (wrap16 1) 8)) ltac:(reflexivity).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x278)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x278)%Z).
  replace (Z.land (ds_match_length X + -3) 255) with (wrap8 (ds_match_length X - 3)) in * by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length X - 3) < 256) by (apply wrap8_range).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1)))
    (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 (Z.shiftr (wrap16 1) 8)))
    65536 (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 (ds_match_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia;
          change (2^8) with 256; Z.div_mod_to_equations; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x284)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x284)%Z).
  assert (MIB : mem_inv usegs _) by eassumption.
  pose proof (rod_length_code _ MIB) as TLC. unfold Z_LENGTH_CODE in TLC.
  ld8ro TLC length_code_a 256 (symaddr Symbols.Ubsan.s__length_code) (wrap8 (ds_match_length X - 3)) lcode Elcode
    ltac:(pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc); lia).
  clear TLC.
  pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc) as Rcode. rewrite <- Elcode in Rcode.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x294)%Z) UR_TRAP.
  (* UBSan's bound on dyn_ltree + 4 (lcode + 257): ~(s + 212) < 4 (lcode + 257) never holds *)
  replace (bv_ltu (wz (18446744073709551615 - (dl_As L + 212))) (wz ((lcode + 257) ≪ 2))) with false
    by (symmetry; apply ltu_notb_falseR; rewrite ?Z.shiftl_mul_pow2 by lia; lia).
  cbv iota.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x298)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x298)%Z).
  replace (wz (dl_As L + 212 + (lcode + 257) ≪ 2)) with (wz (dl_As L + 212 + 4 * lcode + 1028))
    by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2a0)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2a0)%Z).
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257)
    (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2a8)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2a8)%Z).
  assert (MIC : mem_inv usegs _) by eassumption.
  pose proof (rod_dist_code _ MIC) as TDC. unfold Z_DIST_CODE in TDC.
  ld8ro TDC dist_code_a 512 (symaddr Symbols.Ubsan.s__dist_code) 0 dc Edc ltac:(pose proof (dist_code_range 0 ltac:(lia)); lia).
  clear TDC. pose proof (dist_code_range 0 ltac:(lia)) as Rdc30. rewrite <- Edc in Rdc30.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2c0)%Z) UR_TRAP.
  (* UBSan's bound on dyn_dtree + 4 dc: ~(s + 2504) < 4 dc never holds *)
  replace (bv_ltu (wz (18446744073709551615 - (dl_As L + 2504))) (wz (dc ≪ 2))) with false
    by (symmetry; apply ltu_notb_falseR; rewrite ?Z.shiftl_mul_pow2 by lia; lia).
  cbv iota.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2c8)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2c8)%Z).
  replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc X) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2dc)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2dc)%Z).
  ct_store_fc Gdt (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc X) dc + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2fc)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x2fc)%Z).
  name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : RINVU L rest0 lo r fj me (rdist2 (rdist1 X)) mB).
  { subst lcode dc. unfold rdist2, rdist1. cbv zeta.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists;
        unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold UR_HEAD, RKU, rleRU in K1. eapply (K1 ltac:(lia)). exact SI'.
  - specialize (K2 ltac:(lia)). unfold UR_FBA, RKAU, rleRU in K2.
    replace (ds_strstart (rdist2 (rdist1 X))) with (ds_strstart X + ds_match_length X) in K2 by reflexivity.
    zs. eapply K2. exact SI'.
Qed.
End RMATCH.

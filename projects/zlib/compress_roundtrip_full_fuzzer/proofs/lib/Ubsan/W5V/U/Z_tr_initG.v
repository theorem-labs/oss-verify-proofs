(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_initG - _tr_init at the UBSan RT image at every deflateInit2 geometry: Z_trees_ifaceG's
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    [tr_init_stmtG] (the premise HTRI of W5V/U/Zr_dinitAnyG).  ONE G unit.  Guides: plain W5R/P/Z_tr_initG.v (the
    G walk, mmap-port) and live W5V/U/Z_tr_init.v (the U walk at the fixed geometry; U addresses init_block
           , its loop exits         /         /         /         for plain         /         /         /
            /        ).                     (M0J (b)).  NEW. *)



From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Z_tr_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Notation psegs := RtImageU.rtu_psegs.

Ltac showg := lazymatch goal with |- ?g => fail 0 "GOAL" g end.

Definition init_block_postGU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : mem -> dlay -> deflate_state -> Prop) (L : dlay) (WS HS LB : Z) (s : deflate_state) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dl_As L, dl_As L + DS_SIZE)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ DSTxG B m' L (init_block s) /\ dszG (init_block s) WS HS LB.

Lemma init_block_genGU : forall (B : mem -> dlay -> deflate_state -> Prop) (L : dlay) (WS HS LB : Z) (s : deflate_state)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  (forall W ma mb, B ma L s -> munch W ma mb -> wmono psegs ma mb -> disjoint_from W (dl_As L + 2904) 72 -> B mb L s) ->
  (forall ma, B ma L s -> B ma L (init_block s)) ->
  DSTxG B m L s -> dszG s WS HS LB -> mem_inv psegs m ->
  a0 = wz (dl_As L) ->
  evt psegs (init_block_postGU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B L WS HS LB s m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_init_block)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HBm HBs ST SZ MI ->.
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2904); (dl_As L + 5881, dl_As L + 5952)] m) as MUf.
  pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  open_DSTG ST. lay_openG LAY.
  pose proof (lgo_s _ _ _ _ LAY) as (_ & AL & _).
  pose proof (lng_ltf _ LENS) as LNlt. pose proof (lng_dtf _ LENS) as LNdt. pose proof (lng_btf _ LENS) as LNbt.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504)] m) as MU1.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2748)] m) as MU2.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2904)] m) as MU3.
  unfold dlt in Glt.
  uwalk (symaddr (Symbols.Ubsan.s_init_block + 0x2c)%Z) (symaddr (Symbols.Ubsan.s_init_block + 0x2a4)%Z).
  call (Z_tr_init.ib_loop (Z.to_nat L_CODES) L (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 0 m).
  1:{ exact Glt. } 1:{ exact LNlt. } 1:{ exact Rs. } 1:{ lia. } 1:{ unfold L_CODES. lia. } 1:{ unfold L_CODES. lia. }
  1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact MI. }
  all: try (lazymatch goal with |- @eq (bv 64) _ _ => first [reflexivity | (rewrite zb_lxor_ones by lia; f_equal; lia) | (f_equal; lia)] end).
  clear Glt. rename POST into Glt. rewrite arr_fill_unfold in Glt.
  unfold u16arr in Glt. pose proof (avct_zlength (arr_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) (ds_dyn_ltree_dl s) 573 ltac:(lia)) as LCTl.
  mv_group ddt_munch Gdt MU1 WM. clear MU1. unfold ddt in Gdt.
  call (Z_tr_init.ib_dt L (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)).
  1:{ exact Gdt. } 1:{ exact LNdt. } 1:{ exact Rs. } 1:{ eassumption. } 1:{ first [reflexivity | f_equal; lia]. }
  clear Gdt. rename POST into Gdt.
  unfold u16arr in Gdt. pose proof (avct_zlength (arr_fill (ds_dyn_dtree_fc s) 0 30 0) (ds_dyn_dtree_dl s) 61 ltac:(lia)) as LCTd.
  mv_group dbt_munch Gbt MU2 WM. clear MU2. unfold dbt in Gbt.
  call (Z_tr_init.ib_bt L (ds_bl_tree_fc s) (ds_bl_tree_dl s)).
  1:{ exact Gbt. } 1:{ exact LNbt. } 1:{ exact Rs. } 1:{ eassumption. } 1:{ first [reflexivity | f_equal; lia]. }
  clear Gbt. rename POST into Gbt.
  unfold u16arr in Gbt. pose proof (avct_zlength (arr_fill (ds_bl_tree_fc s) 0 19 0) (ds_bl_tree_dl s) 39 ltac:(lia)) as LCTb.
  mv_group dsD_munch GD MU3 WM. clear MU3. open_D GD.
  ustep (symaddr (Symbols.Ubsan.s_init_block + 0x2a4)%Z). at_pc (symaddr (Symbols.Ubsan.s_init_block + 0x288)%Z). zstep.
  pose proof (arr_len_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) as LNf.
  ct_store_fc Glt (arr_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) (ds_dyn_ltree_dl s) 573 (dl_As L + 212) 256 (wrap16 1) ltac:(reflexivity).
  zstep. step. fix_lit_store. step. fix_lit_store. do 2 zstep.
  apply evt_done. unfold init_block_postGU. do 15 eexists. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  tr_groupsG MUf WM.
  apply (HBm [(dl_As L + 212, dl_As L + 2904); (dl_As L + 5881, dl_As L + 5952)] m m0) in GB; [| exact MUf| exact WM| cbn [disjoint_from]; slia].
  apply HBs in GB.
  split; [| unfold dszG, init_block, set_Freq, set_tree_fc, tree_fc; dsred; exact SZ].
  (*                   (gfix5): the 1.4 D group has 5 hidden byte lists (open_D gives hD0..hD4); 3 were given *)
  constructor; [exact GA| exact GB| exact GC
               | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells, init_block, set_Freq, set_tree_fc, tree_fc; dsred; close_cells GD
               | unfold dlt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; change END_BLOCK with 256; exact Glt
               | unfold ddt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; exact Gdt
               | unfold dbt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; exact Gbt
               | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
               | close_lens_with LENS ltac:(unfold init_block, set_Freq, set_tree_fc, tree_fc) | exact LAY | exact GEO].
Qed.

Lemma init_block_specGU : forall (L : dlay) (WS HS LB : Z) (s : deflate_state)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L s -> dszG s WS HS LB -> mem_inv psegs m ->
  a0 = wz (dl_As L) ->
  evt psegs (init_block_postGU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dsB L WS HS LB s m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_init_block)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ST SZ MI E. apply init_block_genGU; [| | exact ST| exact SZ| exact MI| exact E].
  - intros W ma mb H MU WM D. exact (dsB_munch ma mb L s W H MU WM D).
  - intros ma H. exact H.
Qed.

Lemma tr_init_specG : tr_init_stmtG.
Proof.
  unfold tr_init_stmtG. intros until m. intros ST SZ MI ->. unfold Z_TR_INIT.
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (*                   (gfix5): the 1.4 walk of _tr_init, as the plain 1.4 W5V/U/Z_tr_init.tr_init_spec (the zl14lu
     stand-in 1c5b6196, l.191-202) steps it: its D footprint to +5968, the null-state branch (gF), 10 + 4 steps, and
     the 1.4 D group's 5 hidden lists.  The 1.3.1 walk (uwalk                 .. at_pc        ) met the branch as a
     non-literal pc. *)
  pose proof (munch_refl [(dl_As L + 2904, dl_As L + 2976); (dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  open_DSTG ST. lay_openG LAY.
  pose proof (lgo_s _ _ _ _ LAY) as BK. unfold blk_ok in BK.
  destruct GB as (d1 & d2 & d3 & d4 & d5 & d6 & hB1 & hB2 & hB3 & GB). unfold dsBi_cells in GB.
  open_D GD.
  gF. zs2. al8 (dl_As L). gF.
  do 10 zstep.
  zstep. step. fix_lit_store. zstep. step. fix_lit_store.
  do 3 zstep.
  zstep. step. fix_lit_store.
  do 4 zstep.
  tr_groupsG MUf WM.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => assert (ST1 : DSTG mc L (set_bi_valid (set_bi_buf s 0) 0)) end.
  { constructor; [exact GA| exists hB1, hB2, hB3; unfold dsB_cells, Z_SL_DESC, Z_SD_DESC, Z_SBL_DESC; dsred; close_cells GB| exact GC
                 | do 5 eexists; unfold dsD_cells; dsred; close_cells GD
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
                 | close_lensG LENS| exact LAY| exact GEO]. }
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf.
  call (init_block_specGU L WS HS LB (set_bi_valid (set_bi_buf s 0) 0)).
  1:{ exact ST1. } 1:{ exact SZ. } 1:{ eassumption. } 1:{ reflexivity. }
  apply evt_done. unfold tr_init_postG. do 15 eexists. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  split; [exact PC| exact POST].
Qed.

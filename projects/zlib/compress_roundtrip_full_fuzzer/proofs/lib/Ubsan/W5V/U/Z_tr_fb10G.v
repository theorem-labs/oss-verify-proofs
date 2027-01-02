(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_fb10G — U G copy of                   at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_fb10G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                    md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_fb10G.v, source md5                                  *)
(* reloc-w5rtu 38ef536bb56db29dca5bf78cd3680164 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_fbpure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_storedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb7G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb8G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb9G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fbmidG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_scan1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_scan2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TreesTab ubsan_halts.Z.TreeModel ubsan_halts.Z.RefSendTree4 ubsan_halts.Z.RefFlushBlk12
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.CompressModel ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma tfb_SL_rangeG : forall X, 0 <= tfb_SLG X < 2^64.
Proof.
  intros X. unfold tfb_SLG. pose proof (wrap64_range (ds_static_len X + 3 + 7)) as R.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.
Lemma tfb_OL_rangeG : forall X, 0 <= tfb_OLG X < 2^64.
Proof.
  intros X. unfold tfb_OLG. cbv zeta. destruct (_ || _); [apply tfb_SL_rangeG|].
  pose proof (wrap64_range (ds_opt_len X + 3 + 7)) as R.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.
Lemma tfb_branch_eqG : forall X6 buf len,
  tfb_branch X6 buf len = (if (wrap64 (len + 4) <=? tfb_OLG X6) && is_some buf then 2 else if tfb_SLG X6 =? tfb_OLG X6 then 0 else 1).
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
Lemma relro_tfWG : forall L WS HS LB lo (sp : word) m0 m, relro_clean m0 -> munch (tfWG L LB lo sp) m0 m -> dlayR L WS HS LB -> dlay_belowG L WS HS LB lo (bv_unsigned sp) -> lo <= bv_unsigned sp -> relro_clean m.
Proof.
  intros L WS HS LB lo sp m0 m RC MU LAY BEL LE. eapply relro_clean_munch; (*        gfix4: today's binders (r8 fb10G l.72) *) [exact RC| exact MU|].
  pose proof (lgo_s _ _ _ _ (proj1 LAY)) as Bs. pose proof (lgo_b _ _ _ _ (proj1 LAY)) as Bb. unfold blk_ok in Bs, Bb. unfold dlay_belowG in BEL. unfold RELRO_LO, RELRO_HI.
  cbn [disjoint_from]. lia.
Qed.

Definition hi_bodyG (PBL : Z) (X0 X1 X2 X3 X4 X5 X6 : deflate_state) (mb d : Z) (buf : option Z) (len last : Z) : Prop :=
  bt_safe X0 TL /\ bt_safe X1 TD
  /\ (0 <= ds_l_max_code X2 /\ ds_l_max_code X2 + 1 < 573) /\ (forall i, 0 <= i <= ds_l_max_code X2 -> 0 <= Len X2 TL i <= 15)
  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536)
  /\ (0 <= ds_d_max_code X3 /\ ds_d_max_code X3 + 1 < 61) /\ (forall i, 0 <= i <= ds_d_max_code X3 -> 0 <= Len X3 TD i <= 15)
  /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536)
  /\ bt_safe X4 TB
  /\ ((forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_dl X5) i < 16)
      /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_dl X5) i < 65536))
  /\ 0 <= ds_opt_len X5 < 2 ^ 63 /\ 0 <= ds_static_len X5 < 2 ^ 63 /\ 0 <= ds_strategy X5 <= 4
  /\ match d with
     | 0 => RefFlushBlk13.stat_ok PBL last X6
     | 1 => RefFlushBlk12.dyn_ok PBL last X6 mb
     | _ => RefFlushBlk13.sto_ok PBL X6 buf len last
     end.

Section WithBuildTree.
Hypothesis BT : build_tree_stmtG.

(* [comment removed for export] *)
Lemma tfb_hi2G : forall (L : dlay) (WS HS LB : Z) (X4 X5 X6 Rfin : deflate_state) (c : cstrm) (buf : option Z) (last len mb d lo : Z) (m0 : mem)
    (ra0 s0o s1o s2o s3o s4o s5o s6o sp : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L X4 -> dszG X4 WS HS LB -> dzs m L c -> ds_strm X4 = c -> mem_inv usegs m -> relro_clean m0 ->
  munch (tfWG L LB lo sp) m0 m -> wmono usegs m0 m ->
  rw_cells usegs m (bv_unsigned sp + -64) (tf_frameG ra0 s0o s1o s2o s3o s4o s5o s6o) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - Z_TRFB_STACK -> bv_unsigned sp mod 16 = 0 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  bt_safe X4 TB -> X5 = build_tree X4 TB -> mb = tfb_mb X5 -> X6 = tfb_X6 X5 mb -> d = tfb_branch X6 buf len ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_dl X5) i < 65536) ->
  0 <= ds_opt_len X5 < 2^63 -> 0 <= ds_static_len X5 < 2^63 -> 0 <= ds_strategy X5 <= 4 ->
  BINV (4 * LB) X6 ->
  match d with 0 => RefFlushBlk13.stat_ok (4 * LB) last X6 | 1 => RefFlushBlk12.dyn_ok (4 * LB) last X6 mb | _ => RefFlushBlk13.sto_ok (4 * LB) X6 buf len last end ->
  (d = 1 -> ubsan_dynG X6 mb) ->
  RefFlushBlk13.post_ok (4 * LB) last (tfb_emit d X6 mb buf len last) ->
  fb_buf_okG WS buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  Rfin = tfb_fin last (tfb_emit d X6 mb buf len last) ->
  evt usegs (tfb_post_genG ra0 sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc L WS HS LB Rfin lo m0)
      (MS (utfRG L sp last len (buf_ptrG L buf) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x13c)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros ST SZ DZ ESTRM MI RC MU WM FR STK LO AL BEL BTS E5 Emb E6 Ed RBd Rol Rsl Rst BI6 SAFE UB POK BOK Rlen Rl ER.
  pose proof SZ as (SZw & SZh & SZl).
  unfold Z_TRFB_STACK in LO.
  pose proof BEL as BEL0. below_openG BEL0.
  assert (LAY : dlayR L WS HS LB) by exact (dlayR_of _ _ _ _ _ _ ST SZ). pose proof LAY as LAY'. lay_openR LAY'.                                   
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; pose proof (bv_unsigned_in_range 64 sp); unfold bv_modulus in *; lia).
  assert (Rmb : 0 <= mb <= 18) by (rewrite Emb; unfold tfb_mb; pose proof (build_bl_tree_loop_range 17 X5 18 ltac:(lia)); lia).
  unfold utfRG. zs2. zs2. zs2. name_memG m1.
  pose proof (munch_refl (tfWzG L LB lo sp) m1) as MUz. pose proof (wmono_refl usegs m1) as WMz.
  call (BT L WS HS LB X4 TB lo). (*        gfix4: today's build_tree_stmtG binds the geometry and takes dszG *)
  1:{ exact ST. } 1:{ exact SZ. } 1:{ exact MI. } 1:{ eapply relro_tfWG; try eassumption; lia. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. unfold Z_BT_STACK. lia. }
  1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ exact BTS. } 1:{ reflexivity. } 1:{ reflexivity. }
  tr_groupsG MUz WMz. clear MUz WMz ST. rewrite <- E5 in *. rewrite ESP in *. name_memG m2.
  match goal with H : DSTG m2 L X5 |- _ => destruct H as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY5 GEO5] end.
  match goal with H : dszG X5 _ _ _ |- _ => rename H into SZ5 end. pose proof SZ5 as (SZ5w & SZ5h & SZ5l).                                       
  pose proof Gbt as Gbt'. unfold dbt, u16arr in Gbt'.
  pose proof (munch_refl [] m2) as MUm. pose proof (wmono_refl usegs m2) as WMm.
  call (tfb_mbsearchG L WS HS LB X5 sp last len (buf_ptrG L buf)).
  1:{ exact Gbt'. } 1:{ eassumption. } 1:{ exact LAY. } 1:{ exact RBd. }
  rewrite <- Emb. clear Gbt'. tr_groupsG MUm WMm. clear MUm WMm. name_memG m3.
  pose proof (munch_refl [(dl_As L + 5912, dl_As L + 5920)] m3) as MUo. pose proof (wmono_refl usegs m3) as WMo.
  unfold utfRG.
  call (tfb_optlenG L WS HS LB X5 sp last len (buf_ptrG L buf) mb).
  1:{ exact GA. } 1:{ exact GD. } 1:{ eassumption. } 1:{ exact LAY. } 1:{ exact Rol. } 1:{ exact Rsl. } 1:{ exact Rst. } 1:{ exact Rmb. }
  clear GD. tr_groupsG MUo WMo. clear MUo WMo. rewrite <- E6 in *. name_memG m4.
  assert (ST6 : DSTG m4 L X6 /\ dszG X6 WS HS LB).                                       
  { rewrite E6 in *. split; [constructor; [exact GA| exact GB| exact GC| assumption| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY5| exact GEO5]| exact SZ5].
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; assumption. }
  destruct ST6 as [ST6 SZ6].
  clear GA GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  unfold utfRG.
  eapply (tfb_emit_allG L WS HS LB X6 Rfin c buf last len mb (tfb_SLG X6) (tfb_OLG X6) d lo m0);
    [exact ST6| exact SZ6| exact DZ| | eassumption| exact MU| exact WM| exact FR| eassumption| unfold Z_TRFB_STACK; lia| exact BEL| exact BI6| exact BOK| exact Rlen| exact Rl| exact Rmb
    | apply tfb_SL_rangeG| apply tfb_OL_rangeG| rewrite Ed; apply tfb_branch_eqG| exact SAFE| exact UB| exact POK| exact ER].
  rewrite E6, E5. change (ds_strm (tfb_X6 (build_tree X4 TB) mb)) with (ds_strm (build_tree X4 TB)). rewrite (k_build_tree _ _ _ keeps_strm). exact ESTRM.
Qed.

(* [comment removed for export] *)
Lemma tfb_hi1G : forall (L : dlay) (WS HS LB : Z) (s X0 X1 X2 X3 X4 X5 X6 Rfin : deflate_state) (buf : option Z) (last len mb d lo : Z) (m0 : mem)
    (ra0 s0o s1o s2o s3o s4o s5o s6o sp : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L s -> dszG s WS HS LB -> dzs m L (ds_strm s) -> mem_inv usegs m -> relro_clean m0 ->
  munch (tfWG L LB lo sp) m0 m -> wmono usegs m0 m ->
  rw_cells usegs m (bv_unsigned sp + -64) (tf_frameG ra0 s0o s1o s2o s3o s4o s5o s6o) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - Z_TRFB_STACK -> bv_unsigned sp mod 16 = 0 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  0 < ds_level s -> - 2^31 <= cs_data_type (ds_strm s) < 2^31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536) ->
  X0 = tfb_X0 s -> X1 = build_tree X0 TL -> X2 = build_tree X1 TD -> X3 = scan_tree X2 TL (ds_l_max_code X2) -> X4 = scan_tree X3 TD (ds_d_max_code X3) ->
  X5 = build_tree X4 TB -> mb = tfb_mb X5 -> X6 = tfb_X6 X5 mb -> d = tfb_branch X6 buf len ->
  hi_bodyG (4 * LB) X0 X1 X2 X3 X4 X5 X6 mb d buf len last -> (d = 1 -> ubsan_dynG X6 mb) -> BINV (4 * LB) X6 ->
  RefFlushBlk13.post_ok (4 * LB) last (tfb_emit d X6 mb buf len last) ->
  fb_buf_okG WS buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  Rfin = tfb_fin last (tfb_emit d X6 mb buf len last) ->
  evt usegs (tfb_post_genG ra0 sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc L WS HS LB Rfin lo m0)
      (MS (utfRG L sp last len (buf_ptrG L buf) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x58)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros ST SZ DZ MI RC MU WM FR STK LO AL BEL Hlev Rdt RF E0 E1 E2 E3 E4 E5 Emb E6 Ed HI UB BI6 POK BOK Rlen Rl ER.
  pose proof SZ as (SZw & SZh & SZl).
  unfold Z_TRFB_STACK in LO. unfold tf_frameG in FR. pose proof BEL as BEL0. below_openG BEL0.
  assert (LAY : dlayR L WS HS LB) by exact (dlayR_of _ _ _ _ _ _ ST SZ). pose proof (proj2 LAY) as GRNG0.                                       
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; pose proof (bv_unsigned_in_range 64 sp); unfold bv_modulus in *; lia).
  destruct HI as (BTS0 & BTS1 & (Rlm0 & Rlm1) & RLl & RLn & _ & (Rdm0 & Rdm1) & RDl & RDn & _ & BTS4 & (_ & RBd) & Rol & Rsl & Rst & SAFE).
  assert (ES4 : ds_strm X4 = ds_strm X0).
  { rewrite E4, (k_scan_tree _ _ _ keeps_strm), E3, (k_scan_tree _ _ _ keeps_strm), E2, (k_build_tree _ _ _ keeps_strm), E1, (k_build_tree _ _ _ keeps_strm). reflexivity. }
  (* [comment removed for export] *)
  pose proof (lgo_Ss _ _ _ _ (proj1 LAY)) as SEPSs. unfold apart in SEPSs. pose proof (dlay_rangesG _ _ _ _ (proj1 LAY)) as (Rs & _ & _ & _ & Rb & RS).
  pose proof (munch_refl [(dl_S L + 88, dl_S L + 92)] m) as MUd. pose proof (wmono_refl usegs m) as WMd.
  pose proof ST as ST'. destruct ST' as [GA _ _ _ Glt _ _ _ _ _ _ _ _ _ _ _ _]. (*        gfix4: 17 fields *)
  assert (RDT : ct_readable [(dl_S L + 88, dl_S L + 92)] m (dl_As L + 212) (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573)
    by (eapply ct_readable_rw; [exact Glt| lia| lia| cbn [disjoint_from]; lia]).
  call (tfb_detectG L WS HS LB s sp last len (buf_ptrG L buf)).
  1:{ exact GA. } 1:{ exact DZ. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ exact Hlev. } 1:{ exact Rdt. } 1:{ exact RDT. } 1:{ exact RF. }
  clear GA Glt RDT DZ. rewrite <- E0 in *. name_memG m1.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAYs GEOs].
  tr_groupsG MUd WMd. clear MUd WMd.
  (*        gfix4: today's ST0 / SZ0 (r8 fb10G l.203-212) *)
  assert (ST0 : DSTG m1 L X0 /\ dszG X0 WS HS LB).
  { rewrite E0. unfold tfb_X0. destruct (_ && _);
      (split; [constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAYs| exact GEOs]
              | exact SZ]);
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]; constructor; assumption. }
  destruct ST0 as [ST0 SZ0].
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAYs GEOs.
  (* [comment removed for export] *)
  unfold utfRG. zs2. zs2. zs2. name_memG m2.
  pose proof (munch_refl (tfWzG L LB lo sp) m2) as MUz. pose proof (wmono_refl usegs m2) as WMz.
  call (BT L WS HS LB X0 TL lo).
  1:{ exact ST0. } 1:{ exact SZ0. } 1:{ eassumption. } 1:{ eapply relro_tfWG; try eassumption; unfold Z_TRFB_STACK in LO; lia. } 1:{ rewrite ESP. exact STK. }
  1:{ rewrite ESP. unfold Z_BT_STACK, Z_TRFB_STACK in *. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
  1:{ exact BTS0. } 1:{ reflexivity. } 1:{ reflexivity. }
  tr_groupsG MUz WMz. clear MUz WMz ST0 SZ0. rewrite <- E1 in *. rewrite ESP in *. name_memG m3.
  unfold utfRG. zs2. zs2. zs2. name_memG m4.
  pose proof (munch_refl (tfWzG L LB lo sp) m4) as MUz. pose proof (wmono_refl usegs m4) as WMz.
  call (BT L WS HS LB X1 TD lo).
  1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eapply relro_tfWG; try eassumption; unfold Z_TRFB_STACK in LO; lia. } 1:{ rewrite ESP. eassumption. }
  1:{ rewrite ESP. unfold Z_BT_STACK, Z_TRFB_STACK in *. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
  1:{ exact BTS1. } 1:{ reflexivity. } 1:{ reflexivity. }
  tr_groupsG MUz WMz. clear MUz WMz. rewrite <- E2 in *. rewrite ESP in *. name_memG m5.
  (* [comment removed for export] *)
  match goal with H : DSTG m5 L X2 |- _ => pose proof H as ST2; destruct H as [_ GB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _] end.
  pose proof GB as (hB1 & hB2 & hB3 & GBr). unfold dsB_cells in GBr.
  unfold utfRG. zs2. clear GB GBr. zs2. zs2. zs2. name_memG m6.
  pose proof (munch_refl (tfWzG L LB lo sp) m6) as MUz. pose proof (wmono_refl usegs m6) as WMz.
  call (scan_tree_specG L WS HS LB X2 TL (ds_l_max_code X2) lo).
  1:{ exact ST2. } 1:{ eassumption. } 1:{ eassumption. } 1:{ rewrite ESP. eassumption. } 1:{ rewrite ESP. unfold Z_SC_STACK. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
  1:{ left; reflexivity. } 1:{ exact Rlm0. } 1:{ cbn [tsize]. exact Rlm1. } 1:{ cbn [tsize]. exact RLn. } 1:{ exact RLl. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  tr_groupsG MUz WMz. clear MUz WMz ST2. rewrite <- E3 in *. rewrite ESP in *. name_memG m7.
  match goal with H : DSTG m7 L X3 |- _ => pose proof H as ST3; destruct H as [_ GB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _] end.
  pose proof GB as (hC1 & hC2 & hC3 & GBr). unfold dsB_cells in GBr.
  unfold utfRG. zs2. clear GB GBr. zs2. zs2. zs2. name_memG m8.
  pose proof (munch_refl (tfWzG L LB lo sp) m8) as MUz. pose proof (wmono_refl usegs m8) as WMz.
  call (scan_tree_specG L WS HS LB X3 TD (ds_d_max_code X3) lo).
  1:{ exact ST3. } 1:{ eassumption. } 1:{ eassumption. } 1:{ rewrite ESP. eassumption. } 1:{ rewrite ESP. unfold Z_SC_STACK. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
  1:{ right; reflexivity. } 1:{ exact Rdm0. } 1:{ cbn [tsize]. exact Rdm1. } 1:{ cbn [tsize]. exact RDn. } 1:{ exact RDl. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  tr_groupsG MUz WMz. clear MUz WMz ST3. rewrite <- E4 in *. rewrite ESP in *. name_memG m9.
  unfold utfRG.
  match goal with HZ : dzs m9 L (ds_strm X0) |- _ =>
    eapply (tfb_hi2G L WS HS LB X4 X5 X6 Rfin (ds_strm X0) buf last len mb d lo m0);
    [eassumption| eassumption| exact HZ| exact ES4| eassumption| exact RC| exact MU| exact WM| exact FR| eassumption| unfold Z_TRFB_STACK; lia| exact AL| exact BEL
    | exact BTS4| exact E5| exact Emb| exact E6| exact Ed| exact RBd| exact Rol| exact Rsl| exact Rst| exact BI6| exact SAFE| exact UB| exact POK| exact BOK| exact Rlen| exact Rl| exact ER] end.
Qed.

End WithBuildTree.

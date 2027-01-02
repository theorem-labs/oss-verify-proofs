(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_fb11G — U G copy of                   at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_fb11G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                    md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_fb11G.v, source md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_storedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb8G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb10G.
(*        gfix4: today's entry contract (tr_flush_block_of_entryG below; W5H Zg_geomTops takes it) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceGE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Z_tr_fbubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.TreeModel
  ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefFlushBlk12 ubsan_halts.Z.RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition fb_ubsanG (s : deflate_state) (buf : option Z) (len last : Z) : Prop :=
  0 < ds_level s ->
  let X0 := tfb_X0 s in
  let X1 := build_tree X0 TL in
  let X2 := build_tree X1 TD in
  let X3 := scan_tree X2 TL (ds_l_max_code X2) in
  let X4 := scan_tree X3 TD (ds_d_max_code X3) in
  let X5 := build_tree X4 TB in
  let mb := tfb_mb X5 in
  let X6 := tfb_X6 X5 mb in
  tfb_branch X6 buf len = 1 -> ubsan_dynG X6 mb.

Definition tr_flush_block_stmtUG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (buf : option Z) (len last lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L s -> dszG s WS HS LB -> mem_inv usegs m -> relro_clean m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_TRFB_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  BINV (4 * LB) s -> fb_safe s buf len last -> fb_ubsanG s buf len last -> fb_buf_okG WS buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  a0 = wz (dl_As L) -> a1 = wz (match buf with Some off => dl_Aw L + off | None => 0 end) -> a2 = wz len -> a3 = wz last ->
  evt usegs (tr_flush_block_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s buf len last lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_TR_FLUSH_BLOCK) fc None m (seg_rom usegs)).

(* [comment removed for export] *)
(*                   gst2c (               pin;           s2): today's G statement, every pending size (forall LB,
   BINV (4 * LB)) and the G interface conclusion tr_flush_block_stmtG; its proof is today's (r8 fb11G l.67-73) with
   this draft's G names (fb_ubsanG). *)
Lemma tr_flush_block_of_ubsanG :
  (forall LB s buf len last, fb_safe s buf len last -> BINV (4 * LB) s -> fb_ubsanG s buf len last) ->
  tr_flush_block_stmtUG -> tr_flush_block_stmtG.
Proof.
  intros HU H. unfold tr_flush_block_stmtG. intros until m. intros DR SZ MI RC STK LO AL BEL BI FBS BOK Rlen Rl E0 E1 E2 E3.
  eapply H; try eassumption. exact (HU LB s buf len last FBS BI).
Qed.

(*                   gfix4: today's entry form (r8 fb11G l.75-82, the         G pass       ), which W5H Zg_geomTops
   applies to tr_flush_block_specUG under bt19G.build_tree_specG: Z_trees_ifaceGE.tr_flush_block_stmtEG from this
   text's stmtUG; the plain fb_ubsan that W5V/U/Z_tr_fbubsan.flush_ubsan_facts gives is this text's fb_ubsanG by
   conversion (ubsan_dynG / c15G are the plain bodies under G names). *)
Lemma tr_flush_block_of_entryG : tr_flush_block_stmtUG -> tr_flush_block_stmtEG.
Proof.
  intros H. unfold tr_flush_block_stmtEG. intros until m. intros DR SZ MI RC STK LO AL BEL BI FBS FE BOK Rlen Rl E0 E1 E2 E3.
  eapply H; try eassumption. exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Z_tr_fbubsan.flush_ubsan_facts s last FE buf
    len).
Qed.

(* [comment removed for export] *)
Lemma tfb_pre_hiG : forall (LB : Z) s buf len last, 0 < ds_level s ->
  exists X0 X1 X2 X3 X4 X5 X6 mb d,
    X0 = tfb_X0 s /\ X1 = build_tree X0 TL /\ X2 = build_tree X1 TD /\ X3 = scan_tree X2 TL (ds_l_max_code X2) /\ X4 = scan_tree X3 TD (ds_d_max_code X3)
    /\ X5 = build_tree X4 TB /\ mb = tfb_mb X5 /\ X6 = tfb_X6 X5 mb /\ d = tfb_branch X6 buf len
    /\ tfb_pre s buf len last = tfb_emit d X6 mb buf len last
    /\ (RefFlushBlk13.hi_ok (4 * LB) s buf len last -> hi_bodyG (4 * LB) X0 X1 X2 X3 X4 X5 X6 mb d buf len last)
    /\ (fb_ubsanG s buf len last -> d = 1 -> ubsan_dynG X6 mb)
    /\ bits4 X6 = bits4 s.
Proof.
  intros LB s buf len last Hl. do 9 eexists.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [|split; [|split]].
  - unfold tfb_pre. rewrite (proj2 (Z.ltb_lt _ _) Hl). reflexivity.
  - intros H. exact H.
  - intros H. exact (H Hl).
  - exact (RefFlushBlk13.bits4_X6' s).
Qed.

Section WithBuildTree.
Hypothesis BT : build_tree_stmtG.

Lemma tr_flush_block_specUG : tr_flush_block_stmtUG.
Proof using All. (*        gfix4: today's annotation (r8 fb11G l.109) *)
  unfold tr_flush_block_stmtUG. intros until m. intros DR SZ MI RC STK LO AL BEL BI FBS UBS BOK Rlen Rl -> -> -> ->.
  rewrite tfb_post_gen_eqG, tr_flush_block_eq.
  destruct DR as [DZ ST]. unfold Z_TR_FLUSH_BLOCK.
  pose proof BEL as BEL0. below_openG BEL0.
  (*        gfix4: dlayR from the record and SZ, the 17-field record, the pending size as LB (r8 fb11G l.114-121) *)
  pose proof (dlayR_of _ _ _ _ _ _ ST SZ) as LAYR. pose proof SZ as (SZw & SZh & SZl). pose proof (proj2 LAYR) as GRNG0.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEO].
  pose proof LAYR as LAY'. lay_openR LAY'. pose proof (lgo_s _ _ _ _ (proj1 LAYR)) as BK. unfold blk_ok in BK.
  unfold RefFlushBlk13.fb_safe in FBS. cbv zeta in FBS. rewrite (lng_pend _ LENS) in FBS.
  try (replace (4 * ds_lit_bufsize s) with (4 * LB) in FBS by lia).
  destruct FBS as (Rlev & Rdt & _ & RF & POK & HILO).
  pose proof (munch_refl (tfWG L LB lo sp) m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUs. pose proof (wmono_refl usegs m) as WMs.
  assert (LO' : lo <= bv_unsigned sp - 512) by exact LO.
  carve_frame 64%nat STK.
  do 9 zstep.
  tr_groupsG MUs WMs. clear MUs WMs. name_memG m1.
  pose proof GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA'). unfold dsA_cells in GA'.
  uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x54)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x54)%Z).
  clear GA'.
  assert (ST : DSTG m1 L s) by (constructor; assumption).
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.ltb_ge _ _)) in HILO by lia. unfold tfb_pre in POK |- *. rewrite (proj2 (Z.ltb_ge 0 (ds_level s))) in POK |- * by lia.
    do 4 zs2.
    replace (wz (len + 5)) with (wz (wrap64 (len + 5))) by (apply Z_to_bv_eqm; rewrite wrap64_mod, Z.mod_mod by lia; reflexivity).
    unfold utfRG in *.
    eapply (tfb_emit_allG L WS HS LB s _ (ds_strm s) buf last len 0 (wrap64 (len + 5)) (wrap64 (len + 5))
              (if (wrap64 (len + 4) <=? wrap64 (len + 5)) && is_some buf then 2 else 0) lo m);
      [exact ST| exact SZ| exact DZ| reflexivity| eassumption| exact MU| exact WM| exact FR| exact STK| exact LO| exact BEL| exact BI| exact BOK| exact Rlen| exact Rl| lia
      | apply wrap64_range| apply wrap64_range| rewrite Z.eqb_refl; reflexivity| | destruct (_ && _); intros C; discriminate C| exact POK| reflexivity].
    unfold RefFlushBlk13.lo_ok in HILO. destruct buf as [off|]; cbn [is_some].
    + destruct BOK as [Ro1 Ro2]. rewrite !wrap64_id by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. cbn [andb]. exact HILO.
    + rewrite Bool.andb_false_r. exact HILO.
  - (* [comment removed for export] *)
    assert (Hlev : 0 < ds_level s) by lia.
    rewrite (proj2 (Z.ltb_lt _ _) Hlev) in HILO.
    destruct (tfb_pre_hiG LB s buf len last Hlev) as (X0 & X1 & X2 & X3 & X4 & X5 & X6 & mb & d & E0 & E1 & E2 & E3 & E4 & E5 & Emb & E6 & Ed & EPRE & HIB & UBI & B6).
    rewrite EPRE in POK |- *.
    unfold utfRG in *.
    eapply (tfb_hi1G BT L WS HS LB s X0 X1 X2 X3 X4 X5 X6 _ buf last len mb d lo m);
      [exact ST| exact SZ| exact DZ| eassumption| exact RC| exact MU| exact WM| exact FR| exact STK| exact LO| exact AL| exact BEL| exact Hlev| exact Rdt| exact RF
      | exact E0| exact E1| exact E2| exact E3| exact E4| exact E5| exact Emb| exact E6| exact Ed| apply HIB; exact HILO| exact (UBI UBS)| eapply BINV_bits4; [exact B6| exact BI]
      | exact POK| exact BOK| exact Rlen| exact Rl| reflexivity].

Qed.

End WithBuildTree.

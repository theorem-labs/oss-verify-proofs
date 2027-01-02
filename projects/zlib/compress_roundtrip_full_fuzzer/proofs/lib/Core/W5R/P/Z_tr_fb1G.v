(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_fb1G — _tr_flush_block's shared finish at every deflateInit2 geometry (mmap-port           ; generated
      by the trees porter, then HAND-EDITED: the post carries [dszG Rfin], [tfb_post_gen_eqG] is stated against
      Z_trees_ifaceG's [tr_flush_block_postG], [tfb_finishG] takes [dszG Z0]; geometry pin).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_fb1.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt a4fe16af1ae457536cc8cd369fb41889 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_cb3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_cb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_fbtailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac name_memG id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

Notation tfWG L LB lo sp := [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * LB))] (only parsing).

Notation tfWzG L LB lo sp := [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * LB))] (only parsing).

Definition tfb_post_genG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (Rfin : deflate_state) (lo : Z) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch (tfWG L LB lo sp) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ DREPG m' L Rfin /\ dszG Rfin WS HS LB.

Lemma tfb_post_gen_eqG : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s buf len last lo m,
  tr_flush_block_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s buf len last lo m
  = tfb_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB (tr_flush_block s buf len last) lo m.
Proof. reflexivity. Qed.

Definition tfRG (L : dlay) (sp : word) (last len bufp : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (dl_As L)) (wz last) a0 a1 a2 a3 a4 a5 a6 a7
      (wz len) (wz bufp) (wz (dl_As L + 2047)) (wz (dl_As L + 5912)) (wz (dl_As L + 2506)) s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition tf_frameG (ra0 s0o s1o s2o s3o s4o s5o s6o : word) : list cell := [C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0].

Lemma bi_windup_flatG : forall Z0, bi_windup Z0 = upd4 Z0 (wuF_PBG (ds_pending_buf Z0) (ds_pending Z0) (ds_bi_buf Z0) (ds_bi_valid Z0)) (wuF_PDG (ds_pending Z0) (ds_bi_valid Z0)) 0 0.
Proof. intros Z0. rewrite <- (upd4_self Z0) at 1. apply bi_windup_wuFG. Qed.

Lemma wuF_PB_lenG : forall PB PD BB BV, arr_len (wuF_PBG PB PD BB BV) = arr_len PB.
Proof. intros. unfold wuF_PBG. destruct (8 <? BV); [|destruct (0 <? BV)]; rewrite ?arr_len_set; reflexivity. Qed.

Lemma tfb_finishG : forall (L : dlay) (WS HS LB : Z) (Z0 Rfin : deflate_state) (c : cstrm) (last lo pcx : Z) (m0 : mem)
    (ra0 s0o s1o s2o s3o s4o s5o s6o sp : word)
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L Z0 -> dszG Z0 WS HS LB -> dzs m L c -> ds_strm Z0 = c -> mem_inv psegs m ->
  munch (tfWG L LB lo sp) m0 m -> wmono psegs m0 m ->
  rw_cells psegs m (bv_unsigned sp + -64) (tf_frameG ra0 s0o s1o s2o s3o s4o s5o s6o) ->
  stk psegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - 64 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  BINV (4 * LB) Z0 -> (last <> 0 -> ds_pending (bi_windup Z0) <= 4 * LB) ->
  Rfin = (if negb (last =? 0) then bi_windup Z0 else Z0) ->
  ((pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x8d8)%Z) /\ last <> 0) \/ (pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x94c)%Z) /\ last = 0)) ->
  evt psegs (tfb_post_genG ra0 sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc L WS HS LB Rfin lo m0)
      (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (dl_As L)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (dl_As L + 5912)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pcx) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ST SZ DZ ESTRM MI MU WM FR STK LO BEL BI ROOM ER [[-> NZ]|[-> ZE]]; unfold tf_frameG in *.
  -
    rewrite (proj2 (Z.eqb_neq _ _) NZ) in ER. cbn [negb] in ER. specialize (ROOM NZ). rewrite bi_windup_flatG in ER, ROOM.
    rewrite upd4_pending in ROOM. destruct BI as (RBV & RBB & RPD).
    pose proof (munch_refl (WemG L LB) m) as MUw. pose proof (wmono_refl psegs m) as WMw.
    pose proof (dlayR_of _ _ _ _ _ _ ST SZ) as LAYR. pose proof SZ as (SZw & SZh & SZl). pose proof (proj2 LAYR) as GRNG0.
    open_DSTG ST. lay_openG LAY. below_openG BEL. pose proof (lng_pend _ LENS) as LNP.
    pose proof (EMG_of_groups LB _ _ _ GA GD Gpend LNP SZl) as EMH.
    call (tfb_windupG L WS HS LB Z0 (ds_pending_buf Z0) (ds_pending Z0) (ds_bi_buf Z0) (ds_bi_valid Z0)).
    1:{ exact EMH. } 1:{ exact MI. } 1:{ exact LAYR. } 1:{ exact RBV. } 1:{ exact RBB. } 1:{ lia. } 1:{ exact ROOM. }
    match goal with H : EMG LB ?mm _ _ _ _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof H as EMf end.
    destruct (EMG_to_groups _ _ _ _ _ _ _ _ 0 0 EMf eq_refl eq_refl SZl) as (HA & HD & HP).
    clear GA GD Gpend EMH. tr_groupsG MUw WMw.
    do 10 zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold tfb_post_genG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    rewrite ER. unfold DREPG.
    match goal with |- (?A /\ ?B) /\ ?C => cut (A /\ (B /\ C)); [intros (Ha & Hb & Hc); exact (conj (conj Ha Hb) Hc)|] end.
    split.
    + match goal with |- dzs ?mm _ _ => change (dzs mm L (ds_strm Z0)) end. rewrite ESTRM. exact DZ.
    + cb_closeG HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY.
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; rewrite ?wuF_PB_lenG; assumption.
  -
    rewrite (proj2 (Z.eqb_eq _ _) ZE) in ER. cbn [negb] in ER.
    below_openG BEL.
    do 10 zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold tfb_post_genG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    rewrite ER. split; [split; [rewrite ESTRM; exact DZ| exact ST]| exact SZ].
Qed.

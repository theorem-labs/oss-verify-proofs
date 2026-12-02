(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require F_memset Z_dinit_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_kit Z_defl_model Z_defl_kit
     Z_flushpend Z_defl_arms Z_adler32 Zg_adler32_iface Zg_defl_iface Z_defl_path Zg_defl_path Zg_defl_path2 Zg_defl_path3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflStored8.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflSlow6 RefDeflSafeS DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the arm's resets after CLEAR_HASH (ff_st's tail) *)
Definition ffr (X : deflate_state) : deflate_state :=
  if Z.eqb (ds_lookahead X) 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X.

Lemma ff_st_ffr : forall X1, ff_st X1 = ffr (clear_hash (tr_stored_block X1 None 0 0)).
Proof. intros X1. unfold ff_st, ffr. cbv zeta. reflexivity. Qed.

Lemma ffr_strm : forall X, ds_strm (ffr X) = ds_strm X.
Proof. intros X. unfold ffr. destruct (Z.eqb (ds_lookahead X) 0); [destruct X; reflexivity| reflexivity]. Qed.

Lemma clear_hash_strm : forall X, ds_strm (clear_hash X) = ds_strm X.
Proof. intros X. destruct X. reflexivity. Qed.

Lemma clear_hash_lookahead : forall X, ds_lookahead (clear_hash X) = ds_lookahead X.
Proof. intros X. destruct X. reflexivity. Qed.

Lemma ff_st_strm : forall X1, ds_strm (ff_st X1) = ds_strm X1.
Proof.
  intros X1. rewrite ff_st_ffr, ffr_strm, clear_hash_strm.
  pose proof (RefDeflStored8.sb_keep X1 None 0 0) as KK. cbv zeta in KK. exact (proj1 KK).
Qed.

(* a cut inside deflate's body with every caller-saved register and s2..s5 free: Z_defl_kit.DKL at any pc *)
Definition DKA (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom psegs)).

Section FFG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTSB : tr_stored_block_stmt.

(* 0x17a50 .. 0x17a64: _tr_stored_block(s, (char* )0, 0L, 0) *)
Lemma defl_ff_tsb : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  BINV 65536 X1 -> ds_pending (tr_stored_block X1 None 0 0) <= 65536 ->
  DKA L flush rest0 lo r F fc me Q 0x17a64 (tr_stored_block X1 None 0 0) ->
  DKA L flush rest0 lo r F fc me Q 0x17a50 X1.
Proof.
  intros Q X1 BI RP KT. unfold DKA. intros until m'. intros DI. rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST].
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  pose proof (RefDeflStored8.sb_keep X1 None 0 0) as KK. cbv zeta in KK. destruct KK as (K1s & _).
  unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X1) (unbox _ ROOM)) as OL. open_zs ZS.
  zs. zs. zs. zs.
  zstep. call (HTSB L X1 None 0 0 lo).
  1:{ exact ST. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
  1:{ exact BI. } 1:{ exact RP. } 1:{ intros C; exfalso; apply C; reflexivity. } 1:{ exact I. } 1:{ lia. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem m1.
  lazymatch goal with H : stk psegs m1 _ _ |- _ => rename H into STK1 end. rewrite ESP in STK1.
  lazymatch goal with H : DST m1 L _ |- _ => rename H into ST1 end.
  assert (HX2 : exists X2, X2 = tr_stored_block X1 None 0 0) by (eexists; reflexivity). destruct HX2 as [X2 EX2].
  rewrite <- EX2 in K1s, KT, ST1. clear EX2 RP.
  unfold DKA, deflR in KT. eapply KT.
  split; [split; [rewrite K1s; do 4 eexists; exact ZS| exact ST1]|].
  split; [unfold dout; rewrite K1s; exact DOUT|]. split; [rewrite K1s; exact ROOM|].
  split; [exact FR|]. split; [exact STK1|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* 0x17a64 .. 0x17ab4: the flush = 3 test, CLEAR_HASH, slid, and the lookahead = 0 resets *)
Lemma defl_ff_clear : forall (Q : machine_state -> Prop) (X2 : deflate_state),
  flush = 3 -> ds_hash_size X2 = 32768 -> 0 <= ds_lookahead (clear_hash X2) < 2^31 ->
  DKA L flush rest0 lo r F fc me Q 0x17ab4 (ffr (clear_hash X2)) ->
  DKA L flush rest0 lo r F fc me Q 0x17a64 X2.
Proof.
  intros Q X2 F3 EHX RLA KT. unfold DKA. intros until m'. intros DI. rename m' into m.
  pose proof (clear_hash_lookahead X2) as ELA. rewrite ELA in RLA.
  assert (ESTR : ds_strm (ffr (clear_hash X2)) = ds_strm X2) by (rewrite ffr_strm; apply clear_hash_strm).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. rewrite EHX in GA.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  unfold dhead, u16arr in Ghead.
  pose proof (av16_zlength (ds_head X2) 32768 ltac:(lia)) as LH.
  destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat 65534) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
  replace (dl_Ah L + Z.of_nat (Z.to_nat 65534)) with (dl_Ah L + 65534) in H2 by lia.
  apply rw_cells_of_u8arr in H1. rewrite length_firstn, Nat.min_l in H1 by lia.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m) as MUf.
  pose proof (wmono_refl psegs m) as WMf.
  (* li a0,3; bne s6,a0,0x17ab4 *)
  zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia|].
  (* ld a0,120(s0); lw a1,132(s0); lui; addw s2; add s2; add a1,-1; sll; srl a2; add a1; sh zero,0(a1); li a1,0; jal memset *)
  zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs.
  zs. zs.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply F_memset.memset_callZ with (D := dl_Ah L) (C := 0) (N := 65534); [exact H1| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
  lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mhd end.
  assert (Ghead : dhead mhd L (clear_hash X2)).
  { unfold dhead, clear_hash. dsred. rewrite EHX. apply Z_dinit_kit.head_cleared; [exact POST| exact H2| exact (ln_head _ LENS)]. }
  clear POST H2.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mhd) as MUg.
  pose proof (wmono_refl psegs mhd) as WMg.
  (* lw a0,180(s0); sw zero,28(s2); bnez a0,0x17ab4 *)
  zs. zs.
  zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  - (* lookahead <> 0 *)
    assert (EF : ffr (clear_hash X2) = clear_hash X2).
    { unfold ffr. rewrite ELA. replace (ds_lookahead X2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
    name_mem mE. tr_groups MUf WMf. tr_groups MUg WMg.
    unfold DKA, deflR in KT. eapply KT.
    split; [split|].
    + rewrite ESTR. exact ZS.
    + rewrite EF. destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
      constructor; [do 5 eexists; unfold dsA_cells, clear_hash; dsred; rewrite EHX; close_cells GA| exact GB| exact GC
                   | do 5 eexists; unfold dsD_cells, clear_hash; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY1].
      constructor; unfold clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set;
        [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].
    + split; [rewrite ESTR; apply (dout_munch _ m mE L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
      split; [rewrite ESTR; exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
  - (* lookahead = 0: sd zero,152(s0); sw zero,172(s0); sw zero,0(s2) *)
    assert (EF : ffr (clear_hash X2) = set_insert (set_block_start (set_strstart (clear_hash X2) 0) 0) 0).
    { unfold ffr. rewrite ELA. replace (ds_lookahead X2 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
    zs. zs. zs.
    name_mem mE. tr_groups MUf WMf. tr_groups MUg WMg.
    unfold DKA, deflR in KT. eapply KT.
    split; [split|].
    + rewrite ESTR. exact ZS.
    + rewrite EF. destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
      constructor; [do 5 eexists; unfold dsA_cells, clear_hash; dsred; rewrite EHX; close_cells GA| exact GB| exact GC
                   | do 5 eexists; unfold dsD_cells, clear_hash; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY1].
      constructor; unfold clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set;
        [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].
    + split; [rewrite ESTR; apply (dout_munch _ m mE L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
      split; [rewrite ESTR; exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* the whole arm: 0x17a50 .. 0x17ab4, to the flush_pending cut of ff_st X1 *)
Lemma defl_ffg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  flush = 3 -> ff_pre X1 ->
  DKA L flush rest0 lo r F fc me Q 0x17ab4 (ff_st X1) ->
  DKA L flush rest0 lo r F fc me Q 0x17a50 X1.
Proof.
  intros Q X1 F3 (BI & RP & EHX & RLA) KT.
  apply (defl_ff_tsb Q X1 BI RP).
  pose proof (RefDeflStored8.sb_keep X1 None 0 0) as KK. cbv zeta in KK. destruct KK as (_ & _ & _ & K1h & _).
  apply (defl_ff_clear Q _ F3); [rewrite K1h; exact EHX| exact RLA|].
  rewrite <- ff_st_ffr. exact KT.
Qed.
End FFG.

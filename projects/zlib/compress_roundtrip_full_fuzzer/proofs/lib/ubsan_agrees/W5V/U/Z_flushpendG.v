(*                         (          s3, zlib 1.4): REPLACE.  Regenerated from mmap-port's 1.4 W5V/U/Z_flushpend (r13,
   the 32-byte frame) by my copy of        's                (                      ); hand fixes [14]: the G layout
   openers and the G block agreement, in the 1.3.1 G text's words. *)
(** * W5V.U.Z_flushpendG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Z_flushpend.v, source md5                                 , mover md5                                  *)
                                                  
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_memcpy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz SendModel FillWinModel RefDeflFast1 RefDeflFastM DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Z_flushpend: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FLUSH_PENDING : Z := (symaddr Symbols.Ubsan.s_flush_pending).



Definition flush_pending_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (d : deflate_state) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * LB));
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ DREPG m' L (flush_pending d) /\ dszG (flush_pending d) WS HS LB /\ dout m' L rest0 (ds_strm (flush_pending d)).
    (* [14] the 1.3.1 G post's dszG conjunct kept, so the G callers' shapes stay *)

(* [14] the 1.3.1 G text's size lemma (model only) *)
Lemma dszG_flush_pending : forall d WS HS LB, dszG (tr_flush_bits d) WS HS LB -> dszG (flush_pending d) WS HS LB.
Proof.
  intros d WS HS LB H. rewrite flush_pending_eq. cbv zeta.
  destruct (fp_len (tr_flush_bits d) =? 0); [exact H|].
  unfold dszG, fp_tail in *. cbv zeta. destruct (ds_pending (tr_flush_bits d) - fp_len (tr_flush_bits d) =? 0); exact H.
Qed.

(* [14] the G closing tactic, as the 1.3.1 G text has it (GEO, close_lensG) *)
Ltac fp_close_tacG ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEO OUT ES Ek :=
  rewrite ES; split; [split|];
  [ eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
    rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS
  | constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY | exact GEO]
  | dsred; exact OUT ].

Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.
Ltac fp_postG SZF :=
  lazymatch goal with
  | |- ?A /\ ?B /\ ?C => cut (A /\ C); [let HA := fresh in let HC := fresh in intros [HA HC]; exact (conj HA (conj SZF HC))|]
  end.

Lemma tr_flush_bits_strmG : forall s, ds_strm (tr_flush_bits s) = ds_strm s.
Proof. intros s. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.

Section FP.
Hypothesis HTFB : tr_flush_bits_stmtG.   (* [14] the 1.3.1 G text's G hypothesis *)

(* [14] the 1.3.1 G statement (dszG, dio_sepG, the size premise derived), with 1.4's 32-byte frame *)
Lemma flush_pending_specG : forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (rest0 : list byte) (nin lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> dout m L rest0 (ds_strm d) -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  dio_sepG L WS HS LB nin (Z.of_nat (length rest0)) lo ->
  fp_ok d -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending d))) <= length rest0)%nat ->
  a0 = wz (dl_S L) ->
  evt usegs (flush_pending_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_FLUSH_PENDING) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros [ZS ST] SZ OUT MI STK LO BEL IO FPOK RAO ROOM ->. unfold Z_FLUSH_PENDING.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).

  destruct FPOK as [BI FPK]. assert (PBL : ds_lit_bufsize d * 4 = 4 * LB) by lia.
  rewrite PBL in BI, FPK. cbv zeta in FPK.
  pose proof (tr_flush_bits_strmG d) as ES.
  pose proof (flush_pending_eq d) as EF. cbv zeta in EF. rewrite EF in ROOM.
  remember (tr_flush_bits d) as d1 eqn:Ed1.
  destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  assert (EL : fp_len d1 = if cs_avail_out (ds_strm d) <? ds_pending d1 then cs_avail_out (ds_strm d) else ds_pending d1).
  { unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  remember (fp_len d1) as flen eqn:Eflen. clear Eflen.

  open_zs ZS. unfold dout in OUT.
  assert (OL0 : (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { destruct (flen =? 0); [rewrite ES in ROOM; exact ROOM|].
    unfold fp_tail in ROOM. cbv zeta in ROOM. rewrite ES in ROOM.
    destruct (ds_pending d1 - flen =? 0); dsred in ROOM; unfold cs_emit in ROOM; dsred in ROOM;
      rewrite rev_append_rev, length_app, length_rev in ROOM; lia. }
  pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
  pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY. below_openG BEL. io_openG IO.   (* [14] the 1.3.1 G text's openers *)
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * LB));
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
  (* 1.4: 32-byte frame (ra s0 s1 s2 saved); NULL and alignment checks are the ubsan additions *)
  carve_frame 32%nat STK.
  repeat zstep.
  if_cases KA0; zify_cond KA0; rewrite ?unsigned_lit in KA0 by lia.
  1: { exfalso; lia. }
  assert (AL : Z.land (dl_S L) 7 = 0).
    { replace 7 with (Z.ones 3) by reflexivity. rewrite Z.land_ones by lia. change (2^3) with 8. destruct (lgo_S _ _ _ _ LAY) as (_ & M8 & _). exact M8. }
    assert (AB : bv_eqb (wz (Z.land (dl_S L) 7)) (wz 0) = true) by (rewrite AL; reflexivity).
    repeat zstep.
    rewrite AB. cbn [negb]. do 3 zstep.
  assert (ST0 : DSTG m1 L d).
  { apply (DSTG_agree m m1); [exact ST|].   (* [14] the 1.3.1 G text's G agreement *)
    eapply ag_blocksG_munch; [exact LAY| lia| lia| lia| exact MUf| exact WM| | | | |]; cbn [disjoint_from]; slia. }
  clear MUf.
  (* [14] the 1.3.1 G text's G call of tr_flush_bits (its post: the G rep PC and the size POST) *)
  call (HTFB L WS HS LB d).
  1:{ exact ST0. } 1:{ exact SZ. } 1:{ exact MI. } 1:{ exact BI. } 1:{ rewrite <- Ed1. exact RPB. } 1:{ reflexivity. }
  name_mem mC.
  clear ST0 ST LAY. rewrite <- Ed1 in PC, POST.
  rename POST into SZd. pose proof SZd as (SZdw & SZdh & SZdl).
  assert (SZF : dszG (flush_pending d) WS HS LB) by (apply dszG_flush_pending; rewrite <- Ed1; exact SZd).
  destruct PC as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEO].
  open_A GA.
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] mC) as MUf.
  pose proof (wmono_refl usegs mC) as WMf.
  (* 1.4: ld s2 (all of pending), lwu a0 (avail_out), bltu s2, a0 *)
  zstep.
  if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  1: { exfalso; lia. }
  destruct (lgo_s _ _ _ _ LAY) as (_ & M16 & _).
  assert (AL2 : Z.land (dl_As L) 7 = 0).
  { replace 7 with (Z.ones 3) by reflexivity. rewrite Z.land_ones by lia. change (2^3) with 8. lia. }
  assert (AB2 : bv_eqb (wz (Z.land (dl_As L) 7)) (wz 0) = true) by (rewrite AL2; reflexivity).
  zstep. zstep. rewrite AB2. cbn [negb].
  zs. zs. zstep.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).

  eapply (evt_cut usegs (fun ms' => ms' = _)).
  { if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm d) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; lia). apply evt_done. reflexivity.
    - assert (EA : flen = cs_avail_out (ds_strm d)) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
      zstep. apply evt_done. rewrite EA. reflexivity. }
  intros ms' ->. clear EL.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  -
    do 6 zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold flush_pending_postG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    fp_postG SZF.
    rewrite EF. replace (flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    split; [split|].
    + rewrite ES. exists zp1, zp2, zp3, zresv. exact ZS.
    + constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY| exact GEO].
    + rewrite ES. exact OUT.
  -
    do 4 zstep. rewrite ?Z.mod_small by lia.
    remember (length (cs_out_rev (ds_strm d))) as k eqn:Ek.
    assert (KL : (k + Z.to_nat flen <= length rest0)%nat).
    { replace (flen =? 0) with false in ROOM by (symmetry; apply Z.eqb_neq; lia).
      unfold fp_tail in ROOM. cbv zeta in ROOM. rewrite ES in ROOM.
      destruct (ds_pending d1 - flen =? 0); dsred in ROOM; rewrite cs_emit_out_len, arr_slice_length', <- Ek in ROOM; lia. }
    pose proof (u8arr_sub_bytes _ (dl_Ab L) _ (Z.to_nat (ds_pending_out d1)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen)) = Z.to_nat flen)
      by (rewrite length_map; apply arr_slice_length').
    destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat flen) OUT ltac:(rewrite OL; lia)) as (O1 & O2 & O3). clear OUT.
    assert (LO1 : length (firstn k (outv rest0 (ds_strm d))) = k) by (rewrite length_firstn, OL; lia).
    assert (LO3 : length (skipn (k + Z.to_nat flen) (outv rest0 (ds_strm d))) = (length rest0 - (k + Z.to_nat flen))%nat) by (rewrite length_skipn, OL; lia).
    call (memcpy_Z (dl_NO L + Z.of_nat k) (dl_Ab L + ds_pending_out d1) flen).
    1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ zsepG. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat flen) LO1 O1 PC O3) as OUT.
    fold (zb8 (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen)) in OUT.
    rewrite <- (arr_slice_length' (ds_pending_buf d1) (ds_pending_out d1) flen) in OUT. rewrite Ek in OUT.
    rewrite <- outv_emit in OUT by (rewrite <- Ek, arr_slice_length'; exact KL).
    assert (OL' : length (outv rest0 (cs_emit (ds_strm d) (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen))) = length rest0).
    { apply outv_length. rewrite cs_emit_out_len, arr_slice_length', <- Ek. lia. }
    clear O1 O3 PC POST SRC LSRC LO1 LO3.
    zs. zs. zstep.
    if_cases KB1; zify_cond KB1; rewrite ?unsigned_lit in KB1 by lia.
    1: { exfalso; lia. }
    zstep. if_cases KB2; zify_cond KB2; rewrite ?unsigned_lit in KB2 by lia.
    1: { exfalso; lia. }
    zstep. if_cases KB3; zify_cond KB3; rewrite ?unsigned_lit in KB3 by lia.
    1: { exfalso; lia. }
    zs. zs. zs. zstep. if_cases KB4; zify_cond KB4; rewrite ?unsigned_lit in KB4 by lia.
    1: { exfalso; lia. }
    zstep. if_cases KB5; zify_cond KB5; rewrite ?unsigned_lit in KB5 by lia.
    1: { exfalso; lia. }
    zstep. if_cases KB6; zify_cond KB6; rewrite ?unsigned_lit in KB6 by lia.
    1: { exfalso; lia. }
    do 10 zs.
    zstep.
    if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    +
      do 6 zstep.
      release_frame FR STK (bv_unsigned sp).
      apply evt_done. unfold flush_pending_postG. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
      fp_postG SZF.
      rewrite EF. replace (flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      tr_groupsG MUf WMf.
      fp_close_tacG ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEO OUT ES Ek.
    +
      do 2 zs. do 6 zstep.
      release_frame FR STK (bv_unsigned sp).
      apply evt_done. unfold flush_pending_postG. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
      fp_postG SZF.
      rewrite EF. replace (flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      tr_groupsG MUf WMf.
      fp_close_tacG ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEO OUT ES Ek.
Qed.
End FP.

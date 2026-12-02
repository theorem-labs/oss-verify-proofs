(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_defl_hdr.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_arms OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_putmsb OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_defl_hdr: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac post_call_keep segs m :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  pose proof MUc as MUKEEP;
  lazymatch type of MUc with
  | munch _ m ?m' =>
      transport_after_call segs m m' MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try destruct_ands PO;
  try (lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      lazymatch eval vm_compute in (andb (Z.leb 0 n) (Z.ltb n 18446744073709551616)) with
      | true => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity)
      | false => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
      end
  end).


Definition hflags (X : deflate_state) : Z :=
  if ds_level X <? 2 then 0 else if ds_level X <? 6 then 1 else if ds_level X =? 6 then 2 else 3.

Definition hw0 (f : Z) : Z := if f =? 0 then 30721 else if f =? 1 then 30814 else if f =? 2 then 30876 else 30938.
Definition hw1 (f : Z) : Z := if f =? 0 then 30783 else if f =? 1 then 30845 else if f =? 2 then 30907 else 30969.

Definition hdr_fin (s3 : deflate_state) : deflate_state := set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE.







Lemma swrap_loc : forall z, bv_swrap 32 z = (z + 2^31) mod 2^32 - 2^31.
Proof. intro z. reflexivity. Qed.

Lemma hflags_range : forall X, hflags X = 0 \/ hflags X = 1 \/ hflags X = 2 \/ hflags X = 3.
Proof. intros X. unfold hflags. destruct (_ <? 2); [tauto|]. destruct (_ <? 6); [tauto|]. destruct (_ =? 6); tauto. Qed.

Lemma zhdr_eq0 : forall s, ds_w_bits s = 15 -> 0 <= ds_strategy s <= 1 -> ds_strstart s = 0 ->
  zhdr_st s = hdr_fin (putShortMSB s (hw0 (hflags s))).
Proof.
  intros s WB SG SS. unfold zhdr_st, hdr_fin. rewrite WB.
  replace (Z_HUFFMAN_ONLY <=? ds_strategy s) with false by (symmetry; apply Z.leb_gt; unfold Z_HUFFMAN_ONLY; lia). cbn [orb].
  cbv zeta. change (ds_strstart (putShortMSB s ?h)) with (ds_strstart s). rewrite SS. cbn [negb Z.eqb].
  replace (if ds_level s <? 2 then 0 else if ds_level s <? 6 then 1 else if ds_level s =? 6 then 2 else 3) with (hflags s) by reflexivity.
  destruct (hflags_range s) as [E|[E|[E|E]]]; rewrite E; reflexivity.
Qed.

Lemma zhdr_eq1 : forall s, ds_w_bits s = 15 -> 0 <= ds_strategy s <= 1 -> ds_strstart s <> 0 ->
  zhdr_st s = hdr_fin (put_adler (putShortMSB s (hw1 (hflags s)))).
Proof.
  intros s WB SG SS. unfold zhdr_st, hdr_fin, put_adler. rewrite WB.
  replace (Z_HUFFMAN_ONLY <=? ds_strategy s) with false by (symmetry; apply Z.leb_gt; unfold Z_HUFFMAN_ONLY; lia). cbn [orb].
  cbv zeta. change (ds_strstart (putShortMSB s ?h)) with (ds_strstart s).
  replace (ds_strstart s =? 0) with false by (symmetry; apply Z.eqb_neq; exact SS). cbn [negb].
  replace (if ds_level s <? 2 then 0 else if ds_level s <? 6 then 1 else if ds_level s =? 6 then 2 else 3) with (hflags s) by reflexivity.
  destruct (hflags_range s) as [E|[E|[E|E]]]; rewrite E; reflexivity.
Qed.
(*                    the header word deflate passes to its first putShortMSB call at 1.4 (       ): CMF/FLG with the
   level flags and the PRESET_DICT bit, rounded to a multiple of 31 *)
Definition hdrw (X : deflate_state) : Z := if 0 <? ds_strstart X then hw1 (hflags X) else hw0 (hflags X).


Section HDRG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.



Lemma defl_hdrg : forall (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 1 -> ds_w_bits X = 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 65536 -> ds_lit_bufsize X = 16384 ->
  0 <= cs_adler (ds_strm X) < 2^64 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (zhdr_st X) -> ds_status (flush_pending (zhdr_st X)) = 113 -> 0 <= ds_pending (flush_pending (zhdr_st X)) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending (zhdr_st X)))) <= length rest0)%nat ->
  (ds_pending (flush_pending (zhdr_st X)) <> 0 -> DKL L flush rest0 lo r F fc me Q (flush_pending (zhdr_st X))) ->
  (ds_pending (flush_pending (zhdr_st X)) = 0 -> DK L flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) (flush_pending (zhdr_st X))) ->
  DKS L flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0x174)%Z) X.
Proof using HTFB CTX inp.
  intros Q X WR WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK STF RPF ROOMF KL K90.
  assert (C_TAIL : forall (s3 : deflate_state) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word) (mm : mem),
    zhdr_st X = hdr_fin s3 ->
    ds_lit_bufsize s3 = 16384 -> cs_avail_out (ds_strm s3) = cs_avail_out (ds_strm X) ->
    DINV L rest0 lo r me s3 mm ->
    evt usegs Q (MS (deflR L flush r z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0x22c)%Z)) fc None mm (seg_rom usegs))).
  { intros s3 z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 mm EH3 LBS3 ES3 (DR3 & DOUT3 & ROOM3 & FR3 & STK3 & MU3 & WM3 & MI3).
    destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
    destruct DR3 as [ZS3 ST3]. destruct ST3 as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS3 LAY3].
    open_zs ZS3. open_A GA.
    lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK3 ltac:(lia))) as STKB.
    pose proof (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK3 ltac:(lia))) as STKA.
    clear STK3.
    unfold deflR. unfold defl_frame in FR3. unfold defl_W in MU3.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_S L, dl_S L + 112); (lo, bv_unsigned (r_sp r) + -64)] mm) as MUf. pose proof (wmono_refl usegs mm) as WMf.
    zs. zs. zs. zs.
    call (adler32_null_spec lo 0 0).
    all: try first [ lia | eassumption | (rewrite ESP; exact STKA) | (rewrite ESP; unfold ADLER32_FRAME; lia) ].
    zs. zs. zs. zs. zs.
    name_mem mC. tr_groups MUf WMf.
    assert (DRH : DREP mC L (zhdr_st X)).
    { rewrite EH3. unfold hdr_fin. split.
      - dsred. do 4 eexists. unfold zs_call_cells, zs_priv_cells, adler32_init. cbn [app]. dsred. close_cells ZS3.
      - constructor; [do 5 eexists; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS3 | exact LAY3]. }
    assert (DOH : dout mC L rest0 (ds_strm (zhdr_st X))).
    { rewrite EH3. unfold hdr_fin. dsred. apply (dout_munch _ mm mC L rest0 _ DOUT3 ROOM3 MUf WMf); cbn [disjoint_from]; slia. }
    clear ZS3 GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
    lazymatch type of MU3 with ?T => set (MUold := T) in MU3 end.
    zh_drop_defs; eapply evt_cut; [ eapply (flush_pending_spec HTFB L (zhdr_st X) rest0 (zlength inp) lo) | post_call_keep usegs mC ].
    all: try first [ exact DRH | exact DOH | (rewrite ESP; eassumption) | (rewrite ESP; lia) | (rewrite ESP; unfold dlay_below; lia) | exact IO | exact FPOK
                   | (rewrite EH3; unfold hdr_fin; dsred; rewrite LBS3; reflexivity) | (rewrite EH3; unfold hdr_fin; dsred; rewrite ES3; exact RAO)
                   | exact (unbox _ ROOMF) | eassumption | reflexivity ].
    name_mem mD.
    assert (MUE : munch (defl_W L rest0 lo r) me mD) by (eapply munch_trans; [exact MU3 | refine (munch_weaken _ _ _ _ _ MUKEEP); unfold sub_fp, defl_W; intros xq Hxq; cbn [outside] in *; destruct_ands Hxq; rewrite ?ESP in *; repeat split; try exact I; intro; slia]).
    clear MUKEEP.
    lazymatch goal with H : stk usegs mD _ _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    assert (DIF : DINV L rest0 lo r me (flush_pending (zhdr_st X)) mD).
    { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [exact FR3|].
      split; [exact (stk_merge usegs mD lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB ltac:(lia))|].
      split; [exact MUE|]. split; eassumption. }
    destruct DRF as [_ STF']. destruct STF' as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
    zs. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    - unfold DKL, DK, deflR in KL. eapply (KL ltac:(lia)). exact DIF.
    - zs. rewrite STF. zs. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs.
      unfold DK, deflR in K90. eapply (K90 ltac:(lia)). exact DIF.
  }
  unfold DKS. intros until m'. intros DI.
  pose proof DI as DI0.
  destruct DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA.
  clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS DOUT ROOM FR STK MU WM.
  assert (JN : forall (v10 v11 v12 : word), v10 = wz 30720 -> v11 = wz (64 * hflags X) ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 v10 v11 v12 (wz 1) y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0x1ac)%Z)) fc None m' (seg_rom usegs))).
  { intros v10 v11 v12 E10 E11. subst v10 v11. unfold deflR.
    do 22 zs.
    destruct DI0 as (DR0 & DO0 & RO0 & FR0 & ST0 & MU0 & WM0 & MI0).
    destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
    lay_open LAY. below_open BEL.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    pose proof (wmono_refl usegs m') as WR0.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m') as MUf.
    assert (SFX : sub_fp [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] (defl_W L rest0 lo r)).
    { unfold sub_fp, defl_W. intros x Hx. cbn [outside] in *. destruct_ands Hx. repeat split; try exact I; intro; slia. }
    set (MUold := munch (defl_W L rest0 lo r) me m') in MU0.
    call (putShortMSB_spec L X (hdrw X) (hdrw X) lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    1: reflexivity.
    1: (unfold hdrw; destruct (0 <? ds_strstart X); destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E;
        apply bv_eq; vm_compute; reflexivity).
    name_mem mA.
    assert (MUn : munch (defl_W L rest0 lo r) me mA)
      by (eapply munch_trans; [ exact MU0 | eapply (munch_weaken [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] (defl_W L rest0 lo r) m' mA SFX); exact MUf ]).
    pose proof POST as POST2. destruct POST2 as [ZSA STA]. unfold dzs in ZSA. destruct ZSA as (pA1 & pA2 & pA3 & rA & ZH).
    unfold zs_call_cells, zs_priv_cells in ZH. cbn [app] in ZH.
    destruct STA as [GAa GBa GCa GDa Glta Gdta Gbta Gblca Gheapa Gdepa Gwina Gpreva Gheada Gpenda LENSa LAYa]. open_A GAa.
    zs.
    change (ds_strstart (putShortMSB X ?h)) with (ds_strstart X).
    assert (ESX : bv_unsigned (sx32 (wz (ds_strstart X))) = ds_strstart X).
    { assert (W1 : bv_unsigned (wz (ds_strstart X)) = ds_strstart X) by (apply unsigned_lit; lia).
      assert (SW : bv_swrap 32 (ds_strstart X) = ds_strstart X) by (rewrite swrap_loc; Z.div_mod_to_equations; lia).
      unfold sx32. rewrite W1, SW. apply unsigned_lit; lia. }
    zstep. if_cases KS2; zify_cond KS2; rewrite ?ESX in KS2.
    - (* strstart = 0: no adler, straight to the tail at         *)
      eapply (C_TAIL (putShortMSB X (hdrw X))).
      + unfold hdrw. replace (0 <? ds_strstart X) with false by (symmetry; apply Z.ltb_ge; lia).
        exact (zhdr_eq0 X WB SG KS2).
      + unfold putShortMSB, put_byte. dsred. exact LBS.
      + reflexivity.
      + split; [exact POST|].
        split; [unfold putShortMSB, put_byte; dsred; apply (dout_munch _ m' mA L rest0 _ DO0 RO0 MUf WR0); cbn [disjoint_from]; slia|].
        split; [exact RO0|]. split; [exact FR0|]. split; [exact ST0|]. split; [exact MUn|]. split; eassumption.
    - (* strstart <> 0: the adler halves (       -       ), then the tail *)
      rd_lo2 ZH 96%nat.
      zs. zs. zs. zs.
      change (cs_adler (ds_strm (putShortMSB X ?h))) with (cs_adler (ds_strm X)).
      set (ADL := cs_adler (ds_strm X)).
      lazymatch type of POST with DREP _ _ ?s1 => set (X1 := s1) in * end.
      set (MUoldB := munch (defl_W L rest0 lo r) me mA) in MUn.
      pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] mA) as MUg.
      assert (LAND16 : Z.land ADL 65535 = ADL mod 2^16) by (change 65535 with (Z.ones 16); apply Z.land_ones; lia).
      assert (RADA : 0 <= ADL < 2^64) by exact RAD.
      assert (HADL : cs_adler (ds_strm X1) = ADL) by (subst X1; unfold putShortMSB, put_byte; cbn; reflexivity).
      zs.
      call (putShortMSB_spec L X1 (wrap32 (Z.shiftr ADL 16)) (bv_swrap 32 (Z.shiftr ADL 16 + 0)) lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
      1: reflexivity.
      1: reflexivity.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mB end.
      match goal with H : munch [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] mA mB |- _ => pose proof H as CM2 end.
      assert (MUnB : munch (defl_W L rest0 lo r) me mB)
        by (eapply munch_trans; [exact MUn | eapply (munch_weaken [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] (defl_W L rest0 lo r) mA mB SFX); exact CM2]).
      lazymatch goal with H : DREP mB L ?s2 |- _ => rename H into POSTB; set (X2 := s2) in * end.
      pose proof POSTB as POST3. destruct POST3 as [ZSB STB]. unfold dzs in ZSB. destruct ZSB as (pB1 & pB2 & pB3 & rB & ZHB).
      unfold zs_call_cells, zs_priv_cells in ZHB. cbn [app] in ZHB.
      destruct STB as [GAb GBb GCb GDb Gltb Gdtb Gbtb Gblcb Gheapb Gdepb Gwinb Gprevb Gheadb Gpendb LENSb LAYb]. open_A GAb.
      rd_lo2 ZHB 96%nat.
      zs.
      clear CM2.
      set (MUoldC := munch (defl_W L rest0 lo r) me mB) in MUnB.
      zs. zs.
      assert (HADL2 : cs_adler (ds_strm X2) = ADL) by (subst X2; rewrite <- HADL; subst X1; unfold putShortMSB, put_byte; cbn; reflexivity).
      call (putShortMSB_spec L X2 (Z.land ADL 65535) (Z.land ADL 65535) lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
      1: reflexivity.
      1: (rewrite HADL2; unfold zx16; rewrite unsigned_lit by lia; f_equal; symmetry; exact LAND16).
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mC end.
      match goal with H : munch [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] mA mC |- _ => pose proof H as CM3 end.
      assert (MUnC : munch (defl_W L rest0 lo r) me mC)
        by (eapply munch_trans; [exact MUn | eapply (munch_weaken [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] (defl_W L rest0 lo r) mA mC SFX); exact CM3]).
      lazymatch goal with H : DREP mC L ?s3 |- _ => rename H into POSTC end.
      eapply (C_TAIL (putShortMSB X2 (Z.land ADL 65535))).
      + rewrite (zhdr_eq1 X WB SG KS2). subst X2 X1 ADL. unfold hdrw.
        replace (0 <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; lia).
        reflexivity.
      + subst X2 X1. unfold putShortMSB, put_byte. dsred. exact LBS.
      + reflexivity.
      + split; [exact POSTC|].
        split; [eapply (dout_munch _ m' mC L rest0 (ds_strm X) DO0 RO0 MUf WR0); cbn [disjoint_from]; slia|].
        split; [exact RO0|]. split; [exact FR0|]. split; [exact ST0|]. split; [exact MUnC|]. split; eassumption.
  }
  unfold deflR.
  zs. zstep.
  replace (bv_eqb (wz (ds_wrap X)) (wz 0)) with false by (rewrite WR; reflexivity).
  cbv iota. zs. zs.
  zs. zs. zs. zs. zs.
  zstep. if_cases KSG; zify_cond KSG; rewrite ?signed_wz in KSG by lia; [exfalso; lia|]. clear KSG.
  zs. zs. zstep. if_cases KL2; zify_cond KL2; rewrite ?signed_wz in KL2 by lia.
  1: (zs; zstep; if_cases KL6; zify_cond KL6; rewrite ?unsigned_lit in KL6 by lia).
  1: (zstep; if_cases KE6; zify_cond KE6; rewrite ?unsigned_lit in KE6 by lia).
  1: (zs; zstep). 2: (zs; zstep). 3: (zs; zstep). 4: zs.
  1: assert (HF : hflags X = 2) by (unfold hflags; destruct (Z.ltb_spec (ds_level X) 2); [lia|]; destruct (Z.ltb_spec (ds_level X) 6); [lia|]; destruct (Z.eqb_spec (ds_level X) 6); lia).
  2: assert (HF : hflags X = 3) by (unfold hflags; destruct (Z.ltb_spec (ds_level X) 2); [lia|]; destruct (Z.ltb_spec (ds_level X) 6); [lia|]; destruct (Z.eqb_spec (ds_level X) 6); lia).
  3: assert (HF : hflags X = 1) by (unfold hflags; destruct (Z.ltb_spec (ds_level X) 2); [lia|]; destruct (Z.ltb_spec (ds_level X) 6); lia).
  4: assert (HF : hflags X = 0) by (unfold hflags; destruct (Z.ltb_spec (ds_level X) 2); lia).
  all: eapply JN; [ rewrite WB; apply bv_eq; vm_compute; reflexivity | rewrite HF; reflexivity ].
  (* the three putShortMSB calls' premises, shelved by [call] *)
  Unshelve.
  all: first [ eassumption
             | (rewrite ESP; unfold dlay_below; lia)
             | (rewrite ESP; lia)
             | lia
             | (subst X2 X1; unfold putShortMSB, put_byte in *; dsred; lia)
             | (subst X1; unfold putShortMSB, put_byte in *; dsred; lia)
             | (unfold hdrw, hw0, hw1; repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia)
             | (apply Z.mod_small; unfold hdrw, hw0, hw1; repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia)
             | (rewrite wrap32_mod; apply Z.mod_pos_bound; lia)
             | (unfold wrap32; change 4294967295 with (2^32-1); rewrite Z.land_ones by lia; unfold bv_swrap, bv_wrap, bv_modulus; Z.div_mod_to_equations; lia)
             | (unfold bv_swrap, bv_wrap, bv_modulus, wrap32; change 4294967295 with (2^32-1); rewrite Z.land_ones by lia; Z.div_mod_to_equations; lia)
             | (rewrite swrap_loc, wrap32_mod; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)
             | (change 65535 with (2^16-1); rewrite Z.land_ones by lia; lia)
             | (apply Z.mod_small; change 65535 with (2^16-1); rewrite Z.land_ones by lia; lia) ].
Qed.
End HDRG.

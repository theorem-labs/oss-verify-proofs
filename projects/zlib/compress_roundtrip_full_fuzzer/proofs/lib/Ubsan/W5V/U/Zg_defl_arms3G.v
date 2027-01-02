(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_defl_arms3G — deflate()'s small arms with s3 FREE (                  , roots step 2; the s3-free twins
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      that the U roots' arms call, beside W5V/U/Z_defl_kitG3).

    - [defl_buferrG3]: W5V/U/Z_defl_armsG's [defl_buferrG] (the Z_BUF_ERROR return at         /         /        )
      with s3 = y19 for [r_s3 r] and [DKEG3] for [DKEG]; its walk, unchanged (s3 is only carried, and the epilogue
      reloads it).
    - [defl_lf0gG3]: W5V/U/Zg_defl_blocksG's [defl_lf0gG] (last_flush = -1, return Z_OK at        ) the same way.
    - [defl_fingG3]: W5H/U/Zg_defl_finG's [defl_fingG] (gfrz-c1: wrap <> 2) the same way; a UNIT (its s3-fixed twins
      G021 / G187 are        's; the walk carries s3 and is otherwise theirs).  Wrap 2 is W5V/U/DeflGzTrlG's. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit
  ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_putmsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_putmsbG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac to_epi := repeat (lazymatch goal with |- evt _ _ (MS _ _ ?p _ _ _ _) => (let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_deflate + 0xf28)%Z) in lazymatch p with wz symaddr_p1 => fail | _ => first [ zs | (assert (E1 : bv_eqb (wz (symaddr Symbols.Ubsan.s_z_errmsg)) (wz (-56)) = false) by (vm_compute; reflexivity); rewrite E1; cbn [negb]) ] end) end).

Lemma le8_split2 : forall v : word, firstn 2 (le8 v) = le2 v.
Proof.
  intros v. unfold le8, le2, word_to_le_bytes. cbn [Z_to_le_bytes firstn]. reflexivity.
Qed.

Lemma rw_cells_split82 : forall m A pre post (v : word),
  rw_cells usegs m A (pre ++ C8 v :: post) -> rw_cells usegs m A (pre ++ C2 v :: CB 6 (skipn 2 (le8 v)) :: post).
Proof.
  intros m A pre post v H. destruct H as [[Hwf Hb] Hw].
  assert (EB : cells_bytes (pre ++ C2 v :: CB 6 (skipn 2 (le8 v)) :: post) = cells_bytes (pre ++ C8 v :: post)).
  { set (T := skipn 2 (le8 v)).
    assert (E : le8 v = le2 v ++ T) by (subst T; rewrite <- (le8_split2 v); symmetry; apply firstn_skipn).
    rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite E. rewrite <- !app_assoc. reflexivity. }
  assert (ES : cells_size (pre ++ C2 v :: CB 6 (skipn 2 (le8 v)) :: post) = cells_size (pre ++ C8 v :: post)).
  { rewrite !cells_size_app. cbn [cells_size csize]. lia. }
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. cbn [cells_wf cell_wf]. split; [exact I|]. split; [|exact H3].
    rewrite length_skipn, length_le8. reflexivity.
  - rewrite EB. exact Hb.
  - rewrite ES. exact Hw.
Qed.

Section ARMS3.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

Lemma defl_buferrG3 : forall (Q : machine_state -> Prop) (X : deflate_state) (pc : Z)
    (y1 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m : mem),
  pc = (symaddr (Symbols.Ubsan.s_deflate + 0x128)%Z) \/ pc = (symaddr (Symbols.Ubsan.s_deflate + 0x168)%Z) \/ pc = (symaddr (Symbols.Ubsan.s_deflate + 0x528)%Z) ->
  DINVG L WS HS LB rest0 lo r me X m ->
  DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return X Z_BUF_ERROR)) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz (dl_S L)) (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17
                       y18 y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz pc) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros HPC (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) HK.
  assert (RLP : relro_clean m) by (apply (defl_relroG L WS HS LB inp rest0 lo r me CTX); exact MU).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct (errmsg_cells _ RLP) as [GOTE TABE]. unfold Z_GOT_ERRMSG in GOTE. unfold Z_ERRMSG, Z_ERRMSG_PTRS in TABE, GOTE. cbn [map] in TABE.
  destruct DR as [ZS ST]. open_zs ZS. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] m) as MUg. pose proof (wmono_refl usegs m) as WMg.
  assert (FIN : forall mE, munch [(dl_S L, dl_S L + 112)] m mE -> wmono usegs m mE -> mem_inv usegs mE ->
            munch (defl_WG L WS HS LB rest0 lo r) me mE -> wmono usegs me mE ->
            rw_cells usegs mE (bv_unsigned (r_sp r) + -56) (defl_frame r) -> stk usegs mE lo (bv_unsigned (r_sp r) + -56) -> (* mmap-port 1.4: the frame cells and the stack fact are at sp - 56 (W5V DINVG) *)
            dzs mE L (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)) ->
            DINVG L WS HS LB rest0 lo r me (fst (err_return X Z_BUF_ERROR)) mE).
  { intros mE MUg' WMg' MI' MU' WM' FR' STK' ZS'.
    split; [split|].
    - unfold err_return. cbn [fst]. dsred. exact ZS'.
    - apply DSTxG_set_strm; [intros HB; exact HB|].
      apply (DSTG_agree m mE L X ST). pose proof (stg_lay _ _ _ _ ST) as LAYs.
      eapply ag_blocksG_munch; [exact LAYs| lia| lia| lia| exact MUg'| exact WMg'| | | | |]; cbn [disjoint_from]; slia.
    - split; [unfold err_return; cbn [fst]; dsred; exact SZ|].
      split; [unfold err_return; cbn [fst]; dsred; apply (dout_munch _ m mE L rest0 _ DOUT ROOM MUg' WMg'); cbn [disjoint_from]; slia|].
      split; [unfold err_return; cbn [fst]; dsred; exact ROOM|].
      split; [exact FR'|]. split; [exact STK'|]. split; [exact MU'|]. split; [exact WM'| exact MI']. }
  destruct HPC as [->|[->| ->]].
  - zs. zs. zs. zs. name_mem mE. to_epi.
    eapply HK. apply FIN; [exact MUg| exact WMg| eassumption| exact MU| exact WM| exact FR| exact STK|].
    unfold Z_BUF_ERROR, MSG_ERR. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
    do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZS.
  - zs. zs. zs. zs. zs. name_mem mE. to_epi.
    eapply HK. apply FIN; [exact MUg| exact WMg| eassumption| exact MU| exact WM| exact FR| exact STK|].
    unfold Z_BUF_ERROR, MSG_ERR. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
    do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZS.
  - zs. zs. zs. zs. zs. name_mem mE. to_epi.
    eapply HK. apply FIN; [exact MUg| exact WMg| eassumption| exact MU| exact WM| exact FR| exact STK|].
    unfold Z_BUF_ERROR, MSG_ERR. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
    do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZS.
Qed.

Lemma defl_lf0gG3 : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m' : mem),
  DINVG L WS HS LB rest0 lo r me X m' -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush X (-1)) ->
  evt usegs Q (MS (deflR3 L flush r y1 y5 y6 y7 y10 y11 (wz 0) y13 y14 y15 y16 y17 y19 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xf20)%Z)) fc None m' (seg_rom usegs)).
Proof using All.
  intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) HKG.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR3. unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zs. zs. name_mem mA.
  tr_groupsG MUf WMf.
  eapply HKG.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO].
  - split; [exact SZ|]. split; [apply (dout_munch _ m' mA L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma defl_fingG3 : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 -> ds_wrap X <> 2 ->
  (flush = 4 -> 0 < ds_wrap X ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using All.
  intros Q X HFL RW W2 TRL KOK KEND KT1 KT0. unfold DKSG3. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  unfold deflR3.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  -
    assert (F4 : flush = 4) by lia. specialize (KEND F4). specialize (KT1 F4). specialize (KT0 F4). specialize (TRL F4). clear KOK.
    pose proof DI as DI0. destruct DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
    destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO]. open_zs ZS. open_A GA.
    lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
    assert (HW : ds_wrap X = -2 \/ ds_wrap X = -1 \/ ds_wrap X = 0 \/ ds_wrap X = 1) by lia.
    zs.
    destruct HW as [EW|[EW|[EW|EW]]]; rewrite EW; zstep; closed_br.
    1,2,3: zs; zs; eapply (KEND ltac:(lia)); exact DI0.
    assert (WP : 0 < ds_wrap X) by lia. specialize (KT1 WP). specialize (KT0 WP). destruct (TRL WP) as (RP0 & RP4 & RAD & LBS & RAO & FPOK & EWR & RPF & ROOMF).
    clear KEND TRL.
    zs. zs. zstep. closed_br. repeat ((let symaddr_p2 := constr:(symaddr Symbols.Ubsan.s_putShortMSB) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p2) _ _ _ _) => fail | _ => zs end)).
    clear GA ZS. clear DOUT ROOM FR STK MU WM MI.
    pose proof DI0 as (DR4 & SZ4 & DOUT4 & ROOM4 & FR4 & STK4 & MU4 & WM4 & MI4). unfold defl_frame in FR4. unfold defl_WG in MU4.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    assert (W32 : forall x, wrap32 x = x mod 2^32) by (intro x; unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity).
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] m') as MUx. pose proof (wmono_refl usegs m') as WMx.
    call (putShortMSB_specG L WS HS LB X (wrap32 (Z.shiftr (cs_adler (ds_strm X)) 16)) (bv_swrap 32 (cs_adler (ds_strm X) ≫ 16 + 0)) lo).
    1:{ exact DR4. } 1:{ exact SZ4. } 1:{ exact MI4. }
    1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ rewrite ESP. lia. } 1:{ lia. } 1:{ lia. }
    1:{ rewrite W32. apply Z.mod_pos_bound. lia. }
    1:{ rewrite W32. generalize (cs_adler (ds_strm X) ≫ 16) as A0. intro A0. unfold bv_swrap. unfold bv_wrap, bv_half_modulus, bv_modulus. change (2^(32-1)) with 2147483648. change (2^32) with 4294967296. try (change (Z.of_N (2^32)) with 4294967296). try (change (Z.of_N (2^(32-1))) with 2147483648). vm_compute (2^32). lia. }
    1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : DREPG mD L _ |- _ => rename H into DR1 end.
    lazymatch goal with H : dszG (putShortMSB _ _) _ _ _ |- _ => rename H into SZ1 end.
    lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MI1 end.
    pose proof DR1 as DR1c. destruct DR1 as [ZS1 ST1]. unfold putShortMSB, put_byte in ZS1. dsred in ZS1. open_zs ZS1.
    pose proof (rw_cells_split82 mD (dl_S L)
       [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz (cs_avail_in (ds_strm X))); CB 4 zp0; C8 (wz (cs_total_in (ds_strm X)));
        C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp4;
        C8 (wz (cs_total_out (ds_strm X))); C8 (wz (msg_ptr (cs_msg (ds_strm X)))); C8 (wz (dl_As L));
        C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz (cs_data_type (ds_strm X))); CB 4 zp5]
       [C8 zresv0] (wz (cs_adler (ds_strm X))) ZS1) as ZS2. clear ZS1.
    repeat ((let symaddr_p3 := constr:(symaddr Symbols.Ubsan.s_putShortMSB) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p3) _ _ _ _) => fail | _ => zs end)).
    assert (PD : forall b, ds_pending (putShortMSB X b) = ds_pending X + 2) by (intro b; unfold putShortMSB, put_byte; dsred; lia).
    assert (L16 : forall A, 0 <= Z.land A 65535 < 65536) by (intro A; change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; change (2^16) with 65536; apply Z.mod_pos_bound; lia).
    call (putShortMSB_specG L WS HS LB (putShortMSB X (wrap32 (cs_adler (ds_strm X) ≫ 16))) (Z.land (cs_adler (ds_strm X)) 65535) (Z.land (cs_adler (ds_strm X)) 65535) lo).
    1:{ exact DR1c. } 1:{ exact SZ1. } 1:{ exact MI1. }
    1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite PD. lia. } 1:{ rewrite PD. lia. }
    1:{ pose proof (L16 (cs_adler (ds_strm X))). lia. }
    1:{ apply Z.mod_small. pose proof (L16 (cs_adler (ds_strm X))). lia. }
    1:{ reflexivity. } 1:{ unfold zx16. rewrite unsigned_lit by lia. f_equal. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. }
    name_mem mE.
    lazymatch goal with H : DREPG mE L _ |- _ => rename H into DR2 end.
    lazymatch goal with H : dszG (putShortMSB _ _) _ _ _ |- _ => rename H into SZ2 end.
    lazymatch goal with H : mem_inv usegs mE |- _ => rename H into MI2 end.
    repeat ((let symaddr_p4 := constr:(symaddr Symbols.Ubsan.s_flush_pending) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p4) _ _ _ _) => fail | _ => zs end)).
    assert (DOE : dout mE L rest0 (ds_strm (put_adler X))).
    { unfold put_adler, putShortMSB, put_byte. dsred. apply (dout_munch _ m' mE L rest0 _ DOUT4 ROOM4 MUx WMx); cbn [disjoint_from]; slia. }
    clear MUx WMx.
    pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK4 ltac:(lia))) as STKB4. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
    call (flush_pending_specG HTFB L WS HS LB (put_adler X) rest0 (zlength inp) lo).
    1:{ exact DR2. } 1:{ exact SZ2. } 1:{ exact DOE. } 1:{ exact MI2. }
    1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK4 ltac:(lia))). } 1:{ rewrite ESP. lia. }
    1:{ rewrite ESP. unfold dlay_belowG. lia. }
    1:{ exact IO. } 1:{ exact FPOK. }
    1:{ unfold put_adler, putShortMSB, put_byte. dsred. exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mF.
    lazymatch goal with H : stk usegs mF lo _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREPG mF L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
    lazymatch goal with H : dout mF L _ _ |- _ => rename H into DOF end.
    try clear DR1c. try clear DR2. try clear SZ1. try clear SZ2. try clear MI1. try clear MI2. try clear DOE. try clear ZS2. try clear ST1.
    revert DRF SZF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_adler X)). intros s2 DRF SZF DOF EWR RPF ROOMF KT1 KT0.
    destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF GEOF]. open_A GA.
    pose proof SZF as (SZFw & SZFh & SZFl). pose proof (geoG_ranges _ GEOF) as (RgwF & RghF & RglF).
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mF) as MUf. pose proof (wmono_refl usegs mF) as WMf.
    assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
    zs. rewrite EWR, EW. zstep. closed_br. zs. zs. name_mem mG. zs.
    tr_groupsG MUf WMf.
    assert (DIE : DINVG L WS HS LB rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mG).
    { split; [split|].
      - exact ZSF.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENSF | exact LAYF| exact GEOF].
      - split; [exact SZF|]. split; [dsred; apply (dout_munch _ mF mG L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOMF|]. split; [exact FR4|]. split; [first [exact STKF | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB4 ltac:(lia))]|]. split; [exact MU4|]. split; [exact WM4| eassumption]. }
    destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
    + rewrite P0. zs. zs. eapply (KT1 P0). exact DIE.
    + zs. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
      zs. eapply (KT0 PN). exact DIE.
  - zs. zs. eapply (KOK ltac:(lia)). exact DI.
Qed.
End ARMS3.

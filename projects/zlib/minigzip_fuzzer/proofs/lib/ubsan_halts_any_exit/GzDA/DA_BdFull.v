(** * GzDA.DA_BdFull: Z_FULL_FLUSH's part of deflate()'s block_done arm, 0x1a3a8 to 0x1a3f0 at 1.4 (row 2)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    After the empty stored block: CLEAR_HASH (head[hash_size - 1] = NIL, then memset at 0x2a8ec of the other
    hash_size - 1 entries) and, if lookahead == 0, strstart = block_start = insert = 0
    ([DA_Model.bd_reset]); then [DA_BdTail.bd_tail].  The head cells as t1-uncompress's [GzW.DReset] does them
    for lm_init's CLEAR_HASH. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit Z_defl_model Z_defl_kit Z_flushpend Z_defl_arms Z_tr_kit F_memset Zg_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DReset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model DA_BdTail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac lens_ch LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; unfold clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_fill_nat, ?arr_len_set;
  first [assumption | match goal with |- ?g => fail 1 "LENSGOAL" g end].

Section BDFULL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma bd_full : forall (Q : machine_state -> Prop) (Y : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m : mem),
  DINV L rest0 lo r me Y m -> ds_hash_size Y = 32768 -> 0 <= ds_lookahead Y < 2^31 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  fp_ok (bd_reset (clear_hash Y)) -> ds_lit_bufsize (bd_reset (clear_hash Y)) = 16384 ->
  Box (length (cs_out_rev (ds_strm (flush_pending (bd_reset (clear_hash Y))))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (flush_pending (bd_reset (clear_hash Y)))) < 2^31 ->
  (cs_avail_out (ds_strm (flush_pending (bd_reset (clear_hash Y)))) = 0 ->
   DKE L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending (bd_reset (clear_hash Y))) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending (bd_reset (clear_hash Y)))) <> 0 ->
   DK L flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xe4c)%Z) (flush_pending (bd_reset (clear_hash Y)))) ->
  evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Plain.s_deflate + 0xdec)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros DI HS RLA RAO FPOK LBS ROOMF RAOF KB0 KB1.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. open_zs ZS. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm Y) (unbox _ ROOM)) as OL.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  open_DST ST. open_A GA. open_D GD. rewrite HS in GA.
  unfold dhead, u16arr in Ghead.
  pose proof (av16_zlength (ds_head Y) 32768 ltac:(lia)) as LH.
  destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat 65534) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
  replace (dl_Ah L + Z.of_nat (Z.to_nat 65534)) with (dl_Ah L + 65534) in H2 by lia.
  apply rw_cells_of_u8arr in H1. rewrite length_firstn, Nat.min_l in H1 by lia.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m) as MUf.
  pose proof (wmono_refl psegs m) as WMf.
  do 12 zs. (* 1.4: + lui / addw / add s2 = s + 5932 *)
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply memset_callZ with (D := dl_Ah L) (C := 0) (N := 65534); [exact H1| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
  rename POST into HC1.
  assert (LA : ds_lookahead (clear_hash Y) = ds_lookahead Y) by reflexivity.
  assert (ES : ds_strm (clear_hash Y) = ds_strm Y) by reflexivity.
  zs. zs. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia. (* 1.4: + sw zero,28(s2): slid = 0 *)
  -
    assert (ER : bd_reset (clear_hash Y) = clear_hash Y).
    { unfold bd_reset. replace (ds_lookahead (clear_hash Y) =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite LA; lia). reflexivity. }
    rewrite ER in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
    name_mem m2. tr_groups MUf WMf.
    assert (ST2 : DST m2 L (clear_hash Y)).
    { constructor; [do 5 eexists; unfold dsA_cells, clear_hash; dsred; rewrite HS; close_cells GA| exact GB| exact GC
                   | do 5 eexists; unfold dsD_cells, clear_hash; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| | exact Gpend| lens_ch LENS| exact LAY].
      unfold dhead, clear_hash. dsred. rewrite HS. apply head_cleared; [exact HC1| exact H2| exact (ln_head _ LENS)]. }
    assert (DI2 : DINV L rest0 lo r me (clear_hash Y) m2).
    { split; [split|].
      - rewrite ES. exists zp1, zp2, zp3, zresv. exact ZS.
      - exact ST2.
      - split; [unfold dout; rewrite ES; exact DOUT|]. split; [rewrite ES; exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    pose proof (bd_tail L flush inp rest0 lo r F fc me CTX HTFB Q (clear_hash Y)) as T. unfold deflR in T.
    eapply T; [exact DI2| rewrite ES; exact RAO| exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
  -
    assert (ER : bd_reset (clear_hash Y) = set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0).
    { unfold bd_reset. replace (ds_lookahead (clear_hash Y) =? 0) with true by (symmetry; apply Z.eqb_eq; rewrite LA; lia). reflexivity. }
    rewrite ER in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
    zs. zs. zs. (* 1.4: block_start, strstart, insert (through s2) *)
    name_mem m3. tr_groups MUf WMf.
    assert (ST3 : DST m3 L (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0)).
    { constructor; [do 5 eexists; unfold dsA_cells, clear_hash; dsred; rewrite HS; close_cells GA| exact GB| exact GC
                   | do 5 eexists; unfold dsD_cells, clear_hash; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| | exact Gpend| lens_ch LENS| exact LAY].
      unfold dhead, clear_hash. dsred. rewrite HS. apply head_cleared; [exact HC1| exact H2| exact (ln_head _ LENS)]. }
    assert (ESX : ds_strm (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0) = ds_strm Y) by reflexivity.
    assert (DI3 : DINV L rest0 lo r me (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0) m3).
    { split; [split|].
      - rewrite ESX. exists zp1, zp2, zp3, zresv. exact ZS.
      - exact ST3.
      - split; [unfold dout; rewrite ESX; exact DOUT|]. split; [rewrite ESX; exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    pose proof (bd_tail L flush inp rest0 lo r F fc me CTX HTFB Q (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0)) as T.
    unfold deflR in T.
    eapply T; [exact DI3| rewrite ESX; exact RAO| exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
Qed.
End BDFULL.

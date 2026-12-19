
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_Hf_fbC — deflate_huff's tail FLUSH_BLOCK(s, 0) on gzio_fuzzer's patched UBSan link
    (0x216e4 .. 0x217ac; U-B2 row 15, port-design, 2026-10-22)

    The U twin of the plain lineage's GzDA.Hf_fbC: _tr_flush_block (at sp - 64) on the window from block_start
    (masked with s2), block_start = strstart, then flush_pending, a call on U ([U.Z_flushpend.flush_pending_spec];
    plain inlines it), and on to UH_FINC.  UBSan checks the window pointer's sum and the signed
    difference strstart - block_start ([U.Z_slow_kit.sub_guard] / [sub_guard_pos]); the trap is 0x217ec. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_tr_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Z_ukit Z_flushpend Z_slow_model Z_slow_frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay SendModel
  FillWinModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast6 ZCorollaries RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Hf_defs UW_Hf_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** UBSan's pointer-overflow check [p + q < p] (p, q non-negative, p + q below 2^64) is false *)
Lemma ltu_add_false : forall a b, 0 <= a -> 0 <= b -> a + b < 2 ^ 64 -> bv_ltu (wz (a + b)) (wz a) = false.
Proof.
  intros a b Ha Hb Hab. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.

Section HFBC.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma huffU_fbC : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> ds_lit_bufsize X = 16384 -> ds_w_size X = 32768 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  HKU L flush rest0 lo r fj F fc me Q UH_FINC (flush_block_only X 0) ->
  HKU L flush rest0 lo r fj F fc me Q UH_FBC X.
Proof using HTFB HTFBLK CTX inp.
  intros Q X FOK FE LBS WSX RAO ROOM KA. unfold HKU. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
  pose proof (lo_S L (sc_lay _ _ _ _ _ _ CTX)) as (LS0 & LS8 & LS63).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  destruct (fbo_buf_ok X 0 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DST ST. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0.
  io_open I0.
  unfold hufRU. unfold huffU_frame in FR. unfold slow_W in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  unfold UH_FINC, HKU, hufRU in KA. unfold UH_FBC.
  zs. zs.
  if_cases KB; zify_cond KB.
  - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z) UH_TRAP.
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia.
    gdecide_false.
    uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z).
    assert (RL : relro_clean m) by (apply (slow_relro L inp rest0 lo r me CTX); exact MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L X (fb_buf X) (fb_len X) 0 lo).
    1:{ exact DR0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ rewrite ESP. below_close. }
    1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBN NEG). reflexivity. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
    pose proof (fbo_eq X 0) as EFB.
    destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 0) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    destruct POST as [ZS ST]. open_zs ZS.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    tr_groups MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DST mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS1 | exact LAY1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (LB2 : ds_lit_bufsize X2 = 16384).
    { rewrite EX2. cbn [ds_lit_bufsize set_block_start]. rewrite EX1. unfold fbo1.
      pose proof (RefDeflSafeLF.PF_tfb X (fb_buf X) (fb_len X) 0) as KK. unfold RefDeflSafeLF.PF in KK.
      injection KK. intros. congruence. }
    assert (FPEQ : flush_pending X2 = flush_block_only X 0) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ rewrite ?ESP. below_close. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [exact BI9|]. split; [exact RP10|]. split; [exact PB10|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite LB2. reflexivity. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    lazymatch goal with H : DREP _ _ (flush_pending X2) |- _ => rewrite FPEQ in H; rename H into DRC end.
    rewrite FPEQ in POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact DRC|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| eassumption].
  - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z) UH_TRAP.
    replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity).
    replace (bv_ltu (wz (dl_Aw L + ds_block_start X)) (wz (dl_Aw L))) with false by (symmetry; apply ltu_add_false; lia).
    cbv iota.
    uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z) UH_TRAP.
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia.
    br_true.
    uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z).
    assert (RL : relro_clean m) by (apply (slow_relro L inp rest0 lo r me CTX); exact MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L X (fb_buf X) (fb_len X) 0 lo).
    1:{ exact DR0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ rewrite ESP. below_close. }
    1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBP POS). first [ reflexivity | rewrite wrap32_id by lia; reflexivity ]. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
    pose proof (fbo_eq X 0) as EFB.
    destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 0) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    destruct POST as [ZS ST]. open_zs ZS.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    tr_groups MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DST mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS1 | exact LAY1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (LB2 : ds_lit_bufsize X2 = 16384).
    { rewrite EX2. cbn [ds_lit_bufsize set_block_start]. rewrite EX1. unfold fbo1.
      pose proof (RefDeflSafeLF.PF_tfb X (fb_buf X) (fb_len X) 0) as KK. unfold RefDeflSafeLF.PF in KK.
      injection KK. intros. congruence. }
    assert (FPEQ : flush_pending X2 = flush_block_only X 0) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ rewrite ?ESP. below_close. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [exact BI9|]. split; [exact RP10|]. split; [exact PB10|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite LB2. reflexivity. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    lazymatch goal with H : DREP _ _ (flush_pending X2) |- _ => rewrite FPEQ in H; rename H into DRC end.
    rewrite FPEQ in POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact DRC|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| eassumption].
Qed.
End HFBC.

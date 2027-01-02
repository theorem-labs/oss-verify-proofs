
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DA_BdTail — the end of deflate()'s block_done arm on the patched UBSan link (U-B2 row 14, learnings-courier,
    2026-10-22)

    The U twin of GzDA.DA_BdTail.  At 0x20880 every flush's block_done arm joins: flush_pending(strm) (0x20b98),
    then [if (strm->avail_out == 0) { s->last_flush = -1; return Z_OK; }] (0x207d0), else on to 0x20898.  Taken from
    the tail of U/Zg_defl_blocks' [defl_bstateg] Z_BLOCK arm, for any state and any flush. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_defl_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_kit
  Z_defl_kit Z_flushpend Z_defl_arms Zg_adler32_iface Zg_defl_iface Z_defl_path Zg_defl_path Z_ukit Zg_defl_blocks
  Z_putmsb Z_tr_kit Zg_defl_fin Zg_fast_fe Zg_defl_iface2 Zg_defl_path2 Zg_defl_blocks2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_GzTrl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


(** 1.4: the full-flush arm keeps state+0x172c in s3 until the epilogue restores it; [DKE3] is [DKE] for any s3 *)
Definition DKE3 (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w y13 y14 y15 y16 y17 y18
                         y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).

(** 1.4: from the GZIP_STATE arm on, s3 holds strm (mv s3,a0 at 0x2039c) until the epilogue; [deflR3] is [deflR] with s3 = w3 *)
Definition deflR3 (L : dlay) (flush : Z) (r : sregs) (w3 : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_S L)) x10 x11 x12 x13 x14 x15 x16 x17 (wz flush)
      w3 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.
Definition DK3 (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem) (w3 : word)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR3 L flush r w3 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).
Definition DKL3 (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem) (w3 : word)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop := DK3 L flush rest0 lo r F fc me w3 Q Z_DEFL_LF X.
Definition DKS3 (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem) (w3 : word)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR3 L flush r w3 y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).
Lemma DKE_of3 : forall L rest0 lo r F fc me Q w X, DKE3 L rest0 lo r F fc me Q w X -> DKE L rest0 lo r F fc me Q w X.
Proof. intros until X. unfold DKE3, DKE. intros H. intros until m'. intros DI. exact (H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DI). Qed.

Section EPI3.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.

Lemma defl_epi3 : forall (dF : deflate_state) (w12 : word)
    (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
  DINV L rest0 lo r me dF m' ->
  evt usegs (defl_post_gen r F fc L dF w12 inp rest0 lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w12 y13 y14 y15 y16 y17 y18 y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).
Proof using CTX.
  intros until m'. intros (DR & DOUT & _ & (j0 & FR) & STK & MU & WM & MI). unfold defl_frame in FR. unfold Z_DEFL_EPI.
  pose proof (defl_din L inp rest0 lo r me CTX m' MU) as DIN.
  pose proof (dc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 9 zs. release_frame FR STK (bv_unsigned (r_sp r)). zs.
  apply evt_done. unfold defl_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.

Lemma defl_lf0g3 : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
  DINV L rest0 lo r me X m' -> DKE3 L rest0 lo r F fc me Q (wz 0) (set_last_flush X (-1)) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) y10 y11 (wz 0) y13 y14 y15 y16 y17 y18
                       y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xf20)%Z)) fc None m' (seg_rom usegs)).
Proof using CTX.
  intros until m'. intros (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI) HK.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold defl_frame in FR. unfold defl_W in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zstep. zs. name_mem mA.
  tr_groups MUf WMf.
  unfold DKE3, Z_DEFL_EPI in HK. eapply HK.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
  - split; [apply (dout_munch _ m' mA L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact ROOM|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End EPI3.

Section BDTAIL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma bd_tail : forall (Q : machine_state -> Prop) (X2 : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  DINV L rest0 lo r me X2 m -> 0 <= cs_avail_out (ds_strm X2) < 2^31 -> fp_ok X2 -> ds_lit_bufsize X2 = 16384 ->
  Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31 ->
  (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKE L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DKS L flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending X2)) ->
  evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xfd4)%Z)) fc None m (seg_rom usegs)).
Proof using HTFB CTX inp.
  intros until m. intros DI RAO FPOK LBS ROOMF RAOF KB0 KB1.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  zs.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  zstep. call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
  1:{ exact DR. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. below_close. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite LBS. reflexivity. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk usegs mD _ _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MIF end.
  assert (DIF : DINV L rest0 lo r me (flush_pending X2) mD).
  { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKF|].
    split; [exact MU|]. split; [exact WM| exact MIF]. }
  pose proof DRF as [ZSF _]. open_zs ZSF.
  zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
  - rewrite KA1. eapply (defl_lf0g L flush inp rest0 lo r F fc me CTX Q (flush_pending X2)); [exact DIF| exact (KB0 KA1)].
  - unfold DKS, deflR in KB1. eapply (KB1 ltac:(lia)). exact DIF.
Qed.

Lemma bd_tail3 : forall (Q : machine_state -> Prop) (X2 : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 w3 y28 y29 y30 y31 : word) (m : mem),
  0 <= flush <= 5 -> flush <> 4 ->
  DINV L rest0 lo r me X2 m -> 0 <= cs_avail_out (ds_strm X2) < 2^31 -> fp_ok X2 -> ds_lit_bufsize X2 = 16384 ->
  Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31 ->
  (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (flush_pending X2)) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) y10 y11 y12 y13 y14 y15 y16 y17 (wz flush)
                       w3 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xfd4)%Z)) fc None m (seg_rom usegs)).
Proof using HTFB CTX inp.
  intros until m. intros HFL0 F4 DI RAO FPOK LBS ROOMF RAOF KB0 KB1.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  zs.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  zstep. call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
  1:{ exact DR. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. below_close. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite LBS. reflexivity. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk usegs mD _ _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MIF end.
  assert (DIF : DINV L rest0 lo r me (flush_pending X2) mD).
  { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKF|].
    split; [exact MU|]. split; [exact WM| exact MIF]. }
  pose proof DRF as [ZSF _]. open_zs ZSF.
  zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
  - rewrite KA1. eapply (defl_lf0g3 L inp rest0 lo r F fc me CTX Q (flush_pending X2)); [exact DIF| exact (KB0 KA1)].
  - zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    all: try (exfalso; lia).
    zs. zstep. unfold DKE3, Z_DEFL_EPI in KB1. eapply (KB1 ltac:(lia)). exact DIF.
Qed.
End BDTAIL.


Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.
Ltac ta_seps_g LAY :=
  pose proof (lo_sw _ LAY) as SEPsw; pose proof (lo_sp _ LAY) as SEPsp; pose proof (lo_sh _ LAY) as SEPsh;
  pose proof (lo_wb _ LAY) as SEPwb; pose proof (lo_pb _ LAY) as SEPpb; pose proof (lo_hb _ LAY) as SEPhb;
  unfold apart in SEPsw, SEPsp, SEPsh, SEPwb, SEPpb, SEPhb;
  unfold_ds_sizes_in SEPsw; unfold_ds_sizes_in SEPsp; unfold_ds_sizes_in SEPsh;
  unfold_ds_sizes_in SEPwb; unfold_ds_sizes_in SEPpb; unfold_ds_sizes_in SEPhb.

(** the s3-generic copies of the downstream arms (base proofs, s3 = w3) *)
Section W3.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem) (w3 : word).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma bd_tail_w : forall (Q : machine_state -> Prop) (X2 : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  DINV L rest0 lo r me X2 m -> 0 <= cs_avail_out (ds_strm X2) < 2^31 -> fp_ok X2 -> ds_lit_bufsize X2 = 16384 ->
  Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31 ->
  (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending X2)) ->
  evt usegs Q (MS (deflR3 L flush r w3 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xfd4)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros DI RAO FPOK LBS ROOMF RAOF KB0 KB1.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR3. unfold defl_frame in FR. unfold defl_W in MU.
  zs.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  zstep. call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
  1:{ exact DR. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. below_close. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite LBS. reflexivity. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk usegs mD _ _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MIF end.
  assert (DIF : DINV L rest0 lo r me (flush_pending X2) mD).
  { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKF|].
    split; [exact MU|]. split; [exact WM| exact MIF]. }
  pose proof DRF as [ZSF _]. open_zs ZSF.
  zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
  - rewrite KA1. eapply (defl_lf0g3 L inp rest0 lo r F fc me CTX Q (flush_pending X2)); [exact DIF| exact (KB0 KA1)].
  - unfold DKS3, deflR3 in KB1. eapply (KB1 ltac:(lia)). exact DIF.
Qed.

Lemma defl_lf_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  DKE3 L rest0 lo r F fc me Q (wz 0) (set_last_flush X (-1)) -> DKL3 L flush rest0 lo r F fc me w3 Q X.
Proof.
  intros Q X HK. unfold DKL3, DK3. intros until m'. intros (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA.
  unfold deflR3, Z_DEFL_LF. unfold defl_frame in FR. unfold defl_W in MU.
  name_mem mA. pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zstep. zstep. zs. name_mem mB.
  tr_groups MUf WMf.
  unfold DKE3, Z_DEFL_EPI in HK. eapply HK.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
  - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma defl_fing_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 -> ds_wrap X <> 2 ->
  (flush = 4 -> 0 < ds_wrap X ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE3 L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE3 L rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof.
  intros Q X HFL RW W2 TRL KOK KEND KT1 KT0. unfold DKS3. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR3. unfold DKE3, Z_DEFL_EPI in KOK, KEND, KT1, KT0.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - (* [comment removed for export] *)
    assert (F4 : flush = 4) by lia. specialize (KEND F4). specialize (KT1 F4). specialize (KT0 F4). specialize (TRL F4). clear KOK KF.
    pose proof DI as DI0. destruct DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
    pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1]. open_zs ZS. open_A GA.
    lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
    unfold defl_frame in FR. unfold defl_W in MU.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    assert (HW : ds_wrap X = -2 \/ ds_wrap X = -1 \/ ds_wrap X = 0 \/ ds_wrap X = 1) by lia.
    assert (RWs : - 2^31 <= ds_wrap X < 2^31) by lia.
    zs.
    destruct HW as [EW|[EW|[EW|EW]]]; rewrite EW; zstep; closed_br.
    1,2,3: zs; zstep; eapply (KEND ltac:(lia)); exact DI0.
    assert (WP : 0 < ds_wrap X) by lia. specialize (KT1 WP). specialize (KT0 WP). destruct (TRL WP) as (RP0 & RP4 & RAD & LBS & RAO & FPOK & EWR & RPF & ROOMF).
    clear KEND TRL.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
    (* [comment removed for export] *)
    zs. zs. zstep. closed_br. zstep. zstep. zs. zstep.
    clear GA ZS.
    assert (X1F : forall Y b, ds_pending (putShortMSB Y b) = ds_pending Y + 1 + 1 /\ ds_strm (putShortMSB Y b) = ds_strm Y
                              /\ ds_lit_bufsize (putShortMSB Y b) = ds_lit_bufsize Y /\ ds_wrap (putShortMSB Y b) = ds_wrap Y).
    { intros Y b. unfold putShortMSB, put_byte. dsred. repeat split; reflexivity. }
    call (putShortMSB_spec L X (wrap32 (Z.shiftr (cs_adler (ds_strm X)) 16)) (bv_swrap 32 (Z.shiftr (cs_adler (ds_strm X)) 16 + 0)) lo).
    1:{ exact DR0. } 1:{ exact MI. } 1:{ rewrite ESP. below_close. } 1:{ rewrite ESP. lia. } 1:{ lia. } 1:{ lia. }
    1:{ apply wrap32_range. } 1:{ rewrite swrap32_mod32, Z.add_0_r, wrap32_mod. reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mB.
    lazymatch goal with H : DREP mB L _ |- _ => rename H into DR1 end.
    lazymatch goal with H : mem_inv usegs mB |- _ => rename H into MI1 end.
    remember (putShortMSB X (wrap32 (Z.shiftr (cs_adler (ds_strm X)) 16))) as X1 eqn:EX1.
    destruct (X1F X (wrap32 (Z.shiftr (cs_adler (ds_strm X)) 16))) as (P1 & T1 & B1 & W1). rewrite <- EX1 in P1, T1, B1, W1.
    pose proof DR1 as DR1'. destruct DR1' as [ZS1 _]. open_zs ZS1. rewrite T1 in ZS1.
    (* [comment removed for export] *)
    rd_lo2 ZS1 96%nat. zstep. zs. zstep. unfold zx16. clear ZS1 RD.
    call (putShortMSB_spec L X1 (Z.land (cs_adler (ds_strm X)) 65535) (bv_unsigned (wz (cs_adler (ds_strm X))) mod 2^16) lo).
    1:{ exact DR1. } 1:{ exact MI1. } 1:{ rewrite ESP. below_close. } 1:{ rewrite ESP. lia. } 1:{ lia. } 1:{ lia. }
    1:{ change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (cs_adler (ds_strm X)) (2^16) ltac:(lia)). lia. }
    1:{ rewrite unsigned_lit by lia. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
        apply Z.mod_small. pose proof (Z.mod_pos_bound (cs_adler (ds_strm X)) (2^16) ltac:(lia)). lia. }
    1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mB2.
    lazymatch goal with H : DREP mB2 L _ |- _ => rename H into DR2 end.
    lazymatch goal with H : mem_inv usegs mB2 |- _ => rename H into MI2 end.
    assert (EPA : putShortMSB X1 (Z.land (cs_adler (ds_strm X)) 65535) = put_adler X) by (rewrite EX1; reflexivity).
    rewrite EPA in DR2.
    destruct (X1F X1 (Z.land (cs_adler (ds_strm X)) 65535)) as (P2 & T2 & B2 & Wr2). rewrite EPA in P2, T2, B2, Wr2.
    assert (DOUT2 : dout mB2 L rest0 (ds_strm (put_adler X))).
    { rewrite T2, T1. apply (dout_munch _ m' mB2 L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia. }
    clear MUf WMf DR0 DR1 EX1 X1F.
    (* [comment removed for export] *)
    zs. zstep.
    call (flush_pending_spec HTFB L (put_adler X) rest0 (zlength inp) lo).
    1:{ exact DR2. } 1:{ exact DOUT2. } 1:{ exact MI2. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. below_close. }
    1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite B2, B1, LBS. reflexivity. }
    1:{ rewrite T2, T1. exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : stk usegs mD _ _ |- _ => rewrite ?ESP in H; rename H into STKF end.
    lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MIF end.
    clear P2 T2 B2 Wr2 P1 T1 B1 W1 EPA DR2 DOUT2.
    revert DRF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_adler X)). intros s2 DRF DOF EWR RPF ROOMF KT1 KT0.
    (* [comment removed for export] *)
    destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mD) as MUf. pose proof (wmono_refl usegs mD) as WMf.
    assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
    zs. rewrite EWR, EW. zstep. closed_br. zs. zs. name_mem mE.
    tr_groups MUf WMf.
    assert (DIE : DINV L rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mE).
    { split; [split|].
      - exact ZSF.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENSF | exact LAYF].
      - split; [dsred; apply (dout_munch _ mD mE L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    (* [comment removed for export] *)
    zs.
    destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
    + rewrite P0. zstep. change (Z.b2z (0 <? 1)) with 1. zstep. eapply (KT1 P0). exact DIE.
    + zstep. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
      zstep. eapply (KT0 PN). exact DIE.
  - zs. zstep. eapply (KOK ltac:(lia)). exact DI.
Qed.

Lemma defl_fing_gz_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> ds_wrap X = 2 ->
  (flush = 4 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE3 L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof.
  intros Q X HFL W2 TRL KOK KT1 KT0. unfold DKS3. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR3. unfold DKE3, Z_DEFL_EPI in KOK, KT1, KT0.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  2:{ zs. zstep. eapply (KOK ltac:(lia)). exact DI. }
  assert (F4 : flush = 4) by lia. specialize (KT1 F4). specialize (KT0 F4).
  destruct (TRL F4) as (RP0 & RP8 & RAD & RTI & LBS & RAO & FPOK & EWR & RPF & ROOMF). clear KOK TRL.
  destruct DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_sb _ LAY) as SEPb. unfold apart in SEPb. unfold_ds_sizes_in SEPb.
  unfold defl_frame in FR. unfold defl_W in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  remember (cs_adler (ds_strm X)) as a eqn:Ea. remember (cs_total_in (ds_strm X)) as t eqn:Et.
  assert (Ra1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Ra2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Ra3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt1 : 0 <= Z.shiftr t 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt2 : 0 <= Z.shiftr t 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt3 : 0 <= Z.shiftr t 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  (* wrap = 2: neither <= 0 nor the zlib trailer *)
  zs. rewrite W2. zstep. closed_br.
  zs. zs. zstep. closed_br.
  (* the crc32, least significant byte first *)
  do 5 zs. gF. zs2. zs2. zs2. gX. gF.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.land a 255)) ltac:(rewrite unsigned_lit by lia; exact (byte_lo a)).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (Z.shiftr a 8) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 8))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 16))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 24))).
  (* total_in, least significant byte first *)
  do 6 zs. gF. zs2. zs2. zs2. gX. gF.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 (Z.land t 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo t)).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 8) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 8))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 16))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 24))).
  name_mem mB.
  ta_seps_g LAY. tr_groups MUf WMf. subst a t.
  (* every disjunction left in context multiplies each later lia's case split *)
  clear SEPsw SEPsp SEPsh SEPwb SEPpb SEPhb SEPb.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (DR4 : DREP mB L (put_gztrl X)).
  { split.
    - unfold put_gztrl. dsred. do 4 eexists. exact ZS.
    - unfold put_gztrl.
      constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                   | exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead
                   | unfold dpend; dsred; exact Gpend| unfold gztrl_pb; close_lens_set LENS | exact LAY1]. }
  assert (DOUT4 : dout mB L rest0 (ds_strm (put_gztrl X)))
    by (unfold put_gztrl; dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
  clear ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  (* 0x20a98, shared with the zlib trailer: flush_pending, wrap = -wrap, the return code *)
  zstep. zs. zstep.
  call (flush_pending_spec HTFB L (put_gztrl X) rest0 (zlength inp) lo).
  1:{ exact DR4. } 1:{ exact DOUT4. } 1:{ assumption. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. below_close. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ unfold put_gztrl; dsred; rewrite LBS; reflexivity. }
  1:{ unfold put_gztrl; dsred; exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk usegs mD _ _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MIF end.
  clear DR4 DOUT4.
  revert DRF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_gztrl X)). intros s2 DRF DOF EWR RPF ROOMF KT1 KT0.
  destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF]. open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mD) as MUf. pose proof (wmono_refl usegs mD) as WMf.
  assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
  zs. rewrite EWR. zstep. closed_br. zs. zs. name_mem mE.
  ta_seps_g LAY. pose proof (lo_sb _ LAY) as SEPb. unfold apart in SEPb. unfold_ds_sizes_in SEPb.
  tr_groups MUf WMf.
  clear SEPsw SEPsp SEPsh SEPwb SEPpb SEPhb SEPb.
  assert (DIE : DINV L rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mE).
  { split; [split|].
    - exact ZSF.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENSF | exact LAYF].
    - split; [dsred; apply (dout_munch _ mD mE L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
      split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zs.
  destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
  - rewrite P0. zstep. change (Z.b2z (0 <? 1)) with 1. zstep. eapply (KT1 P0). exact DIE.
  - zstep. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
    zstep. eapply (KT0 PN). exact DIE.
Qed.

(** both trailers: U/Zg_defl_fin's [defl_fing] at wrap <> 2, [defl_fing_gz] at wrap 2 *)

Lemma defl_fing3_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush = 4 -> ds_wrap X = 2 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE3 L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE3 L rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof.
  intros Q X HFL RW TRL1 TRL2 KOK KEND K11 K10 K21 K20.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2].
  - apply defl_fing_gz_w; [exact HFL| exact W2| intros F4; exact (TRL2 F4 W2)| exact KOK
                        | intros F4; exact (K21 F4 W2)| intros F4; exact (K20 F4 W2)].
  - apply (defl_fing_w Q X HFL RW W2);
      [intros F4 WP; exact (TRL1 F4 WP W2)| exact KOK| exact KEND
      | intros F4 WP; exact (K11 F4 WP W2)| intros F4 WP; exact (K10 F4 WP W2)].
Qed.

Lemma defl_fin_ne4_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> flush <> 4 -> DKE3 L rest0 lo r F fc me Q (wz 0) X -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof.
  intros Q X HFL F4 KOK. unfold DKS3. intros until m'. intros DI.
  unfold deflR3. unfold DKE3, Z_DEFL_EPI in KOK.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [exfalso; lia|].
  zs. zstep. eapply KOK. exact DI.
Qed.

Lemma defl_fing4_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush = 4 -> ds_wrap X = 2 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE3 L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE3 L rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKE3 L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof.
  intros Q X HFL RW TRL1 TRL2 KOK KEND K11 K10 K21 K20.
  destruct (Z.eq_dec flush 4) as [F4|F4].
  - exact (defl_fing3_w Q X ltac:(lia) RW TRL1 TRL2 KOK KEND K11 K10 K21 K20).
  - exact (defl_fin_ne4_w Q X HFL F4 (KOK F4)).
Qed.

Lemma defl_blk98g4_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> cs_avail_in (ds_strm X) = 0 -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_status X < 1000 ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = true -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush = 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush <> 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X.
Proof.
  intros Q X HFL AI0 RLA RST KRUN KOK KFIN. unfold DKS3. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  unfold deflR3. unfold Z_NO_FLUSH, FINISH_STATE in *.
  assert (RSTs : - 2^31 <= ds_status X < 2^31) by lia.
  zs. zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  - (* lookahead == 0 *)
    replace (ds_lookahead X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb] in *.
    zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
    + assert (F0 : flush = 0) by lia. replace (flush =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb] in *.
      zs. zstep. unfold DKE3, Z_DEFL_EPI in KOK. eapply (KOK eq_refl F0). exact DI0.
    + assert (F4 : flush <> 0) by lia. replace (flush =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb] in *.
      zs. zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      * replace (ds_status X =? 666) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in *.
        unfold DKS3, deflR3 in KRUN. eapply (KRUN eq_refl). exact DI0.
      * replace (ds_status X =? 666) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in *.
        zstep. unfold DKS3, deflR3 in KFIN. eapply (KFIN eq_refl F4). exact DI0.
  - replace (ds_lookahead X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb] in *.
    unfold DKS3, deflR3 in KRUN. eapply (KRUN eq_refl). exact DI0.
Qed.

Lemma defl_blk90g_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (cs_avail_in (ds_strm X) <> 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X) ->
  (cs_avail_in (ds_strm X) = 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X) ->
  DK3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) X.
Proof.
  intros Q X RAI KRUN K98. unfold DK3. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [ZS _]. open_zs ZS.
  unfold deflR3. zstep. zs. zstep. zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
  - unfold DKS3, deflR3 in KRUN. eapply (KRUN ltac:(lia)). exact DI0.
  - unfold DKS3, deflR3 in K98. eapply (K98 ltac:(lia)). exact DI0.
Qed.

End W3.

(** the s3-generic copies of U/Zg_defl_blocks' [defl_bstateg] / [defl_blk98g] and U/Zg_defl_blocks2's [defl_rung2] *)
Section W3B.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem) (w3 : word).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.

Lemma defl_bstateg_w : forall (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state)
    (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  DINV L rest0 lo r me X1 m -> 0 <= cs_avail_out (ds_strm X1) < 2^31 -> (flush = 0 \/ flush = 4 \/ flush = 5) ->
  (b = need_more -> cs_avail_out (ds_strm X1) = 0 -> DKL3 L flush rest0 lo r F fc me w3 Q X1) ->
  (b = need_more -> cs_avail_out (ds_strm X1) <> 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) X1) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKL3 L flush rest0 lo r F fc me w3 Q (set_status X1 FINISH_STATE)) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (set_status X1 FINISH_STATE)) ->
  (b = finish_done -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (set_status X1 FINISH_STATE)) ->
  (b = block_done -> flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = 16384
     /\ Box (length (cs_out_rev (ds_strm (flush_pending X1))) <= length rest0)%nat
     /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
     /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X1) (-1)))
     /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending X1))) ->
  evt usegs Q (MS (deflR3 L flush r w3 y1 y5 y6 y7 (wz (bs_code b)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros DI RAO HFL KNM0 KNM1 KFS0 KFS1 KFD KBD.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR3. unfold defl_frame in FR. unfold defl_W in MU.
  (* [comment removed for export] *)
  assert (C_D34 : forall (s2 : deflate_state) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word) (mm : mem),
    DINV L rest0 lo r me s2 mm -> 0 <= cs_avail_out (ds_strm s2) < 2^31 ->
    (cs_avail_out (ds_strm s2) = 0 -> DKL3 L flush rest0 lo r F fc me w3 Q s2) ->
    (cs_avail_out (ds_strm s2) <> 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) s2) ->
    evt usegs Q (MS (deflR3 L flush r w3 z1 z5 z6 z7 (wz (dl_S L)) z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xf14)%Z)) fc None mm (seg_rom usegs))).
  { intros s2 z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 mm DI2 RA2 K0 K1.
    pose proof DI2 as DI0. destruct DI2 as (DR2 & _). destruct DR2 as [ZS2 _]. open_zs ZS2.
    unfold deflR3. zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    - zs. zstep. unfold DKE3, Z_DEFL_EPI in K1. eapply (K1 ltac:(lia)). exact DI0.
    - unfold DKL3, DK3, Z_DEFL_LF, deflR3 in K0. eapply (K0 ltac:(lia)). exact DI0. }
  (* [comment removed for export] *)
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  destruct b; cbn [bs_code].
  - (* [comment removed for export] *)
    do 4 zs. zstep. closed_br. zs. zstep. closed_br.
    eapply (C_D34 X1); [exact DI| exact RAO| apply KNM0; reflexivity| apply KNM1; reflexivity].
  - (* [comment removed for export] *)
    destruct (KBD eq_refl) as (F5 & FPOK & LBS & ROOMF & RAOF & KB0 & KB1).
    do 4 zs. zstep. closed_br. zs. zstep. closed_br. zs. zs. zstep. closed_br. zs.
    zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [| exfalso; lia].
    zs.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
    zstep. call (flush_pending_spec HTFB L X1 rest0 (zlength inp) lo).
    1:{ exact (proj1 DI). } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. below_close. }
    1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite LBS. reflexivity. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : stk usegs mD _ _ |- _ => rewrite ?ESP in H; rename H into STKF end.
    lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    lazymatch goal with H : mem_inv usegs mD |- _ => rename H into MIF end.
    assert (DIF : DINV L rest0 lo r me (flush_pending X1) mD).
    { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| exact MIF]. }
    pose proof DRF as [ZSF _]. open_zs ZSF.
    zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
    + (* [comment removed for export] *)
      rewrite KA1. eapply (defl_lf0g3 L inp rest0 lo r F fc me CTX Q (flush_pending X1)); [exact DIF| exact (KB0 KA1)].
    + unfold DKS3, deflR3 in KB1. eapply (KB1 ltac:(lia)). exact DIF.
  - (* [comment removed for export] *)
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groups MUf WMf.
    assert (DIB : DINV L rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
      - split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br.
    eapply (C_D34 (set_status X1 FINISH_STATE)); [exact DIB| exact RAO| apply KFS0; reflexivity| apply KFS1; reflexivity].
  - (* [comment removed for export] *)
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groups MUf WMf.
    assert (DIB : DINV L rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
      - split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br. zs. zs. zstep. closed_br.
    unfold DKS3, deflR3 in KFD. eapply (KFD eq_refl). exact DIB.
Qed.

(* [comment removed for export] *)

Lemma defl_blk98g_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> cs_avail_in (ds_strm X) = 0 -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_status X < 1000 ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = true -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush = 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush <> 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X.
Proof.
  intros Q X HFL AI0 RLA RST KRUN KOK KFIN. unfold DKS3. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  unfold deflR3. unfold Z_NO_FLUSH, FINISH_STATE in *.
  assert (RSTs : - 2^31 <= ds_status X < 2^31) by lia.
  zs. zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  - (* [comment removed for export] *)
    replace (ds_lookahead X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb] in *.
    zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
    + assert (F0 : flush = 0) by lia. replace (flush =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb] in *.
      zs. zstep. unfold DKE3, Z_DEFL_EPI in KOK. eapply (KOK eq_refl F0). exact DI0.
    + assert (F4 : flush <> 0) by lia. replace (flush =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb] in *.
      zs. zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      * replace (ds_status X =? 666) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in *.
        unfold DKS3, deflR3 in KRUN. eapply (KRUN eq_refl). exact DI0.
      * replace (ds_status X =? 666) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in *.
        zstep. unfold DKS3, deflR3 in KFIN. eapply (KFIN eq_refl F4). exact DI0.
  - replace (ds_lookahead X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb] in *.
    unfold DKS3, deflR3 in KRUN. eapply (KRUN eq_refl). exact DI0.
Qed.


Lemma defl_rung2_w : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  din_tie inp X -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_wrap X <> 0 -> - 2 <= ds_wrap X <= 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536) ->
  (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush) ->
  (4 <= ds_level X -> slow_safe X flush /\ Z_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush) ->
  Box (length (cs_out_rev (ds_strm (fst (dblk2 X flush)))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (fst (dblk2 X flush))) < 2^31 ->
  (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk2 X flush))) = 0 -> DKL3 L flush rest0 lo r F fc me w3 Q (fst (dblk2 X flush))) ->
  (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk2 X flush))) <> 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (fst (dblk2 X flush))) ->
  (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk2 X flush))) = 0 -> DKL3 L flush rest0 lo r F fc me w3 Q (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk2 X flush))) <> 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = finish_done -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = block_done -> flush = 5 /\ fp_ok (fst (dblk2 X flush)) /\ ds_lit_bufsize (fst (dblk2 X flush)) = 16384
     /\ Box (length (cs_out_rev (ds_strm (flush_pending (fst (dblk2 X flush))))) <= length rest0)%nat
     /\ 0 <= cs_avail_out (ds_strm (flush_pending (fst (dblk2 X flush)))) < 2^31
     /\ (cs_avail_out (ds_strm (flush_pending (fst (dblk2 X flush)))) = 0 -> DKE3 L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending (fst (dblk2 X flush))) (-1)))
     /\ (cs_avail_out (ds_strm (flush_pending (fst (dblk2 X flush)))) <> 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending (fst (dblk2 X flush))))) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X.
Proof.
  intros Q X HFL LV SG TIE WS HS LBS W0 WRG RAI RAO SE SAFEF SAFES ROOMF RAO2 KNM0 KNM1 KFS0 KFS1 KFD KBD.
  unfold DKS3. intros until m'. intros DI. pose proof DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (RL : relro_clean m) by (apply (defl_relro L inp rest0 lo r me CTX); exact MU).
  assert (DINm : din m L inp) by (apply (defl_din L inp rest0 lo r me CTX); exact MU).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR3. unfold defl_frame in FR. unfold defl_W in MU.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (F05 : 0 <= flush <= 5) by lia.
  assert (AFTER : forall (mA : mem) (y1' y5' y6' y7' y11' y12' y13' y14' y15' y16' y17' y28' y29' y30' y31' : word),
    DINV L rest0 lo r me (fst (dblk2 X flush)) mA ->
    evt usegs Q (MS (deflR3 L flush r w3 y1' y5' y6' y7' (wz (bs_code (snd (dblk2 X flush)))) y11' y12' y13' y14' y15' y16' y17' y28' y29' y30' y31')
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec8)%Z)) fc None mA (seg_rom usegs))).
  { intros. eapply defl_bstateg_w; eassumption. }
  zs. zstep. if_cases KL; zify_cond KL; rewrite ?signed_wz, ?unsigned_lit in KL by lia.
  - (* level 0: deflate_stored *)
    destruct (SE ltac:(lia)) as [SEN PBS].
    unfold dblk2 in *. replace (ds_level X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zstep. call (HSTO L X flush inp rest0 lo).
    1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. }
    1:{ rewrite ESP. unfold Z_STORED_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
    1:{ exact IO. } 1:{ exact SEN. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact LBS. } 1:{ exact PBS. }
    1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mA.
    lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
    lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
      ReturnFrame.read_block H; destruct H as [DRA DOA] end.
    lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
    zstep. apply AFTER.
    split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
  - (* levels 1..9: configuration_table[level].func *)
    unfold dblk2 in *. replace (ds_level X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia).
    zs. zs. zstep. if_cases KS3; zify_cond KS3; rewrite ?signed_wz, ?unsigned_lit in KS3 by lia; try (exfalso; lia).
    zs. zstep. if_cases KS2; zify_cond KS2; rewrite ?signed_wz, ?unsigned_lit in KS2 by lia; try (exfalso; lia).
    zs. zstep. if_cases KG9; zify_cond KG9; rewrite ?signed_wz, ?unsigned_lit in KG9 by lia; try (exfalso; lia).
    zs. zs. zs. zs.
    rewrite ?(Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    zstep. if_cases KGP; zify_cond KGP; rewrite ?signed_wz, ?unsigned_lit in KGP by lia; try (exfalso; lia).
    destruct (Z_le_gt_dec (ds_level X) 3) as [LV3 | LV4].
    + (* levels 1..3: deflate_fast *)
      destruct (SAFEF ltac:(lia)) as (SAFE1 & FBS & FFE).
      replace (ds_level X <=? 3) with true in * by (symmetry; apply Z.leb_le; lia).
      pose proof (cfg_cell_fast m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_FAST in CFG.
      replace ((symaddr Symbols.Ubsan.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
      zs. zs. zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HFAST L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_FAST_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
      1:{ exact IO. } 1:{ exact SAFE1. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact W0. } 1:{ exact WRG. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact FBS. } 1:{ exact FFE. } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
    + (* levels 4..9: deflate_slow *)
      destruct (SAFES ltac:(lia)) as (SAFE4 & SBS & SFE).
      replace (ds_level X <=? 3) with false in * by (symmetry; apply Z.leb_gt; lia).
      pose proof (cfg_cell m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_SLOW in CFG.
      replace ((symaddr Symbols.Ubsan.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
      zs. zs. zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HSLOW L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
      1:{ exact IO. } 1:{ exact SAFE4. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact W0. } 1:{ exact WRG. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact SBS. } 1:{ exact SFE. } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
Qed.

End W3B.

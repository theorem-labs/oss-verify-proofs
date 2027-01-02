
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DInit2c — deflateInit2_'s success tail on gzio_fuzzer's UBSan image (U-B2 row 12; t1-uncompress)

    The plain lineage's GzW/DInit2c on the U kit.  [dinit2_last_okU]: the four allocations are in and non-NULL
    (0x1ed20): pending_buf and its size, level, strategy, sym_buf / sym_end, method; UBSan checks that
    pending_buf + lit_bufsize does not wrap (trap 0x1edfc); then deflateInit2_ tail-calls deflateReset
    ([UW_DReset.deflateReset_anyU], closed here as [deflateReset_gU] by U/Z_tr_init's tr_init_spec and
    GzUW/UCrc_top's crc32_null_specU).  The state the reset leaves is the model's [dFg] at wrap 2 and the given
    level and strategy, over the five blocks ([dinitG2_of]).  U's deflateReset needs 192 bytes of stack below the
    caller's sp ([Z_DRESET_STACKU]), so the tail takes [lo <= sp - 192]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Z_ukit Z_trees_iface Z_tr_init
  Z_dinit_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib
  FillWinModel RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit UCrc_top UW_DInit2 UW_DInit2b UW_DReset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** deflateReset at any wrap with its two callees' contracts discharged *)
Definition deflateReset_gU := deflateReset_anyU tr_init_spec crc32_null_specU.

(** plain DInitKit's rw_cells_app (submission 5's) *)
Lemma rw_cells_appU : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <->
  rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The model: the state before and after the reset (GzW/DInit2c's)            *)
(* ------------------------------------------------------------------------- *)

(** the five blocks' junk oracles (state, window, prev, head, pending) *)
Definition G5 (jks jkw jkp jkh jkb : list byte) (k : N) : Z -> Z :=
  match k with 0%N => orc jks | 1%N => orc jkw | 2%N => orc jkp | 3%N => orc jkh | _ => orc jkb end.

(** deflateInit2's state after deflateReset, at wrap 2, windowBits 15, memLevel 8 *)
Definition dinitG2_of (G : N -> Z -> Z) (cs : cstrm) (lv sg : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8 lv sg 8.

(** ... and just before it (pending_out is whatever malloc left) *)
Definition spreG2 (G : N -> Z -> Z) (cs : cstrm) (po lv sg : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8) lv sg 8) po.

Definition s_raw2 (G : N -> Z -> Z) (cs : cstrm) : deflate_state := ds_of_oracle (G 0%N) 0%N cs.

Lemma RK0_set_po : forall s po, RK0 (set_pending_out s po) = RK0 s.
Proof. intros s po. destruct s. reflexivity. Qed.

Lemma dinitG2_state_eq : forall G cs po lv sg, LM (tr_init (RK0 (rk_wrap (spreG2 G cs po lv sg)))) = dinitG2_of G cs lv sg.
Proof.
  intros G cs po lv sg. unfold rk_wrap. cbn [ds_wrap spreG2 set_pending_out s_fin set_method set_strategy set_level set_sym_end
    S5g s_pb s_lbs s_hd s_prv s_win s_setup set_pending_buf_size set_pending_buf_blk set_pending_buf set_lit_bufsize set_high_water
    set_head_blk set_head set_prev_blk set_prev set_window_blk set_window set_hash_shift set_hash_mask set_hash_size set_hash_bits
    set_w_mask set_w_size set_w_bits set_gzhead set_wrap set_status ds_of_oracle]. cbn [Z.ltb Z.compare].
  unfold spreG2. rewrite RK0_set_po. unfold dinitG2_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8 lv sg 8).
Qed.

Lemma spreG2_facts : forall G cs po lv sg,
  deflateStateCheck (spreG2 G cs po lv sg) = false /\ ds_wrap (spreG2 G cs po lv sg) = 2 /\ ds_level (spreG2 G cs po lv sg) = lv
  /\ ds_w_size (spreG2 G cs po lv sg) = 32768 /\ ds_hash_size (spreG2 G cs po lv sg) = 32768.
Proof. intros. repeat split; reflexivity. Qed.

Lemma spreG2_lens : forall G cs po lv sg, dlens (spreG2 G cs po lv sg).
Proof. intros. constructor; reflexivity. Qed.

Lemma spreG2_A_cells : forall G cs po lv sg L h1 h2 h3 h4 h5,
  dsA_cells L (spreG2 G cs po lv sg) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz 65536); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz 2); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
   C1 (Z_to_bv 8 8); CB 3 h3;
   C4 (wz (swrap32 (init_u32 (G 0%N) 76 0)));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (init_u64 (G 0%N) 104 0));
   C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L)); C4 (wz (init_u32 (G 0%N) 128 0));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 h5;
   C8 (wz (swrap64 (init_u64 (G 0%N) 152 0)));
   C4 (wz (init_u32 (G 0%N) 160 0));
   C4 (wz (init_u32 (G 0%N) 164 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 168 0)));
   C4 (wz (init_u32 (G 0%N) 172 0));
   C4 (wz (init_u32 (G 0%N) 176 0));
   C4 (wz (init_u32 (G 0%N) 180 0));
   C4 (wz (init_u32 (G 0%N) 184 0));
   C4 (wz (init_u32 (G 0%N) 188 0));
   C4 (wz (init_u32 (G 0%N) 192 0)); C4 (wz lv);
   C4 (wz sg); C4 (wz (init_u32 (G 0%N) 204 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 208 0)))].
Proof. intros. reflexivity. Qed.

Lemma spreG2_D_cells : forall G cs po lv sg L h0 h1 h2 h3 h4,
  dsD_cells L (spreG2 G cs po lv sg) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + 16384));
   C4 (wz 16384); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz 49149); CB 4 h1;
   C8 (wz (init_u64 (G 0%N) 5912 0));
   C8 (wz (init_u64 (G 0%N) 5920 0));
   C4 (wz (init_u32 (G 0%N) 5928 0));
   C4 (wz (init_u32 (G 0%N) 5932 0));
   C2 (wz (init_u16 (G 0%N) 5936 0)); CB 2 h2;
   C4 (wz (swrap32 (init_u32 (G 0%N) 5940 0)));
   CB 4 h3; C4 (wz 0);
   C8 (wz 0); CB 4 h4; C4 (wz 0)].
Proof. intros. reflexivity. Qed.

Lemma spreG2_Bi_cells : forall G cs po lv sg, dsBi_cells (spreG2 G cs po lv sg) = dsBi_cells (s_raw2 G cs).
Proof. intros. reflexivity. Qed.
Lemma spreG2_C_cells : forall G cs po lv sg, dsC_cells (spreG2 G cs po lv sg) = dsC_cells (s_raw2 G cs).
Proof. intros. reflexivity. Qed.
Lemma spreG2_lt : forall G cs po lv sg m L, dlt m L (s_raw2 G cs) -> dlt m L (spreG2 G cs po lv sg). Proof. intros. assumption. Qed.
Lemma spreG2_dt : forall G cs po lv sg m L, ddt m L (s_raw2 G cs) -> ddt m L (spreG2 G cs po lv sg). Proof. intros. assumption. Qed.
Lemma spreG2_bt : forall G cs po lv sg m L, dbt m L (s_raw2 G cs) -> dbt m L (spreG2 G cs po lv sg). Proof. intros. assumption. Qed.
Lemma spreG2_blc : forall G cs po lv sg m L, dblc m L (s_raw2 G cs) -> dblc m L (spreG2 G cs po lv sg). Proof. intros. assumption. Qed.
Lemma spreG2_heap : forall G cs po lv sg m L, dheap m L (s_raw2 G cs) -> dheap m L (spreG2 G cs po lv sg). Proof. intros. assumption. Qed.
Lemma spreG2_dep : forall G cs po lv sg m L, ddep m L (s_raw2 G cs) -> ddep m L (spreG2 G cs po lv sg). Proof. intros. assumption. Qed.
Lemma spreG2_win : forall G cs po lv sg m L, u8arr usegs m (dl_Aw L) (av8 (blk_bytes (G 1%N) 65536) 65536) -> dwin m L (spreG2 G cs po lv sg).
Proof. intros. assumption. Qed.
Lemma spreG2_prev : forall G cs po lv sg m L, u16arr usegs m (dl_Ap L) (av16 (blk_ush (G 2%N) 32768) 32768) -> dprev m L (spreG2 G cs po lv sg).
Proof. intros. assumption. Qed.
Lemma spreG2_head : forall G cs po lv sg m L, u16arr usegs m (dl_Ah L) (av16 (blk_ush (G 3%N) 32768) 32768) -> dhead m L (spreG2 G cs po lv sg).
Proof. intros. assumption. Qed.
Lemma spreG2_pend : forall G cs po lv sg m L, u8arr usegs m (dl_Ab L) (av8 (blk_bytes (G 4%N) 65536) 65536) -> dpend m L (spreG2 G cs po lv sg).
Proof. intros. assumption. Qed.

(* ------------------------------------------------------------------------- *)
(* The machine tail                                                          *)
(* ------------------------------------------------------------------------- *)

(** What deflateInit2_ leaves on success: the caller's registers back, the reset's footprint, a0 = Z_OK, the
    stream (public part reset, the state pointer, data_type Z_UNKNOWN, adler = crc32(0)) and the state. *)
Definition dinit2_okpostU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (G : N -> Z -> Z) (cs : cstrm) (lv sg ni ai no ao : Z) (p1 p2 p3 : list byte) (resv : word) (lo : Z)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ a0 = wz 0
    /\ rw_cells usegs m' (dl_S L) (zs_rawU (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 0) (wz 2) p3 (wz 0) resv)
    /\ DST m' L (dinitG2_of G cs lv sg).

Section TAIL.
Variables (lv sg lo : Z) (jks junkF : list byte) (b : blk) (cs : cstrm)
  (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HSG : 0 <= sg <= 4.
Hypothesis LOSP : lo <= bv_unsigned sp + -192.
Hypothesis SP16 : bv_unsigned sp mod 16 = 0.

Local Notation FRC := [CB 8 junkF; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma dinit2_last_okU : forall (L : dlay) (jkw jkp jkh jkb : list byte) (m1 : mem)
    (ni ai ti no ao to : Z) (p1 p2 : list byte) (dt0 : word) (p30 : list byte) (adl0 resv0 : word)
    (a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  dlay_ok L -> dlay_below L lo (bv_unsigned sp) ->
  stk usegs m lo (bv_unsigned sp + -80) -> rw_cells usegs m (bv_unsigned sp + -80) FRC ->
  rw_cells usegs m (dl_S L) (zs_pub ni ai ti no ao to p1 p2) ->
  rw_cells usegs m (dl_S L + 48) (dinit_priv2 (dl_As L)) ->
  rw_cells usegs m (dl_S L + 88) [C4 dt0; CB 4 p30; C8 adl0; C8 resv0] ->
  rw_cells usegs m (dl_As L) (dinit_A (dl_S L) jks b cs (wz (dl_Aw L)) (wz (dl_Ap L)) (wz (dl_Ah L))) ->
  rw_cells usegs m (dl_As L + 5881) (dinit_D1 jks b cs) ->
  rw_cells usegs m1 (dl_As L) [CB (Z.to_nat 5968) jks] -> agree_on (dl_As L + 212) (dl_As L + 5881) m1 m ->
  rw_cells usegs m (dl_Aw L) [CB (Z.to_nat 65536) jkw] -> rw_cells usegs m (dl_Ap L) [CB (Z.to_nat 65536) jkp] ->
  rw_cells usegs m (dl_Ah L) [CB (Z.to_nat 65536) jkh] -> rw_cells usegs m (dl_Ab L) [CB (Z.to_nat 65536) jkb] ->
  relro_clean m -> mem_inv usegs m ->
  evt usegs (dinit2_okpostU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L
               (G5 jks jkw jkp jkh jkb) cs lv sg ni ai no ao p1 p2 p30 resv0 lo m)
    (MS (mkR (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (dl_S L)) (wz (dl_As L)) (wz (dl_Ab L))
             a1 a2 a3 a4 a5 a6 a7 (wz (dl_As L + 5888)) (wz (sg mod 2 ^ 64)) (wz lv) (wz 2) (wz 8) (wz 15) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z)) fc None m (seg_rom usegs)).
Proof using LOSP HLV.
  intros until m. intros LAY BEL STK FR ZP ZS ZR GA GD CBs AGs CBw CBp CBh CBb RC MI.
  pose proof LAY as LAY0. lay_open LAY0. pose proof BEL as BEL0. below_open BEL0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D1, dsD_raw in GD.
  cbn [s_lbs s_setup set_status set_wrap set_gzhead set_w_bits set_w_size set_w_mask set_hash_bits set_hash_size set_hash_mask set_hash_shift
       set_high_water set_lit_bufsize
       ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
       ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match
       ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level
       ds_strategy ds_good_match ds_nice_match ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert
       ds_bi_buf ds_bi_valid ds_high_water] in GA, GD.
  change (Z.shiftl 1 15) with 32768 in GA. change (Z.shiftl 1 (8 + 7)) with 32768 in GA. change (8 + 7) with 15 in GA.
  change ((15 + MIN_MATCH - 1) / MIN_MATCH) with 5 in GA. change (32768 - 1) with 32767 in GA. change (Z.shiftl 1 (8 + 6)) with 16384 in GD.
  unfold zs_pub in ZP.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m) as MU5.
  pose proof (wmono_refl usegs m) as WM5.
  do 5 zs.
  zs. if_cases K1; zify_cond K1; [rewrite ?unsigned_lit in K1 by lia; rewrite ?Z.mod_small in K1 by lia; lia|].
  zs. zs. if_cases K2; zify_cond K2; [rewrite ?unsigned_lit in K2 by lia; rewrite ?Z.mod_small in K2 by lia; lia|].
  zs. zs. if_cases K3; zify_cond K3; [rewrite ?unsigned_lit in K3 by lia; rewrite ?Z.mod_small in K3 by lia; lia|].
  zs. if_cases K4; zify_cond K4; [rewrite ?unsigned_lit in K4 by lia; rewrite ?Z.mod_small in K4 by lia; lia|].
  (* UBSan: pending_buf + lit_bufsize does not wrap *)
  zs. ustep Z_DINIT2_TRAP.
  do 9 zs.
  zstep. replace (le1 (wz 8)) with [Z_to_bv 8 8] by (vm_compute; reflexivity). mem_after_store.
  zs. do 9 zs. zs. zs.
  release_frame FR STK (bv_unsigned sp).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end.
  lazymatch goal with H : munch _ m m0 |- _ => rename H into MU end.
  lazymatch goal with H : wmono _ m m0 |- _ => rename H into WM end.
  assert (MI0 : mem_inv usegs m0) by eassumption.
  pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  assert (RC0 : relro_clean m0).
  { eapply relro_clean_munch; [exact RC| exact MU|]. unfold RELRO_LO, RELRO_HI. cbn [disjoint_from]. lia. }
  assert (AGJ : agree_on (dl_As L + 212) (dl_As L + 5881) m1 m0).
  { eapply agree_on_trans; [exact AGs|]. replace (dl_As L + 5881) with (dl_As L + 212 + 5669) by lia.
    apply (agree_on_of_munch _ _ _ _ _ MU WM); [lia| lia|]. cbn [disjoint_from]. lia. }
  remember (init_u64 (orc jks) 32 0 - dl_Ab L) as po eqn:Epo.
  set (G := G5 jks jkw jkp jkh jkb).
  assert (ST : DSTi m0 L (spreG2 G cs po lv sg)).
  { pose proof (recast_Bi m1 (dl_As L) jks 0%N cs CBs) as GB. pose proof (recast_C m1 (dl_As L) jks 0%N cs CBs) as GC.
    pose proof (recast_lt m1 (dl_As L) jks 0%N cs CBs) as Glt. pose proof (recast_dt m1 (dl_As L) jks 0%N cs CBs) as Gdt.
    pose proof (recast_bt m1 (dl_As L) jks 0%N cs CBs) as Gbt. pose proof (recast_blc m1 (dl_As L) jks 0%N cs CBs) as Gblc.
    pose proof (recast_heap m1 (dl_As L) jks 0%N cs CBs) as Gheap. pose proof (recast_dep m1 (dl_As L) jks 0%N cs CBs) as Gdep.
    change (Z.to_nat 65536) with (Z.to_nat (2 * 32768)) in CBp, CBh.
    pose proof (recast_bytes m0 (dl_Aw L) jkw 65536 CBw ltac:(lia)) as Gwin. pose proof (recast_ush m0 (dl_Ap L) jkp 32768 CBp ltac:(lia)) as Gprev.
    pose proof (recast_ush m0 (dl_Ah L) jkh 32768 CBh ltac:(lia)) as Ghead. pose proof (recast_bytes m0 (dl_Ab L) jkb 65536 CBb ltac:(lia)) as Gpend.
    unfold jw in GA. constructor.
    - do 5 eexists; rewrite spreG2_A_cells; subst G; cbn [G5]; close_cells GA.
    - do 9 eexists; rewrite spreG2_Bi_cells; unfold s_raw2; subst G; cbn [G5]; eapply (Z_dview.rw_cells_agree m1 m0); [exact GB|].
      lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 72 by reflexivity end.
      eapply agree_on_sub; [exact AGJ| lia| lia].
    - unfold dsC; rewrite spreG2_C_cells; unfold s_raw2; subst G; cbn [G5]; eapply (Z_dview.rw_cells_agree m1 m0); [exact GC|].
      lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 8 by reflexivity end.
      eapply agree_on_sub; [exact AGJ| lia| lia].
    - do 5 eexists; rewrite spreG2_D_cells; subst G; cbn [G5]; close_cells GD.
    - apply spreG2_lt; unfold s_raw2; subst G; cbn [G5]; apply (dlt_agree m1 m0 _ _ Glt); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia].
    - apply spreG2_dt; unfold s_raw2; subst G; cbn [G5]; apply (ddt_agree m1 m0 _ _ Gdt); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia].
    - apply spreG2_bt; unfold s_raw2; subst G; cbn [G5]; apply (dbt_agree m1 m0 _ _ Gbt); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia].
    - apply spreG2_blc; unfold s_raw2; subst G; cbn [G5]; apply (dblc_agree m1 m0 _ _ Gblc); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia].
    - apply spreG2_heap; unfold s_raw2; subst G; cbn [G5]; apply (dheap_agree m1 m0 _ _ Gheap); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia].
    - apply spreG2_dep; unfold s_raw2; subst G; cbn [G5]; apply (ddep_agree m1 m0 _ _ Gdep); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia].
    - apply spreG2_win; subst G; cbn [G5]; exact Gwin.
    - apply spreG2_prev; subst G; cbn [G5]; exact Gprev.
    - apply spreG2_head; subst G; cbn [G5]; exact Ghead.
    - apply spreG2_pend; subst G; cbn [G5]; exact Gpend.
    - exact (spreG2_lens _ _ _ _ _).
    - exact LAY. }
  assert (ZS0 : rw_cells usegs m0 (dl_S L) (zs_rawU (dl_As L) ni ai ti no ao to p1 p2 (wz 0) (wz 0) dt0 p30 adl0 resv0)).
  { unfold zs_rawU, zs_pub. apply (proj2 (rw_cells_appU usegs m0 (dl_S L) _ _)). split; [exact ZP|].
    cbn [cells_size csize Nat.add]. change (Z.of_nat 48) with 48.
    change [C8 (wz 0); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 dt0; CB 4 p30; C8 adl0; C8 resv0]
      with ([C8 (wz 0); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)] ++ [C4 dt0; CB 4 p30; C8 adl0; C8 resv0]).
    apply (proj2 (rw_cells_appU usegs m0 (dl_S L + 48) _ _)). split; [exact ZS|].
    cbn [cells_size csize Nat.add]. change (Z.of_nat 40) with 40. replace (dl_S L + 48 + 40) with (dl_S L + 88) by lia. exact ZR. }
  destruct (spreG2_facts G cs po lv sg) as (Fchk & Fwrap & Flev & Fws & Fhs).
  eapply evt_mono.
  { eapply (deflateReset_gU L (spreG2 G cs po lv sg) ni ai ti no ao to p1 p2 (wz 0) (wz 0) dt0 p30 adl0 resv0 lo).
    - exact ST.
    - exact ZS0.
    - exact RC0.
    - exact Fchk.
    - rewrite Fwrap. lia.
    - rewrite Flev. exact HLV.
    - exact Fws.
    - exact Fhs.
    - reflexivity.
    - exact STK.
    - exact BEL.
    - unfold Z_DRESET_STACKU. lia.
    - exact MI0.
    - reflexivity. }
  intros ms' POST. cbv beta.
  destruct POST as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & EA0 & ZS' & ST').
  rewrite dinitG2_state_eq in ST'.
  unfold dinit2_okpostU. do 15 eexists. exists m'.
  split; [reflexivity|].
  split.
  { eapply munch_trans; [| exact MU']. eapply munch_weaken; [| exact MU].
    unfold sub_fp. intros x OUT. cbn [outside] in OUT |- *. lia. }
  split; [eapply wmono_trans; [exact WM| exact WM']|].
  split; [exact MI'|]. split; [exact STK'|]. split; [exact EA0|].
  split; [| exact ST'].
  change (rk_adler (spreG2 G cs po lv sg)) with 0 in ZS'. exact ZS'.
Qed.
End TAIL.

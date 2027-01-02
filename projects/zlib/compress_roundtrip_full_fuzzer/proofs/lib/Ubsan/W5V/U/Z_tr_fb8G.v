(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_fb8G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_fb8G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_fb8G.v, source md5                                  *)
(* reloc-w5rtu 01def8988d13c6cedf4ca0b292378a95 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_storedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb7G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TreesTab ubsan_halts.Z.TreeModel ubsan_halts.Z.RefSendTree4 ubsan_halts.Z.RefFlushBlk12
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ubsan_dynG (X : deflate_state) (mb : Z) : Prop :=
  3 <= mb /\ 256 <= ds_l_max_code X /\ c15G (ds_dyn_ltree_fc X) 286 /\ c15G (ds_dyn_dtree_fc X) 30
  /\ (forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_fc X) i < 32768).
Lemma tfb_emit_nsG : forall (L : dlay) (WS HS LB : Z) (X Rfin : deflate_state) (c : cstrm) (buf : option Z) (last len bufp mb SL OL d lo : Z) (m0 : mem)
    (ra0 s0o s1o s2o s3o s4o s5o s6o sp : word)
    (ra gp tp t0 t1 t2 a1 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L X -> dszG X WS HS LB -> dzs m L c -> ds_strm X = c -> mem_inv usegs m ->
  munch (tfWG L LB lo sp) m0 m -> wmono usegs m0 m ->
  rw_cells usegs m (bv_unsigned sp + -64) (tf_frameG ra0 s0o s1o s2o s3o s4o s5o s6o) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - Z_TRFB_STACK -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  BINV (4 * LB) X -> 0 <= last <= 1 -> 0 <= mb <= 18 -> 0 <= SL < 2^64 -> 0 <= OL < 2^64 ->
  d = (if SL =? OL then 0 else 1) ->
  match d with 0 => RefFlushBlk13.stat_ok (4 * LB) last X | 1 => RefFlushBlk12.dyn_ok (4 * LB) last X mb | _ => RefFlushBlk13.sto_ok (4 * LB) X buf len last end ->
  (d = 1 -> ubsan_dynG X mb) ->
  RefFlushBlk13.post_ok (4 * LB) last (tfb_emit d X mb buf len last) ->
  Rfin = tfb_fin last (tfb_emit d X mb buf len last) ->
  evt usegs (tfb_post_genG ra0 sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc L WS HS LB Rfin lo m0)
      (MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) a1 (wz SL) (wz OL) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x384)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ST SZ DZ ESTRM MI MU WM FR STK LO BEL BI Rl Rmb RSL ROL Ed SAFE UB POK ER.
  pose proof SZ as (SZw & SZh & SZl).
  pose proof BI as (RBV & RBB & RPD).
  pose proof ST as ST'. destruct ST' as [_ _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY]. pose proof LAY as LAY'. lay_openG LAY'. (*        gfix3: the record's field is dlay_okG *)
  destruct GD as (hD0 & hD1 & hD2 & hD3 & hD4 & GD). unfold dsD_cells in GD.
  unfold utfRG. zs2. clear GD. zstep. br_cases K.
  -
    rewrite (proj2 (Z.eqb_neq _ _) K) in Ed. subst d. destruct (UB eq_refl) as (U1 & U2 & U3 & U4 & U5).
    eapply (tfb_arm_dynG L WS HS LB X Rfin c buf last len bufp mb lo m0); try eassumption. lia.
  -
    rewrite (proj2 (Z.eqb_eq _ _) K) in Ed. subst d. rewrite tfb_emit_0 in POK, ER.
    eapply (tfb_arm_staticG L WS HS LB X Rfin c last len bufp lo m0); try eassumption.
Qed.
Lemma tfb_emit_allG : forall (L : dlay) (WS HS LB : Z) (X Rfin : deflate_state) (c : cstrm) (buf : option Z) (last len mb SL OL d lo : Z) (m0 : mem)
    (ra0 s0o s1o s2o s3o s4o s5o s6o sp : word)
    (ra gp tp t0 t1 t2 a1 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L X -> dszG X WS HS LB -> dzs m L c -> ds_strm X = c -> mem_inv usegs m ->
  munch (tfWG L LB lo sp) m0 m -> wmono usegs m0 m ->
  rw_cells usegs m (bv_unsigned sp + -64) (tf_frameG ra0 s0o s1o s2o s3o s4o s5o s6o) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - Z_TRFB_STACK -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  BINV (4 * LB) X -> fb_buf_okG WS buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 -> 0 <= mb <= 18 -> 0 <= SL < 2^64 -> 0 <= OL < 2^64 ->
  d = (if (wrap64 (len + 4) <=? OL) && is_some buf then 2 else if SL =? OL then 0 else 1) ->
  match d with 0 => RefFlushBlk13.stat_ok (4 * LB) last X | 1 => RefFlushBlk12.dyn_ok (4 * LB) last X mb | _ => RefFlushBlk13.sto_ok (4 * LB) X buf len last end ->
  (d = 1 -> ubsan_dynG X mb) ->
  RefFlushBlk13.post_ok (4 * LB) last (tfb_emit d X mb buf len last) ->
  Rfin = tfb_fin last (tfb_emit d X mb buf len last) ->
  evt usegs (tfb_post_genG ra0 sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc L WS HS LB Rfin lo m0)
      (MS (utfRG L sp last len (buf_ptrG L buf) ra gp tp t0 t1 t2 (wz mb) a1 (wz SL) (wz OL) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x32c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ST SZ DZ ESTRM MI MU WM FR STK LO BEL BI BOK Rlen Rl Rmb RSL ROL Ed SAFE UB POK ER.
  pose proof SZ as (SZw & SZh & SZl).
  pose proof BI as (RBV & RBB & RPD).
  pose proof (dlayR_of _ _ _ _ _ _ ST SZ) as LAY. pose proof LAY as LAY'. lay_openR LAY'. (*        gfix3: dlayR from the record and SZ *)
  unfold utfRG. destruct buf as [off|]; cbn [buf_ptrG is_some] in *.
  -
    pose proof BOK as [Roff Roff2].
    zstep. br_false. zs2. zstep. br_cases K.
    +
      rewrite wrap64_id in Ed by lia. rewrite (proj2 (Z.leb_gt _ _)) in Ed by lia. cbn [andb] in Ed.
      eapply (tfb_emit_nsG L WS HS LB X Rfin c (Some off) last len (dl_Aw L + off) mb SL OL d lo m0); try eassumption.
    + rewrite wrap64_id in Ed by lia. rewrite (proj2 (Z.leb_le _ _)) in Ed by lia. cbn [andb] in Ed. subst d. rewrite tfb_emit_2 in POK, ER.
      eapply (tfb_arm_storedG L WS HS LB X Rfin c (Some off) last len lo m0); try eassumption.
  -
    rewrite Bool.andb_false_r in Ed.
    zstep. br_true.
    eapply (tfb_emit_nsG L WS HS LB X Rfin c None last len 0 mb SL OL d lo m0); try eassumption.
Qed.
Definition tfb_SLG (X6 : deflate_state) : Z := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3.
Definition tfb_OLG (X6 : deflate_state) : Z :=
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  if (tfb_SLG X6 <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then tfb_SLG X6 else opt_lenb.
Definition tfb_optlen_postG (L : dlay) (X5 : deflate_state) (sp : word) (last len bufp mb : Z)
    (ra gp tp t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a1 a4 m',
    ms' = MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) a1 (wz (tfb_SLG (tfb_X6 X5 mb))) (wz (tfb_OLG (tfb_X6 X5 mb))) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x32c)%Z)) fc None m' (seg_rom usegs)
    /\ munch [(dl_As L + 5912, dl_As L + 5920)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ dsD m' L (tfb_X6 X5 mb).
Lemma tfb_optlenG : forall (L : dlay) (WS HS LB : Z) (X5 : deflate_state) (sp : word) (last len bufp mb : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  dsA m L X5 -> dsD m L X5 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= ds_opt_len X5 < 2^63 -> 0 <= ds_static_len X5 < 2^63 -> 0 <= ds_strategy X5 <= 4 -> 0 <= mb <= 18 ->
  evt usegs (tfb_optlen_postG L X5 sp last len bufp mb ra gp tp t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x2ec)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GA GD MI LAY Rol Rsl Rst Rmb.
  pose proof (munch_refl [(dl_As L + 5912, dl_As L + 5920)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof LAY as LAY'. lay_openR LAY'.
  destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). unfold dsA_cells in GA.
  destruct GD as (hD0 & hD1 & hD2 & hD3 & hD4 & GD). unfold dsD_cells in GD.
  assert (SHR : forall x, 0 <= x < 2^63 + 200 -> 0 <= Z.shiftr x 3 < 2^63).
  { intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  assert (E6o : ds_opt_len (tfb_X6 X5 mb) = mb * 2 + mb + ds_opt_len X5 + 17).
  { unfold tfb_X6. rewrite RefFlushBlk13.ds_opt_len_set_opt_len, wrap64_id by lia. lia. }
  assert (ESL : tfb_SLG (tfb_X6 X5 mb) = Z.shiftr (ds_static_len X5 + 10) 3).
  { unfold tfb_SLG. change (ds_static_len (tfb_X6 X5 mb)) with (ds_static_len X5). rewrite wrap64_id by lia. f_equal. lia. }
  assert (EOLb : Z.shiftr (wrap64 (ds_opt_len (tfb_X6 X5 mb) + 3 + 7)) 3 = Z.shiftr (mb * 2 + mb + ds_opt_len X5 + 27) 3).
  { rewrite E6o, wrap64_id by lia. f_equal. lia. }
  pose proof (SHR (ds_static_len X5 + 10) ltac:(lia)) as RSLb. pose proof (SHR (mb * 2 + mb + ds_opt_len X5 + 27) ltac:(lia)) as ROLb.
  unfold utfRG. zs2. zs2. zs2. shl_norm. do 5 zs2.
  zs2. zs2. reg_as (mb * 2 + mb + ds_opt_len X5 + 17) (mb * 2 + mb + ds_opt_len X5 + 17).
  zstep.
  set (SLb := Z.shiftr (ds_static_len X5 + 10) 3) in *. set (OLb := Z.shiftr (mb * 2 + mb + ds_opt_len X5 + 27) 3) in *.
  zstep. br_cases K.
  -
    zs2.
    apply evt_done. unfold tfb_optlen_postG, utfRG. rewrite ESL. unfold tfb_OLG. rewrite EOLb, ESL. fold SLb OLb.
    rewrite (proj2 (Z.leb_le SLb OLb)) by lia. cbn [orb]. do 3 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    exists hD0, hD1, hD2, hD3, hD4. unfold dsD_cells. rewrite E6o. close_cells GD.
  - zs2. zs2. zstep. br_cases K2.
    +
      apply evt_done. unfold tfb_optlen_postG, utfRG. rewrite ESL. unfold tfb_OLG. rewrite EOLb, ESL. fold SLb OLb.
      rewrite (proj2 (Z.leb_gt SLb OLb)) by lia. change (ds_strategy (tfb_X6 X5 mb)) with (ds_strategy X5). unfold Z_FIXED.
      rewrite (proj2 (Z.eqb_neq _ _) K2). cbn [orb]. do 3 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      exists hD0, hD1, hD2, hD3, hD4. unfold dsD_cells. rewrite E6o. close_cells GD.
    + zs2.
      apply evt_done. unfold tfb_optlen_postG, utfRG. rewrite ESL. unfold tfb_OLG. rewrite EOLb, ESL. fold SLb OLb.
      change (ds_strategy (tfb_X6 X5 mb)) with (ds_strategy X5). unfold Z_FIXED.
      rewrite (proj2 (Z.eqb_eq _ _) K2), Bool.orb_true_r. do 3 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      exists hD0, hD1, hD2, hD3, hD4. unfold dsD_cells. rewrite E6o. close_cells GD.
Qed.

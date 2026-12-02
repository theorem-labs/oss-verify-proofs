(* W5BR twin (       ,           ;           s1 (a)):                    MERGE3 from                    md5                                 , A_D                    md5                                 , A_R                    md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                  md5                                 ; global table                    (4 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA2.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA2.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA2.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_updwin_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_updwin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefUpdWin1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A Require Import RetF.
Local Notation bsegs := RtImageB.rtb_psegs.


(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Notation il_setw := Z_updwin.il_setw.
Notation s_fresh := Z_updwin.s_fresh.

Definition ZA_UPDW_STACK : Z := 0x10080.   (* TWIN: + rt_zalloc's 16-byte frame *)
(* [N4a] the window's footprint is its own size n = iwsz s (1 << wbits), 32768 only at wbits 15 *)
Definition updw_W (L : ilay) (Aw n : Z) : list (Z * Z) := [(il_As L, il_As L + ZI_SIZE); (Aw, Aw + n)].

Section Stmt.
Variable RT : rt_sig.

Definition updatewindow_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (il_S L) -> a1 = wz E -> a2 = wz copy ->
  IREP haII bsegs m L s c -> ienvA RT Σ m L s (bv_unsigned sp) lo -> lo + ZA_UPDW_STACK <= bv_unsigned sp ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (iwsz s) <= rt_credit RT Σ ->   (* [N4a] *)
  (exists ras, In (0x85474 :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  8 <= is_wbits s <= 15 -> 0 <= copy <= 1 -> (is_wsize s <> 0 -> is_wsize s = iwsz s) -> 0 <= uw_wnext0 s < iwsz s -> 0 <= uw_whave0 s <= iwsz s ->   (* [N4a] *)
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  (exists p k, In (p, k) (rt_live RT Σ) /\ ~ In (p, k) (ichunks L s) /\ p <= E - copy /\ E <= p + k) ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_UPDATEWINDOW m)))
    (fun cf => exists (Σ' : rts RT) (Aw : Z) (sw : inflate_state),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) m' ms
            /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (updw_W L Aw (iwsz s)) m m'   (* [N4a] *)
            /\ IREP haII bsegs m' (il_setw L Aw) (updw_core sw src put copy) c) cf
       /\ match is_window_blk s with
          | Some _ => Aw = il_Aw L /\ sw = s /\ rt_live RT Σ' = rt_live RT Σ
          | None => (exists junk, Z.of_nat (length junk) = iwsz s /\ sw = s_fresh s 6%N junk) /\ rt_live RT Σ' = (Aw, iwsz s) :: rt_live RT Σ   (* [N4a] *)
          end
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - match is_window_blk s with Some _ => 0 | None => mcost (iwsz s) end <= rt_credit RT Σ').   (* [N4a] *)
End Stmt.

Lemma win_after_memcpy : forall (m4 m5 : mem) Aw (w src : arr) (put copy wn Wn : Z),   (* [N4a] Wn = iwsz s *)
  u8arr bsegs m4 Aw (av8 w Wn) -> Wn <= arr_len w -> 0 <= wn -> 0 <= copy -> wn + copy <= Wn ->
  agree_iv Aw (Aw + wn) m4 m5 -> agree_iv (Aw + wn + copy) (Aw + Wn) m4 m5 -> wmono bsegs m4 m5 ->
  bytes_at bsegs m5 (Aw + wn) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  u8arr bsegs m5 Aw (av8 (arr_blit w wn src (put - copy) copy) Wn).
Proof.
  intros m4 m5 Aw w src put copy wn Wn GW LW Hwn Hc Hle AG1 AG3 WM SRC.
  pose proof (av8_length w Wn) as LA.
  destruct (u8arr_split3 bsegs m4 _ _ (Z.to_nat wn) (Z.to_nat copy) GW ltac:(rewrite av8_length; lia)) as (W1 & WC & W3).
  replace (Z.of_nat (Z.to_nat wn)) with wn in WC, W3 by lia. replace (Z.of_nat (Z.to_nat copy)) with copy in W3 by lia.
  rewrite <- (av8_blit w src wn (put - copy) copy Wn) by lia.
  apply (u8arr_join3k bsegs m5 Aw _ _ _ (Z.to_nat wn) (Z.to_nat copy)); [rewrite length_firstn, av8_length; lia| | |].
  - apply (u8arr_agree bsegs m4 m5 _ _ W1). rewrite length_firstn, av8_length. replace (Z.of_nat (Init.Nat.min (Z.to_nat wn) (Z.to_nat Wn))) with wn by lia. exact AG1.
  - replace (Z.of_nat (Z.to_nat wn)) with wn by lia. split.
    + split; [cbn [cells_wf cell_wf]; split; [| exact I]; rewrite length_map; unfold arr_slice; rewrite arr_slice_nat_length; lia|].
      cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SRC.
    + apply (wr_at_wmono' m4 m5); [| exact WM]. replace (Z.of_nat (cells_size [CB (Z.to_nat copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))])) with copy by (cbn; lia).
      exact (rw_cells_wr_at bsegs m4 _ _ copy WC ltac:(cbn; lia)).
  - replace (Z.of_nat (Z.to_nat wn)) with wn by lia. replace (Z.of_nat (Z.to_nat copy)) with copy by lia.
    apply (u8arr_agree bsegs m4 m5 _ _ W3). rewrite length_skipn, av8_length. replace (Aw + wn + copy + Z.of_nat (Z.to_nat Wn - (Z.to_nat wn + Z.to_nat copy))) with (Aw + Wn) by lia. exact AG3.
Qed.

Lemma sA_explicit : forall s, 8 <= is_wbits s <= 15 -> (is_wsize s <> 0 -> is_wsize s = iwsz s) ->   (* [N4a] *)
  sA s = iset_whave (iset_wnext (iset_wsize s (iwsz s)) (uw_wnext0 s)) (uw_whave0 s).
Proof.
  intros s Hwb Hws. unfold sA, uw_wnext0, uw_whave0. destruct (Z.eqb_spec (is_wsize s) 0) as [E0|NE0].
  - rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_win.shl32_1_pow (is_wbits s)) by lia. reflexivity.   (* [N4a] *)
  - rewrite <- (Hws NE0). destruct s; reflexivity.
Qed.

Section UPDW2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contractV_gen RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma in_split_other : forall {A} (x y : A) (l l1 l2 : list A), l = l1 ++ x :: l2 -> In y l -> y <> x -> In y (l1 ++ l2).
Proof.
  intros A x y l l1 l2 -> H NE. apply in_app_or in H. apply in_or_app. destruct H as [H|[H|H]]; [left; exact H| exfalso; exact (NE (eq_sym H))| right; exact H].
Qed.

End UPDW2.

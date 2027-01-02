(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: two fields that no write touches are read by the new lemmas req_set4 and
   req_set2. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure2 Z_updwin_pure.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_updwin Zg_updwin_pure Zg_updwin.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefUpdWin1.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_updwA Z_updwA2 Zg_updwA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_zriA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma sA_idem : forall s, is_wbits s = 15 -> sA (sA s) = sA s.
Proof.
  intros s Hwb. unfold sA at 2 3. destruct (is_wsize s =? 0) eqn:E.
  - unfold sA. rewrite Hwb. destruct s; reflexivity.
  - unfold sA. rewrite E. reflexivity.
Qed.

Lemma updw_core_sA : forall s src e copy, is_wbits s = 15 -> updw_core s src e copy = updw_core (sA s) src e copy.
Proof. intros s src e copy Hwb. unfold updw_core. rewrite (sA_idem s Hwb). reflexivity. Qed.

Lemma updw_core_wlen : forall s src e copy, arr_len (is_window (updw_core s src e copy)) = arr_len (is_window s).
Proof.
  intros s src e copy. unfold updw_core, sA. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] =>
           lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end;
  destruct s; cbn -[arr_blit arr_len]; rewrite ?arr_len_blit; reflexivity.
Qed.

Lemma src_suffixA : forall (m : mem) src put copy E n,
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) -> 0 <= n <= copy ->
  bytes_at bsegs m (E - n) (map (Z_to_bv 8) (arr_slice src (put - n) n)).
Proof.
  intros m src put copy E n SRC Hn.
  replace copy with ((copy - n) + n) in SRC at 3 by lia. rewrite Zg_updwin.arr_slice_app, map_app in SRC by lia.
  apply bytes_at_app in SRC. destruct SRC as [_ SRC].
  rewrite length_map in SRC. unfold arr_slice in SRC at 1. rewrite arr_slice_nat_length in SRC.
  replace (E - copy + Z.of_nat (Z.to_nat (copy - n))) with (E - n) in SRC by lia.
  replace (put - copy + (copy - n)) with (put - n) in SRC by lia. exact SRC.
Qed.

Lemma src_prefixA : forall (m : mem) src put copy E n,
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) -> 0 <= n <= copy ->
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) n)).
Proof.
  intros m src put copy E n SRC Hn.
  replace copy with (n + (copy - n)) in SRC at 3 by lia. rewrite Zg_updwin.arr_slice_app, map_app in SRC by lia.
  apply bytes_at_app in SRC. exact (proj1 SRC).
Qed.

Lemma len_sliceA : forall (src : arr) o n, length (map (Z_to_bv 8) (arr_slice src o n)) = Z.to_nat n.
Proof. intros. rewrite length_map. unfold arr_slice. apply arr_slice_nat_length. Qed.

Local Lemma req_set4 : forall s w v n h, let x := iset_whave (iset_wnext (iset_wsize (iset_window s w) v) n) h in is_reqwrap x = is_reqwrap s /\ is_reqbits x = is_reqbits s.
Proof. intros. split; reflexivity. Qed.
Local Lemma req_set2 : forall s n h, let x := iset_whave (iset_wnext s n) h in is_reqwrap x = is_reqwrap s /\ is_reqbits x = is_reqbits s.
Proof. intros. split; reflexivity. Qed.

Section UPDWG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contract RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Definition tailG_post (Σ : rts RT) PMc (cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : word) (sp lo : Z) (L : ilay) (sw : inflate_state) (m3 : mem)
    : config -> Prop :=
  ASTA RT Σ PMc (fun ms => exists m7, ret_st cra (wz sp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m7 ms
     /\ rt_after RT Σ sp lo m3 m7
     /\ (forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) (bv_unsigned a) ->
           ~ (il_As L + 72 <= bv_unsigned a < il_As L + 88) -> ~ (il_Aw L <= bv_unsigned a < il_Aw L + 32768) -> ~ (sp - 112 <= bv_unsigned a < sp + -104) -> m7 a = m3 a)
     /\ rw_cells bsegs m7 (il_As L) (isA_cells haII L sw)
     /\ u8arr bsegs m7 (il_Aw L) (av8 (is_window sw) 32768)).

Section TAILG.
Variables (Σ : rts RT) (PMc : Model -> Prop) (sp lo : Z) (L : ilay) (s s1 : inflate_state) (c : icall) (src : arr) (put copy E : Z) (b : blk) (p k : Z) (l1 l2 : list (Z * Z)).
Variables (gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : word) (j : list byte).
Hypotheses (FDO : fdfs_only PMc) (MST : mat_stable PMc).
Hypotheses (LOR : lo + ZA_UPDW_STACK <= sp) (LOS : 0x7fff7f800000 <= lo) (SPT : sp + 16 <= 2^47) (SPA : sp mod 16 = 0).
Hypotheses (LAY : ilay_okA haII L s) (SLO : il_S L + 112 <= lo) (AsLO : il_As L + 7176 <= lo) (AwLO : il_Aw L + 32768 <= lo).
Hypotheses (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) (INs : In (il_As L, 7176) (rt_live RT Σ)) (LV : rt_live RT Σ = l1 ++ (il_Aw L, 32768) :: l2).
Hypotheses (HB : is_window_blk s = Some b) (Hwb : is_wbits s = 15) (Hc : 0 <= copy < 2^32).
Hypotheses (ES1 : s1 = sA s) (Hws1 : is_wsize s1 = 32768) (Hwn1 : 0 <= is_wnext s1 < 32768) (Hwh1 : 0 <= is_whave s1 <= 32768) (LW1 : arr_len (is_window s1) = 32768).
Hypotheses (INp : In (p, k) (l1 ++ l2)) (APs : il_As L + 7176 <= p \/ p + k <= il_As L) (Hp1 : p <= E - copy) (Hp2 : E <= p + k).

Lemma HB1 : is_window_blk s1 = Some b.
Proof using ES1 HB. rewrite ES1. unfold sA. destruct (is_wsize s =? 0); ired; exact HB. Qed.
Lemma WIN1 : is_window s1 = is_window s.
Proof using ES1. rewrite ES1. unfold sA. destruct (is_wsize s =? 0); ired; reflexivity. Qed.

Local Ltac tail_prep :=
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW); specialize (RW ltac:(rewrite HB; discriminate)); destruct RW as (Aw0 & Aw16 & AwH);
  pose proof LAY as (_ & _ & AP & SHA & SHS & WAP); specialize (WAP ltac:(rewrite HB; discriminate)); destruct WAP as (_ & APw & APSw & SHw); unfold apart, sh_apart in AP, SHA, SHS, APw, APSw, SHw;
  assert (INw : In (il_Aw L, 32768) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; right; left; reflexivity);
  assert (INp' : In (p, k) (rt_live RT Σ)) by (rewrite LV; apply in_app_or in INp; apply in_or_app; destruct INp as [H|H]; [left; exact H| right; right; exact H]);
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; unfold ZA_UPDW_STACK in LOR; lia);
  pose proof HB1 as HBs1; pose proof WIN1 as WINs1.

Lemma tailG_app : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m3 : mem),
  ART RT Σ m3 -> mem_inv bsegs m3 -> stk bsegs m3 lo (sp + -112) ->
  rw_cells bsegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m3 (il_As L) (isA_cells haII L s1) -> u8arr bsegs m3 (il_Aw L) (av8 (is_window s1) 32768) ->
  bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  copy < 32768 -> copy <= 32768 - is_wnext s1 ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz 32768) x11 (wz 32768) x13 a4 a5 a6 a7
                                          (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom bsegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 sp lo L (updw_core s1 src put copy) m3).
Proof using All.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL CD. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  pose proof (af_live_range RT AF Σ m3 p k ART3 INp') as (P0 & P1 & _).
  pose proof (af_live_disj RT AF Σ m3 (il_Aw L) 32768 p k l1 l2 ART3 LV INp) as DJ.
  set (wn := is_wnext s1) in *. set (wh := is_whave s1) in *.

  pose proof (updw_wcG_part RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs ST3 FR3 GA3 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. replace (Z.min (32768 - wn) copy) with copy in W by lia.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & (m4 & -> & MU4 & WM4 & MI4 & ST4 & FR4 & GA4) & Hc4'). clear Hc4.

  assert (ART4 : ART RT Σ m4).
  { apply (ART_of_munch RT AF Σ m3 m4 _ lo ART3 LOW MU4 WM4). apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  assert (GW4 : u8arr bsegs m4 (il_Aw L) (av8 (is_window s1) 32768)).
  { apply (u8arr_agree bsegs m3 m4 _ _ GW3). rewrite av8_length. apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (SRC4 : bytes_at bsegs m4 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
  { apply (bytes_at_agree bsegs m3 m4 _ _ SRC3). rewrite len_sliceA. apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }

  assert (LSRC : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - copy) copy))) = copy) by (rewrite len_sliceA; lia).
  eapply (cps_realizes bsegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA2) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L + wn)) (wz (E - copy)) (wz copy) (wz wn) a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz copy) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz (32768 - wn)) t3 t4 t5 t6
             F fc m4 (il_Aw L + wn) (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC4.
    -
      split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub bsegs m4 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m4 p k ART4 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    -
      split; [| split].
      + intros Hc0. split; [apply (acc_sub bsegs m4 (il_Aw L) 32768); [exact (proj2 (af_acc_live RT AF Σ m4 (il_Aw L) 32768 ART4 INw))| lia| lia]|].
        left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + apply (wr_at_sub m4 (il_Aw L) 32768); [| lia| lia| lia].
        pose proof (proj2 GW4) as WR. rewrite av8_length in WR. exact WR.
    - lia.
    - exact ART4.
    - exact MI4.
    - unfold call_ok. rewrite EU112. split; [exact ST4|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & fc5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC in PRES5.

  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + copy)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m4 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + copy)) m4 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells bsegs m5 (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ FR4). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells bsegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ GA4). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (GW5 : u8arr bsegs m5 (il_Aw L) (av8 (arr_blit (is_window s1) wn src (put - copy) copy) 32768)).
  { apply (win_after_memcpy m4 m5 (il_Aw L) (is_window s1) src put copy wn GW4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); [| | exact WM5| exact BY5].
    - apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
    - apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia]. }

  pose proof (updw_wdG_app RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L + wn)) d1 d2 d3 d4 d5 d6 d7 (wz 1) v3 v4 v5 v6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra E copy
                s1 b Σ F5 fc5 m5 MI5 ART5 LOW INs ST5 FR5 GA5 HBs1 Hws1 Hwn1 Hwh1 ltac:(lia)) as W.
  fold wn wh in W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.

  apply Hk. eapply ASTA_conseq; [exact Hc6|]. intros ms (m6 & RS6 & MU6 & WM6 & MI6 & ST6 & GA6).
  exists m6. split; [exact RS6|].
  assert (ART6 : ART RT Σ m6).
  { apply (ART_of_munch RT AF Σ m5 m6 _ lo ART5 LOW MU6 WM6). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART6| split; [exact MI6| split; [exact (wmono_trans bsegs m3 m5 m6 (wmono_trans bsegs m3 m4 m5 WM4 WM5) WM6)| exact ST6]]]. }
  split.
  { intros a Ha H1 H2 H3. rewrite (MU6 a) by (cbn [outside]; split; [lia| exact I]). rewrite (PRES5 a Ha) by lia. apply MU4. cbn [outside]. split; [lia| exact I]. }
  rewrite (Zg_updwin_pure.updw_app s1 src put copy Hws1 Hwn1 Hwh1) by lia. fold wn wh.
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA6. ired_in GA6. rewrite Hws1 in GA6. exact GA6.
  - unfold uw_set. ired. apply (u8arr_agree bsegs m5 m6 _ _ GW5). rewrite av8_length.
    apply (agree_iv_of_munch _ m5 m6 _ _ MU6); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma tailG_full : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m3 : mem),
  ART RT Σ m3 -> mem_inv bsegs m3 -> stk bsegs m3 lo (sp + -112) ->
  rw_cells bsegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m3 (il_As L) (isA_cells haII L s1) -> u8arr bsegs m3 (il_Aw L) (av8 (is_window s1) 32768) ->
  bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  32768 <= copy ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz 32768) x11 (wz 32768) x13 a4 a5 a6 a7
                                          (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom bsegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 sp lo L (updw_core s1 src put copy) m3).
Proof using All.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CG. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  pose proof (af_live_range RT AF Σ m3 p k ART3 INp') as (P0 & P1 & _).
  pose proof (af_live_disj RT AF Σ m3 (il_Aw L) 32768 p k l1 l2 ART3 LV INp) as DJ.

  pose proof (updw_wcG_full RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs GA3 HBs1 HB Hws1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & -> & Hc4'). clear Hc4.

  pose proof (src_suffixA m3 src put copy E 32768 SRC3 ltac:(lia)) as SRCW.
  assert (LSRC : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - 32768) 32768))) = 32768) by (rewrite len_sliceA; lia).
  eapply (cps_realizes bsegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA3) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L)) (wz (E - 32768)) (wz 32768) x13 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6
             F fc m3 (il_Aw L) (E - 32768) (map (Z_to_bv 8) (arr_slice src (put - 32768) 32768)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRCW.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub bsegs m3 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m3 p k ART3 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub bsegs m3 (il_Aw L) 32768); [exact (proj2 (af_acc_live RT AF Σ m3 (il_Aw L) 32768 ART3 INw))| lia| lia]|].
        left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + pose proof (proj2 GW3) as WR. rewrite av8_length in WR. exact WR.
    - lia.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU112. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & fc5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC in PRES5.
  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + 32768)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + 32768)) m3 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells bsegs m5 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree bsegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells bsegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree bsegs m3 m5 _ _ GA3). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (GW5 : u8arr bsegs m5 (il_Aw L) (av8 (arr_blit (is_window s1) 0 src (put - 32768) 32768) 32768)).
  { assert (EBL : map (Z_to_bv 8) (arr_slice src (put - 32768) 32768) = av8 (arr_blit (is_window s1) 0 src (put - 32768) 32768) 32768).
    { rewrite <- (av8_blit (is_window s1) src 0 (put - 32768) 32768 32768) by lia. change (Z.to_nat 0) with 0%nat.
      rewrite firstn_O, app_nil_l, Nat.add_0_l. rewrite skipn_all2 by (rewrite av8_length; lia). rewrite app_nil_r. reflexivity. }
    rewrite <- EBL. split; [exact BY5|]. rewrite len_sliceA. replace (Z.of_nat (Z.to_nat 32768)) with 32768 by lia.
    apply (wr_at_wmono' m3 m5); [| exact WM5]. pose proof (proj2 GW3) as WR. rewrite av8_length in WR. exact WR. }

  pose proof (updw_wdG_full RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L)) d1 d2 d3 d4 d5 d6 d7 s4 s9 s10 s11 v3 v4 v5 v6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E copy
                s1 b Σ F5 fc5 m5 MI5 ART5 LOW INs ST5 FR5 GA5 HBs1 Hws1) as W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.

  apply Hk. eapply ASTA_conseq; [exact Hc6|]. intros ms (m6 & RS6 & MU6 & WM6 & MI6 & ST6 & GA6).
  exists m6. split; [exact RS6|].
  assert (ART6 : ART RT Σ m6).
  { apply (ART_of_munch RT AF Σ m5 m6 _ lo ART5 LOW MU6 WM6). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART6| split; [exact MI6| split; [exact (wmono_trans bsegs m3 m5 m6 WM5 WM6)| exact ST6]]]. }
  split.
  { intros a Ha H1 H2 H3. rewrite (MU6 a) by (cbn [outside]; split; [lia| exact I]). apply (PRES5 a Ha). lia. }
  rewrite (Zg_updwin_pure.updw_full s1 src put copy Hws1) by lia.
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA6. ired_in GA6. rewrite ?Hws1 in GA6. rewrite (proj1 (req_set4 _ _ _ _ _)), (proj2 (req_set4 _ _ _ _ _)). rewrite (proj1 (req_set2 _ _ _)), (proj2 (req_set2 _ _ _)) in GA6. exact GA6.
  - unfold uw_set. ired. apply (u8arr_agree bsegs m5 m6 _ _ GW5). rewrite av8_length.
    apply (agree_iv_of_munch _ m5 m6 _ _ MU6); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma tailG_wrap : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m3 : mem),
  ART RT Σ m3 -> mem_inv bsegs m3 -> stk bsegs m3 lo (sp + -112) ->
  rw_cells bsegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m3 (il_As L) (isA_cells haII L s1) -> u8arr bsegs m3 (il_Aw L) (av8 (is_window s1) 32768) ->
  bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  copy < 32768 -> 32768 - is_wnext s1 < copy ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz 32768) x11 (wz 32768) x13 a4 a5 a6 a7
                                          (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom bsegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 sp lo L (updw_core s1 src put copy) m3).
Proof using All.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL CD. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  pose proof (af_live_range RT AF Σ m3 p k ART3 INp') as (P0 & P1 & _).
  pose proof (af_live_disj RT AF Σ m3 (il_Aw L) 32768 p k l1 l2 ART3 LV INp) as DJ.
  set (wn := is_wnext s1) in *. set (dist := 32768 - wn). set (n2 := copy - dist).
  assert (Hd : 0 < dist < copy) by lia. assert (Hn2 : 0 < n2 <= wn) by lia.
  pose proof (av8_length (is_window s1) 32768) as LWIN.

  pose proof (updw_wcG_part RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs ST3 FR3 GA3 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. fold dist in W. replace (Z.min dist copy) with dist in W by lia.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & (m4 & -> & MU4 & WM4 & MI4 & ST4 & FR4 & GA4) & Hc4'). clear Hc4.

  assert (ART4 : ART RT Σ m4).
  { apply (ART_of_munch RT AF Σ m3 m4 _ lo ART3 LOW MU4 WM4). apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  assert (GW4 : u8arr bsegs m4 (il_Aw L) (av8 (is_window s1) 32768)).
  { apply (u8arr_agree bsegs m3 m4 _ _ GW3). rewrite av8_length. apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (SRC4 : bytes_at bsegs m4 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
  { apply (bytes_at_agree bsegs m3 m4 _ _ SRC3). rewrite len_sliceA. apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }

  pose proof (src_prefixA m4 src put copy E dist SRC4 ltac:(lia)) as SRC1.
  assert (LSRC1 : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - copy) dist))) = dist) by (rewrite len_sliceA; lia).
  eapply (cps_realizes bsegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA2) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L + wn)) (wz (E - copy)) (wz dist) (wz wn) a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6
             F fc m4 (il_Aw L + wn) (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) dist)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC1.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC1.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub bsegs m4 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m4 p k ART4 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub bsegs m4 (il_Aw L) 32768); [exact (proj2 (af_acc_live RT AF Σ m4 (il_Aw L) 32768 ART4 INw))| lia| lia]|].
        left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + apply (wr_at_sub m4 (il_Aw L) 32768); [| lia| lia| lia].
        pose proof (proj2 GW4) as WR. rewrite av8_length in WR. exact WR.
    - lia.
    - exact ART4.
    - exact MI4.
    - unfold call_ok. rewrite EU112. split; [exact ST4|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & fc5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC1 in PRES5.
  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + dist)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m4 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + dist)) m4 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells bsegs m5 (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ FR4). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells bsegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ GA4). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (SRC5 : bytes_at bsegs m5 (E - n2) (map (Z_to_bv 8) (arr_slice src (put - n2) n2))).
  { apply (src_suffixA m5 src put copy E n2); [| lia]. apply (bytes_at_agree bsegs m4 m5 _ _ SRC4). rewrite len_sliceA.
    apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists p, k. split; [exact INp'| lia]. }
  assert (LSRC2 : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - n2) n2))) = n2) by (rewrite len_sliceA; lia).

  pose proof (updw_wdG_wrap1 RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L + wn)) d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 E copy s1 b Σ F5 fc5 m5
                MI5 ART5 LOW INs GA5 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. fold dist in W. fold n2 in W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.
  destruct (ASTA_unpack RT Σ _ _ cf6 Hc6) as (ms6 & -> & Hc6'). clear Hc6.

  eapply (cps_realizes bsegs _ _ T cf6).
  { apply (MCPY Σ PMc (wz UPDW_RA4) (wz (sp + -112)) gp (wz TP_A) v0 v1 v2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L)) (wz (E - n2)) (wz n2) d3 d4 d5 d6 d7
             (wz (il_As L + 88)) (wz n2) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) v3 v4 v5 v6
             F5 fc5 m5 (il_Aw L) (E - n2) (map (Z_to_bv 8) (arr_slice src (put - n2) n2)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC2.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC5.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub bsegs m5 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m5 p k ART5 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub bsegs m5 (il_Aw L) 32768); [exact (proj2 (af_acc_live RT AF Σ m5 (il_Aw L) 32768 ART5 INw))| lia| lia]|].
        left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + apply (wr_at_sub m5 (il_Aw L) 32768); [| lia| lia| lia].
        apply (wr_at_wmono' m4 m5); [| exact WM5]. pose proof (proj2 GW4) as WR. rewrite av8_length in WR. exact WR.
    - lia.
    - exact ART5.
    - exact MI5.
    - unfold call_ok. rewrite EU112. split; [exact ST5|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc6'. }
  clear Hc6'. intros cf7 Hc7. unfold icpt_post in Hc7.
  destruct (ASTA_unpack RT Σ _ _ cf7 Hc7) as (ms7 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & BY6) & Hc7'). clear Hc7.
  destruct RS6 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & F6 & fc6 & ->).
  rewrite EU112 in ST6, PRES6. rewrite LSRC2 in PRES6.
  assert (KEEP6 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + n2)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m5 m6).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + n2)) m5 m6 lo' hi');
      [intros a (Ha & Hb0); exact (PRES6 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR6 : rw_cells bsegs m6 (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree bsegs m5 m6 _ _ FR5). apply KEEP6; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA6 : rw_cells bsegs m6 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree bsegs m5 m6 _ _ GA5). apply KEEP6; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }

  assert (GW6 : u8arr bsegs m6 (il_Aw L) (av8 (arr_blit (arr_blit (is_window s1) wn src (put - copy) dist) 0 src (put - n2) n2) 32768)).
  { rewrite <- (Zg_updwin_pure.av8_blit2 (is_window s1) src wn (put - copy) dist (put - n2) n2 32768) by lia.
    destruct (u8arr_split3 bsegs m4 _ _ (Z.to_nat n2) (Z.to_nat (wn - n2)) GW4 ltac:(rewrite av8_length; lia)) as (W1 & WC & W3).
    replace (Z.of_nat (Z.to_nat n2)) with n2 in WC, W3 by lia. replace (Z.of_nat (Z.to_nat (wn - n2))) with (wn - n2) in W3 by lia.
    replace (Z.to_nat n2 + Z.to_nat (wn - n2))%nat with (Z.to_nat wn) in W3 by lia.
    replace (il_Aw L + n2 + (wn - n2)) with (il_Aw L + wn) in W3 by lia.
    rewrite (skipn_firstn_comm (Z.to_nat n2) (Z.to_nat wn)).
    replace (Z.to_nat wn - Z.to_nat n2)%nat with (Z.to_nat (wn - n2)) by lia.
    apply (u8arr_join3k bsegs m6 (il_Aw L) _ _ _ (Z.to_nat n2) (Z.to_nat (wn - n2))); [rewrite len_sliceA; reflexivity| | |].
    - split; [exact BY6|]. rewrite len_sliceA. replace (Z.of_nat (Z.to_nat n2)) with n2 by lia.
      apply (wr_at_wmono' m4 m6); [| exact (wmono_trans bsegs m4 m5 m6 WM5 WM6)]. pose proof (proj2 W1) as WR. rewrite length_firstn, av8_length in WR.
      replace (Z.of_nat (Init.Nat.min (Z.to_nat n2) (Z.to_nat 32768))) with n2 in WR by lia. exact WR.
    - replace (Z.of_nat (Z.to_nat n2)) with n2 by lia. apply (rw_cells_agree bsegs m4 m6 _ _ WC). cbn [cells_size csize Nat.add].
      replace (Z.of_nat (Z.to_nat (wn - n2) + 0)) with (wn - n2) by lia.
      apply (agree_iv_trans _ _ m4 m5 m6).
      + apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + apply KEEP6; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
    - replace (il_Aw L + Z.of_nat (Z.to_nat n2) + Z.of_nat (Z.to_nat (wn - n2))) with (il_Aw L + wn) by lia. split.
      + apply (bytes_at_agree bsegs m5 m6 _ _ BY5). rewrite len_sliceA. replace (Z.of_nat (Z.to_nat dist)) with dist by lia.
        apply KEEP6; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), 32768. split; [exact INw| lia].
      + rewrite len_sliceA. replace (Z.of_nat (Z.to_nat dist)) with dist by lia.
        apply (wr_at_wmono' m4 m6); [| exact (wmono_trans bsegs m4 m5 m6 WM5 WM6)]. pose proof (proj2 W3) as WR. rewrite length_skipn, av8_length in WR.
        replace (Z.of_nat (Z.to_nat 32768 - Z.to_nat wn)) with dist in WR by lia. exact WR. }

  pose proof (updw_wdG_wrap2 RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                u0 u1 u2 (wz (il_Aw L)) e1 e2 e3 e4 e5 e6 e7 (wz 1) u3 u4 u5 u6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra E n2 dist
                s1 b Σ F6 fc6 m6 MI6 ART6 LOW INs ST6 FR6 GA6 HBs1 Hws1 ltac:(lia)) as W.
  walk_cps W cf7 Hc7' Σ MST. intros cf8 Hc8. clear Hc7'.

  apply Hk. eapply ASTA_conseq; [exact Hc8|]. intros ms (m7 & RS7 & MU7 & WM7 & MI7 & ST7 & GA7).
  exists m7. split; [exact RS7|].
  assert (ART7 : ART RT Σ m7).
  { apply (ART_of_munch RT AF Σ m6 m7 _ lo ART6 LOW MU7 WM7). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART7| split; [exact MI7| split; [| exact ST7]]].
           apply (wmono_trans bsegs m3 m6 m7); [exact (wmono_trans bsegs m3 m5 m6 (wmono_trans bsegs m3 m4 m5 WM4 WM5) WM6)| exact WM7]. }
  split.
  { intros a Ha H1 H2 H3. rewrite (MU7 a) by (cbn [outside]; split; [lia| exact I]).
    rewrite (PRES6 a Ha) by lia. rewrite (PRES5 a Ha) by lia. apply MU4. cbn [outside]. split; [lia| exact I]. }
  rewrite (Zg_updwin_pure.updw_wrap s1 src put copy Hws1 Hwn1) by lia. fold wn. fold dist. fold n2.
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA7. ired_in GA7. rewrite ?Hws1 in GA7. exact GA7.
  - unfold uw_set. ired. apply (u8arr_agree bsegs m6 m7 _ _ GW6). rewrite av8_length.
    apply (agree_iv_of_munch _ m6 m7 _ _ MU7); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.
End TAILG.
End UPDWG2.

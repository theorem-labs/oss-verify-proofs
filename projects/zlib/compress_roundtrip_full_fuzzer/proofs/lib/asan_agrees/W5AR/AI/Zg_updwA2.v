(* TWIN at the round-trip allocator words, e3 V class (pc-inflate                        ): from                   md5                                 ; global table                    (5 hits); per-file table                                                                                           TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_updwA2.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_updwA2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_updwin_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_updwin.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_updwin_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState RefUpdWin1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_updwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_updwA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_updwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* [N4a] at every window bits 8..15 (plain N4's W5N/P/Z_updwin_pure.sA_idem proof) *)
Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac Lia.lia ::=
  idtac;
  lazymatch goal with
  | |- (_ \/ _) /\ _ => solve [ sp_cj ]
  | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
  | |- _ => first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | Zify.zify; xlia Lia.zchecker ]
  end.
Lemma sA_idem : forall s, 8 <= is_wbits s <= 15 -> sA (sA s) = sA s.
Proof.
  intros s Hb. unfold sA at 1. destruct (Z.eqb_spec (is_wsize (sA s)) 0) as [E|NE]; [|reflexivity].
  exfalso. unfold sA in E. destruct (Z.eqb_spec (is_wsize s) 0) as [E0|NE0]; [|contradiction].
  cbn in E. rewrite (shl32_1_pow (is_wbits s)) in E by lia. pose proof (pow_wb_range _ Hb). lia.
Qed.

Lemma updw_core_sA : forall s src e copy, 8 <= is_wbits s <= 15 -> updw_core s src e copy = updw_core (sA s) src e copy.   (* [N4a] *)
Proof. intros s src e copy Hwb. unfold updw_core. rewrite (sA_idem s Hwb). reflexivity. Qed.

Lemma updw_core_wlen : forall s src e copy, arr_len (is_window (updw_core s src e copy)) = arr_len (is_window s).
Proof.
  intros s src e copy. unfold updw_core, sA. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] =>
           lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end;
  destruct s; cbn -[arr_blit arr_len]; rewrite ?arr_len_blit; reflexivity.
Qed.

Lemma src_suffixA : forall (m : mem) src put copy E n,
  bytes_at asegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) -> 0 <= n <= copy ->
  bytes_at asegs m (E - n) (map (Z_to_bv 8) (arr_slice src (put - n) n)).
Proof.
  intros m src put copy E n SRC Hn.
  replace copy with ((copy - n) + n) in SRC at 3 by lia. rewrite Zg_updwin.arr_slice_app, map_app in SRC by lia.
  apply bytes_at_app in SRC. destruct SRC as [_ SRC].
  rewrite length_map in SRC. unfold arr_slice in SRC at 1. rewrite arr_slice_nat_length in SRC.
  replace (E - copy + Z.of_nat (Z.to_nat (copy - n))) with (E - n) in SRC by lia.
  replace (put - copy + (copy - n)) with (put - n) in SRC by lia. exact SRC.
Qed.

Lemma src_prefixA : forall (m : mem) src put copy E n,
  bytes_at asegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) -> 0 <= n <= copy ->
  bytes_at asegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) n)).
Proof.
  intros m src put copy E n SRC Hn.
  replace copy with (n + (copy - n)) in SRC at 3 by lia. rewrite Zg_updwin.arr_slice_app, map_app in SRC by lia.
  apply bytes_at_app in SRC. exact (proj1 SRC).
Qed.

Lemma len_sliceA : forall (src : arr) o n, length (map (Z_to_bv 8) (arr_slice src o n)) = Z.to_nat n.
Proof. intros. rewrite length_map. unfold arr_slice. apply arr_slice_nat_length. Qed.

Section UPDWG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contractV_gen RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Definition tailG_post (Σ : rts RT) PMc (cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : word) (fc : fcsr0) (sp lo : Z) (L : ilay) (sw : inflate_state) (m3 : mem)
    : config -> Prop :=
  ASTA RT Σ PMc (fun ms => exists m7, ret_stF cra (wz sp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m7 ms
     /\ rt_after RT Σ sp lo m3 m7
     /\ (forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) (bv_unsigned a) ->
           ~ (il_As L + 72 <= bv_unsigned a < il_As L + 88) -> ~ (il_Aw L <= bv_unsigned a < il_Aw L + iwsz sw) -> m7 a = m3 a)   (* [N4a] *)
     /\ rw_cells asegs m7 (il_As L) (isA_cells haII L sw)
     /\ u8arr asegs m7 (il_Aw L) (av8 (is_window sw) (iwsz sw))).   (* [N4a] *)

Section TAILG.
Variables (Σ : rts RT) (PMc : Model -> Prop) (sp lo : Z) (L : ilay) (s s1 : inflate_state) (c : icall) (src : arr) (put copy E : Z) (b : blk) (p k : Z) (l1 l2 : list (Z * Z)).
Variables (gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : word) (j : list byte).
Hypotheses (FDO : vmgrow_stable PMc) (MST : mat_stable PMc).
Hypotheses (LOR : lo + ZA_UPDW_STACK <= sp) (LOS : 0x7fff7f800000 <= lo) (SPT : sp + 16 <= 2^47) (SPA : sp mod 16 = 0).
Hypotheses (LAY : ilay_okA haII L s) (SLO : il_S L + 112 <= lo) (AsLO : il_As L + 7176 <= lo) (AwLO : il_Aw L + (iwsz s) <= lo).
Hypotheses (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) (INs : In (il_As L, 7176) (rt_live RT Σ)) (LV : rt_live RT Σ = l1 ++ (il_Aw L, (iwsz s)) :: l2).
Hypotheses (HB : is_window_blk s = Some b) (Hwb : 8 <= is_wbits s <= 15) (Hc : 0 <= copy < 2^32).
Hypotheses (ES1 : s1 = sA s) (Hws1 : is_wsize s1 = (iwsz s)) (Hwn1 : 0 <= is_wnext s1 < (iwsz s)) (Hwh1 : 0 <= is_whave s1 <= (iwsz s)) (LW1 : arr_len (is_window s1) = (iwsz s)).
Hypotheses (INp : In (p, k) (l1 ++ l2)) (APs : il_As L + 7176 <= p \/ p + k <= il_As L) (Hp1 : p <= E - copy) (Hp2 : E <= p + k).

Lemma HB1 : is_window_blk s1 = Some b.
Proof using ES1 HB. rewrite ES1. unfold sA. destruct (is_wsize s =? 0); ired; exact HB. Qed.
Lemma WIN1 : is_window s1 = is_window s.
Proof using ES1. rewrite ES1. unfold sA. destruct (is_wsize s =? 0); ired; reflexivity. Qed.

(* [N4a] the window size is kept by sA and updw_core: neither writes wbits *)
Lemma updw_core_wbitsA : forall s0 src0 e0 copy0, is_wbits (updw_core s0 src0 e0 copy0) = is_wbits s0.
Proof.
  intros s0 src0 e0 copy0. unfold updw_core, sA. cbv zeta.
  repeat match goal with |- context [if ?bb then _ else _] => destruct bb end; reflexivity.
Qed.
Lemma WSZ1 : forall src0 e0 copy0, iwsz (updw_core s1 src0 e0 copy0) = iwsz s.
Proof using ES1. intros src0 e0 copy0. unfold iwsz. rewrite updw_core_wbitsA, ES1. unfold sA. destruct (is_wsize s =? 0); reflexivity. Qed.

Local Ltac tail_prep :=
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW); specialize (RW ltac:(rewrite HB; discriminate)); destruct RW as (Aw0 & Aw16 & AwH);
  pose proof LAY as (_ & _ & AP & SHA & SHS & WAP); specialize (WAP ltac:(rewrite HB; discriminate)); destruct WAP as (_ & APw & APSw & SHw); unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS, APw, APSw, SHw;
  assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; right; left; reflexivity);
  assert (INp' : In (p, k) (rt_live RT Σ)) by (rewrite LV; apply in_app_or in INp; apply in_or_app; destruct INp as [H|H]; [left; exact H| right; right; exact H]);
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; unfold ZA_UPDW_STACK in LOR; lia);
  pose proof HB1 as HBs1; pose proof WIN1 as WINs1.

Lemma tailG_app : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m3 : mem),
  ART RT Σ m3 -> mem_inv asegs m3 -> stk asegs m3 lo (sp + -112) ->
  rw_cells asegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m3 (il_As L) (isA_cells haII L s1) -> u8arr asegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s)) ->
  bytes_at asegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  copy < (iwsz s) -> copy <= (iwsz s) - is_wnext s1 ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
                                          (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom asegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fc sp lo L (updw_core s1 src put copy) m3).
Proof using All - MALLOC.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL CD. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  pose proof (af_live_range RT AF Σ m3 p k ART3 INp') as (P0 & P1 & _).
  pose proof (af_live_disj RT AF Σ m3 (il_Aw L) (iwsz s) p k l1 l2 ART3 LV INp) as DJ.
  set (wn := is_wnext s1) in *. set (wh := is_whave s1) in *.

  pose proof (updw_wcG_part RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs GA3 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. replace (Z.min ((iwsz s) - wn) copy) with copy in W by lia.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & (x13' & ->) & Hc4'). clear Hc4.

  assert (LSRC : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - copy) copy))) = copy) by (rewrite len_sliceA; lia).
  eapply (cps_realizes asegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA2) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L + wn)) (wz (E - copy)) (wz copy) x13' a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz copy) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz ((iwsz s) - wn)) t3 t4 t5 t6
             F fc m3 (il_Aw L + wn) (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC3.
    -
      split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m3 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m3 p k ART3 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    -
      split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m3 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m3 (il_Aw L) (iwsz s) ART3 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply (wr_at_sub m3 (il_Aw L) (iwsz s)); [| lia| lia| lia].
        pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.   (* [N4a] *)
    - lia.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU112. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC in PRES5.

  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + copy)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + copy)) m3 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells asegs m5 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells asegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m3 m5 _ _ GA3). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (GW5 : u8arr asegs m5 (il_Aw L) (av8 (arr_blit (is_window s1) wn src (put - copy) copy) (iwsz s))).
  { apply (win_after_memcpy m3 m5 (il_Aw L) (is_window s1) src put copy wn (iwsz s) GW3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); [| | exact WM5| exact BY5].
    - apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
    - apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia]. }

  pose proof (updw_wdG_app RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L + wn)) d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E copy
                s1 b Σ F5 fc m5 MI5 ART5 LOW INs ST5 FR5 GA5 HBs1 Hws1 Hwn1 Hwh1 ltac:(lia)) as W.
  fold wn wh in W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.

  apply Hk. eapply ASTA_conseq; [exact Hc6|]. intros ms (m6 & RS6 & MU6 & WM6 & MI6 & ST6 & GA6).
  exists m6. rewrite ?WSZ1.   (* [N4a] *)
  split; [exact RS6|].
  assert (ART6 : ART RT Σ m6).
  { apply (ART_of_munch RT AF Σ m5 m6 _ lo ART5 LOW MU6 WM6). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART6| split; [exact MI6| split; [exact (wmono_trans asegs m3 m5 m6 WM5 WM6)| exact ST6]]]. }
  split.
  { intros a Ha H1 H2. rewrite (MU6 a) by (cbn [outside]; split; [lia| exact I]). apply (PRES5 a Ha). lia. }
  rewrite (Zg_updwin_pure.updw_app s1 src put copy (iwsz s) Hws1 ltac:(pose proof (iwsz_range s Hwb); lia) Hwn1 Hwh1) by lia.   (* [N4a] *) fold wn wh.
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA6. ired_in GA6. rewrite Hws1 in GA6. exact GA6.
  - unfold uw_set. ired. apply (u8arr_agree asegs m5 m6 _ _ GW5). rewrite av8_length, ?iwsz_nat.
    apply (agree_iv_of_munch _ m5 m6 _ _ MU6); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma tailG_full : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m3 : mem),
  ART RT Σ m3 -> mem_inv asegs m3 -> stk asegs m3 lo (sp + -112) ->
  rw_cells asegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m3 (il_As L) (isA_cells haII L s1) -> u8arr asegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s)) ->
  bytes_at asegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  (iwsz s) <= copy ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
                                          (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom asegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fc sp lo L (updw_core s1 src put copy) m3).
Proof using All - MALLOC.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CG. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  pose proof (af_live_range RT AF Σ m3 p k ART3 INp') as (P0 & P1 & _).
  pose proof (af_live_disj RT AF Σ m3 (il_Aw L) (iwsz s) p k l1 l2 ART3 LV INp) as DJ.

  pose proof (updw_wcG_full RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs GA3 HBs1 HB Hws1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & -> & Hc4'). clear Hc4.

  pose proof (src_suffixA m3 src put copy E (iwsz s) SRC3 ltac:(lia)) as SRCW.
  assert (LSRC : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - (iwsz s)) (iwsz s)))) = (iwsz s)) by (rewrite len_sliceA; lia).
  eapply (cps_realizes asegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA3) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L)) (wz (E - (iwsz s))) (wz (iwsz s)) x13 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6
             F fc m3 (il_Aw L) (E - (iwsz s)) (map (Z_to_bv 8) (arr_slice src (put - (iwsz s)) (iwsz s))) lo FDO MST eq_refl eq_refl); rewrite ?LSRC.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRCW.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m3 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m3 p k ART3 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m3 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m3 (il_Aw L) (iwsz s) ART3 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.
    - lia.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU112. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC in PRES5.
  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + (iwsz s))) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + (iwsz s))) m3 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells asegs m5 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells asegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m3 m5 _ _ GA3). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (GW5 : u8arr asegs m5 (il_Aw L) (av8 (arr_blit (is_window s1) 0 src (put - (iwsz s)) (iwsz s)) (iwsz s))).
  { assert (EBL : map (Z_to_bv 8) (arr_slice src (put - (iwsz s)) (iwsz s)) = av8 (arr_blit (is_window s1) 0 src (put - (iwsz s)) (iwsz s)) (iwsz s)).
    { rewrite <- (av8_blit (is_window s1) src 0 (put - (iwsz s)) (iwsz s) (iwsz s)) by lia. change (Z.to_nat 0) with 0%nat.
      rewrite firstn_O, app_nil_l, Nat.add_0_l. rewrite skipn_all2 by (rewrite av8_length; lia). rewrite app_nil_r. reflexivity. }
    rewrite <- EBL. split; [exact BY5|]. rewrite len_sliceA. replace (Z.of_nat (Z.to_nat (iwsz s))) with (iwsz s) by lia.
    apply (wr_at_wmono' m3 m5); [| exact WM5]. pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR. }

  pose proof (updw_wdG_full RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L)) d1 d2 d3 d4 d5 d6 d7 s4 s9 s10 s11 v3 v4 v5 v6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E copy
                s1 b Σ F5 fc m5 MI5 ART5 LOW INs ST5 FR5 GA5 HBs1 Hws1) as W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.

  apply Hk. eapply ASTA_conseq; [exact Hc6|]. intros ms (m6 & RS6 & MU6 & WM6 & MI6 & ST6 & GA6).
  exists m6. rewrite ?WSZ1.   (* [N4a] *)
  split; [exact RS6|].
  assert (ART6 : ART RT Σ m6).
  { apply (ART_of_munch RT AF Σ m5 m6 _ lo ART5 LOW MU6 WM6). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART6| split; [exact MI6| split; [exact (wmono_trans asegs m3 m5 m6 WM5 WM6)| exact ST6]]]. }
  split.
  { intros a Ha H1 H2. rewrite (MU6 a) by (cbn [outside]; split; [lia| exact I]). apply (PRES5 a Ha). lia. }
  rewrite (Zg_updwin_pure.updw_full s1 src put copy (iwsz s) Hws1 ltac:(pose proof (iwsz_range s Hwb); lia)) by lia.   (* [N4a] *)
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA6. ired_in GA6. rewrite ?Hws1 in GA6. exact GA6.
  - unfold uw_set. ired. apply (u8arr_agree asegs m5 m6 _ _ GW5). rewrite av8_length, ?iwsz_nat.
    apply (agree_iv_of_munch _ m5 m6 _ _ MU6); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma tailG_wrap : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m3 : mem),
  ART RT Σ m3 -> mem_inv asegs m3 -> stk asegs m3 lo (sp + -112) ->
  rw_cells asegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m3 (il_As L) (isA_cells haII L s1) -> u8arr asegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s)) ->
  bytes_at asegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  copy < (iwsz s) -> (iwsz s) - is_wnext s1 < copy ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
                                          (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom asegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fc sp lo L (updw_core s1 src put copy) m3).
Proof using All - MALLOC.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL CD. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  pose proof (af_live_range RT AF Σ m3 p k ART3 INp') as (P0 & P1 & _).
  pose proof (af_live_disj RT AF Σ m3 (il_Aw L) (iwsz s) p k l1 l2 ART3 LV INp) as DJ.
  set (wn := is_wnext s1) in *. set (dist := (iwsz s) - wn). set (n2 := copy - dist).
  assert (Hd : 0 < dist < copy) by lia. assert (Hn2 : 0 < n2 <= wn) by lia.
  pose proof (av8_length (is_window s1) (iwsz s)) as LWIN.

  pose proof (updw_wcG_part RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs GA3 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. fold dist in W. replace (Z.min dist copy) with dist in W by lia.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & (x13' & ->) & Hc4'). clear Hc4.

  pose proof (src_prefixA m3 src put copy E dist SRC3 ltac:(lia)) as SRC1.
  assert (LSRC1 : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - copy) dist))) = dist) by (rewrite len_sliceA; lia).
  eapply (cps_realizes asegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA2) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L + wn)) (wz (E - copy)) (wz dist) x13' a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6
             F fc m3 (il_Aw L + wn) (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) dist)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC1.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC1.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m3 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m3 p k ART3 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m3 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m3 (il_Aw L) (iwsz s) ART3 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply (wr_at_sub m3 (il_Aw L) (iwsz s)); [| lia| lia| lia].
        pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.   (* [N4a] *)
    - lia.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU112. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC1 in PRES5.
  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + dist)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + dist)) m3 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells asegs m5 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells asegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m3 m5 _ _ GA3). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (SRC5 : bytes_at asegs m5 (E - n2) (map (Z_to_bv 8) (arr_slice src (put - n2) n2))).
  { apply (src_suffixA m5 src put copy E n2); [| lia]. apply (bytes_at_agree asegs m3 m5 _ _ SRC3). rewrite len_sliceA.
    apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists p, k. split; [exact INp'| lia]. }
  assert (LSRC2 : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - n2) n2))) = n2) by (rewrite len_sliceA; lia).

  pose proof (updw_wdG_wrap1 RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L + wn)) d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 E copy s1 b Σ F5 fc m5
                MI5 ART5 LOW INs GA5 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. fold dist in W. fold n2 in W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.
  destruct (ASTA_unpack RT Σ _ _ cf6 Hc6) as (ms6 & -> & Hc6'). clear Hc6.

  eapply (cps_realizes asegs _ _ T cf6).
  { apply (MCPY Σ PMc (wz UPDW_RA4) (wz (sp + -112)) gp (wz TP_A) v0 v1 v2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L)) (wz (E - n2)) (wz n2) d3 d4 d5 d6 d7
             (wz n2) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) v3 v4 v5 v6
             F5 fc m5 (il_Aw L) (E - n2) (map (Z_to_bv 8) (arr_slice src (put - n2) n2)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC2.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC5.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m5 p k); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m5 p k ART5 INp')).
      + left. exists p, k. split; [exact INp'| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m5 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m5 (il_Aw L) (iwsz s) ART5 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply (wr_at_sub m5 (il_Aw L) (iwsz s)); [| lia| lia| lia].
        apply (wr_at_wmono' m3 m5); [| exact WM5]. pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.
    - lia.
    - exact ART5.
    - exact MI5.
    - unfold call_ok. rewrite EU112. split; [exact ST5|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc6'. }
  clear Hc6'. intros cf7 Hc7. unfold icpt_post in Hc7.
  destruct (ASTA_unpack RT Σ _ _ cf7 Hc7) as (ms7 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & BY6) & Hc7'). clear Hc7.
  destruct RS6 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & F6 & ->).
  rewrite EU112 in ST6, PRES6. rewrite LSRC2 in PRES6.
  assert (KEEP6 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + n2)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m5 m6).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + n2)) m5 m6 lo' hi');
      [intros a (Ha & Hb0); exact (PRES6 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR6 : rw_cells asegs m6 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m5 m6 _ _ FR5). apply KEEP6; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA6 : rw_cells asegs m6 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m5 m6 _ _ GA5). apply KEEP6; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }

  assert (GW6 : u8arr asegs m6 (il_Aw L) (av8 (arr_blit (arr_blit (is_window s1) wn src (put - copy) dist) 0 src (put - n2) n2) (iwsz s))).
  { rewrite <- (Zg_updwin_pure.av8_blit2 (is_window s1) src wn (put - copy) dist (put - n2) n2 (iwsz s)) by lia.
    destruct (u8arr_split3 asegs m3 _ _ (Z.to_nat n2) (Z.to_nat (wn - n2)) GW3 ltac:(rewrite av8_length; lia)) as (W1 & WC & W3).
    replace (Z.of_nat (Z.to_nat n2)) with n2 in WC, W3 by lia. replace (Z.of_nat (Z.to_nat (wn - n2))) with (wn - n2) in W3 by lia.
    replace (Z.to_nat n2 + Z.to_nat (wn - n2))%nat with (Z.to_nat wn) in W3 by lia.
    replace (il_Aw L + n2 + (wn - n2)) with (il_Aw L + wn) in W3 by lia.
    rewrite (skipn_firstn_comm (Z.to_nat n2) (Z.to_nat wn)).
    replace (Z.to_nat wn - Z.to_nat n2)%nat with (Z.to_nat (wn - n2)) by lia.
    apply (u8arr_join3k asegs m6 (il_Aw L) _ _ _ (Z.to_nat n2) (Z.to_nat (wn - n2))); [rewrite len_sliceA; reflexivity| | |].
    - split; [exact BY6|]. rewrite len_sliceA. replace (Z.of_nat (Z.to_nat n2)) with n2 by lia.
      apply (wr_at_wmono' m3 m6); [| exact (wmono_trans asegs m3 m5 m6 WM5 WM6)]. pose proof (proj2 W1) as WR. rewrite length_firstn, av8_length in WR.
      replace (Z.of_nat (Init.Nat.min (Z.to_nat n2) (Z.to_nat (iwsz s)))) with n2 in WR by lia. exact WR.
    - replace (Z.of_nat (Z.to_nat n2)) with n2 by lia. apply (rw_cells_agree asegs m3 m6 _ _ WC). cbn [cells_size csize Nat.add].
      replace (Z.of_nat (Z.to_nat (wn - n2) + 0)) with (wn - n2) by lia.
      apply (agree_iv_trans _ _ m3 m5 m6).
      + apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply KEEP6; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
    - replace (il_Aw L + Z.of_nat (Z.to_nat n2) + Z.of_nat (Z.to_nat (wn - n2))) with (il_Aw L + wn) by lia. split.
      + apply (bytes_at_agree asegs m5 m6 _ _ BY5). rewrite len_sliceA. replace (Z.of_nat (Z.to_nat dist)) with dist by lia.
        apply KEEP6; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + rewrite len_sliceA. replace (Z.of_nat (Z.to_nat dist)) with dist by lia.
        apply (wr_at_wmono' m3 m6); [| exact (wmono_trans asegs m3 m5 m6 WM5 WM6)]. pose proof (proj2 W3) as WR. rewrite length_skipn, av8_length in WR.
        replace (Z.of_nat (Z.to_nat (iwsz s) - Z.to_nat wn)) with dist in WR by lia. exact WR. }

  pose proof (updw_wdG_wrap2 RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                u0 u1 u2 (wz (il_Aw L)) e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E n2 dist
                s1 b Σ F6 fc m6 MI6 ART6 LOW INs ST6 FR6 GA6 HBs1 Hws1 ltac:(lia)) as W.
  walk_cps W cf7 Hc7' Σ MST. intros cf8 Hc8. clear Hc7'.

  apply Hk. eapply ASTA_conseq; [exact Hc8|]. intros ms (m7 & RS7 & MU7 & WM7 & MI7 & ST7 & GA7).
  exists m7. rewrite ?WSZ1.   (* [N4a] *)
  split; [exact RS7|].
  assert (ART7 : ART RT Σ m7).
  { apply (ART_of_munch RT AF Σ m6 m7 _ lo ART6 LOW MU7 WM7). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART7| split; [exact MI7| split; [| exact ST7]]].
           apply (wmono_trans asegs m3 m6 m7); [exact (wmono_trans asegs m3 m5 m6 WM5 WM6)| exact WM7]. }
  split.
  { intros a Ha H1 H2. rewrite (MU7 a) by (cbn [outside]; split; [lia| exact I]).
    rewrite (PRES6 a Ha) by lia. apply (PRES5 a Ha). lia. }
  rewrite (Zg_updwin_pure.updw_wrap s1 src put copy (iwsz s) Hws1 ltac:(pose proof (iwsz_range s Hwb); lia) Hwn1) by lia.   (* [N4a] *) fold wn. fold dist. fold n2.
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA7. ired_in GA7. rewrite ?Hws1 in GA7. exact GA7.
  - unfold uw_set. ired. apply (u8arr_agree asegs m6 m7 _ _ GW6). rewrite av8_length, ?iwsz_nat.
    apply (agree_iv_of_munch _ m6 m7 _ _ MU7); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.
End TAILG.
(** ** [        (A),           s2] the three tails with the source in a slot of a frame (updatewindow_cpsG's second
    source arm: inflate's 1-byte buffer at destLen 0 is a frame slot).  TAILG's text but for the source facts: its range
    and window apartness from af_frames_range, its class rng_class's frame arm, its bytes aclient (in_fframe), and its
    acc carried (not re-read from ART: no art_facts gives a frame's acc): at m3 a premise, at m5 through the first
    memcpy's rt_pres_ex (the frame's shadow is aclient, in_fframe_shadow, and lies apart from the window). *)
Section TAILGF.
Variables (Σ : rts RT) (PMc : Model -> Prop) (sp lo : Z) (L : ilay) (s s1 : inflate_state) (c : icall) (src : arr) (put copy E : Z) (b : blk) (f : Z) (kf : nat) (l1 l2 : list (Z * Z)).
Variables (gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : word) (j : list byte).
Hypotheses (FDO : vmgrow_stable PMc) (MST : mat_stable PMc).
Hypotheses (LOR : lo + ZA_UPDW_STACK <= sp) (LOS : 0x7fff7f800000 <= lo) (SPT : sp + 16 <= 2^47) (SPA : sp mod 16 = 0).
Hypotheses (LAY : ilay_okA haII L s) (SLO : il_S L + 112 <= lo) (AsLO : il_As L + 7176 <= lo) (AwLO : il_Aw L + (iwsz s) <= lo).
Hypotheses (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) (INs : In (il_As L, 7176) (rt_live RT Σ)) (LV : rt_live RT Σ = l1 ++ (il_Aw L, (iwsz s)) :: l2).
Hypotheses (HB : is_window_blk s = Some b) (Hwb : 8 <= is_wbits s <= 15) (Hc : 0 <= copy < 2^32).
Hypotheses (ES1 : s1 = sA s) (Hws1 : is_wsize s1 = (iwsz s)) (Hwn1 : 0 <= is_wnext s1 < (iwsz s)) (Hwh1 : 0 <= is_whave s1 <= (iwsz s)) (LW1 : arr_len (is_window s1) = (iwsz s)).
Hypotheses (INf : In (f, kf) (rt_frames RT Σ)) (Hf1 : f <= E - copy) (Hf2 : E <= f + fs_size kf - 8).

Lemma HB1F : is_window_blk s1 = Some b.
Proof using ES1 HB. rewrite ES1. unfold sA. destruct (is_wsize s =? 0); ired; exact HB. Qed.
Lemma WIN1F : is_window s1 = is_window s.
Proof using ES1. rewrite ES1. unfold sA. destruct (is_wsize s =? 0); ired; reflexivity. Qed.
Lemma WSZ1F : forall src0 e0 copy0, iwsz (updw_core s1 src0 e0 copy0) = iwsz s.
Proof using ES1. intros src0 e0 copy0. unfold iwsz. rewrite updw_core_wbitsA, ES1. unfold sA. destruct (is_wsize s =? 0); reflexivity. Qed.

(** the frame-slot source's facts at a memory with ART: its range (below the stack window), apart from the window
    chunk, its shadow apart from the window chunk *)
Local Ltac tail_prep :=
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW); specialize (RW ltac:(rewrite HB; discriminate)); destruct RW as (Aw0 & Aw16 & AwH);
  pose proof LAY as (_ & _ & AP & SHA & SHS & WAP); specialize (WAP ltac:(rewrite HB; discriminate)); destruct WAP as (_ & APw & APSw & SHw); unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS, APw, APSw, SHw;
  assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; right; left; reflexivity);
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; unfold ZA_UPDW_STACK in LOR; lia);
  pose proof HB1F as HBs1; pose proof WIN1F as WINs1; pose proof (fs_size_nonneg kf) as FSZ.
Local Ltac frame_src ART3 INw :=
  pose proof (af_frames_range RT AF Σ _ f kf ART3 INf) as (P0 & P1 & _ & FRL);
  pose proof (FRL (il_Aw L) (iwsz s) INw) as DJ;
  pose proof (proj1 (af_fshadow_apart RT AF Σ _ f kf ART3 INf) (il_Aw L) (iwsz s) INw) as DJS;
  pose proof (shad_mono f (E - copy) Hf1) as SHf1; pose proof (shad_mono E (f + fs_size kf) ltac:(lia)) as SHf2.

Lemma tailGF_app : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m3 : mem),
  ART RT Σ m3 -> mem_inv asegs m3 -> stk asegs m3 lo (sp + -112) ->
  rw_cells asegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m3 (il_As L) (isA_cells haII L s1) -> u8arr asegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s)) ->
  bytes_at asegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) -> acc asegs m3 (E - copy) copy ->
  copy < (iwsz s) -> copy <= (iwsz s) - is_wnext s1 ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
                                          (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom asegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fc sp lo L (updw_core s1 src put copy) m3).
Proof using All - MALLOC.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 ACC3 CL CD. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  frame_src ART3 INw.
  set (wn := is_wnext s1) in *. set (wh := is_whave s1) in *.

  pose proof (updw_wcG_part RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs GA3 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. replace (Z.min ((iwsz s) - wn) copy) with copy in W by lia.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & (x13' & ->) & Hc4'). clear Hc4.

  assert (LSRC : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - copy) copy))) = copy) by (rewrite len_sliceA; lia).
  eapply (cps_realizes asegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA2) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L + wn)) (wz (E - copy)) (wz copy) x13' a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz copy) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz ((iwsz s) - wn)) t3 t4 t5 t6
             F fc m3 (il_Aw L + wn) (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC3.
    -
      split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m3 (E - copy) copy); [exact ACC3| lia| lia].
      + right; left. exists f, kf. split; [exact INf| lia].
    -
      split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m3 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m3 (il_Aw L) (iwsz s) ART3 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply (wr_at_sub m3 (il_Aw L) (iwsz s)); [| lia| lia| lia].
        pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.   (* [N4a] *)
    - lia.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU112. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC in PRES5.

  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + copy)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + copy)) m3 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells asegs m5 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells asegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m3 m5 _ _ GA3). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (GW5 : u8arr asegs m5 (il_Aw L) (av8 (arr_blit (is_window s1) wn src (put - copy) copy) (iwsz s))).
  { apply (win_after_memcpy m3 m5 (il_Aw L) (is_window s1) src put copy wn (iwsz s) GW3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); [| | exact WM5| exact BY5].
    - apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
    - apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia]. }

  pose proof (updw_wdG_app RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L + wn)) d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E copy
                s1 b Σ F5 fc m5 MI5 ART5 LOW INs ST5 FR5 GA5 HBs1 Hws1 Hwn1 Hwh1 ltac:(lia)) as W.
  fold wn wh in W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.

  apply Hk. eapply ASTA_conseq; [exact Hc6|]. intros ms (m6 & RS6 & MU6 & WM6 & MI6 & ST6 & GA6).
  exists m6. rewrite ?WSZ1F.   (* [N4a] *)
  split; [exact RS6|].
  assert (ART6 : ART RT Σ m6).
  { apply (ART_of_munch RT AF Σ m5 m6 _ lo ART5 LOW MU6 WM6). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART6| split; [exact MI6| split; [exact (wmono_trans asegs m3 m5 m6 WM5 WM6)| exact ST6]]]. }
  split.
  { intros a Ha H1 H2. rewrite (MU6 a) by (cbn [outside]; split; [lia| exact I]). apply (PRES5 a Ha). lia. }
  rewrite (Zg_updwin_pure.updw_app s1 src put copy (iwsz s) Hws1 ltac:(pose proof (iwsz_range s Hwb); lia) Hwn1 Hwh1) by lia.   (* [N4a] *) fold wn wh.
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA6. ired_in GA6. rewrite Hws1 in GA6. exact GA6.
  - unfold uw_set. ired. apply (u8arr_agree asegs m5 m6 _ _ GW5). rewrite av8_length, ?iwsz_nat.
    apply (agree_iv_of_munch _ m5 m6 _ _ MU6); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma tailGF_full : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m3 : mem),
  ART RT Σ m3 -> mem_inv asegs m3 -> stk asegs m3 lo (sp + -112) ->
  rw_cells asegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m3 (il_As L) (isA_cells haII L s1) -> u8arr asegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s)) ->
  bytes_at asegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) -> acc asegs m3 (E - copy) copy ->
  (iwsz s) <= copy ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
                                          (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom asegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fc sp lo L (updw_core s1 src put copy) m3).
Proof using All - MALLOC.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 ACC3 CG. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  frame_src ART3 INw.

  pose proof (updw_wcG_full RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs GA3 HBs1 HB Hws1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & -> & Hc4'). clear Hc4.

  pose proof (src_suffixA m3 src put copy E (iwsz s) SRC3 ltac:(lia)) as SRCW.
  assert (LSRC : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - (iwsz s)) (iwsz s)))) = (iwsz s)) by (rewrite len_sliceA; lia).
  eapply (cps_realizes asegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA3) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L)) (wz (E - (iwsz s))) (wz (iwsz s)) x13 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6
             F fc m3 (il_Aw L) (E - (iwsz s)) (map (Z_to_bv 8) (arr_slice src (put - (iwsz s)) (iwsz s))) lo FDO MST eq_refl eq_refl); rewrite ?LSRC.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRCW.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m3 (E - copy) copy); [exact ACC3| lia| lia].
      + right; left. exists f, kf. split; [exact INf| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m3 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m3 (il_Aw L) (iwsz s) ART3 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.
    - lia.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU112. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC in PRES5.
  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + (iwsz s))) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + (iwsz s))) m3 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells asegs m5 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells asegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m3 m5 _ _ GA3). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (GW5 : u8arr asegs m5 (il_Aw L) (av8 (arr_blit (is_window s1) 0 src (put - (iwsz s)) (iwsz s)) (iwsz s))).
  { assert (EBL : map (Z_to_bv 8) (arr_slice src (put - (iwsz s)) (iwsz s)) = av8 (arr_blit (is_window s1) 0 src (put - (iwsz s)) (iwsz s)) (iwsz s)).
    { rewrite <- (av8_blit (is_window s1) src 0 (put - (iwsz s)) (iwsz s) (iwsz s)) by lia. change (Z.to_nat 0) with 0%nat.
      rewrite firstn_O, app_nil_l, Nat.add_0_l. rewrite skipn_all2 by (rewrite av8_length; lia). rewrite app_nil_r. reflexivity. }
    rewrite <- EBL. split; [exact BY5|]. rewrite len_sliceA. replace (Z.of_nat (Z.to_nat (iwsz s))) with (iwsz s) by lia.
    apply (wr_at_wmono' m3 m5); [| exact WM5]. pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR. }

  pose proof (updw_wdG_full RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L)) d1 d2 d3 d4 d5 d6 d7 s4 s9 s10 s11 v3 v4 v5 v6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E copy
                s1 b Σ F5 fc m5 MI5 ART5 LOW INs ST5 FR5 GA5 HBs1 Hws1) as W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.

  apply Hk. eapply ASTA_conseq; [exact Hc6|]. intros ms (m6 & RS6 & MU6 & WM6 & MI6 & ST6 & GA6).
  exists m6. rewrite ?WSZ1F.   (* [N4a] *)
  split; [exact RS6|].
  assert (ART6 : ART RT Σ m6).
  { apply (ART_of_munch RT AF Σ m5 m6 _ lo ART5 LOW MU6 WM6). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART6| split; [exact MI6| split; [exact (wmono_trans asegs m3 m5 m6 WM5 WM6)| exact ST6]]]. }
  split.
  { intros a Ha H1 H2. rewrite (MU6 a) by (cbn [outside]; split; [lia| exact I]). apply (PRES5 a Ha). lia. }
  rewrite (Zg_updwin_pure.updw_full s1 src put copy (iwsz s) Hws1 ltac:(pose proof (iwsz_range s Hwb); lia)) by lia.   (* [N4a] *)
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA6. ired_in GA6. rewrite ?Hws1 in GA6. exact GA6.
  - unfold uw_set. ired. apply (u8arr_agree asegs m5 m6 _ _ GW5). rewrite av8_length, ?iwsz_nat.
    apply (agree_iv_of_munch _ m5 m6 _ _ MU6); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma tailGF_wrap : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m3 : mem),
  ART RT Σ m3 -> mem_inv asegs m3 -> stk asegs m3 lo (sp + -112) ->
  rw_cells asegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m3 (il_As L) (isA_cells haII L s1) -> u8arr asegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s)) ->
  bytes_at asegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) -> acc asegs m3 (E - copy) copy ->
  copy < (iwsz s) -> (iwsz s) - is_wnext s1 < copy ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
                                          (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                                          (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_K) fc None m3 (seg_rom asegs))))
    (tailG_post Σ PMc cra gp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fc sp lo L (updw_core s1 src put copy) m3).
Proof using All - MALLOC.
  intros until m3. intros ART3 MI3 ST3 FR3 GA3 GW3 SRC3 ACC3 CL CD. intros T cf3 Hc3 Hk. unfold ZA_UPDW_STACK in LOR.
  tail_prep.
  frame_src ART3 INw.
  set (wn := is_wnext s1) in *. set (dist := (iwsz s) - wn). set (n2 := copy - dist).
  assert (Hd : 0 < dist < copy) by lia. assert (Hn2 : 0 < n2 <= wn) by lia.
  pose proof (av8_length (is_window s1) (iwsz s)) as LWIN.

  pose proof (updw_wcG_part RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 E copy s1 b Σ F fc m3
                MI3 ART3 LOW INs GA3 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. fold dist in W. replace (Z.min dist copy) with dist in W by lia.
  walk_cps W cf3 Hc3 Σ MST. intros cf4 Hc4. clear Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & (x13' & ->) & Hc4'). clear Hc4.

  pose proof (src_prefixA m3 src put copy E dist SRC3 ltac:(lia)) as SRC1.
  assert (LSRC1 : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - copy) dist))) = dist) by (rewrite len_sliceA; lia).
  eapply (cps_realizes asegs _ _ T cf4).
  { apply (MCPY Σ PMc (wz UPDW_RA2) (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L + wn)) (wz (E - copy)) (wz dist) x13' a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6
             F fc m3 (il_Aw L + wn) (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) dist)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC1.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC1.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m3 (E - copy) copy); [exact ACC3| lia| lia].
      + right; left. exists f, kf. split; [exact INf| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m3 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m3 (il_Aw L) (iwsz s) ART3 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply (wr_at_sub m3 (il_Aw L) (iwsz s)); [| lia| lia| lia].
        pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.   (* [N4a] *)
    - lia.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU112. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros cf5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & BY5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & ->).
  rewrite EU112 in ST5, PRES5. rewrite LSRC1 in PRES5.
  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + dist)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L + wn <= x < il_Aw L + wn + dist)) m3 m5 lo' hi');
      [intros a (Ha & Hb0); exact (PRES5 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells asegs m5 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA5 : rw_cells asegs m5 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m3 m5 _ _ GA3). apply KEEP5; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  assert (SRC5 : bytes_at asegs m5 (E - n2) (map (Z_to_bv 8) (arr_slice src (put - n2) n2))).
  { apply (src_suffixA m5 src put copy E n2); [| lia]. apply (bytes_at_agree asegs m3 m5 _ _ SRC3). rewrite len_sliceA.
    apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; right; left. exists f, kf. split; [exact INf| lia]. }
  (* the source's acc at m5: its shadow is aclient (in_fframe_shadow) and apart from the window, so the first memcpy
     kept it *)
  assert (ACC5 : acc asegs m5 (E - copy) copy).
  { intros i Hi. destruct (ACC3 i Hi) as (bb & BB & OK). exists bb. split; [| exact OK].
    pose proof (shad_mono f (E - copy + i) ltac:(lia)) as SH1.
    pose proof (shad_mono (E - copy + i) (f + fs_size kf - 8) ltac:(lia)) as SH2.
    assert (SH3 : shad (f + fs_size kf - 8) + 1 = shad (f + fs_size kf)).
    { unfold shad. replace (f + fs_size kf) with ((f + fs_size kf - 8) + 1 * 8) by lia. rewrite Z.div_add by lia. lia. }
    apply (bytes_at_agree asegs m3 m5 _ _ BB). assert (Q8 : (E - copy + i) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia).
    apply KEEP5; [| unfold shad, SHB; pose proof (Z.div_pos (E - copy + i) 8 ltac:(lia) ltac:(lia)); lia
                  | change (Z.of_nat (length [bb])) with 1; unfold shad, SHB; lia].
    intros x Hx. cbn [length] in Hx. split.
    - right; right; right; right. exists f, kf. split; [exact INf| lia].
    - lia. }
  assert (LSRC2 : Z.of_nat (length (map (Z_to_bv 8) (arr_slice src (put - n2) n2))) = n2) by (rewrite len_sliceA; lia).

  pose proof (updw_wdG_wrap1 RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                v0 v1 v2 (wz (il_Aw L + wn)) d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 E copy s1 b Σ F5 fc m5
                MI5 ART5 LOW INs GA5 HBs1 HB Hws1 Hwn1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold wn in W. fold dist in W. fold n2 in W.
  walk_cps W cf5 Hc5' Σ MST. intros cf6 Hc6. clear Hc5'.
  destruct (ASTA_unpack RT Σ _ _ cf6 Hc6) as (ms6 & -> & Hc6'). clear Hc6.

  eapply (cps_realizes asegs _ _ T cf6).
  { apply (MCPY Σ PMc (wz UPDW_RA4) (wz (sp + -112)) gp (wz TP_A) v0 v1 v2 (wz (il_As L + 72)) (wz E)
             (wz (il_Aw L)) (wz (E - n2)) (wz n2) d3 d4 d5 d6 d7
             (wz n2) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) v3 v4 v5 v6
             F5 fc m5 (il_Aw L) (E - n2) (map (Z_to_bv 8) (arr_slice src (put - n2) n2)) lo FDO MST eq_refl eq_refl); rewrite ?LSRC2.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact SRC5.
    - split; [| left; lia]. intros Hc0. split.
      + apply (acc_sub asegs m5 (E - copy) copy); [exact ACC5| lia| lia].
      + right; left. exists f, kf. split; [exact INf| lia].
    - split; [| split].
      + intros Hc0. split; [apply (acc_sub asegs m5 (il_Aw L) (iwsz s)); [exact (proj2 (af_acc_live RT AF Σ m5 (il_Aw L) (iwsz s) ART5 INw))| lia| lia]|].
        left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + intros i Hi. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply (wr_at_sub m5 (il_Aw L) (iwsz s)); [| lia| lia| lia].
        apply (wr_at_wmono' m3 m5); [| exact WM5]. pose proof (proj2 GW3) as WR. rewrite av8_length, ?iwsz_nat in WR. exact WR.
    - lia.
    - exact ART5.
    - exact MI5.
    - unfold call_ok. rewrite EU112. split; [exact ST5|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA LOR. Z.div_mod_to_equations. lia. }
  { exact Hc6'. }
  clear Hc6'. intros cf7 Hc7. unfold icpt_post in Hc7.
  destruct (ASTA_unpack RT Σ _ _ cf7 Hc7) as (ms7 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & BY6) & Hc7'). clear Hc7.
  destruct RS6 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & F6 & ->).
  rewrite EU112 in ST6, PRES6. rewrite LSRC2 in PRES6.
  assert (KEEP6 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + n2)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m5 m6).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_Aw L <= x < il_Aw L + n2)) m5 m6 lo' hi');
      [intros a (Ha & Hb0); exact (PRES6 a Ha Hb0)| exact H0| exact H1| exact HP]. }
  assert (FR6 : rw_cells asegs m6 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree asegs m5 m6 _ _ FR5). apply KEEP6; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold updw_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA6 : rw_cells asegs m6 (il_As L) (isA_cells haII L s1)).
  { apply (rw_cells_agree asegs m5 m6 _ _ GA5). apply KEEP6; [| lia| unfold isA_cells; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [| lia]. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }

  assert (GW6 : u8arr asegs m6 (il_Aw L) (av8 (arr_blit (arr_blit (is_window s1) wn src (put - copy) dist) 0 src (put - n2) n2) (iwsz s))).
  { rewrite <- (Zg_updwin_pure.av8_blit2 (is_window s1) src wn (put - copy) dist (put - n2) n2 (iwsz s)) by lia.
    destruct (u8arr_split3 asegs m3 _ _ (Z.to_nat n2) (Z.to_nat (wn - n2)) GW3 ltac:(rewrite av8_length; lia)) as (W1 & WC & W3).
    replace (Z.of_nat (Z.to_nat n2)) with n2 in WC, W3 by lia. replace (Z.of_nat (Z.to_nat (wn - n2))) with (wn - n2) in W3 by lia.
    replace (Z.to_nat n2 + Z.to_nat (wn - n2))%nat with (Z.to_nat wn) in W3 by lia.
    replace (il_Aw L + n2 + (wn - n2)) with (il_Aw L + wn) in W3 by lia.
    rewrite (skipn_firstn_comm (Z.to_nat n2) (Z.to_nat wn)).
    replace (Z.to_nat wn - Z.to_nat n2)%nat with (Z.to_nat (wn - n2)) by lia.
    apply (u8arr_join3k asegs m6 (il_Aw L) _ _ _ (Z.to_nat n2) (Z.to_nat (wn - n2))); [rewrite len_sliceA; reflexivity| | |].
    - split; [exact BY6|]. rewrite len_sliceA. replace (Z.of_nat (Z.to_nat n2)) with n2 by lia.
      apply (wr_at_wmono' m3 m6); [| exact (wmono_trans asegs m3 m5 m6 WM5 WM6)]. pose proof (proj2 W1) as WR. rewrite length_firstn, av8_length in WR.
      replace (Z.of_nat (Init.Nat.min (Z.to_nat n2) (Z.to_nat (iwsz s)))) with n2 in WR by lia. exact WR.
    - replace (Z.of_nat (Z.to_nat n2)) with n2 by lia. apply (rw_cells_agree asegs m3 m6 _ _ WC). cbn [cells_size csize Nat.add].
      replace (Z.of_nat (Z.to_nat (wn - n2) + 0)) with (wn - n2) by lia.
      apply (agree_iv_trans _ _ m3 m5 m6).
      + apply KEEP5; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + apply KEEP6; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
    - replace (il_Aw L + Z.of_nat (Z.to_nat n2) + Z.of_nat (Z.to_nat (wn - n2))) with (il_Aw L + wn) by lia. split.
      + apply (bytes_at_agree asegs m5 m6 _ _ BY5). rewrite len_sliceA. replace (Z.of_nat (Z.to_nat dist)) with dist by lia.
        apply KEEP6; [| lia| lia]. intros x Hx. split; [| lia]. right; right; left. exists (il_Aw L), (iwsz s). split; [exact INw| lia].
      + rewrite len_sliceA. replace (Z.of_nat (Z.to_nat dist)) with dist by lia.
        apply (wr_at_wmono' m3 m6); [| exact (wmono_trans asegs m3 m5 m6 WM5 WM6)]. pose proof (proj2 W3) as WR. rewrite length_skipn, av8_length in WR.
        replace (Z.of_nat (Z.to_nat (iwsz s) - Z.to_nat wn)) with dist in WR by lia. exact WR. }

  pose proof (updw_wdG_wrap2 RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                u0 u1 u2 (wz (il_Aw L)) e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra j E n2 dist
                s1 b Σ F6 fc m6 MI6 ART6 LOW INs ST6 FR6 GA6 HBs1 Hws1 ltac:(lia)) as W.
  walk_cps W cf7 Hc7' Σ MST. intros cf8 Hc8. clear Hc7'.

  apply Hk. eapply ASTA_conseq; [exact Hc8|]. intros ms (m7 & RS7 & MU7 & WM7 & MI7 & ST7 & GA7).
  exists m7. rewrite ?WSZ1F.   (* [N4a] *)
  split; [exact RS7|].
  assert (ART7 : ART RT Σ m7).
  { apply (ART_of_munch RT AF Σ m6 m7 _ lo ART6 LOW MU7 WM7). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  split. { split; [exact ART7| split; [exact MI7| split; [| exact ST7]]].
           apply (wmono_trans asegs m3 m6 m7); [exact (wmono_trans asegs m3 m5 m6 WM5 WM6)| exact WM7]. }
  split.
  { intros a Ha H1 H2. rewrite (MU7 a) by (cbn [outside]; split; [lia| exact I]).
    rewrite (PRES6 a Ha) by lia. apply (PRES5 a Ha). lia. }
  rewrite (Zg_updwin_pure.updw_wrap s1 src put copy (iwsz s) Hws1 ltac:(pose proof (iwsz_range s Hwb); lia) Hwn1) by lia.   (* [N4a] *) fold wn. fold dist. fold n2.
  split.
  - unfold isA_cells, uw_set. ired. unfold isA_cells in GA7. ired_in GA7. rewrite ?Hws1 in GA7. exact GA7.
  - unfold uw_set. ired. apply (u8arr_agree asegs m6 m7 _ _ GW6). rewrite av8_length, ?iwsz_nat.
    apply (agree_iv_of_munch _ m6 m7 _ _ MU7); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.
End TAILGF.
End UPDWG2.

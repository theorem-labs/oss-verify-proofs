(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         1.4 (B,           ;           s1):        's d18k B stage text (        ) with        's 1.4 inflate_state field map applied SIMULTANEOUSLY (                                +60/72/80 -> +72/88/96, 7160 -> 7176), plus 7160 -> 7176 at the `(il_As L), N` / `(il_As L) N` sites that tool does not match (                   ) *)
(* W5BR twin (       ,           ;           s1 (a)):                    MERGE3 from                     md5                                 , A_D                     md5                                 , A_R                     md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* At the test program's allocator. *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_updwA3.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_updwA3.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_updwA3.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_updwA3.v, source md5
  , moved md5                                  *)
(* reloc-p4cfb d19835ba4a6320d913372bd13631a453 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_updwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.AI.Z_updwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_updwA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_updwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_updwA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.AI.ZAr_rtzallocV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
(* [        (A)] acc over a munch (RT_trans.acc_transport), for the frame-slot source; Required, cited qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(*                           (c13 inflate family): P/Z_dview and W5P/P/Z_dview define av8 with the same text. The
   ZG_irep window facts hold P's copy; this file's and Zg_updwA2's statements hold W5P's. Converting one into the other
   by unification at n = (iwsz s) unfolds the whole window (b10 / b14 timeouts), so the copies meet by rewriting with
   this lemma, which is checked once at a variable n. *)
Lemma av8_PW : forall a n,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av8 a n =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av8 a n.
Proof. reflexivity. Qed.

Section UPDWG3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contractV_gen RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma updw_tailG : forall (Σ : rts RT) PMc (x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte) (gp : word) F (fc : fcsr0) (m : mem)
    (sp lo : Z) (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E : Z) (b : blk) (p k : Z) (l1 l2 : list (Z * Z)),
  vmgrow_stable PMc -> mat_stable PMc ->
  lo + ZA_UPDW_STACK <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= 2^47 -> sp mod 16 = 0 ->
  ilay_okA haII L s -> il_S L + 112 <= lo -> il_As L + 7176 <= lo -> il_Aw L + (iwsz s) <= lo ->
  ART RT Σ m -> mem_inv bsegs m -> rt_sp0 RT Σ - STACK_WIN <= lo -> stk bsegs m lo (sp + -112) ->
  In (il_As L, 7176) (rt_live RT Σ) -> rt_live RT Σ = l1 ++ (il_Aw L, (iwsz s)) :: l2 ->
  (exists f kf, In (f, kf) (rt_frames RT Σ) /\ f <= il_S L /\ il_S L + 112 <= f + fs_size kf - 8) ->
  rw_cells bsegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  IREP haII bsegs m L s c -> zsh bsegs m (il_S L) 14 -> is_window_blk s = Some b ->
  8 <= is_wbits s <= 15 -> 0 <= copy < 2^32 -> (is_wsize s <> 0 -> is_wsize s = (iwsz s)) -> 0 <= uw_wnext0 s < (iwsz s) -> 0 <= uw_whave0 s <= (iwsz s) ->
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  In (p, k) (l1 ++ l2) -> (il_As L + 7176 <= p \/ p + k <= il_As L) -> p <= E - copy -> E <= p + k ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 x8 (wz E) x10 x11 x12 x13 a4 a5 a6 a7
                                          (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_J) fc None m (seg_rom bsegs))))
    (fun cf => ASTA RT Σ PMc (fun ms => exists m', ret_stF cra (wz sp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m' ms
            /\ rt_after RT Σ sp lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp (updw_W L (il_Aw L) (iwsz s)) m m'   (* [N4a] *)
            /\ IREP haII bsegs m' L (updw_core s src put copy) c /\ zsh bsegs m' (il_S L) 14) cf).
Proof.
  intros until l2. intros FDO MST LOR LOS SPT SPA LAY SLO AsLO AwLO ART0 MI0 LOW ST0 INs LV FRM FR0 IR ZS0 HB Hwb Hc Hws Hwn Hwh SRC INp APs Hp1 Hp2.
  intros T cf Hcf Hk. pose proof LOR as LOR0. unfold ZA_UPDW_STACK, al_updw_stack, harness_allocator in LOR.
  pose proof IR as ((p1 & p2 & dt & p3 & resv & CELLS0) & ISTm). pose proof ISTm as [GA0 GT0 Gl0 Gw0 Gc0 GW0 ARR LAY'].
  assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; right; left; reflexivity).
  assert (INp' : In (p, k) (rt_live RT Σ)) by (rewrite LV; apply in_app_or in INp; apply in_or_app; destruct INp as [H|H]; [left; exact H| right; right; exact H]).
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW). specialize (RW ltac:(rewrite HB; discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
  pose proof LAY as (_ & _ & AP & SHA & SHS & WAP). specialize (WAP ltac:(rewrite HB; discriminate)). destruct WAP as (_
    & APw & APSw & SHw). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS,
    APw, APSw, SHw.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_live_range RT AF Σ m p k ART0 INp') as (P0 & P1 & _).
  assert (LW : arr_len (is_window s) = (iwsz s)) by (destruct ARR as (_ & _ & _ & AL); apply AL; rewrite HB; discriminate).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).

  set (wn := uw_wnext0 s) in *. set (wh := uw_whave0 s) in *.
  set (s1 := iset_whave (iset_wnext (iset_wsize s (iwsz s)) wn) wh).
  assert (ES1 : s1 = sA s) by (symmetry; apply sA_explicit; [exact Hwb| exact Hws]).
  assert (Hws1 : is_wsize s1 = (iwsz s)) by (subst s1; ired; reflexivity).
  assert (Hwn1 : 0 <= is_wnext s1 < (iwsz s)) by (subst s1; ired; exact Hwn).
  assert (Hwh1 : 0 <= is_whave s1 <= (iwsz s)) by (subst s1; ired; exact Hwh).
  assert (LW1 : arr_len (is_window s1) = (iwsz s)) by (subst s1; ired; exact LW).
  assert (HB1' : is_window_blk s1 = Some b) by (subst s1; ired; exact HB).

  pose proof (updw_wjG (ALLOC := harness_allocator) RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY
    SLO AsLO Hwb
                x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                MI0 ART0 LOW INs GA0 HB Hws) as W.
  rewrite <- ES1 in W.
  walk_cps W cf Hcf Σ MST. intros cf3 Hc3. clear Hcf.
  destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms3 & (m3 & x11' & -> & MU3 & WM3 & MI3 & GA3) & Hc3'). clear Hc3.
  assert (ART3 : ART RT Σ m3).
  { apply (ART_of_munch RT AF Σ m m3 _ lo ART0 LOW MU3 WM3). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  pose proof (stk_wmono' m m3 _ _ ST0 WM3) as ST3.
  assert (FR3 : rw_cells bsegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_transport bsegs _ m m3 _ _ FR0 MU3 WM3). unfold updw_saved. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
  assert (GW3 : u8arr bsegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s))).
  { subst s1. ired. rewrite <- av8_PW. unfold iwin in GW0. rewrite HB in GW0. apply (u8arr_agree bsegs m m3 _ _ GW0).
    rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av8_length,
    ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av8_length.
    apply (agree_iv_of_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (SRC3 : bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
  { apply (bytes_at_agree bsegs m m3 _ _ SRC). rewrite len_sliceA.
    apply (agree_iv_of_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }

  eapply (cps_realizes bsegs _ _ T cf3); [| exact Hc3'|].
  { destruct (Z_lt_le_dec copy (iwsz s)) as [CL|CG].
    - destruct (Z_le_gt_dec copy ((iwsz s) - is_wnext s1)) as [CD|CD].
      + apply (tailG_app RT AF MCPY Σ PMc sp lo L s s1 c src put copy E b p k l1 l2 gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
                 HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INp APs Hp1 Hp2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
                 ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL CD).
      + apply (tailG_wrap (ALLOC := harness_allocator) RT AF MCPY Σ PMc sp lo L s s1 c src put copy E b p k l1 l2 gp cra
        c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
                 HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INp APs Hp1 Hp2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
                 ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL ltac:(lia)).
    - apply (tailG_full RT AF MCPY Σ PMc sp lo L s s1 c src put copy E b p k l1 l2 gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
               HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INp APs Hp1 Hp2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
               ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CG). }
  intros cf7 Hc7. apply Hk. unfold tailG_post in Hc7. eapply ASTA_conseq; [exact Hc7|].
  intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PW & GA7 & GW7).
  assert (EWZ7 : iwsz (updw_core s1 src put copy) = iwsz s)   (* [N4a] neither sA nor updw_core writes wbits *)
    by (unfold iwsz; rewrite updw_core_wbitsA, ES1; unfold sA; destruct (is_wsize s =? 0); reflexivity).
  rewrite ?EWZ7 in PW, GW7.
  exists m7. split; [exact RS7|].
  split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans bsegs m m3 m7 WM3 WM7)| exact ST7]]]. }
  split.
  {
    intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2 & _).
    pose proof (aclient_low RT AF Σ m sp lo (bv_unsigned a) ART0 LOW Ha) as AL.
    rewrite (PW a); [| destruct Ha as [H|H]; [left; lia| right; exact H]| lia| lia| lia].
    apply MU3. cbn [outside]. split; [lia| exact I]. }

  rewrite (updw_core_sA s src put copy Hwb). rewrite <- ES1.
  pose proof (updw_core_shape s1 src put copy) as SHP. cbv zeta in SHP.
  set (sw := updw_core s1 src put copy) in *.
  assert (LWs : arr_len (is_window sw) = (iwsz s)) by (subst sw; rewrite updw_core_wlen; exact LW1).
  assert (AG37 : forall lo' hi', il_As L + 88 <= lo' \/ hi' <= il_As L + 72 -> il_Aw L + (iwsz s) <= lo' \/ hi' <= il_Aw L -> 0 <= lo' -> hi' <= 2^64 -> hi' <= lo ->
                 (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x) -> agree_iv lo' hi' m m7).
  { intros lo' hi' D1 D2 H0 H1 HLO HC. apply (agree_iv_trans lo' hi' m m3 m7).
    - apply (agree_iv_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
    - apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_As L + 72 <= x < il_As L + 88) /\ ~ (il_Aw L <= x < il_Aw L + (iwsz s)) /\ ~ (sp - 112 <= x < sp + -104)) m3 m7 lo' hi');
        [intros a (Ha & Hb0 & Hc0 & Hd0); exact (PW a Ha Hb0 Hc0 Hd0)| exact H0| exact H1|].
      intros x Hx. split; [apply HC; exact Hx|]. clear - D1 D2 Hx HLO LOR. lia. }
  destruct FRM as (f & kf & INf & Hf1 & Hf2).
  pose proof (af_frames_range RT AF Σ m f kf ART0 INf) as (Ff0 & Ff1 & _). pose proof (fs_size_nonneg kf) as FSZ.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (SH14 : shad (il_S L) + 14 <= shad (f + fs_size kf)) by (rewrite <- (shad_add8 (il_S L) 14 S8); apply shad_mono; lia).
  pose proof (shad_mono f (il_S L) Hf1) as SHf.
  rewrite SHP. rewrite SHP in GA7, GW7. unfold uw_set in GA7, GW7 |- *. ired_in GA7. ired_in GW7.
  split.
  { split.
    -
      exists p1, p2, dt, p3, resv. apply (rw_cells_agree bsegs m m7 _ _ CELLS0). unfold izs_call_cells, izs_priv_cells. cbn [cells_size csize Nat.add app length].
      apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; right; left. exists f, kf. split; [exact INf| lia].
    - constructor.
      + unfold isA. exact GA7.
      + destruct GT0 as (pad & GT). exists pad. unfold isT_cells in *. subst s1. ired. apply (rw_cells_agree bsegs m m7 _ _ GT). cbn [cells_size csize Nat.add].
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold ilens in *. subst s1. ired. apply (u16arr_agree bsegs m m7 _ _ Gl0). rewrite
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold iwork in *. subst s1. ired. apply (u16arr_agree bsegs m m7 _ _ Gw0). rewrite
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold icodes in *. subst s1. ired. apply (u32arr_agree bsegs m m7 _ _ Gc0). rewrite
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_length,
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold iwin. ired. rewrite HB1'. rewrite ?av8_PW. exact GW7.
      + unfold iarrs in *. ired. subst s1. ired. destruct ARR as (R1 & R2 & R3 & _). split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
        intros _. ired_in LWs. exact LWs.
      + apply (ilay_okA_wb haII L s); [subst s1; ired; reflexivity| subst s1; ired; reflexivity| exact LAY]. }   (* [N4a] wbits kept *)
  apply (zsh_agree bsegs m m7 (il_S L) 14 ZS0). change (Z.of_nat 14) with 14. apply AG37; [lia| lia| lia| lia| lia|].
  intros x Hx. right; right; right; right. exists f, kf. split; [exact INf| lia].
Qed.
(** [        (A),           s2] updw_tailG with the source in a slot of a frame (g, kg): its acc is a premise at m
    and is carried over the window-cursor walk's munch (the state cells; the frame's shadow lies apart from the state
    chunk by af_fshadow_apart), then the frame-source tails of Zg_updwA2 *)
Lemma updw_tailGF : forall (Σ : rts RT) PMc (x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte) (gp : word) F (fc : fcsr0) (m : mem)
    (sp lo : Z) (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E : Z) (b : blk) (g : Z) (kg : nat) (l1 l2 : list (Z * Z)),
  vmgrow_stable PMc -> mat_stable PMc ->
  lo + ZA_UPDW_STACK <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= 2^47 -> sp mod 16 = 0 ->
  ilay_okA haII L s -> il_S L + 112 <= lo -> il_As L + 7176 <= lo -> il_Aw L + (iwsz s) <= lo ->
  ART RT Σ m -> mem_inv bsegs m -> rt_sp0 RT Σ - STACK_WIN <= lo -> stk bsegs m lo (sp + -112) ->
  In (il_As L, 7176) (rt_live RT Σ) -> rt_live RT Σ = l1 ++ (il_Aw L, (iwsz s)) :: l2 ->
  (exists f kf, In (f, kf) (rt_frames RT Σ) /\ f <= il_S L /\ il_S L + 112 <= f + fs_size kf - 8) ->
  rw_cells bsegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  IREP haII bsegs m L s c -> zsh bsegs m (il_S L) 14 -> is_window_blk s = Some b ->
  8 <= is_wbits s <= 15 -> 0 <= copy < 2^32 -> (is_wsize s <> 0 -> is_wsize s = (iwsz s)) -> 0 <= uw_wnext0 s < (iwsz s) -> 0 <= uw_whave0 s <= (iwsz s) ->
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  In (g, kg) (rt_frames RT Σ) -> g <= E - copy -> E <= g + fs_size kg - 8 -> acc bsegs m (E - copy) copy ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 x8 (wz E) x10 x11 x12 x13 a4 a5 a6 a7
                                          (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_J) fc None m (seg_rom bsegs))))
    (fun cf => ASTA RT Σ PMc (fun ms => exists m', ret_stF cra (wz sp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m' ms
            /\ rt_after RT Σ sp lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp (updw_W L (il_Aw L) (iwsz s)) m m'   (* [N4a] *)
            /\ IREP haII bsegs m' L (updw_core s src put copy) c /\ zsh bsegs m' (il_S L) 14) cf).
Proof.
  intros until l2. intros FDO MST LOR LOS SPT SPA LAY SLO AsLO AwLO ART0 MI0 LOW ST0 INs LV FRM FR0 IR ZS0 HB Hwb Hc Hws Hwn Hwh SRC INg Hg1 Hg2 ACC0.
  intros T cf Hcf Hk. pose proof LOR as LOR0. unfold ZA_UPDW_STACK, al_updw_stack, harness_allocator in LOR.
  pose proof IR as ((p1 & p2 & dt & p3 & resv & CELLS0) & ISTm). pose proof ISTm as [GA0 GT0 Gl0 Gw0 Gc0 GW0 ARR LAY'].
  assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; right; left; reflexivity).
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW). specialize (RW ltac:(rewrite HB; discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
  pose proof LAY as (_ & _ & AP & SHA & SHS & WAP). specialize (WAP ltac:(rewrite HB; discriminate)). destruct WAP as (_
    & APw & APSw & SHw). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS,
    APw, APSw, SHw.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_frames_range RT AF Σ m g kg ART0 INg) as (P0 & P1 & _ & FRLg). pose proof (fs_size_nonneg kg) as FSZg.
  pose proof (FRLg (il_As L) 7176 INs) as APs.
  pose proof (proj1 (af_fshadow_apart RT AF Σ m g kg ART0 INg) (il_As L) 7176 INs) as APSs.
  pose proof (shad_mono g (E - copy) Hg1) as SHg1.
  assert (SHg2 : shad (E - copy + copy - 1) + 1 <= shad (g + fs_size kg)).
  { unfold shad. replace (g + fs_size kg) with ((g + fs_size kg - 8) + 1 * 8) by lia. rewrite Z.div_add by lia.
    pose proof (Z.div_le_mono (E - copy + copy - 1) (g + fs_size kg - 8) 8 ltac:(lia) ltac:(lia)). lia. }
  assert (LW : arr_len (is_window s) = (iwsz s)) by (destruct ARR as (_ & _ & _ & AL); apply AL; rewrite HB; discriminate).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).

  set (wn := uw_wnext0 s) in *. set (wh := uw_whave0 s) in *.
  set (s1 := iset_whave (iset_wnext (iset_wsize s (iwsz s)) wn) wh).
  assert (ES1 : s1 = sA s) by (symmetry; apply sA_explicit; [exact Hwb| exact Hws]).
  assert (Hws1 : is_wsize s1 = (iwsz s)) by (subst s1; ired; reflexivity).
  assert (Hwn1 : 0 <= is_wnext s1 < (iwsz s)) by (subst s1; ired; exact Hwn).
  assert (Hwh1 : 0 <= is_whave s1 <= (iwsz s)) by (subst s1; ired; exact Hwh).
  assert (LW1 : arr_len (is_window s1) = (iwsz s)) by (subst s1; ired; exact LW).
  assert (HB1' : is_window_blk s1 = Some b) by (subst s1; ired; exact HB).

  pose proof (updw_wjG (ALLOC := harness_allocator) RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY
    SLO AsLO Hwb
                x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                MI0 ART0 LOW INs GA0 HB Hws) as W.
  rewrite <- ES1 in W.
  walk_cps W cf Hcf Σ MST. intros cf3 Hc3. clear Hcf.
  destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms3 & (m3 & x11' & -> & MU3 & WM3 & MI3 & GA3) & Hc3'). clear Hc3.
  assert (ART3 : ART RT Σ m3).
  { apply (ART_of_munch RT AF Σ m m3 _ lo ART0 LOW MU3 WM3). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  pose proof (stk_wmono' m m3 _ _ ST0 WM3) as ST3.
  assert (FR3 : rw_cells bsegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_transport bsegs _ m m3 _ _ FR0 MU3 WM3). unfold updw_saved. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
  assert (GW3 : u8arr bsegs m3 (il_Aw L) (av8 (is_window s1) (iwsz s))).
  { subst s1. ired. rewrite <- av8_PW. unfold iwin in GW0. rewrite HB in GW0. apply (u8arr_agree bsegs m m3 _ _ GW0).
    rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av8_length,
    ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av8_length.
    apply (agree_iv_of_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (SRC3 : bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
  { apply (bytes_at_agree bsegs m m3 _ _ SRC). rewrite len_sliceA.
    apply (agree_iv_of_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
  (* the frame source's acc over the cursor walk's munch (the state cells; the frame's shadow is apart from them) *)
  assert (ACC3 : acc bsegs m3 (E - copy) copy).
  { destruct (Z_le_gt_dec copy 0) as [C0| C0]; [intros i Hi; lia|].
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_trans.acc_transport _ m m3 (E -
      copy) copy ACC0 MU3 ltac:(lia)). cbn [disjoint_from].
    pose proof (shad_mono (E - copy) (E - copy + copy - 1) ltac:(lia)) as SHm. split; [lia| exact I]. }

  eapply (cps_realizes bsegs _ _ T cf3); [| exact Hc3'|].
  { destruct (Z_lt_le_dec copy (iwsz s)) as [CL|CG].
    - destruct (Z_le_gt_dec copy ((iwsz s) - is_wnext s1)) as [CD|CD].
      + apply (tailGF_app RT AF MCPY Σ PMc sp lo L s s1 c src put copy E b g kg l1 l2 gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
                 HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INg Hg1 Hg2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
                 ART3 MI3 ST3 FR3 GA3 GW3 SRC3 ACC3 CL CD).
      + apply (tailGF_wrap (ALLOC := harness_allocator) RT AF MCPY Σ PMc sp lo L s s1 c src put copy E b g kg l1 l2 gp
        cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
                 HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INg Hg1 Hg2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
                 ART3 MI3 ST3 FR3 GA3 GW3 SRC3 ACC3 CL ltac:(lia)).
    - apply (tailGF_full RT AF MCPY Σ PMc sp lo L s s1 c src put copy E b g kg l1 l2 gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
               HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INg Hg1 Hg2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
               ART3 MI3 ST3 FR3 GA3 GW3 SRC3 ACC3 CG). }
  intros cf7 Hc7. apply Hk. unfold tailG_post in Hc7. eapply ASTA_conseq; [exact Hc7|].
  intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PW & GA7 & GW7).
  assert (EWZ7 : iwsz (updw_core s1 src put copy) = iwsz s)   (* [N4a] neither sA nor updw_core writes wbits *)
    by (unfold iwsz; rewrite updw_core_wbitsA, ES1; unfold sA; destruct (is_wsize s =? 0); reflexivity).
  rewrite ?EWZ7 in PW, GW7.
  exists m7. split; [exact RS7|].
  split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans bsegs m m3 m7 WM3 WM7)| exact ST7]]]. }
  split.
  {
    intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2 & _).
    pose proof (aclient_low RT AF Σ m sp lo (bv_unsigned a) ART0 LOW Ha) as AL.
    rewrite (PW a); [| destruct Ha as [H|H]; [left; lia| right; exact H]| lia| lia| lia].
    apply MU3. cbn [outside]. split; [lia| exact I]. }

  rewrite (updw_core_sA s src put copy Hwb). rewrite <- ES1.
  pose proof (updw_core_shape s1 src put copy) as SHP. cbv zeta in SHP.
  set (sw := updw_core s1 src put copy) in *.
  assert (LWs : arr_len (is_window sw) = (iwsz s)) by (subst sw; rewrite updw_core_wlen; exact LW1).
  assert (AG37 : forall lo' hi', il_As L + 88 <= lo' \/ hi' <= il_As L + 72 -> il_Aw L + (iwsz s) <= lo' \/ hi' <= il_Aw L -> 0 <= lo' -> hi' <= 2^64 -> hi' <= lo ->
                 (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x) -> agree_iv lo' hi' m m7).
  { intros lo' hi' D1 D2 H0 H1 HLO HC. apply (agree_iv_trans lo' hi' m m3 m7).
    - apply (agree_iv_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
    - apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_As L + 72 <= x < il_As L + 88) /\ ~ (il_Aw L <= x < il_Aw L + (iwsz s)) /\ ~ (sp - 112 <= x < sp + -104)) m3 m7 lo' hi');
        [intros a (Ha & Hb0 & Hc0 & Hd0); exact (PW a Ha Hb0 Hc0 Hd0)| exact H0| exact H1|].
      intros x Hx. split; [apply HC; exact Hx|]. clear - D1 D2 Hx HLO LOR. lia. }
  destruct FRM as (f & kf & INf & Hf1 & Hf2).
  pose proof (af_frames_range RT AF Σ m f kf ART0 INf) as (Ff0 & Ff1 & _). pose proof (fs_size_nonneg kf) as FSZ.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (SH14 : shad (il_S L) + 14 <= shad (f + fs_size kf)) by (rewrite <- (shad_add8 (il_S L) 14 S8); apply shad_mono; lia).
  pose proof (shad_mono f (il_S L) Hf1) as SHf.
  rewrite SHP. rewrite SHP in GA7, GW7. unfold uw_set in GA7, GW7 |- *. ired_in GA7. ired_in GW7.
  split.
  { split.
    -
      exists p1, p2, dt, p3, resv. apply (rw_cells_agree bsegs m m7 _ _ CELLS0). unfold izs_call_cells, izs_priv_cells. cbn [cells_size csize Nat.add app length].
      apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; right; left. exists f, kf. split; [exact INf| lia].
    - constructor.
      + unfold isA. exact GA7.
      + destruct GT0 as (pad & GT). exists pad. unfold isT_cells in *. subst s1. ired. apply (rw_cells_agree bsegs m m7 _ _ GT). cbn [cells_size csize Nat.add].
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold ilens in *. subst s1. ired. apply (u16arr_agree bsegs m m7 _ _ Gl0). rewrite
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold iwork in *. subst s1. ired. apply (u16arr_agree bsegs m m7 _ _ Gw0). rewrite
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold icodes in *. subst s1. ired. apply (u32arr_agree bsegs m m7 _ _ Gc0). rewrite
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_length,
        ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold iwin. ired. rewrite HB1'. rewrite ?av8_PW. exact GW7.
      + unfold iarrs in *. ired. subst s1. ired. destruct ARR as (R1 & R2 & R3 & _). split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
        intros _. ired_in LWs. exact LWs.
      + apply (ilay_okA_wb haII L s); [subst s1; ired; reflexivity| subst s1; ired; reflexivity| exact LAY]. }   (* [N4a] wbits kept *)
  apply (zsh_agree bsegs m m7 (il_S L) 14 ZS0). change (Z.of_nat 14) with 14. apply AG37; [lia| lia| lia| lia| lia|].
  intros x Hx. right; right; right; right. exists f, kf. split; [exact INf| lia].
Qed.
Theorem updatewindow_proofG : updatewindow_cpsG RT.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s c src put copy E lo.
  intros FDO MST -> -> -> -> IR EN LOR LVM CRED UW Hwb Hc Hws Hwn Hwh SRC SRCA. intros T cf Hcf Hk.
  pose proof IR as ((p1 & p2 & dt & p3 & resv & CELLS0) & ISTm). pose proof ISTm as [GA0 GT0 Gl0 Gw0 Gc0 GW0 ARR LAY].
  destruct EN as [ART0 MI0 ST0 LOW SPT SPA SP0 LVI FRM ZS0 FRS].
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hcf.
  assert (SPR : 0 <= sp_ < 2^64) by (subst sp_; apply bv_unsigned_in_range).
  unfold ZA_UPDW_STACK, al_updw_stack, harness_allocator in LOR.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct FRM as (f & kf & INf & Hf1 & Hf2).
  pose proof (af_frames_range RT AF Σ m f kf ART0 INf) as (Ff0 & Ff1 & _ & FRL). pose proof (fs_size_nonneg kf) as FSZ.
  assert (INs : In (il_As L, 7176) (rt_live RT Σ)) by (apply LVI; apply ichunks_state).
  pose proof (af_live_range RT AF Σ m (il_As L) 7176 ART0 INs) as (_ & AsR & _).
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW).
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (SLO : il_S L + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (AsLO : il_As L + 7176 <= lo) by (unfold STACK_WIN in *; lia).
  assert (EU112 : bv_unsigned (wz (sp_ + -112)) = sp_ + -112) by (apply unsigned_lit; lia).
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.

  (* [        (A)] the           live chunk (the first arm, the proof as before) or a slot of a frame (the second arm) *)
  destruct SRCA as (p & k & [(INp & NIp) | ((g & kg & INg & Hgp1 & Hgp2) & ACCgp)] & Hp1 & Hp2).
  {
  pose proof (af_live_range RT AF Σ m p k ART0 INp) as (P0 & PR & _).
  assert (PLO : p + k <= lo) by (unfold STACK_WIN in *; lia).
  destruct (in_split _ _ INs) as (k1 & k2 & LVs).
  assert (NEs : (p, k) <> (il_As L, 7176)) by (intros E0; apply NIp; rewrite E0; apply ichunks_state).
  pose proof (af_live_disj RT AF Σ m (il_As L) 7176 p k k1 k2 ART0 LVs (in_split_other _ _ _ _ _ LVs INp NEs)) as APs.
  destruct (is_window_blk s) as [b|] eqn:HB.
  -
    specialize (RW ltac:(discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
    assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (apply LVI; apply ichunks_window; rewrite HB; discriminate).
    pose proof (af_live_range RT AF Σ m (il_Aw L) (iwsz s) ART0 INw) as (_ & AwR & _).
    assert (AwLO : il_Aw L + (iwsz s) <= lo) by (unfold STACK_WIN in *; lia).
    destruct (in_split _ _ INw) as (l1 & l2 & LVw).
    assert (NEw : (p, k) <> (il_Aw L, (iwsz s))) by (intros E0; apply NIp; rewrite E0; apply ichunks_window; rewrite HB; discriminate).
    pose proof (in_split_other _ _ _ _ _ LVw INp NEw) as INp'.

    pose proof (updw_wa (ALLOC := harness_allocator) RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl
      ltac:(lia) LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 685304 with
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & x12 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (IR1 : IREP haII bsegs m1 L s c).
    { split; [exists p1, p2, dt, p3, resv; exact CELLS1|]. apply (IST_agree haII bsegs m m1 L s ISTm).
      intros a Ha. apply MU1. unfold wa. destruct (in_ichunks L s a Ha) as (q & n & Hq & Hqa).
      destruct (ichunks_in L s q n Hq) as [E0|(_ & E0)]; injection E0 as -> ->; rewrite unsigned_lit by lia; cbn [outside]; (split; [lia| exact I]). }
    eapply (cps_realizes bsegs _ _ T cf1); [| exact Hc1'|].
    { apply (updw_tailG Σ PMc ra t0 t1 t2 s0 (wz (il_S L)) (wz (il_Aw L)) x12 a3 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F fc m1
               sp_ lo L s c src put copy E b p k l1 l2 FDO MST ltac:(unfold ZA_UPDW_STACK, al_updw_stack,
                 harness_allocator; lia) LOS SPH SPA LAY SLO AsLO AwLO);
        [| exact MI1| exact LOW| exact ST1| exact INs| exact LVw| exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
         | exact FR1| exact IR1| exact ZS1| exact HB| exact Hwb| exact Hc| exact Hws| exact Hwn| exact Hwh| | exact INp'| exact APs| exact Hp1| exact Hp2].
      - apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia.
      - apply (bytes_at_agree bsegs m m1 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
        apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    intros cf7 Hc7. apply Hk. exists Σ, (il_Aw L), s. rewrite ?HB.
    split; [| split; [split; [reflexivity| split; reflexivity]| split; [reflexivity| split; [reflexivity| split; [reflexivity| unfold mcost; destruct ((iwsz s) <=? 64512); lia]]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans bsegs m m1 m7 WM1 WM7)| exact ST7]]]. }
    split. { intros a Ha Ho. pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             rewrite (PRES7 a Ha Ho). apply MU1. cbn [outside]. split; [lia| exact I]. }
    replace (il_setw L (il_Aw L)) with L by (destruct L; reflexivity). exact IR7.
  -

    pose proof (updw_wm RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl ltac:(lia) LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 685304 with
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    (*         resolution (g1, Zg_updwA3): B's post (OURS) with the harness call's extra witness x10 (THEIRS) *)
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & x10 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (ART1 : ART RT Σ m1).
    { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros y Hy. left. unfold USTACK_TOP. lia. }
    pose proof (iwsz_range s Hwb) as HWRm.   (* [N4a] the window's size 2 ^ wbits *)

    eapply (cps_realizes bsegs _ _ T cf1).
    (*         resolution (g1, Zg_updwA3): the harness call (THEIRS: rtzalloc_proof_ch, a0 = x10) at B's registers (OURS) *)
    { apply (rtzalloc_proofV RT AF MALLOC Σ PMc (wz ZA_UPDW_RA) (wz (sp_ + -112)) gp (wz TP_A) t0 t1 t2 (wz 1) (wz E)
      x10 (wz (iwsz s)) (wz 1) (wz ZG_ZALLOC) a4 a5 a6 a7
               (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 (iwsz s) lo FDO MST).
      - lia.
      - match goal with |- ?f _ _ = _ => unfold f end. rewrite !unsigned_lit by lia. rewrite (Z.mod_small (iwsz s)) by lia.
        change (1 mod 2 ^ 32) with 1. rewrite Z.mul_1_r. destruct (Z.eqb_spec (iwsz s) 0); [lia| reflexivity].
      - reflexivity.
      - lia.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU112. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA LOR. Z.div_mod_to_equations. lia.
      - rewrite EU112. unfold RT_STACK in *. lia.
      -
        (*         resolution r2 (B: s0 = 1 at this call, so there is no frame record to walk): rtzalloc_proofV's
           trivial-trace premise, as B's default-allocator twin discharges its unwind (unwind_ok_low) *)
        rewrite EU112, unsigned_lit by lia; lia. }
    { exact Hc1'. }
    clear Hc1'. intros cf2 (Σ1 & Aw & Hc2 & LV1 & FRS1 & SP1 & VS1 & CR1 & Aw0 & Aw16 & AwTOP).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WA2 & ACC2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU112 in ST2, PRES2.

    assert (INw : In (Aw, (iwsz s)) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    assert (INs1 : In (il_As L, 7176) (rt_live RT Σ1)) by (rewrite LV1; right; exact INs).
    assert (INf1 : In (f, kf) (rt_frames RT Σ1)) by (rewrite FRS1; exact INf).
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
    pose proof (af_live_range RT AF Σ1 m2 Aw (iwsz s) ART2 INw) as (_ & AwR & AwSEG). rewrite SP1 in AwR.
    assert (AwLO : Aw + (iwsz s) <= lo) by lia.
    pose proof (af_live_disj RT AF Σ1 m2 Aw (iwsz s) (il_As L) 7176 [] (rt_live RT Σ) ART2 LV1 INs) as APw.
    pose proof (af_live_disj RT AF Σ1 m2 Aw (iwsz s) p k [] (rt_live RT Σ) ART2 LV1 INp) as APp.
    pose proof (af_frames_range RT AF Σ1 m2 f kf ART2 INf1) as (_ & _ & _ & FRL1). pose proof (FRL1 Aw (iwsz s) INw) as APSw.
    pose proof (proj1 (af_fshadow_apart RT AF Σ1 m2 f kf ART2 INf1) Aw (iwsz s) INw) as SHw0.
    assert (SH14 : shad (il_S L) + 14 <= shad (f + fs_size kf)) by (rewrite <- (shad_add8 (il_S L) 14 S8); apply shad_mono; lia).
    pose proof (shad_mono f (il_S L) Hf1) as SHf.
    destruct (wr_at_rw_CB m2 Aw (iwsz s) WA2 ltac:(lia)) as (junk & WJ).
    assert (LJ : Z.of_nat (length junk) = (iwsz s)) by (destruct WJ as [[[LL _] _] _]; cbn [cells_wf cell_wf] in LL; lia).
    apply (u8arr_of_rw_cells bsegs m2 Aw (Z.to_nat (iwsz s))) in WJ. rewrite <- (av8_junk junk (iwsz s) LJ) in WJ.
    clear WA2 ACC2.

    assert (KEEP2 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x) -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m1 m2).
    { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x) m1 m2 lo' hi'); [exact PRES2| exact H0| exact H1| exact HP]. }
    assert (FR2 : rw_cells bsegs m2 (sp_ + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). apply KEEP2; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros y Hy. unfold updw_saved in Hy. cbn [cells_size csize Nat.add] in Hy.
      left. unfold USTACK_TOP. lia. }
    assert (CELLS2 : rw_cells bsegs m2 (il_S L) (izs_call_cells haII L c p1 p2 dt p3 resv)).
    { unfold strm in CELLS1. apply (rw_cells_agree bsegs m1 m2 _ _ CELLS1). apply KEEP2; [| lia| unfold izs_call_cells, izs_priv_cells; cbn [cells_size csize Nat.add app length]; lia].
      intros y Hy. unfold izs_call_cells, izs_priv_cells in Hy. cbn [cells_size csize Nat.add app length] in Hy. right; right; right; left. exists f, kf. split; [exact INf| lia]. }
    assert (ZS2 : zsh bsegs m2 (il_S L) 14).
    { apply (zsh_agree bsegs m1 m2 (il_S L) 14 ZS1). change (Z.of_nat 14) with 14. apply KEEP2; [| lia| lia]. intros y Hy.
      right; right; right; right. exists f, kf. split; [exact INf| lia]. }
    assert (AGs : agree_iv (il_As L) (il_As L + 7176) m m2).
    { apply (agree_iv_trans _ _ m m1 m2).
      - apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
      - apply KEEP2; [| lia| lia]. intros y Hy. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
    assert (GA2 : rw_cells bsegs m2 (il_As L) (isA_cells haII L s)).
    { apply (rw_cells_agree bsegs m m2 _ _ GA0). unfold isA_cells. cbn [cells_size csize Nat.add]. eapply agree_iv_sub; [exact AGs| lia| lia]. }

    (*         resolution (g1, Zg_updwA3): B's arguments (OURS) with the harness statement's lo bound by lia (THEIRS) *)
    pose proof (updw_wr (ALLOC := harness_allocator) RT AF sp_ lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPH
      LAY SLO AsLO Hwb
                  u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s4 s8 s9 s10 s11 u3 u4 u5 u6 E copy Aw Σ1 F2 fc m2 MI2 ART2 LOW1 INs1 GA2 HB ltac:(unfold USTACK_TOP in AwTOP; lia)) as W.
    walk_cps W cf2 Hc2' Σ1 MST. intros cf3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & x11 & -> & MU3 & WM3 & MI3 & GA3) & Hc3'). clear Hc3.
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 LOW1 MU3 WM3). apply wclient_cons; [| apply wclient_nil]. intros y Hy.
      right; right; left. exists (il_As L), 7176. split; [exact INs1| lia]. }
    pose proof (stk_wmono' m2 m3 _ _ ST2 WM3) as ST3.
    assert (AG23 : forall lo' hi', il_As L + 96 <= lo' \/ hi' <= il_As L + 88 -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m2 m3).
    { intros lo' hi' D H0 H1. apply (agree_iv_munch _ m2 m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    set (L' := Z_irep.mkIL (il_S L) (il_As L) Aw (il_NI L) (il_NO L)) in GA3.
    set (sw := s_fresh s 6%N junk).

    assert (LAY' : ilay_okA haII L' sw).
    { subst L' sw. unfold ilay_okA. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_Aw]. pose proof LAY as (C1 & C2 & C3 & C4 & C5 & _).
      split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|]. intros _.
      try change (iwsz (Z_updwin.s_fresh s 6%N junk)) with (iwsz s).   (* [N4a] the fresh window keeps wbits *)
      unfold ichunk_ok, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart. cbn [ii_top
        haII]. unfold ZA_SEGTOP. unfold USTACK_TOP, SEGTOP_A in *.
      split; [repeat split; lia|]. split; [lia|]. split; [lia| lia]. }
    assert (IR3 : IREP haII bsegs m3 L' sw c).
    { subst L' sw. split.
      - exists p1, p2, dt, p3, resv. unfold izs_call_cells, izs_priv_cells in *. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_NI Z_irep.il_NO app] in *.
        apply (rw_cells_agree bsegs m2 m3 _ _ CELLS2). cbn [cells_size csize Nat.add app length]. pose proof LAY as (_ &
          _ & AP & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in AP. apply AG23;
          lia.
      - constructor.
        + unfold isA. unfold Z_updwin.s_fresh. unfold isA_cells in *. ired. ired_in GA3. exact GA3.
        + destruct GT0 as (pad & GT). exists pad. unfold isT_cells, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As].
          apply (rw_cells_agree bsegs m m3 _ _ GT). cbn [cells_size csize Nat.add]. apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold ilens, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u16arr_agree bsegs m m3 _ _ Gl0).
          rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold iwork, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u16arr_agree bsegs m m3 _ _ Gw0).
          rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold icodes, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u32arr_agree bsegs m m3 _ _ Gc0).
          rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold iwin, Z_updwin.s_fresh. ired. cbn [Z_irep.il_Aw]. rewrite ?av8_PW. apply (u8arr_agree bsegs m2 m3 _ _
          WJ). rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av8_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av8_length. apply AG23;
          lia.
        + unfold iarrs, Z_updwin.s_fresh in *. ired. destruct ARR as (R1 & R2 & R3 & _). split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
          intros _. unfold iarr_u8_of. apply arr_len_init.
        + exact LAY'. }
    assert (FR3 : rw_cells bsegs m3 (sp_ + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_transport bsegs _ m2 m3 _ _ FR2 MU3 WM3). unfold updw_saved. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
    assert (ZS3 : zsh bsegs m3 (il_S L) 14).
    { pose proof LAY as (_ & _ & _ & SHA & _). unfold sh_apart in SHA. apply (zsh_munch bsegs _ m2 m3 (il_S L) 14 ZS2 MU3). cbn [disjoint_from]. change (Z.of_nat 14) with 14. split; [lia| exact I]. }
    assert (SRC3 : bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
    { apply (bytes_at_agree bsegs m m3 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
      apply (agree_iv_trans _ _ m m1 m3); [apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; split; [lia| exact I]]|].
      apply (agree_iv_trans _ _ m1 m2 m3); [apply KEEP2; [| lia| lia]; intros y Hy; right; right; left; exists p, k; split; [exact INp| lia]|].
      apply AG23; lia. }
    eapply (cps_realizes bsegs _ _ T cf3); [| exact Hc3'|].
    { apply (updw_tailG Σ1 PMc (wz ZA_UPDW_RA) u0 u1 u2 (wz 1) (wz Aw) x11 b2 b3 b4 b5 b6 b7 s4 s8 s9 s10 s11 u3 u4 u5 u6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F2 fc m3
               sp_ lo L' sw c src put copy E 6%N p k [] (rt_live RT Σ) FDO MST ltac:(unfold ZA_UPDW_STACK,
                 al_updw_stack, harness_allocator; lia) LOS SPH SPA LAY');
        [subst L'; cbn [Z_irep.il_S]; exact SLO| subst L'; cbn [Z_irep.il_As]; exact AsLO| subst L'; cbn [Z_irep.il_Aw]; exact AwLO
        | exact ART3| exact MI3| exact LOW1| exact ST3| subst L'; cbn [Z_irep.il_As]; exact INs1| subst L'; cbn [Z_irep.il_Aw app]; exact LV1
        | rewrite FRS1; subst L'; cbn [Z_irep.il_S]; exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
        | exact FR3| exact IR3| subst L'; cbn [Z_irep.il_S]; exact ZS3
        | subst sw; unfold Z_updwin.s_fresh; ired; reflexivity
        | subst sw; unfold Z_updwin.s_fresh; ired; exact Hwb| exact Hc
        | subst sw; unfold Z_updwin.s_fresh; ired; exact Hws
        | subst sw; unfold uw_wnext0 in *; unfold Z_updwin.s_fresh; ired; exact Hwn
        | subst sw; unfold uw_whave0 in *; unfold Z_updwin.s_fresh; ired; exact Hwh
        | exact SRC3| exact INp| subst L'; cbn [Z_irep.il_As]; exact APs| exact Hp1| exact Hp2]. }
    intros cf7 Hc7. apply Hk. exists Σ1, Aw, sw. rewrite ?HB.
    split; [| split; [split; [exists junk; split; [exact LJ| reflexivity]| exact LV1]| split; [exact FRS1| split; [exact SP1| split; [exact VS1| rewrite CR1; lia]]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [| exact ST7]]].
             apply (wmono_trans bsegs m m2 m7); [apply (wmono_trans bsegs m m1 m2); [exact WM1| exact WM2]| exact (wmono_trans bsegs m2 m3 m7 WM3 WM7)]. }
    split. { intros a Ha Ho. unfold updw_W in Ho, PRES7. subst L'. cbn [Z_irep.il_As Z_irep.il_Aw] in PRES7. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2 & _).
             pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             assert (Ha1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) sp_ (bv_unsigned a)).
             { rewrite LV1, FRS1. destruct Ha as [H|[H|[H|H]]]; [left; exact H| right; left; exact H| | right; right; right; exact H].
               right; right; left. destruct H as (q & n & Hin & Hq). exists q, n. split; [right; exact Hin| exact Hq]. }
             rewrite (PRES7 a Ha1) by (cbn [outside]; split; [exact Ho1| split; [exact Ho2| exact I]]).
             rewrite (MU3 a) by (cbn [outside]; split; [lia| exact I]).
             rewrite (PRES2 a) by (destruct Ha as [H|H]; [left; lia| right; exact H]).
             apply MU1. cbn [outside]. split; [lia| exact I]. }
    exact IR7.
  }
  {
  (* the premise's room [p, p + k) sits in the frame slot and holds [E - copy, E): narrow it to the copied bytes *)
  assert (Hg1 : g <= E - copy) by lia.
  assert (Hg2 : E <= g + fs_size kg - 8) by lia.
  assert (ACCg : acc bsegs m (E - copy) copy) by (apply (acc_sub bsegs m p k); [exact ACCgp| lia| lia]).
  clear Hgp1 Hgp2 ACCgp Hp1 Hp2. clear p k.
  (* the frame source (g, kg): below the stack window, apart from the state chunk, its shadow apart from it *)
  pose proof (af_frames_range RT AF Σ m g kg ART0 INg) as (P0 & PR & _ & FRLg). pose proof (fs_size_nonneg kg) as FSZg.
  assert (PLO : g + fs_size kg <= lo) by (unfold STACK_WIN in *; lia).
  pose proof (FRLg (il_As L) 7176 INs) as APs.
  pose proof (proj1 (af_fshadow_apart RT AF Σ m g kg ART0 INg) (il_As L) 7176 INs) as APSs.
  pose proof (shad_mono g (E - copy) Hg1) as SHg1.
  assert (SHg2 : shad (E - copy + copy - 1) + 1 <= shad (g + fs_size kg)).
  { unfold shad. replace (g + fs_size kg) with ((g + fs_size kg - 8) + 1 * 8) by lia. rewrite Z.div_add by lia.
    pose proof (Z.div_le_mono (E - copy + copy - 1) (g + fs_size kg - 8) 8 ltac:(lia) ltac:(lia)). lia. }
  pose proof (shad_mono (E - copy) (E - copy + copy - 1)) as SHm.
  destruct (is_window_blk s) as [b|] eqn:HB.
  -
    specialize (RW ltac:(discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
    assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (apply LVI; apply ichunks_window; rewrite HB; discriminate).
    pose proof (af_live_range RT AF Σ m (il_Aw L) (iwsz s) ART0 INw) as (_ & AwR & _).
    assert (AwLO : il_Aw L + (iwsz s) <= lo) by (unfold STACK_WIN in *; lia).
    destruct (in_split _ _ INw) as (l1 & l2 & LVw).

    pose proof (updw_wa (ALLOC := harness_allocator) RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl
      ltac:(lia) LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 685304 with
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & x12 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (IR1 : IREP haII bsegs m1 L s c).
    { split; [exists p1, p2, dt, p3, resv; exact CELLS1|]. apply (IST_agree haII bsegs m m1 L s ISTm).
      intros a Ha. apply MU1. unfold wa. destruct (in_ichunks L s a Ha) as (q & n & Hq & Hqa).
      destruct (ichunks_in L s q n Hq) as [E0|(_ & E0)]; injection E0 as -> ->; rewrite unsigned_lit by lia; cbn [outside]; (split; [lia| exact I]). }
    (* the frame source's acc over the entry walk's munch (below sp; the frame's shadow lies far below) *)
    assert (ACC1 : acc bsegs m1 (E - copy) copy).
    { destruct (Z_le_gt_dec copy 0) as [C0| C0]; [intros i Hi; lia|].
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_trans.acc_transport _ m m1 (E -
        copy) copy ACCg MU1 ltac:(lia)). cbn [disjoint_from].
      pose proof (SHm ltac:(lia)) as SHm'. pose proof (shad_range (g + fs_size kg) ltac:(unfold USTACK_TOP in *; lia)) as SRg.
      unfold SHB, K_HIGH_SHADOW_hi in SRg. split; [lia| exact I]. }
    eapply (cps_realizes bsegs _ _ T cf1); [| exact Hc1'|].
    { apply (updw_tailGF Σ PMc ra t0 t1 t2 s0 (wz (il_S L)) (wz (il_Aw L)) x12 a3 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F fc m1
               sp_ lo L s c src put copy E b g kg l1 l2 FDO MST ltac:(unfold ZA_UPDW_STACK, al_updw_stack,
                 harness_allocator; lia) LOS SPH SPA LAY SLO AsLO AwLO);
        [| exact MI1| exact LOW| exact ST1| exact INs| exact LVw| exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
         | exact FR1| exact IR1| exact ZS1| exact HB| exact Hwb| exact Hc| exact Hws| exact Hwn| exact Hwh| | exact INg| exact Hg1| exact Hg2| exact ACC1].
      - apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia.
      - apply (bytes_at_agree bsegs m m1 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
        apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    intros cf7 Hc7. apply Hk. exists Σ, (il_Aw L), s. rewrite ?HB.
    split; [| split; [split; [reflexivity| split; reflexivity]| split; [reflexivity| split; [reflexivity| split; [reflexivity| unfold mcost; destruct ((iwsz s) <=? 64512); lia]]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans bsegs m m1 m7 WM1 WM7)| exact ST7]]]. }
    split. { intros a Ha Ho. pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             rewrite (PRES7 a Ha Ho). apply MU1. cbn [outside]. split; [lia| exact I]. }
    replace (il_setw L (il_Aw L)) with L by (destruct L; reflexivity). exact IR7.
  -

    pose proof (updw_wm RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl ltac:(lia) LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 685304 with
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    (*         resolution (g1, Zg_updwA3): B's post (OURS) with the harness call's extra witness x10 (THEIRS) *)
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & x10 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (ART1 : ART RT Σ m1).
    { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros y Hy. left. unfold USTACK_TOP. lia. }
    pose proof (iwsz_range s Hwb) as HWRm.   (* [N4a] the window's size 2 ^ wbits *)

    eapply (cps_realizes bsegs _ _ T cf1).
    (*         resolution (g1, Zg_updwA3): the harness call (THEIRS: rtzalloc_proof_ch, a0 = x10) at B's registers (OURS) *)
    { apply (rtzalloc_proofV RT AF MALLOC Σ PMc (wz ZA_UPDW_RA) (wz (sp_ + -112)) gp (wz TP_A) t0 t1 t2 (wz 1) (wz E)
      x10 (wz (iwsz s)) (wz 1) (wz ZG_ZALLOC) a4 a5 a6 a7
               (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 (iwsz s) lo FDO MST).
      - lia.
      - match goal with |- ?f _ _ = _ => unfold f end. rewrite !unsigned_lit by lia. rewrite (Z.mod_small (iwsz s)) by lia.
        change (1 mod 2 ^ 32) with 1. rewrite Z.mul_1_r. destruct (Z.eqb_spec (iwsz s) 0); [lia| reflexivity].
      - reflexivity.
      - lia.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU112. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA LOR. Z.div_mod_to_equations. lia.
      - rewrite EU112. unfold RT_STACK in *. lia.
      -
        (*         resolution r2 (B: s0 = 1 at this call, so there is no frame record to walk): rtzalloc_proofV's
           trivial-trace premise, as B's default-allocator twin discharges its unwind (unwind_ok_low) *)
        rewrite EU112, unsigned_lit by lia; lia. }
    { exact Hc1'. }
    clear Hc1'. intros cf2 (Σ1 & Aw & Hc2 & LV1 & FRS1 & SP1 & VS1 & CR1 & Aw0 & Aw16 & AwTOP).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WA2 & ACC2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU112 in ST2, PRES2.

    assert (INw : In (Aw, (iwsz s)) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    assert (INs1 : In (il_As L, 7176) (rt_live RT Σ1)) by (rewrite LV1; right; exact INs).
    assert (INf1 : In (f, kf) (rt_frames RT Σ1)) by (rewrite FRS1; exact INf).
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
    pose proof (af_live_range RT AF Σ1 m2 Aw (iwsz s) ART2 INw) as (_ & AwR & AwSEG). rewrite SP1 in AwR.
    assert (AwLO : Aw + (iwsz s) <= lo) by lia.
    pose proof (af_live_disj RT AF Σ1 m2 Aw (iwsz s) (il_As L) 7176 [] (rt_live RT Σ) ART2 LV1 INs) as APw.
    assert (INg1 : In (g, kg) (rt_frames RT Σ1)) by (rewrite FRS1; exact INg).
    pose proof (af_frames_range RT AF Σ1 m2 g kg ART2 INg1) as (_ & _ & _ & FRLg1). pose proof (FRLg1 Aw (iwsz s) INw) as APp.
    pose proof (af_frames_range RT AF Σ1 m2 f kf ART2 INf1) as (_ & _ & _ & FRL1). pose proof (FRL1 Aw (iwsz s) INw) as APSw.
    pose proof (proj1 (af_fshadow_apart RT AF Σ1 m2 f kf ART2 INf1) Aw (iwsz s) INw) as SHw0.
    assert (SH14 : shad (il_S L) + 14 <= shad (f + fs_size kf)) by (rewrite <- (shad_add8 (il_S L) 14 S8); apply shad_mono; lia).
    pose proof (shad_mono f (il_S L) Hf1) as SHf.
    destruct (wr_at_rw_CB m2 Aw (iwsz s) WA2 ltac:(lia)) as (junk & WJ).
    assert (LJ : Z.of_nat (length junk) = (iwsz s)) by (destruct WJ as [[[LL _] _] _]; cbn [cells_wf cell_wf] in LL; lia).
    apply (u8arr_of_rw_cells bsegs m2 Aw (Z.to_nat (iwsz s))) in WJ. rewrite <- (av8_junk junk (iwsz s) LJ) in WJ.
    clear WA2 ACC2.

    assert (KEEP2 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x) -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m1 m2).
    { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x) m1 m2 lo' hi'); [exact PRES2| exact H0| exact H1| exact HP]. }
    assert (FR2 : rw_cells bsegs m2 (sp_ + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). apply KEEP2; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros y Hy. unfold updw_saved in Hy. cbn [cells_size csize Nat.add] in Hy.
      left. unfold USTACK_TOP. lia. }
    assert (CELLS2 : rw_cells bsegs m2 (il_S L) (izs_call_cells haII L c p1 p2 dt p3 resv)).
    { unfold strm in CELLS1. apply (rw_cells_agree bsegs m1 m2 _ _ CELLS1). apply KEEP2; [| lia| unfold izs_call_cells, izs_priv_cells; cbn [cells_size csize Nat.add app length]; lia].
      intros y Hy. unfold izs_call_cells, izs_priv_cells in Hy. cbn [cells_size csize Nat.add app length] in Hy. right; right; right; left. exists f, kf. split; [exact INf| lia]. }
    assert (ZS2 : zsh bsegs m2 (il_S L) 14).
    { apply (zsh_agree bsegs m1 m2 (il_S L) 14 ZS1). change (Z.of_nat 14) with 14. apply KEEP2; [| lia| lia]. intros y Hy.
      right; right; right; right. exists f, kf. split; [exact INf| lia]. }
    assert (AGs : agree_iv (il_As L) (il_As L + 7176) m m2).
    { apply (agree_iv_trans _ _ m m1 m2).
      - apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
      - apply KEEP2; [| lia| lia]. intros y Hy. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
    assert (GA2 : rw_cells bsegs m2 (il_As L) (isA_cells haII L s)).
    { apply (rw_cells_agree bsegs m m2 _ _ GA0). unfold isA_cells. cbn [cells_size csize Nat.add]. eapply agree_iv_sub; [exact AGs| lia| lia]. }

    (*         resolution (g1, Zg_updwA3): B's arguments (OURS) with the harness statement's lo bound by lia (THEIRS) *)
    pose proof (updw_wr (ALLOC := harness_allocator) RT AF sp_ lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPH
      LAY SLO AsLO Hwb
                  u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s4 s8 s9 s10 s11 u3 u4 u5 u6 E copy Aw Σ1 F2 fc m2 MI2 ART2 LOW1 INs1 GA2 HB ltac:(unfold USTACK_TOP in AwTOP; lia)) as W.
    walk_cps W cf2 Hc2' Σ1 MST. intros cf3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & x11 & -> & MU3 & WM3 & MI3 & GA3) & Hc3'). clear Hc3.
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 LOW1 MU3 WM3). apply wclient_cons; [| apply wclient_nil]. intros y Hy.
      right; right; left. exists (il_As L), 7176. split; [exact INs1| lia]. }
    pose proof (stk_wmono' m2 m3 _ _ ST2 WM3) as ST3.
    assert (AG23 : forall lo' hi', il_As L + 96 <= lo' \/ hi' <= il_As L + 88 -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m2 m3).
    { intros lo' hi' D H0 H1. apply (agree_iv_munch _ m2 m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    set (L' := Z_irep.mkIL (il_S L) (il_As L) Aw (il_NI L) (il_NO L)) in GA3.
    set (sw := s_fresh s 6%N junk).

    assert (LAY' : ilay_okA haII L' sw).
    { subst L' sw. unfold ilay_okA. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_Aw]. pose proof LAY as (C1 & C2 & C3 & C4 & C5 & _).
      split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|]. intros _.
      try change (iwsz (Z_updwin.s_fresh s 6%N junk)) with (iwsz s).   (* [N4a] the fresh window keeps wbits *)
      unfold ichunk_ok, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart. cbn [ii_top
        haII]. unfold ZA_SEGTOP. unfold USTACK_TOP, SEGTOP_A in *.
      split; [repeat split; lia|]. split; [lia|]. split; [lia| lia]. }
    assert (IR3 : IREP haII bsegs m3 L' sw c).
    { subst L' sw. split.
      - exists p1, p2, dt, p3, resv. unfold izs_call_cells, izs_priv_cells in *. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_NI Z_irep.il_NO app] in *.
        apply (rw_cells_agree bsegs m2 m3 _ _ CELLS2). cbn [cells_size csize Nat.add app length]. pose proof LAY as (_ &
          _ & AP & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in AP. apply AG23;
          lia.
      - constructor.
        + unfold isA. unfold Z_updwin.s_fresh. unfold isA_cells in *. ired. ired_in GA3. exact GA3.
        + destruct GT0 as (pad & GT). exists pad. unfold isT_cells, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As].
          apply (rw_cells_agree bsegs m m3 _ _ GT). cbn [cells_size csize Nat.add]. apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold ilens, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u16arr_agree bsegs m m3 _ _ Gl0).
          rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold iwork, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u16arr_agree bsegs m m3 _ _ Gw0).
          rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av16_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold icodes, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u32arr_agree bsegs m m3 _ _ Gc0).
          rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold iwin, Z_updwin.s_fresh. ired. cbn [Z_irep.il_Aw]. rewrite ?av8_PW. apply (u8arr_agree bsegs m2 m3 _ _
          WJ). rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av8_length,
          ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av8_length. apply AG23;
          lia.
        + unfold iarrs, Z_updwin.s_fresh in *. ired. destruct ARR as (R1 & R2 & R3 & _). split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
          intros _. unfold iarr_u8_of. apply arr_len_init.
        + exact LAY'. }
    assert (FR3 : rw_cells bsegs m3 (sp_ + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_transport bsegs _ m2 m3 _ _ FR2 MU3 WM3). unfold updw_saved. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
    assert (ZS3 : zsh bsegs m3 (il_S L) 14).
    { pose proof LAY as (_ & _ & _ & SHA & _). unfold sh_apart in SHA. apply (zsh_munch bsegs _ m2 m3 (il_S L) 14 ZS2 MU3). cbn [disjoint_from]. change (Z.of_nat 14) with 14. split; [lia| exact I]. }
    assert (SRC3 : bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
    { apply (bytes_at_agree bsegs m m3 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
      apply (agree_iv_trans _ _ m m1 m3); [apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; split; [lia| exact I]]|].
      apply (agree_iv_trans _ _ m1 m2 m3); [apply KEEP2; [| lia| lia]; intros y Hy; right; right; right; left; exists g, kg; split; [exact INg| lia]|].
      apply AG23; lia. }
    (* the frame source's acc at m3: over the entry munch (below sp), the malloc (its shadow is aclient,
       in_fframe_shadow) and the window-pointer store (the state cells; the shadow is apart from the state chunk) *)
    assert (ACC3 : acc bsegs m3 (E - copy) copy).
    { destruct (Z_le_gt_dec copy 0) as [C0| C0]; [intros i Hi; lia|].
      pose proof (SHm ltac:(lia)) as SHm'. pose proof (shad_range (g + fs_size kg) ltac:(unfold USTACK_TOP in *; lia)) as SRg.
      unfold SHB, K_HIGH_SHADOW_hi in SRg.
      intros i Hi. destruct (ACCg i Hi) as (bb & BB & OK). exists bb. split; [| exact OK].
      pose proof (shad_mono (E - copy) (E - copy + i) ltac:(lia)) as SHi1.
      pose proof (shad_mono (E - copy + i) (E - copy + copy - 1) ltac:(lia)) as SHi2.
      pose proof (shad_range (E - copy + i) ltac:(unfold USTACK_TOP in *; lia)) as SRi. unfold SHB, K_HIGH_SHADOW_hi in SRi.
      apply (bytes_at_agree bsegs m m3 _ _ BB). change (Z.of_nat (length [bb])) with 1.
      apply (agree_iv_trans _ _ m m1 m3); [apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; split; [lia| exact I]]|].
      apply (agree_iv_trans _ _ m1 m2 m3); [apply KEEP2; [| lia| lia]; intros y Hy; right; right; right; right; exists g, kg; split; [exact INg| lia]|].
      apply AG23; lia. }
    eapply (cps_realizes bsegs _ _ T cf3); [| exact Hc3'|].
    { apply (updw_tailGF Σ1 PMc (wz ZA_UPDW_RA) u0 u1 u2 (wz 1) (wz Aw) x11 b2 b3 b4 b5 b6 b7 s4 s8 s9 s10 s11 u3 u4 u5 u6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F2 fc m3
               sp_ lo L' sw c src put copy E 6%N g kg [] (rt_live RT Σ) FDO MST ltac:(unfold ZA_UPDW_STACK,
                 al_updw_stack, harness_allocator; lia) LOS SPH SPA LAY');
        [subst L'; cbn [Z_irep.il_S]; exact SLO| subst L'; cbn [Z_irep.il_As]; exact AsLO| subst L'; cbn [Z_irep.il_Aw]; exact AwLO
        | exact ART3| exact MI3| exact LOW1| exact ST3| subst L'; cbn [Z_irep.il_As]; exact INs1| subst L'; cbn [Z_irep.il_Aw app]; exact LV1
        | rewrite FRS1; subst L'; cbn [Z_irep.il_S]; exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
        | exact FR3| exact IR3| subst L'; cbn [Z_irep.il_S]; exact ZS3
        | subst sw; unfold Z_updwin.s_fresh; ired; reflexivity
        | subst sw; unfold Z_updwin.s_fresh; ired; exact Hwb| exact Hc
        | subst sw; unfold Z_updwin.s_fresh; ired; exact Hws
        | subst sw; unfold uw_wnext0 in *; unfold Z_updwin.s_fresh; ired; exact Hwn
        | subst sw; unfold uw_whave0 in *; unfold Z_updwin.s_fresh; ired; exact Hwh
        | exact SRC3| exact INg1| exact Hg1| exact Hg2| exact ACC3]. }
    intros cf7 Hc7. apply Hk. exists Σ1, Aw, sw. rewrite ?HB.
    split; [| split; [split; [exists junk; split; [exact LJ| reflexivity]| exact LV1]| split; [exact FRS1| split; [exact SP1| split; [exact VS1| rewrite CR1; lia]]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [| exact ST7]]].
             apply (wmono_trans bsegs m m2 m7); [apply (wmono_trans bsegs m m1 m2); [exact WM1| exact WM2]| exact (wmono_trans bsegs m2 m3 m7 WM3 WM7)]. }
    split. { intros a Ha Ho. unfold updw_W in Ho, PRES7. subst L'. cbn [Z_irep.il_As Z_irep.il_Aw] in PRES7. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2 & _).
             pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             assert (Ha1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) sp_ (bv_unsigned a)).
             { rewrite LV1, FRS1. destruct Ha as [H|[H|[H|H]]]; [left; exact H| right; left; exact H| | right; right; right; exact H].
               right; right; left. destruct H as (q & n & Hin & Hq). exists q, n. split; [right; exact Hin| exact Hq]. }
             rewrite (PRES7 a Ha1) by (cbn [outside]; split; [exact Ho1| split; [exact Ho2| exact I]]).
             rewrite (MU3 a) by (cbn [outside]; split; [lia| exact I]).
             rewrite (PRES2 a) by (destruct Ha as [H|H]; [left; lia| right; exact H]).
             apply MU1. cbn [outside]. split; [lia| exact I]. }
    exact IR7.
  }
Qed.
End UPDWG3.

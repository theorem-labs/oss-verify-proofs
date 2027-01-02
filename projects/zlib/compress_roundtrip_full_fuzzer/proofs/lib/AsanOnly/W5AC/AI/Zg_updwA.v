(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_updwA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_updwA.v,
  source md5                                 , mover md5                                  *)
(* reloc-w5rta cf2b4543ef9b2d1de025da0f26beca11 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_updwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).

Definition UPDW_K : Z := 0xa4e70.
Definition UPDW_RA3 : Z := 0xa4f3c.
Definition UPDW_RA4 : Z := 0xa4ee8.

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Ltac br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_norm; solve_cond_rec] end.
Ltac br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_norm; solve_cond_rec] end.

Section UPDWG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S : Z) (L : ilay) (s : inflate_state) (c : icall) (gp tp : word).
Hypothesis ES : il_S L = S.
Hypothesis LO : lo + 0x10070 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : ilay_okA haII L s.
Hypothesis SLO : il_S L + 112 <= lo.
Hypothesis AsLO : il_As L + 7176 <= lo.
Hypothesis Hwb : 8 <= is_wbits s <= 15.   (* [N4a] was is_wbits s = 15 *)

Lemma G_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.
Lemma G_EU112 : bv_unsigned (wz (sp + -112)) = sp + -112. Proof. apply unsigned_lit. lia. Qed.
Lemma G_geom : 0 < il_As L /\ il_As L mod 16 = 0 /\ 0 < il_S L /\ il_S L mod 8 = 0 /\ 0x5fc000 <= il_S L
  /\ (il_S L + 112 <= il_As L \/ il_As L + 7176 <= il_S L) /\ (il_As L + 7176 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_As L)
  /\ (il_S L + 112 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_S L).
Proof.
  pose proof LAY as ((a1 & a2 & a3 & _) & (f1 & f2 & f3 & f4) & AP & SH1 & SH2 & _). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in *. cbn [ii_top
    haII] in f4. unfold ZA_SEGTOP in f4.
  repeat split; lia.
Qed.

Lemma updw_wjG : forall (x1 t0 t1 t2 s0 x10 x11 x12 x13 a4 a5 a6 a7 s4 s7 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = Some b ->
  (is_wsize s <> 0 -> is_wsize s = (iwsz s)) ->
  evt asegs (fun ms => exists (m1 : mem) (x11' : word),
      ms = MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11' (wz (iwsz s)) x13 a4 a5 a6 a7
                   (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz UPDW_K) fc None m1 (seg_rom asegs)
      /\ munch [(il_As L + 72, il_As L + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ rw_cells asegs m1 (il_As L) (isA_cells haII L (sA s)))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 s0 (wz E) x10 x11 x12 x13 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) s7 (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_J) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN GA HB Hws. unfold UPDW_J, UPDW_K in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges (haII (ALLOC := ALLOC)) L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 &
    Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 72, il_As L + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 72, il_As L + 88)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.   (* [N4a] *)
  pose proof HWR as HWR2. unfold iwsz in HWR2.
  zhide.
  destruct (Z.eq_dec (is_wsize s) 0) as [W0z|W0n].
  -
    rewrite W0z in GA.
    assert (ESA : sA s = iset_whave (iset_wnext (iset_wsize s (iwsz s)) 0) 0) by (unfold sA; rewrite W0z,
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.shl32_1_pow (is_wbits s)) by
      lia; reflexivity).   (* [N4a] *)
    rewrite ESA.

    xsteps_to 0xa4df4. zstep. zstep. if_false. zstep. zstep. if_false.

    xsteps_to 0xa4e10. zstep. zstep. if_false. zstep. zstep. rewrite (zx32_wz (is_wbits s)) by lia. zstep. if_false. zstep. zstep.   (* [N4a] *)
    destruct (sllw1_pow_wb (is_wbits s) Hwb) as [EP1 EP2]. rewrite ?EP2, ?EP1. zstep. rewrite ?EP2, ?EP1. lstep.
    xsteps_to 0xa4e3c. zstep. zstep. if_false. lstep.
    xsteps_to 0xa4e54. zstep. zstep. if_false. lstep.

    zstep. zstep. if_false. zstep. first [rewrite (zx32_wz (iwsz s)) by lia | rewrite (zx32_wz (2 ^ is_wbits s)) by lia]. zstep. rewrite ?swrap32_small by lia. try replace (iwsz s + 0) with (iwsz s) by lia.   (* [N4a] *)
    apply evt_done. eexists. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold isA_cells. ired. rewrite HB. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.   (* [N4a] *)
  -
    specialize (Hws W0n). rewrite Hws in GA.
    assert (ESA : sA s = s) by (unfold sA; rewrite Hws; replace (iwsz s =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).   (* [N4a] *)
    rewrite ESA.
    xsteps_to 0xa4df4. zstep. zstep. if_false. zstep. rewrite ?sx32_wz by lia. zstep. br_true.   (* [N4a] wsize = iwsz s, not 0 *)
    zstep. zstep. if_false. zstep. first [rewrite (zx32_wz (iwsz s)) by lia | rewrite (zx32_wz (2 ^ is_wbits s)) by lia]. zstep. rewrite ?swrap32_small by lia. try replace (iwsz s + 0) with (iwsz s) by lia.   (* [N4a] *)
    apply evt_done. eexists. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold isA_cells. rewrite HB, Hws, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.   (* [N4a] *)
Qed.

Lemma updw_wcG_part : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= is_wnext s1 < (iwsz s) -> 0 <= copy < (iwsz s) -> 0 <= E - copy -> E < 2^47 ->
  let dist := (iwsz s) - is_wnext s1 in let n1 := Z.min dist copy in
  evt asegs (fun ms => exists (x13' : word),
      ms = MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E)
                   (wz (il_Aw L + is_wnext s1)) (wz (E - copy)) (wz n1) x13' a4 a5 a6 a7
                   (wz copy) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz n1) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m (seg_rom asegs))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_K) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN GA HB1 HB Hws Hwn Hc E0 E1. cbv zeta. unfold UPDW_K, UPDW_RA2, e_asan_memcpy in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges (haII (ALLOC := ALLOC)) L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 &
    Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_false.
  xsteps_to 0xa4e80. zstep. zstep. if_false. zstep. rewrite (zx32_wz (is_wnext s1)) by lia. zstep. rewrite ?swrap32_small by lia. zstep.
  zstep. if_cases Kd; revert Kd; br_norm; intros Kd.
  -
    zify_bool Kd. replace (Z.min ((iwsz s) - is_wnext s1) copy) with ((iwsz s) - is_wnext s1) by lia.
    zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite !land_ones32 by lia. replace (E + - copy) with (E - copy) by lia.
    apply evt_done. eexists. reflexivity.
  -
    zify_bool Kd. replace (Z.min ((iwsz s) - is_wnext s1) copy) with copy by lia.
    zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite !land_ones32 by lia. replace (E + - copy) with (E - copy) by lia.
    apply evt_done. eexists. reflexivity.
Qed.

Lemma updw_wcG_full : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = (iwsz s) -> (iwsz s) <= copy < 2^32 -> 0 <= E - copy -> E < 2^47 ->
  evt asegs (fun ms =>
      ms = MS (mkR (wz UPDW_RA3) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E)
                   (wz (il_Aw L)) (wz (E - (iwsz s))) (wz (iwsz s)) x13 a4 a5 a6 a7
                   (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m (seg_rom asegs))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_K) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN GA HB1 HB Hws Hc E0 E1. unfold UPDW_K, UPDW_RA3, e_asan_memcpy in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges (haII (ALLOC := ALLOC)) L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 &
    Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_true.

  zstep. zstep. if_false. zstep. zstep. zstep.
  replace (E + - (iwsz s)) with (E - (iwsz s)) by lia.
  apply evt_done. reflexivity.
Qed.

Lemma updw_wdG_app : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk asegs m lo (sp + -112) -> rw_cells asegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= is_wnext s1 < (iwsz s) -> 0 <= is_whave s1 <= (iwsz s) -> 0 <= copy <= (iwsz s) - is_wnext s1 ->
  evt asegs (fun ms => exists m1 : mem, ret_stF cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo sp
      /\ rw_cells asegs m1 (il_As L)
           (isA_cells haII L (iset_whave (iset_wnext s1 (if is_wnext s1 + copy =? (iwsz s) then 0 else is_wnext s1 + copy))
                                         (if is_whave s1 <? (iwsz s) then is_whave s1 + copy else is_whave s1))))
    (MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz copy) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz ((iwsz s) - is_wnext s1)) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA2)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN ST FR GA HB Hws Hwn Hwh Hc. rewrite (ret_pc_even UPDW_RA2) by (unfold UPDW_RA2; lia). unfold UPDW_RA2, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_true.

  zstep. zstep. if_false. zstep. zstep. rewrite (sx32_wz (is_wnext s1)) by lia. zstep. if_false. zstep. rewrite (sx32_wz (iwsz s)) by lia.
  zstep. rewrite ?swrap32_small by lia. zstep. zstep. zstep. zstep.
  rewrite mask_eq_clang by lia.
  zstep. lstep.

  zstep. zstep. zstep. zstep. if_false. zstep. rewrite (sx32_wz (is_whave s1)) by lia. zstep.
  destruct (Z_lt_le_dec (is_whave s1) (iwsz s)) as [WH|WH].
  - br_false. zstep. zstep. if_false. zstep. lstep.
    replace (is_whave s1 <? (iwsz s)) with true by (symmetry; apply Z.ltb_lt; exact WH).
    zstep. do 13 lstep. release_frame FR ST sp. lstep. lstep.
    apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
  - br_true.
    replace (is_whave s1 <? (iwsz s)) with false by (symmetry; apply Z.ltb_ge; exact WH).
    zstep. do 13 lstep. release_frame FR ST sp. lstep. lstep.
    apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.

Lemma updw_wdG_wrap1 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= is_wnext s1 < (iwsz s) -> 0 <= copy < (iwsz s) -> (iwsz s) - is_wnext s1 < copy -> 0 <= E - copy -> E < 2^47 ->
  let dist := (iwsz s) - is_wnext s1 in
  evt asegs (fun ms =>
      ms = MS (mkR (wz UPDW_RA4) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (il_Aw L)) (wz (E - (copy - dist))) (wz (copy - dist)) a3 a4 a5 a6 a7
                   (wz (copy - dist)) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m (seg_rom asegs))
    (MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA2)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN GA HB1 HB Hws Hwn Hc Hd E0 E1. cbv zeta. rewrite (ret_pc_even UPDW_RA2) by (unfold UPDW_RA2; lia).
  unfold UPDW_RA2, UPDW_RA4, e_asan_memcpy in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges (haII (ALLOC := ALLOC)) L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 &
    Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_false.
  zstep. zstep. if_false. zstep. rewrite ?swrap32_small by lia. zstep. zstep. zstep. zstep. zstep.
  rewrite !land_ones32 by lia. replace (E + - (copy - ((iwsz s) - is_wnext s1))) with (E - (copy - ((iwsz s) - is_wnext s1))) by lia.
  apply evt_done. reflexivity.
Qed.

Lemma updw_wdG_wrap2 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (E n2 dist : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk asegs m lo (sp + -112) -> rw_cells asegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= n2 < (iwsz s) ->
  evt asegs (fun ms => exists m1 : mem, ret_stF cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo sp
      /\ rw_cells asegs m1 (il_As L) (isA_cells haII L (iset_whave (iset_wnext s1 n2) (iwsz s))))
    (MS (mkR (wz UPDW_RA4) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz n2) (wz (il_As L + 88)) (wz (il_As L + 80)) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA4)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN ST FR GA HB Hws Hn2. rewrite (ret_pc_even UPDW_RA4) by (unfold UPDW_RA4; lia). unfold UPDW_RA4, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. zstep. if_false. lstep.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_true. zstep. lstep. zstep.
  do 13 lstep. release_frame FR ST sp. lstep. lstep.
  apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  rewrite ?sx32_wz in GA by lia.   (* [N4a] the stored whave = wsize = iwsz s, sign-extended *)
  unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.

Lemma updw_wdG_full : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk asegs m lo (sp + -112) -> rw_cells asegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = (iwsz s) ->
  evt asegs (fun ms => exists m1 : mem, ret_stF cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo sp
      /\ rw_cells asegs m1 (il_As L) (isA_cells haII L (iset_whave (iset_wnext s1 0) (iwsz s))))
    (MS (mkR (wz UPDW_RA3) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) x20 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 72) 3 + SHB))
             (wz (Z.shiftr (il_As L + 88) 3 + SHB)) x25 x26 x27 t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA3)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN ST FR GA HB Hws. rewrite (ret_pc_even UPDW_RA3) by (unfold UPDW_RA3; lia). unfold UPDW_RA3, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. zstep. zstep. zstep. zstep. if_false. lstep.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. lstep. zstep.
  do 13 lstep. release_frame FR ST sp. lstep. lstep.
  apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  rewrite ?sx32_wz in GA by lia.   (* [N4a] the stored whave = wsize = iwsz s, sign-extended *)
  unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.
End Mid. End UPDWG.

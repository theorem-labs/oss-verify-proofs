(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_proA3.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_proA3.v,
  source md5                                 , mover md5                                  *)
(* reloc-w5rta 7838153a8c277a40f563d986d8eb7fc3 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeS2.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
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

Definition IPRO_D : Z := 0x9f400.

Definition mode_td (md : Z) : Z := if md =? TYPE then TYPEDO else md.

Section IPRO3.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ipro_wC : forall (usp spb Fr lo : Z) (L : ilay) (s : inflate_state) (c : icall) (p1 p2 p3 : list byte) (dt resv : word) (j472 : list byte)
    (gp tp t0 t1 t2 x12 x13 a5 a6 a7 s3 s4 s6 s10 s11 t3 t4 t5 t6 : word) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  let S := il_S L in let As := il_As L in
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 656 < 2^47 -> 0 <= usp < 2^63 -> 0 < Fr -> Fr + 64 <= lo ->
  ilay_okA haII L s -> S + 112 <= lo -> As + 7176 <= lo -> 0 < il_NI L + ic_next_in c < 2^47 -> 0 < il_NO L + ic_next_out c < 2^47 ->
  HEAD <= is_mode s <= SYNC ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (izs_call_cells haII L c p1 p2 dt p3 resv) -> zsh asegs m S 14 -> rw_cells asegs m As (isA_cells haII L s) ->
  rw_cells asegs m (spb + 472) [CB 8 j472] ->
  evt asegs (fun ms => exists (m' : mem) (x11' x12' x13' : word),
      ms = MS (mkR (wz (As + 8)) (wz spb) gp tp (wz (il_NO L + ic_next_out c)) (wz (Z.shiftr S 3 + SHB)) (wz (il_NI L + ic_next_in c)) (wz usp) (wz spb) (wz Fr) x11' x12' x13' (wz As) (wz (S + 24)) (wz (Z.shiftr (S + 24) 3 + SHB)) (wz (S + 8)) (wz S) s3 s4 (wz SHB) s6 (wz (-2)) (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 (wz (Z.shiftr (As + 8) 3 + SHB)) t6)
             F (wz IPRO_D) fc None m' (seg_rom asegs)
      /\ munch [(As + 8, As + 12); (spb + 472, spb + 480)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' S (izs_call_cells haII L c p1 p2 dt p3 resv) /\ zsh asegs m' S 14
      /\ rw_cells asegs m' As (isA_cells haII L (iset_mode s (mode_td (is_mode s))))
      /\ rw_cells asegs m' (spb + 472) [C8 (wz 16209)])
    (MS (mkR (wz IPRO_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) (wz (-15)) x12 x13 (wz (-13)) a5 a6 a7 (wz S) s3 s4 (wz SHB) s6 (wz (-2)) (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 t5 t6)
        F (wz IPRO_B) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LOS LOB SPH USP F0 FLO LAY SLO AsLO NIR NOR MR MI HA LOW IN CELLS ZS GA SL.
  unfold IPRO_RA1, IPRO_B, IPRO_D in *. unfold HEAD, SYNC in MR.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 8, il_As L + 12); (spb + 472, spb + 480)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 8, il_As L + 12); (spb + 472, spb + 480)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI
    Z_irep.il_NO] in CELLS. unfold ZG_ZALLOC, ZG_ZFREE in CELLS. pose proof al_zalloc_range. pose proof al_zfree_range.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  xsteps_to 0x9f2ac. zstep. zstep. if_true. zstep. zstep. ifT.
  xsteps_to 0x9f2d0. zstep. zstep. if_true. zstep. zstep. ifT.

  xsteps_to 0x9f2f4. zstep. zstep. if_true. zstep. zstep. ifT.
  xsteps_to 0x9f314. zstep. zstep. if_true. zstep. zstep. ifT.

  xsteps_to 0x9f338. zstep. zstep. if_true. zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep. zstep. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_true.

  xsteps_to 0x9f36c. zstep. zstep. if_true. zstep. zstep. ifT.
  xsteps_to 0x9f38c. zstep. zstep. if_true. zstep. zstep. zstep. ifT.

  zstep. zstep. if_true. zstep. xsteps_to 0x9f3c4. zstep. zstep. if_true. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  zstep. zstep. zstep. lstep.
  zstep. br_cases K.
  -
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI
      Z_irep.il_NO]; unfold ZG_ZALLOC, ZG_ZFREE; exact CELLS|].
    split; [exact ZS|]. split; [| exact SL].
    unfold mode_td. replace (is_mode s =? TYPE) with false by (symmetry; apply Z.eqb_neq; unfold TYPE; exact K).
    unfold isA_cells. ired. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
  -
    zstep. zstep. if_true. lstep. zstep. lstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI
      Z_irep.il_NO]; unfold ZG_ZALLOC, ZG_ZFREE; exact CELLS|].
    split; [exact ZS|]. split; [| exact SL].
    unfold mode_td. replace (is_mode s =? TYPE) with true by (symmetry; apply Z.eqb_eq; unfold TYPE; lia).
    unfold isA_cells, TYPEDO. ired. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.
End IPRO3.

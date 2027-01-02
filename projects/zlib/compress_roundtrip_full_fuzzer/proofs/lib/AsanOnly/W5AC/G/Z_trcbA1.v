(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trcbA1.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trcbA1.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2fe27152c78b88a1ca918d78e5a5bcb3 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Definition acba1_hideP (P : Prop) : Prop := P.
Local Ltac hidec H := lazymatch type of H with ?T => change T with (acba1_hideP T) in H end.

Definition ZA_COMPRESS_BLOCK : Z := (symaddr Symbols.Asan.s_compress_block).
Definition CB_HEAD : Z := (symaddr (Symbols.Asan.s_compress_block + 0xc8)%Z).
Definition CB_LATCH : Z := (symaddr (Symbols.Asan.s_compress_block + 0x73c)%Z).
Definition CB_LATCH2 : Z := (symaddr (Symbols.Asan.s_compress_block + 0x740)%Z).
Definition CB_S1 : Z := (symaddr (Symbols.Asan.s_compress_block + 0x26c)%Z).
Definition CB_END : Z := (symaddr (Symbols.Asan.s_compress_block + 0x9ec)%Z).
Definition CB_EPI : Z := (symaddr (Symbols.Asan.s_compress_block + 0xb14)%Z).

Definition acbR (L : dlay) (LT DT sx : Z) (x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp : word) : bvmap 5 word :=
  mkR x1 sp gp tp (wz (dl_As L + 5888)) x6 x7 x8 (wz 257) (wz (dl_As L + 5940)) (wz LT) (wz DT) (wz (dl_As L + 16)) x14 (wz (dl_As L + 5936))
      (wz (dl_As L + 40)) (wz (dl_As L + 5900)) (wz 65535) (wz (Z.shiftr (dl_As L + 5888) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x21
      (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz 4) x24 x25 x26 x27 (wz SHB) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz sx) (wz 16).

Definition acb_post2 (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 w m',
    ms' = MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp) F (wz CB_LATCH2) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Section CB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Lemma cbA_S1 : forall (s : deflate_state) (lfc ldl : arr) (LT DT sx lc pT nT : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x6 x7 x8 x14 x21 x24 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m LT lfc ldl 286 -> 0 <= lc < 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT ->
  0 <= arr_get lfc lc < 65536 -> 0 <= arr_get ldl lc <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - arr_get ldl lc < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (acb_post2 L wsG hsG lbG s LT DT sx (sbF_PB PB PD BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_PD PD BV (arr_get ldl lc))
                       (sbF_BB BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_BV BV (arr_get ldl lc)) sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 x24 (wz lc) x26 x27 sp gp tp) F (wz CB_S1) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM RDL Rlc RLT1 RLT2 ALT ORT RT1 RT2 RV Rl RBV RPD ROOM. unfold acbR, CB_S1.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). clear Rw Rp Rh RS.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI lc Rlc) as [RDc RDl].
  zstep. shl_norm. zstep. zstep.

  ck3. sl. zstep. zs. rewrite (zx16_small (arr_get ldl lc)) by lia. sl.

  ck3. zs. sl. zstep. zs. rewrite (zx16_small (arr_get lfc lc)) by lia. sl.

  set (V := arr_get lfc lc) in *. set (l := arr_get ldl lc) in *. clearbody V l.
  zs. zs. zs. zs.

  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs. zstep. br_cases K.
  -

    zs. zstep. zstep. if_true. reg_as (l + BV) (BV + l). zs.

    apply evt_done. unfold acb_post2, acbR, CB_LATCH2, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -

    ck3. sl. ck3. sl. zs. zs. zs. zs. zs.

    first [ assert (RPD2 : PD + 2 <= 4 * lbG) by (apply ROOM; lia) | assert (RPD2 : PD + 2 <= 4 * lbG) by (apply ROOM; [reflexivity| lia]) | idtac ].
    ck3. sl.
    try hidec HW. try hidec HBB. try hidec LO.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).

    zstep. sl. zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.

    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zs. zs.

    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs. zstep. zstep. if_true.

    reg_as (l + BV + -16) (BV + l - 16). zs.
    apply evt_done. unfold acb_post2, acbR, CB_LATCH2, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition cbA_S6_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 wbb m',
    ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz CB_EPI) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ rw_cells asegs m' (bv_unsigned sp + 16) [C8 (wz (dl_As L))].

Lemma cbA_S6 : forall (s : deflate_state) (lfc ldl : arr) (LT V l pT nT : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 t0 t1 t2 s0 s1 a2 a4 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get lfc 256 -> l = arr_get ldl 256 ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m (bv_unsigned sp + 16) [C8 (wz (dl_As L))] -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 128 <= 2^47 ->
  ct_readable (Wem L lbG) m LT lfc ldl 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT ->
  0 <= V < 65536 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (cbA_S6_post L wsG hsG lbG s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) sp gp tp F fc m0)
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L + 5940)) (wz LT) a2 (wz (dl_As L + 16)) a4 (wz (dl_As L + 5936)) (wz (dl_As L + 40)) a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz SHB) t4 t5 t6) F (wz CB_END) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EV El EMH HBB MI MU WM AM F16 SPs SPb SPH RDL RLT1 RLT2 ALT ORT RT1 RT2 RV Rl RBV RPD ROOM. unfold CB_END.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). clear Rw Rp Rh RS.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI 256 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  zstep. ck3. sl. ck3. zs. rewrite (zx16_small l) by lia. sl.

  zstep. ck3. zs. sl. ck3. zs. rewrite (zx16_small V) by lia. sl.

  clear EV El.
  zs. zs. zs. zs. zs.

  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs. zstep. br_cases K.
  -
    zs. zstep. sl. zs.

    apply evt_done. unfold cbA_S6_post, CB_EPI, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 30 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend|]. split; [exact LO| assumption].
  -
    ck3. sl. ck3. sl. zs. zs. zs. zs. zs. zs.

    first [ assert (RPD2 : PD + 2 <= 4 * lbG) by (apply ROOM; lia) | assert (RPD2 : PD + 2 <= 4 * lbG) by (apply ROOM; [reflexivity| lia]) | idtac ].
    ck3. sl.
    try hidec HW. try hidec HBB. try hidec LO.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.

    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zs. zs. zs.

    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs. zstep. zstep. sl. zs.

    reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold cbA_S6_post, CB_EPI, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 30 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz| assumption].

Qed.
End CB.
Arguments cbA_S6_post : clear implicits.

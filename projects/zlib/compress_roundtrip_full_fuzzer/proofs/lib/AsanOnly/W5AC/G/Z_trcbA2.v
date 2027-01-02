(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trcbA2.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trcbA2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 860258cd6fa2b31605e90384ead86724 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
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
Local Definition acba2_hideP (P : Prop) : Prop := P.
Local Ltac hidec H := lazymatch type of H with ?T => change T with (acba2_hideP T) in H end.

Definition CB_S2 : Z := (symaddr (Symbols.Asan.s_compress_block + 0x148)%Z).
Definition CB_S3A : Z := (symaddr (Symbols.Asan.s_compress_block + 0x378)%Z).
Definition CB_S3B : Z := (symaddr (Symbols.Asan.s_compress_block + 0x3a0)%Z).
Definition CB_S4 : Z := (symaddr (Symbols.Asan.s_compress_block + 0x4c8)%Z).

Lemma unsigned_wz_neg : forall z, - 2^63 <= z < 0 -> bv_unsigned (wz z) = z + 2^64.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- (Z.mod_add z 1 (2^64)) by lia. apply Z.mod_small. lia.
Qed.
Lemma cb_range_test : forall code, 0 <= code < 29 -> bv_ltu (wz (code + -28)) (wz (-20)) = negb ((8 <=? code) && (code <=? 27)).
Proof.
  intros code H. unfold bv_ltu. rewrite (unsigned_wz_neg (-20)) by lia.
  destruct (Z.eq_dec code 28) as [->|NE].
  - change (28 + -28) with 0. rewrite unsigned_lit by lia. reflexivity.
  - rewrite unsigned_wz_neg by lia.
    destruct (Z.leb_spec 8 code), (Z.leb_spec code 27); cbn [andb negb]; [apply Z.ltb_ge| | apply Z.ltb_lt| apply Z.ltb_lt]; lia.
Qed.

Lemma land16_small : forall x, 0 <= x < 2^16 -> Z.land x 65535 = x.
Proof. intros x Hx. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Section CB2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).
Hypothesis ORlc : shz_or RT Σ Z_LENGTH_CODE 256.

Definition cbA_S2_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV BV0 : Z) (dist lc code : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x8 x14 x21 w m',
    ms' = MS (acbR L LT DT sx x1 x6 (wz (code * 4)) x8 x14 x21 (wz dist) (wz lc) (wz code) (wz BV) sp gp tp) F (wz CB_S3A) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD w (wz BV0) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma cbA_S2 : forall (s : deflate_state) (lfc ldl : arr) (LT DT sx lc dist code V l pT nT : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x6 x7 x8 x14 x21 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  code = arr_get length_code_a lc -> V = arr_get lfc (code + 257) -> l = arr_get ldl (code + 257) ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m LT lfc ldl 286 -> 0 <= lc < 256 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT ->
  0 <= V < 65536 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (cbA_S2_post L wsG hsG lbG s LT DT sx (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) BV dist lc code sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 (wz dist) (wz lc) x26 x27 sp gp tp) F (wz CB_S2) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY ORlc GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros Ecode EV El EMH HBB MI MU WM AM RDL Rlc RLT1 RLT2 ALT ORT RT1 RT2 RV Rl RBV RPD ROOM. unfold acbR, CB_S2.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). clear Rw Rp Rh RS.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
  open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI (code + 257) ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  pose proof (u8ro_read asegs m Z_LENGTH_CODE (av8 length_code_a 256) lc _ (wa (Z_LENGTH_CODE + lc)) (rod_length_code m MI)
                (av8_nth length_code_a 256 lc ltac:(lia)) ltac:(lia) eq_refl) as RDlc. rewrite <- Ecode in RDlc.
  unfold Z_LENGTH_CODE in *.
  zstep. zstep. zstep.

  ck3. sl. zsb. rewrite (bv8_small code) by lia.
  zs2. shl_norm. zstep. zstep.

  ck3. sl. zstep. zs. rewrite (zx16_small l) by lia. sl.
  zstep. ck3. zs. sl. zstep. zs. rewrite (zx16_small V) by lia. sl.

  clear Ecode EV El.
  zs. zs. zs. zs.
  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs. zstep. br_cases K.
  -
    zs2. reg_as (BV + l) (BV + l).

    apply evt_done. unfold cbA_S2_post, acbR, CB_S3A, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 7 eexists.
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
    zstep. sl. zs. zs2. zs.

    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.

    reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold cbA_S2_post, acbR, CB_S3A, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 7 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition cbA_S3a_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (dist lc code : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x8 x14 x21 w m',
    ms' = MS (acbR L LT DT sx x1 (wz (Z_EXTRA_LBITS + code * 4)) (wz (code * 4)) x8 x14 x21 (wz dist) (wz lc) (wz code) (wz BV) sp gp tp) F (wz CB_S3B) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma cbA_S3a : forall (s : deflate_state) (LT DT sx lc dist code : Z) (PB : arr) (PD BB BV BV0 : Z) (wbb : word) (m0 : mem)
    (x1 x6 x8 x14 x21 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV0) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  shz_or RT Σ Z_EXTRA_LBITS 112 -> 0 <= code <= 28 -> 0 <= BV <= 32 ->
  evt asegs (cbA_S3a_post L wsG hsG lbG s LT DT sx PB PD BB BV dist lc code sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 (wz (code * 4)) x8 x14 x21 (wz dist) (wz lc) (wz code) (wz BV) sp gp tp) F (wz CB_S3A) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM ORxl Rcode RBV. unfold acbR, CB_S3A.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). clear Rw Rp Rh RS.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  zstep. sl. zs.
  zstep. zstep. zstep.

  destruct (Z_lt_le_dec code 28) as [C27|C28].
  -
    unfold Z_EXTRA_LBITS in ORxl. ck3. sl.

    apply evt_done. unfold cbA_S3a_post, acbR, CB_S3B, Z_EXTRA_LBITS. do 6 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact HBB].
  -
    assert (Ec : code = 28) by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (proj1 (List.Forall_forall _ _) (af_acc_lits RT AF Σ mm (AM mm MU WM)) _ acc_lits_extra_lbits) as ACC end.
    cbn [fst snd] in ACC. destruct (ACC 115 ltac:(lia)) as (b & HB & OK). clear ACC.
    unfold Z_EXTRA_LBITS in *.
    assert (Hb8 : bv_unsigned b < 8) by (destruct OK as [H0|(H1 & H2)]; [rewrite H0| ]; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (u8ro_read asegs mm (shad (145248 + 115)) [b] 0 b (wz (Z.shiftr (145248 + code * 4) 3 + SHB)) HB eq_refl ltac:(lia)
                    ltac:(unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; rewrite Ec; reflexivity)) as HR end.

    zstep. zstep. zstep. rewrite (sxb_small b) by lia.

    zstep. destruct OK as [H0|(H1 & H2)].
    + rewrite H0. if_false.
      apply evt_done. unfold cbA_S3a_post, acbR, CB_S3B. do 6 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact HBB].
    + pose proof (bv_unsigned_in_range 8 b) as Rb8. unfold bv_modulus in Rb8.
      replace (negb (bv_eqb (wz (bv_unsigned b)) (wz 0))) with true by (symmetry; apply Bool.negb_true_iff; unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
      cbv iota.
      zstep. rewrite land7 by lia. replace ((145248 + code * 4) mod 8) with 0 by (rewrite Ec; reflexivity). zstep.
      replace ((145248 + 115) mod 8) with 3 in H2 by reflexivity.

      zstep. ifT_s.

      apply evt_done. unfold cbA_S3a_post, acbR, CB_S3B. do 6 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact HBB].
Qed.

Definition cbA_S3b_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (dist lc : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x7 x8 x14 x21 x26 x27 w m',
    ms' = MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 (wz dist) (wz lc) x26 x27 sp gp tp) F (wz CB_S4) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma cbA_S3b : forall (s : deflate_state) (LT DT sx lc dist code V l : Z) (X : bool) (PB : arr) (PD BB BV : Z) (w : word) (m0 : mem)
    (x1 x8 x14 x21 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  code = arr_get length_code_a lc -> V = lc - arr_get base_length_a code -> l = arr_get extra_lbits_a code -> X = (8 <=? code) && (code <=? 27) ->
  EM m L wsG hsG lbG s PB PD w (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  shz_or RT Σ Z_BASE_LENGTH 112 -> 0 <= lc < 256 ->
  0 <= BV <= 16 -> 0 <= PD -> (X = true -> 16 - l < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (cbA_S3b_post L wsG hsG lbG s LT DT sx (if X then sbF_PB PB PD BB BV V l else PB) (if X then sbF_PD PD BV l else PD)
                (if X then sbF_BB BB BV V l else BB) (if X then sbF_BV BV l else BV) dist lc sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 (wz (Z_EXTRA_LBITS + code * 4)) (wz (code * 4)) x8 x14 x21 (wz dist) (wz lc) (wz code) (wz BV) sp gp tp) F (wz CB_S3B) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros Ecode EV El EX EMH HW MI MU WM AM ORbl Rlc RBV RPD ROOM. unfold acbR, CB_S3B.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). clear Rw Rp Rh RS.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
  pose proof (extra_lbits_facts code Rcode) as (Rex & Rbase & _). rewrite <- El in Rex.
  pose proof (length_base_le lc Rlc) as RVlo. rewrite <- Ecode in RVlo.
  open_EM EMH.
  pose proof (u32ro_read m Z_BASE_LENGTH (av32 base_length_a 29) code _ (wa (Z_BASE_LENGTH + 4 * code)) (rod_base_length m MI)
              (av32_nth base_length_a 29 code ltac:(lia)) ltac:(lia) eq_refl) as RDb.
  pose proof (u32ro_read m Z_EXTRA_LBITS (av32 extra_lbits_a 29) code _ (wa (Z_EXTRA_LBITS + 4 * code)) (rod_extra_lbits m MI)
              (av32_nth extra_lbits_a 29 code ltac:(lia)) ltac:(lia) eq_refl) as RDe.
  rewrite <- El in RDe. unfold Z_BASE_LENGTH, Z_EXTRA_LBITS in *.
  zstep. zstep. zstep. rewrite cb_range_test by lia. rewrite <- EX.
  destruct X.
  -
    cbn [negb].
    assert (CX : 8 <= code <= 27) by (symmetry in EX; apply andb_true_iff in EX; rewrite !Z.leb_le in EX; lia).
    zstep. zstep. zstep.

    ck3. zs. sl. zs.
    assert (RV : 0 <= V < 256) by lia.
    zs2. zs2. rewrite <- EV.

    clear Ecode EV El.
    zstep. br_cases K.
    +
      zstep. sl. zs. zs. zs.
      sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW).
      zs. zs. reg_as (l + BV) (BV + l). zstep. sl. zs.

      apply evt_done. unfold cbA_S3b_post, acbR, CB_S4, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 10 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend| exact LO].
    +
      zstep. sl. zs. zs. zs.
      sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW).
      zstep. zs. zstep. zstep. sl.

      ck3. sl. zs. zs. zs. zs. zs.
      first [ assert (RPD2 : PD + 2 <= 4 * lbG) by (apply ROOM; lia) | assert (RPD2 : PD + 2 <= 4 * lbG) by (apply ROOM; [reflexivity| lia]) | idtac ].
      ck3. sl.
      try hidec HW. try hidec HBB. try hidec LO.
      pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
      zs. zs. zs. zs. zs.
      ck3. rd_c2 GD 55%nat 1. zsb. sl.

      pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
      zstep. sl. zs. zs2. rewrite (land16_small V) by lia. zs2. zs.

      zs2. rewrite srlw_val16 by lia.
      pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
      zs. zs. zstep. zstep. sl. zs.

      reg_as (l + BV + -16) (BV + l - 16).
      apply evt_done. unfold cbA_S3b_post, acbR, CB_S4, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 10 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
  -
    cbn [negb].

    apply evt_done. unfold cbA_S3b_post, acbR, CB_S4. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact HW].

Qed.
End CB2.
Arguments cbA_S2_post : clear implicits.
Arguments cbA_S3a_post : clear implicits.
Arguments cbA_S3b_post : clear implicits.

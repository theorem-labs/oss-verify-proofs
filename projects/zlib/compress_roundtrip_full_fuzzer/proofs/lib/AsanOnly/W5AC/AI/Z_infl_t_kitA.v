(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_t_kitA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_t_kitA.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.Inftrees
  ubsan_halts.Z.ItableModel ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeTY
  ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_itab_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma rod_orderA : forall m, mem_inv asegs m -> bytes_at asegs m ZA_ORDER (u16s (av16 order_a 19)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_ORDER; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma order_rdA : forall m i a, mem_inv asegs m -> 0 <= i < 19 -> a = wa (ZA_ORDER + 2 * i) ->
  ov_read_bytes asegs m a 2 = Some (le2 (wz (arr_get order_a i))).
Proof.
  intros m i a MI Hi ->. eapply u16ro_read; [exact (rod_orderA m MI)| apply av16_nth; exact Hi| lia| reflexivity].
Qed.

Section TK.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma order_acc : forall Σ (m : mem), ART RT Σ m -> acc asegs m ZA_ORDER 38.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_ORDER, 38) ltac:(unfold ACC_LITS, ZA_ORDER; cbn; repeat (first [left; reflexivity| right]))) as A1.
  exact A1.
Qed.
Lemma zsh_order : forall Σ (m : mem), ART RT Σ m -> zsh asegs m ZA_ORDER 4.
Proof.
  intros Σ m HA. apply (zsh_of_acc m ZA_ORDER 4); [reflexivity| unfold ZA_ORDER; lia| unfold ZA_ORDER; cbn; lia|].
  apply (acc_sub asegs m ZA_ORDER 38); [exact (order_acc Σ m HA)| lia| cbn; lia].
Qed.

Lemma order_granule : forall Σ (m : mem) k, ART RT Σ m -> 0 <= k < 19 ->
  exists b : byte, ov_read_bytes asegs m (wz (Z.shiftr (ZA_ORDER + 2 * k) 3 + SHB)) 1 = Some [b]
    /\ bv_unsigned b < 8 /\ (bv_unsigned b = 0 \/ (0 < bv_unsigned b /\ (ZA_ORDER + 2 * k) mod 8 + 1 < bv_unsigned b)).
Proof.
  intros Σ m k HA Hk.
  destruct (Z_lt_le_dec k 16) as [LT|GE].
  - exists (Z_to_bv 8 0). split; [| rewrite Z_to_bv_small by (unfold bv_modulus; cbn; lia); lia].
    apply (shz_rdS asegs m ZA_ORDER 4 (ZA_ORDER + 2 * k) _ (zsh_order Σ m HA)); [reflexivity| unfold ZA_ORDER; lia| unfold ZA_ORDER; cbn; lia| reflexivity].
  - destruct (order_acc Σ m HA (2 * k + 1) ltac:(lia)) as (b & BY & SHOK).
    assert (E8 : shad (ZA_ORDER + (2 * k + 1)) = Z.shiftr (ZA_ORDER + 2 * k) 3 + SHB).
    { unfold shad. rewrite Z.shiftr_div_pow2 by lia. unfold ZA_ORDER. Z.div_mod_to_equations. lia. }
    exists b. split.
    + apply (u8ro_read asegs m (Z.shiftr (ZA_ORDER + 2 * k) 3 + SHB) [b] 0 b); [rewrite <- E8; exact BY| reflexivity| lia| unfold wa; f_equal; lia].
    + unfold sh_ok in SHOK. replace ((ZA_ORDER + (2 * k + 1)) mod 8) with ((ZA_ORDER + 2 * k) mod 8 + 1) in SHOK by (unfold ZA_ORDER; Z.div_mod_to_equations; lia).
      split; [destruct SHOK as [H|H]; lia| destruct SHOK as [H|H]; [left; exact H| right; lia]].
Qed.

Lemma ienvA_of_ix : forall X Σ (m : mem) s,
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> mem_inv asegs m -> stk asegs m (ix_lo X) (ix_spb X) -> zsh asegs m (il_S (ix_L X)) 14 ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] the window's size is the call's *)
  ienvA RT Σ m (ix_L X) s (ix_spb X) (ix_lo X).
Proof.
  intros X Σ m s XO HS HA MI STK ZSH Pwin Pwb. pose proof HS as (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt.
  pose proof (xo_state _ XO) as (_ & _ & _ & INs). destruct (xo_sf _ XO) as (INf & G1 & G2).
  constructor.
  - exact HA. - exact MI. - exact STK.
  - rewrite SP0; clear - XSt; lia.
  - clear - XSt; ul.
  - clear - XSt; Z.div_mod_to_equations; lia.
  - rewrite SP0; clear - XSt; lia.
  - intros e He. rewrite LV. unfold ichunks in He. apply in_app_or in He. destruct He as [He|[He|[]]].
    + destruct (is_window_blk s) eqn:EW; [| destruct He]. destruct He as [<-|[]].
      unfold iwsz. rewrite (Pwb ltac:(discriminate)).   (* [N4a] (destruct generalized Pwb to Some b <> None) *)
      exact (proj1 (proj2 (proj2 (proj2 (xo_win _ XO (Pwin ltac:(discriminate))))))).
    + rewrite <- He. exact INs.
  - exists (ix_sf X), (ix_sk X). rewrite FRS. unfold ix_frames. split; [right; exact INf| split; [exact G1| exact G2]].
  - exact ZSH.
  - rewrite FRS. pose proof (xo_frames _ XO) as XF. clear - XF. unfold ix_frames, FRAMES_MAX in *. cbn [length] in *. lia.
Qed.

Lemma IMEMK_after_call : forall X Σ Σ' s s' c r (m m' : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> IMEMK X (mkW s c r) m ->
  rt_after RT Σ' (ix_spb X) (ix_lo X) m m' ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) (itab_W (ix_L X) (ix_lo X) (ix_spb X)) m m' ->
  IST haII asegs m' (ix_L X) s' -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  IMEMK X (mkW s' c r) m' /\ ART RT Σ' m'.
Proof.
  intros X Σ Σ' s s' c r m m' XO HS HA HM (ART' & MI' & WM' & STK') PRES ST' PR.
  pose proof HM as ((r0 & j0 & j112 & j512 & j520 & EQS & FRM) & [SAV1 (jg & SAV2)] & (HDR & (hb & HB) & SHF) & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & FAs & FS & _). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & STOP & SAs & SSH & _).
  pose proof (shad_range (ix_Fr X) ltac:(clear - F0 FLO XSt; ul)) as SRF. pose proof (shad_range (il_S (ix_L X)) ltac:(clear - S0 SLO XSt; ul)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.
  pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_no _ XO) as XNo. pose proof (xo_ni _ XO) as XNi.
  pose proof (xo_is _ XO) as XIS. pose proof (xo_os _ XO) as XOS. unfold apart in XIS, XOS.
  destruct (xo_sf _ XO) as (INf & G1 & G2). pose proof HS as (LV & FRS & SP0).
  unfold apart, sh_apart in FAs, FS, SAs, SSH.
  destruct (xo_nich _ XO) as (pi & ki & INpi & PI1 & PI2 & _). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _).
  pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) G1) as SM1.
  pose proof (shad_mono (il_S (ix_L X) + 8 * 14) (ix_sf X + fs_size (ix_sk X)) ltac:(clear - G2; lia)) as SM2. rewrite (shad_add8 (il_S (ix_L X)) 14 S8) in SM2.
  pose proof (fs_size_nonneg (ix_sk X)) as FSN.
  pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FL).
  assert (AGC : forall P : Z -> Prop,
    (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) x /\ ~ (ix_lo X <= x < ix_spb X) /\ ~ (il_As (ix_L X) <= x < il_As (ix_L X) + ZI_SIZE)) -> agree_on P m m').
  { intros P HP. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx. destruct (HP x Hx) as (A1 & A2 & A3). split; [exact A1|]. unfold itab_W. cbn [outside]. split; [exact A2| split; [exact A3| exact I]]. }
  rewrite LV, FRS in AGC. unfold ix_frames in AGC.
  assert (FRM' : rw_cells asegs m' (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j112 j512 j520)).
  { apply (D_kit.rw_cells_agree asegs m m' _ _ FRM); [| exact WM']. apply AGC.
    intros x Hx. unfold iframe_cells, islots in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO. split; [left; ul| lia]. }
  assert (SAV' : isaved X m').
  { split; [| exists jg]; [apply (D_kit.rw_cells_agree asegs m m' _ _ SAV1); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SAV2); [| exact WM']]; apply AGC; intros x Hx.
    - unfold isaved_cells, isaved_regs in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO. split; [left; ul| lia].
    - cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by (clear - XSt; lia). clear - Hx XSt AsLO. split; [left; ul| lia]. }
  assert (FAK' : ifake X m').
  { split; [| split; [exists hb|]];
    [apply (D_kit.rw_cells_agree asegs m m' _ _ HDR); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ HB); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SHF); [| exact WM']];
    apply AGC; intros x Hx; cbn [cells_size csize Nat.add] in Hx.
    - clear - Hx FAs FLO. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - clear - Hx FAs FLO. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - unfold ifake_sh in Hx. cbn [cells_size csize Nat.add] in Hx.
      assert (E64 : shad (ix_Fr X + fs_size 0) = shad (ix_Fr X) + 8).
      { change (fs_size 0) with 64. rewrite (shad_add (ix_Fr X) 64) by (clear - F32; Z.div_mod_to_equations; lia). reflexivity. }
      clear - Hx FSA SRF E64 XSt. split; [right; right; right; right; exists (ix_Fr X), 0%nat; split; [left; reflexivity| rewrite E64; lia]| split; [ul| lia]]. }
  assert (ZS' : izs haII asegs m' (ix_L X) c).
  { apply (izs_agree haII asegs m m' (ix_L X) c ZS). intros a Ha.
    apply (AGC (fun x => il_S (ix_L X) <= x < il_S (ix_L X) + 112)); [| unfold wa; rewrite unsigned_lit by (clear - Ha S0 SLO XSt; ul); exact Ha].
    intros x Hx. clear - Hx G1 G2 FSN INf SLO SAs. split; [right; right; right; left; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| lia]. }
  assert (ZSH' : zsh asegs m' (il_S (ix_L X)) 14).
  { apply (zsh_agree asegs m m' _ _ ZSH). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha SRS; rewrite unsigned_lit by lia; reflexivity).
    apply (AGC (fun x => shad (il_S (ix_L X)) <= x < shad (il_S (ix_L X)) + 14)); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx SM1 SM2 G1 G2 FSN INf SSH SRS XSt.
    split; [right; right; right; right; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| split; [ul| lia]]. }
  assert (IN' : iin m' X).
  { unfold iin in *. apply (bytes_at_agree asegs m m' _ _ IN). rewrite av8_length, Z2Nat.id by (clear - XNi; lia). intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNi XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NI (ix_L X) <= x < il_NI (ix_L X) + arr_len (ix_input X))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INpi PI1 PI2 XNi XIS.
    split; [right; right; left; exists pi, ki; split; [exact INpi| lia]| lia]. }
  assert (OUT' : iout m' (ix_L X) (ix_rest0 X) c (ir_put r)).
  { unfold iout in *. apply (u8arr_agree asegs m m' _ _ OUT). rewrite Z_infl_defs.iout_bytes_length by exact PR. intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNo XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NO (ix_L X) <= x < il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INq Q1 Q2 XNo XOS.
    destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];
      [split; [right; right; left; exists q, l; split; [exact INq| lia]| lia]
      | split; [right; right; right; left; exists fq, kq; split; [right; exact INfq| lia]| lia]]. }
  assert (CPA' : agree_on (CP X) (ix_m0 X) m').
  { apply (agree_trans _ _ m m'); [exact CPA|]. apply AGC. intros x HCP. pose proof HCP as [HC HO]. split; [| split].
    - eapply (aclient_mono _ _ _ _ _ _ x HC); [intros e He; first [exact He| rewrite LV; exact He| rewrite <- LV; exact He]| intros e He; right; exact He| clear - XSt; lia].
    - pose proof (CP_low RT AF X Σ m x XO HS HA HCP) as K. clear - K XSt. lia.
    - unfold ix_W in HO. cbn [outside] in HO. exact (proj1 (proj2 HO)). }
  split; [| exact ART'].
  split; [exists r0, j0, j112, j512, j520; split; [exact EQS| exact FRM']|].
  split; [exact SAV'|]. split; [exact FAK'|]. split; [exact STK'|]. split; [split; [exact ZS'| exact ST']|].
  split; [exact ZSH'|]. split; [exact IN'|]. split; [exact OUT'|]. split; [exact MI'|]. split; [exact CPA'| exact (wmono_trans asegs _ m m' WM0 WM')].
Qed.

Lemma IMEM_after_call : forall X Σ Σ' s s' c r (m m' : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> IMEM X (mkW s c r) m ->
  rt_after RT Σ' (ix_spb X) (ix_lo X) m m' ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) (itab_W (ix_L X) (ix_lo X) (ix_spb X)) m m' ->
  IST haII asegs m' (ix_L X) s' -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  IMEM X (mkW s' c r) m' /\ ART RT Σ' m'.
Proof.
  intros X Σ Σ' s s' c r m m' XO HS HA HM (ART' & MI' & WM' & STK') PRES ST' PR.
  pose proof HM as ((j0 & j112 & j512 & j520 & FRM) & [SAV1 (jg & SAV2)] & (HDR & (hb & HB) & SHF) & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & FAs & FS & _). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & STOP & SAs & SSH & _).
  pose proof (shad_range (ix_Fr X) ltac:(clear - F0 FLO XSt; ul)) as SRF. pose proof (shad_range (il_S (ix_L X)) ltac:(clear - S0 SLO XSt; ul)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.
  pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_no _ XO) as XNo. pose proof (xo_ni _ XO) as XNi.
  pose proof (xo_is _ XO) as XIS. pose proof (xo_os _ XO) as XOS. unfold apart in XIS, XOS.
  destruct (xo_sf _ XO) as (INf & G1 & G2). pose proof HS as (LV & FRS & SP0).
  unfold apart, sh_apart in FAs, FS, SAs, SSH.
  destruct (xo_nich _ XO) as (pi & ki & INpi & PI1 & PI2 & _). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _).
  pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) G1) as SM1.
  pose proof (shad_mono (il_S (ix_L X) + 8 * 14) (ix_sf X + fs_size (ix_sk X)) ltac:(clear - G2; lia)) as SM2. rewrite (shad_add8 (il_S (ix_L X)) 14 S8) in SM2.
  pose proof (fs_size_nonneg (ix_sk X)) as FSN.
  pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FL).
  assert (AGC : forall P : Z -> Prop,
    (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) x /\ ~ (ix_lo X <= x < ix_spb X) /\ ~ (il_As (ix_L X) <= x < il_As (ix_L X) + ZI_SIZE)) -> agree_on P m m').
  { intros P HP. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx. destruct (HP x Hx) as (A1 & A2 & A3). split; [exact A1|]. unfold itab_W. cbn [outside]. split; [exact A2| split; [exact A3| exact I]]. }
  rewrite LV, FRS in AGC. unfold ix_frames in AGC.
  assert (FRM' : rw_cells asegs m' (ix_spb X) (iframe_cells X r (wz (ir_ret r)) j0 j112 j512 j520)).
  { apply (D_kit.rw_cells_agree asegs m m' _ _ FRM); [| exact WM']. apply AGC.
    intros x Hx. unfold iframe_cells, islots in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO. split; [left; ul| lia]. }
  assert (SAV' : isaved X m').
  { split; [| exists jg]; [apply (D_kit.rw_cells_agree asegs m m' _ _ SAV1); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SAV2); [| exact WM']]; apply AGC; intros x Hx.
    - unfold isaved_cells, isaved_regs in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO. split; [left; ul| lia].
    - cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by (clear - XSt; lia). clear - Hx XSt AsLO. split; [left; ul| lia]. }
  assert (FAK' : ifake X m').
  { split; [| split; [exists hb|]];
    [apply (D_kit.rw_cells_agree asegs m m' _ _ HDR); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ HB); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SHF); [| exact WM']];
    apply AGC; intros x Hx; cbn [cells_size csize Nat.add] in Hx.
    - clear - Hx FAs FLO. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - clear - Hx FAs FLO. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - unfold ifake_sh in Hx. cbn [cells_size csize Nat.add] in Hx.
      assert (E64 : shad (ix_Fr X + fs_size 0) = shad (ix_Fr X) + 8).
      { change (fs_size 0) with 64. rewrite (shad_add (ix_Fr X) 64) by (clear - F32; Z.div_mod_to_equations; lia). reflexivity. }
      clear - Hx FSA SRF E64 XSt. split; [right; right; right; right; exists (ix_Fr X), 0%nat; split; [left; reflexivity| rewrite E64; lia]| split; [ul| lia]]. }
  assert (ZS' : izs haII asegs m' (ix_L X) c).
  { apply (izs_agree haII asegs m m' (ix_L X) c ZS). intros a Ha.
    apply (AGC (fun x => il_S (ix_L X) <= x < il_S (ix_L X) + 112)); [| unfold wa; rewrite unsigned_lit by (clear - Ha S0 SLO XSt; ul); exact Ha].
    intros x Hx. clear - Hx G1 G2 FSN INf SLO SAs. split; [right; right; right; left; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| lia]. }
  assert (ZSH' : zsh asegs m' (il_S (ix_L X)) 14).
  { apply (zsh_agree asegs m m' _ _ ZSH). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha SRS; rewrite unsigned_lit by lia; reflexivity).
    apply (AGC (fun x => shad (il_S (ix_L X)) <= x < shad (il_S (ix_L X)) + 14)); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx SM1 SM2 G1 G2 FSN INf SSH SRS XSt.
    split; [right; right; right; right; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| split; [ul| lia]]. }
  assert (IN' : iin m' X).
  { unfold iin in *. apply (bytes_at_agree asegs m m' _ _ IN). rewrite av8_length, Z2Nat.id by (clear - XNi; lia). intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNi XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NI (ix_L X) <= x < il_NI (ix_L X) + arr_len (ix_input X))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INpi PI1 PI2 XNi XIS.
    split; [right; right; left; exists pi, ki; split; [exact INpi| lia]| lia]. }
  assert (OUT' : iout m' (ix_L X) (ix_rest0 X) c (ir_put r)).
  { unfold iout in *. apply (u8arr_agree asegs m m' _ _ OUT). rewrite Z_infl_defs.iout_bytes_length by exact PR. intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNo XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NO (ix_L X) <= x < il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INq Q1 Q2 XNo XOS.
    destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];
      [split; [right; right; left; exists q, l; split; [exact INq| lia]| lia]
      | split; [right; right; right; left; exists fq, kq; split; [right; exact INfq| lia]| lia]]. }
  assert (CPA' : agree_on (CP X) (ix_m0 X) m').
  { apply (agree_trans _ _ m m'); [exact CPA|]. apply AGC. intros x HCP. pose proof HCP as [HC HO]. split; [| split].
    - eapply (aclient_mono _ _ _ _ _ _ x HC); [intros e He; first [exact He| rewrite LV; exact He| rewrite <- LV; exact He]| intros e He; right; exact He| clear - XSt; lia].
    - pose proof (CP_low RT AF X Σ m x XO HS HA HCP) as K. clear - K XSt. lia.
    - unfold ix_W in HO. cbn [outside] in HO. exact (proj1 (proj2 HO)). }
  split; [| exact ART'].
  split; [exists j0, j112, j512, j520; exact FRM'|].
  split; [exact SAV'|]. split; [exact FAK'|]. split; [exact STK'|]. split; [split; [exact ZS'| exact ST']|].
  split; [exact ZSH'|]. split; [exact IN'|]. split; [exact OUT'|]. split; [exact MI'|]. split; [exact CPA'| exact (wmono_trans asegs _ m m' WM0 WM')].
Qed.

(* [A14] g-residue 11-11: no t2 home at CODELENS's entry: 1.4's LENLENS exit to CODELENS (       ..       ) reloads
   ra / a0 / t5 / t4 / t6 after inflate_table but not t2, and CODELENS uses t2 as a temp *)
Definition CLE (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r)
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h31 q = wz (il_As (ix_L X) + 108).
Lemma CLE_of_hhome : forall X r q, hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) -> CLE X r q.
Proof. intros X r q (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29) E26. unfold CLE. repeat split; assumption. Qed.

Definition lenlens_coreA (flush : Z) : Prop := forall X w Σ PMc q ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  ILOOPk RT X w Σ PC_LENLENS q ms -> hhome X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATI X w -> is_mode (w_s w) = LENLENS -> 0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' 0 /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm_LENLENS ivar_ref flush w) ms' /\ PATI X (wof (arm_LENLENS ivar_ref flush w))) cf).

Definition codelens_coreA (flush : Z) : Prop := forall X w Σ PMc q ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  ILOOPk RT X w Σ PC_CODELENS q ms -> CLE X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATI X w -> is_mode (w_s w) = CODELENS -> 0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' 0 /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm_CODELENS ivar_ref flush w) ms' /\ PATI X (wof (arm_CODELENS ivar_ref flush w))) cf).
End TK.

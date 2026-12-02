(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel ZProg RefDeflSafeI5b HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat ZPat ZApiOk DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_zrdA Z_dresetA Z_dresetA2 Z_dresetA3 Z_dresetA4 I_lkit D_rlkit Zg_dresetGA Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzWA Require Import WA_RKeep WA_DReset WA_DInit2m WA_DInit2 WA_DInit2a WA_DInit2b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzWA Require WA_DResetBr14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RetF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.

(** at wrap >= 0 deflateResetKeep does not negate *)
Lemma rk_wrap_pos : forall s, 0 <= ds_wrap s -> rk_wrap s = s.
Proof. intros s H. unfold rk_wrap. replace (ds_wrap s <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.

(** the stream after deflateInit2_ at wrap 2: adler = crc32(0, NULL, 0) = 0 (P.Zg_dinit_modelG's [zsG] has 1) *)
Definition zsG2 : zstrm := mkZS 0 0 0 2 MSG_NULL.

(** The five blocks' junk bytes as the model's per-block fresh contents. *)
Definition G5 (jks jkw jkp jkh jkb : list byte) (k : N) : Z -> Z :=
  match k with 0%N => orc jks | 1%N => orc jkw | 2%N => orc jkp | 3%N => orc jkh | _ => orc jkb end.

Section ApiGZ.
Variable RT : rt_sig.

Definition za_envG (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo (bv_unsigned sp)
  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + ZA_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= rt_ceil RT Σ
  /\ (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat.

Definition strm_okG (Σ : rts RT) (m : mem) (S : Z) : Prop :=
  S mod 8 = 0 /\ ZA_SEGTOP <= S /\ (S + 112 <= shad 0 \/ shad USTACK_TOP <= S)
  /\ shome (rt_live RT Σ) (rt_frames RT Σ) [] S /\ acc asegs m S ZS_SIZEOF.

(** A.Zg_dinit_ifaceGA's [deflateInit_cpsG] for gz_init's call: deflateInit2_ with method 8, windowBits 31,
    memLevel 8, the level lv (-1..9) and strategy st *)
Definition deflateInit2_cpsGZ (lv st V : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wint lv -> a2 = wz 8 -> a3 = wz 31 -> a4 = wz 8 -> a5 = wz st -> a6 = wz V -> a7 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_okG Σ m S -> za_envG Σ m sp lo -> LIB_A m ->
  ro_cells asegs m V [C1 (Z_to_bv 8 49)] -> acc asegs m V 1 ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZA_DINITG_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DEFLATE_INIT2 m)))
    (fun c => exists (Σ' : rts RT) (As Aw Ap Ah Ab : Z) (jks jkw jkp jkh jkb : list byte),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ DREPq haI asegs m' (Z_drep.mkDL S As Aw Ap Ah Ab 0 0) (dinitG2_of (G5 jks jkw jkp jkh jkb) (lvz lv) st) zsG2) c
       /\ rt_live RT Σ' = d_chunks As Aw Ap Ah Ab ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ - ZA_DINITG_COST <= rt_credit RT Σ'
       /\ length jks = Z.to_nat 5968 /\ length jkw = Z.to_nat 65536 /\ length jkp = Z.to_nat 65536
       /\ length jkh = Z.to_nat 65536 /\ length jkb = Z.to_nat 65536
       /\ As mod 16 = 0 /\ Aw mod 16 = 0 /\ Ap mod 16 = 0 /\ Ah mod 16 = 0 /\ Ab mod 16 = 0
       (* zlib 1.4's zmemzero is visible in the post: the state's junk is its first 8 bytes then zeros (the
          proof's witness is [jks14 jks0]).  The plain 1.4 model's deflateInit2 reads the fresh state as [zero_past8 j0]
          (GzW/DInstance.gd_init2_of), so the ASan instances (minigzip's cpD_ginit, the A view's D_instGFacts) need it. *)
       /\ jks = firstn 8 jks ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)).

End ApiGZ.

Lemma za_env_of_call : forall (RT : rt_sig) (Σ : rts RT) (m : mem) (sp : word) (lo : Z),
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> lo + ZA_STACK <= bv_unsigned sp ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat ->
  za_envG RT Σ m sp lo.
Proof.
  intros RT Σ m sp lo HA MI (ST & LO & _ & TOP & AL) HS HC HF.
  exact (conj HA (conj MI (conj ST (conj LO (conj HS (conj TOP (conj AL (conj HC HF)))))))).
Qed.

Section Fresh.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Lemma apart_of_ncl : forall S A n, (forall x, S <= x < S + 112 -> ~ (A <= x < A + n)) -> 0 < n -> apart S 112 A n.
Proof.
  intros S A n H Hn. unfold apart. destruct (Z_le_gt_dec (S + 112) A) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (A + n) S) as [L'|L']; [right; exact L'|]. exfalso. apply (H (Z.max S A)); lia.
Qed.

Lemma fresh_chunk_nclient : forall Σ1 (m : mem) A n live sp a,
  ART RT Σ1 m -> rt_live RT Σ1 = (A, n) :: live -> A + n <= sp ->
  aclient live (rt_frames RT Σ1) sp a -> ~ (A <= a < A + n).
Proof using AF.
  intros Σ1 m A n live sp a HA LV LE H. assert (INA : In (A, n) (rt_live RT Σ1)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ1 m A n HA INA) as (R0 & R1 & R2).
  destruct H as [H|[H|[H|[H|H]]]].
  - lia.
  - pose proof (client_static_range a H). lia.
  - destruct H as (p & k & Hin & Hx). pose proof (af_live_disj RT AF Σ1 m A n p k [] live HA LV Hin). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ1 m f k HA Hin) as (_ & _ & _ & FL). pose proof (FL A n INA). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (proj1 (af_fshadow_apart RT AF Σ1 m f k HA Hin) A n INA). lia.
Qed.
End Fresh.

Lemma recast_A0 : forall (m : mem) As jks, rw_cells asegs m As [CB (Z.to_nat 5968) jks] ->
  rw_cells asegs m As (diA0 (orc jks) jks (jw jks 0) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)).
Proof. intros m As jks H. unfold diA0. exact (recast_A asegs m As jks 0%N dinit_cs H). Qed.
(* A/ZG_dinit_kit's 1.4 recast_D reads the block after deflateInit2_'s zmemzero, so it
   takes the zero tail (HZ) *)
Lemma recast_D0 : forall (m : mem) As jks, rw_cells asegs m As [CB (Z.to_nat 5968) jks] ->
  (forall k, 8 <= Z.of_nat k < 5968 -> nth k jks (Z_to_bv 8 0) = Z_to_bv 8 0) -> rw_cells asegs m (As + 5881) (diD0 (orc jks) jks (jw jks 5888)).
Proof. intros m As jks H HZ. unfold diD0. exact (recast_D asegs m As jks 0%N dinit_cs H HZ). Qed.

(** the state block after deflateInit2_'s zmemzero, memset(s + 8, 0, 5960): its first 8 bytes
    kept, the rest zero.  [jks14 jks] is deflateInit2_cpsGZ's jks witness at 1.4 (the post quantifies it). *)
Definition jks14 (jks : list byte) : list byte := firstn 8 jks ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960).

Lemma jks14_len : forall jks, length jks = Z.to_nat 5968 -> length (jks14 jks) = Z.to_nat 5968.
Proof. intros jks H. unfold jks14. rewrite app_length, firstn_length, repeat_length, H. lia. Qed.

Lemma jks14_zero : forall jks, length jks = Z.to_nat 5968 ->
  forall k, 8 <= Z.of_nat k < 5968 -> nth k (jks14 jks) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof. intros jks H k Hk. unfold jks14. rewrite app_nth2 by (rewrite firstn_length, H; lia). apply nth_repeat. Qed.

Lemma jks14_orc : forall jks, length jks = Z.to_nat 5968 -> forall i, 8 <= i < 5968 -> orc (jks14 jks) i = 0.
Proof. intros jks H i Hi. unfold orc. rewrite (jks14_zero jks H (Z.to_nat i)) by lia. reflexivity. Qed.

Lemma jks14_jw56 : forall jks, length jks = Z.to_nat 5968 -> jw (jks14 jks) 56 = wz 0.
Proof.
  intros jks H. unfold jw, init_u64, init_u32, init_u16. rewrite !(jks14_orc jks H) by lia. reflexivity.
Qed.

Lemma zmemzero_cells : forall (m m' : mem) A jks,
  rw_cells asegs m A [CB (Z.to_nat 5968) jks] -> wmono asegs m m' ->
  agree_on (fun x => A <= x < A + 8) m m' ->
  bytes_at asegs m' (A + 8) (repeat (Z_to_bv 8 0) (Z.to_nat 5960)) ->
  rw_cells asegs m' A [CB (Z.to_nat 5968) (jks14 jks)].
Proof.
  intros m m' A jks H W K BZ.
  assert (LEN : length jks = Z.to_nat 5968) by exact (proj1 (proj1 (proj1 H))).
  assert (LENZ : Z.of_nat (length jks) = 5968) by (rewrite LEN; reflexivity).
  pose proof H as H'. rewrite <- LEN in H'.
  pose proof (cb_subZ asegs m A jks 0 8 H' ltac:(lia) ltac:(lia) ltac:(lia)) as Q1. rewrite Z.add_0_r in Q1.
  pose proof (cb_subZ asegs m A jks 8 5960 H' ltac:(lia) ltac:(lia) ltac:(lia)) as Q2. clear H'.
  assert (P1 : rw_cells asegs m' A [CB (Z.to_nat 8) (sub jks (Z.to_nat 0) (Z.to_nat 8))]).
  { apply (rw_cells_agree_nw asegs m m' _ _ Q1). intros a Ha. apply K. cbn [cells_size csize] in Ha. lia. }
  assert (P2 : rw_cells asegs m' (A + 8) [CB (Z.to_nat 5960) (repeat (Z_to_bv 8 0) (Z.to_nat 5960))]).
  { split; [split|].
    - cbn [cells_wf cell_wf]. split; [apply repeat_length| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BZ.
    - apply (wr_at_transport asegs m m'); [| exact W]. pose proof (proj2 Q2) as WQ. cbn [cells_size csize] in WQ |- *. exact WQ. }
  assert (PM : rw_cells asegs m' A ([CB (Z.to_nat 8) (sub jks (Z.to_nat 0) (Z.to_nat 8))] ++ [CB (Z.to_nat 5960) (repeat (Z_to_bv 8 0) (Z.to_nat 5960))])).
  { apply Zh_kit.rw_cells_app. split; [exact P1|]. cbn [cells_size csize]. replace (A + Z.of_nat (Z.to_nat 8 + 0)) with (A + 8) by lia. exact P2. }
  apply (rw_cells_recastG asegs m' A _ _ PM).
  - cbn [cells_wf cell_wf]. split; [exact (jks14_len jks LEN)| exact I].
  - unfold jks14, sub. cbn [cells_bytes cbytes app skipn]. rewrite ?app_nil_r. reflexivity.
Qed.

Lemma spreG2A_win : forall segs G po lv st (m : mem) L, u8arr segs m (dl_Aw L) (av8 (blk_bytes (G 1%N) 65536) 65536) -> dwin segs m L (spreG2 G po lv st).
Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_prev : forall segs G po lv st (m : mem) L, u16arr segs m (dl_Ap L) (av16 (blk_ush (G 2%N) 32768) 32768) -> dprev segs m L (spreG2 G po lv st).
Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_head : forall segs G po lv st (m : mem) L, u16arr segs m (dl_Ah L) (av16 (blk_ush (G 3%N) 32768) 32768) -> dhead segs m L (spreG2 G po lv st).
Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_pend : forall segs G po lv st (m : mem) L, u8arr segs m (dl_Ab L) (av8 (blk_bytes (G 4%N) 65536) 65536) -> dpend segs m L (spreG2 G po lv st).
Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_lt : forall segs G po lv st (m : mem) L, dlt segs m L (s_raw G) -> dlt segs m L (spreG2 G po lv st).     Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_dt : forall segs G po lv st (m : mem) L, ddt segs m L (s_raw G) -> ddt segs m L (spreG2 G po lv st).     Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_bt : forall segs G po lv st (m : mem) L, dbt segs m L (s_raw G) -> dbt segs m L (spreG2 G po lv st).     Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_blc : forall segs G po lv st (m : mem) L, dblc segs m L (s_raw G) -> dblc segs m L (spreG2 G po lv st).  Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_heap : forall segs G po lv st (m : mem) L, dheap segs m L (s_raw G) -> dheap segs m L (spreG2 G po lv st). Proof. intros segs G po lv st m L H0. exact H0. Qed.
Lemma spreG2A_dep : forall segs G po lv st (m : mem) L, ddep segs m L (s_raw G) -> ddep segs m L (spreG2 G po lv st).  Proof. intros segs G po lv st m L H0. exact H0. Qed.

Section DINITZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MAL : malloc_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis TRINIT : tr_init_cpsA RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem deflateInit2_proofGZ : forall lv st, -1 <= lv <= 9 -> 0 <= st <= 4 -> forall V, 0 < V -> V + 8 <= ZA_SEGTOP -> V mod 8 = 0 -> deflateInit2_cpsGZ RT lv st V.
Proof.
  intros lv st Hlv Hst V HV0 HV1 HV8. unfold deflateInit2_cpsGZ. pose proof (lvz_range lv Hlv) as HlvZ.
  assert (HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0) by (split; [exact HV0| split; [exact HV1| exact HV8]]).
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2 jmsg jstate jrest lo.
  intros FDO MST -> -> -> -> -> -> -> -> -> STRM SOK ENV LIBm VBY VACC LIVB CRED. intros T c Hc Hk.
  destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRM).
  destruct SOK as (S8 & SSEG & SSH & HOME & ACC). unfold ZS_SIZEOF in ACC, STRM. unfold ZA_STACK in LOR.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).

  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (shome_range RT AF Σ m [] S ART0 HOME) as (HS0 & HS1).
  assert (G_LO : lo + 176 <= sp_) by (unfold RT_STACK in *; lia).
  assert (G_LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo) by (unfold ZA_SEGTOP, SEGTOP_A, STACK_WIN, USTACK_TOP in *; lia).
  pose proof (shad_add8 S 14 S8) as SH14. change (8 * 14) with 112 in SH14.
  assert (SEP9 : S + 112 <= shad S \/ shad S + 14 <= S).
  { destruct SSH as [H|H]; [left; pose proof (shad_mono 0 S ltac:(lia)); lia|].
    right. pose proof (shad_mono (S + 112) USTACK_TOP ltac:(unfold USTACK_TOP in *; lia)) as M. lia. }
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU176 : bv_unsigned (wz (sp_ + -176)) = sp_ + -176) by (apply unsigned_lit; lia).

  destruct (zs_tail_recast asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0)]) jrest ltac:(exact STRM)) as (dt & p3 & adl & resv & ZS0). clear STRM.
  rewrite <- app_assoc in ZS0. cbn [app] in ZS0.
  assert (ZSH0 : zsh asegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  pose proof (proj1 (af_got_lib RT AF Σ m ART0)) as GOTL.
  destruct (VACC 0 ltac:(lia)) as (vb & VBSH & VBOK). rewrite Z.add_0_r in VBSH, VBOK. clear VACC.
  assert (VB : ro_cells asegs m (shad V) [C1 vb]).
  { split; [cbn; split; [reflexivity| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact VBSH. }
  assert (VBOK' : bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) by (unfold sh_ok in VBOK; rewrite HV8 in VBOK; lia).

  pose proof (di_w1z S lo sp_ lv st V gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 p3 adl resv G_LO G_LOS G_SPH RS SEP9 Hlv Hst HV
                ra (wz TP_A) t0 t1 t2 t3 t4 t5 t6 F fc m jmsg jstate dt vb ST0 MI0 (af_client_consts RT AF Σ m ART0) GOTL VB VBOK' VBY ZSH0 ZS0) as W.
  rewrite <- ESP in W. unfold di_post1z in W. apply P.Z_dinit_kit.box in SEP9.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x6 & x7 & j0 & j1 & j2 & j3 & j4 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZSH1) & Hc1'). clear Hc1 VB VBSH VBOK VBOK'.
  assert (WC1 : wclient [(lo, sp_); (S, S + 112)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. home_ac. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (LIB1 : LIB_A m1).
  { apply (LIB_A_of_munch m m1 _ LIBm MU1). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }

  assert (CP1 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m1 a = m a).
  { intros a Ha Ho. apply MU1. pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha). cbn [outside]. repeat split; lia. }

  unfold ZA_DINITG_COST in CRED.
  assert (MC : mcost 5968 = 134217728 /\ mcost 65536 = 84934656) by (unfold mcost; split; reflexivity). destruct MC as (MC1 & MC2).
  eapply (cps_realizes asegs _ _ T c1).
  { apply (MAL Σ PMc (wz DI_RA1) (wz (sp_ + -176)) gp (wz TP_A) (wz S) x6 x7 (wz (S + 48)) (wz (S + 64)) (wz 5968) (wz 1) (wz 5968) (wz ZA_ZCALLOC) (wz 8) (wz st) (wz 0) (wz 8)
             s2 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (S + 80)) (wz 2) (wz 15) s7 (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6
             F fc m1 5968 lo FDO MST).
    - lia.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU176. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU176, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DI_RA1; lia). unfold DI_RA1, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ1 & As & Hc2 & LV1 & FRS1 & SP1 & VS1 & CR1 & As0 & As16 & AsT).
  destruct (ASTA_unpack RT Σ1 _ _ c2 Hc2) as (ms2 & (m2a & RS2 & (ART2a & MI2a & WM2a & ST2a) & PRES2a & WRs & ACCs) & Hc2a). clear Hc2.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU176 in ST2a, PRES2a. rewrite (ret_pc_even DI_RA1) in Hc2a by (unfold DI_RA1; lia).

  assert (INs1 : In (As, 5968) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  pose proof (af_live_range RT AF Σ1 m2a As 5968 ART2a INs1) as (_ & AR1 & AR2). rewrite SP1 in AR1.
  assert (RA5 : As + 5968 <= lo) by lia. assert (RA3 : As + 5968 <= 2^47) by (unfold USTACK_TOP in AsT; lia).
  assert (RAs : Box (0 < As /\ As mod 16 = 0 /\ As + 5968 <= 2^47 /\ (As + 5968 <= 0x10000 \/ ZA_SEGTOP <= As) /\ As + 5968 <= lo))
    by (constructor; unfold ZA_SEGTOP, SEGTOP_A in *; repeat split; lia).
  clear AR2.
  assert (NCs : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (As <= a < As + 5968)).
  { intros a Ha. apply (fresh_chunk_nclient RT AF Σ1 m2a As 5968 (rt_live RT Σ) sp_ a ART2a LV1 ltac:(lia)). rewrite FRS1. exact Ha. }
  assert (SEPs : Box (apart S 112 As 5968)).
  { constructor. apply apart_of_ncl; [| lia]. intros x Hx. apply (NCs x). home_ac. }
  assert (HOME1 : shome (rt_live RT Σ1) (rt_frames RT Σ1) [] S) by (apply (shome_mono _ _ _ _ _ _ HOME); home_incl).
  pose proof (shome_shadow_apart RT AF Σ1 m2a [] S As 5968 ART2a HOME1 S8 INs1 ltac:(lia)) as SHAs0.
  assert (SEPzs : Box (sh_apart S As 5968)) by (constructor; unfold sh_apart; rewrite SH14 in SHAs0; lia). clear SHAs0 HOME1.
  destruct (wr_at_rw_CB m2a As 5968 WRs ltac:(lia)) as (jks0 & CBs0).
  pose proof (cells_at_wf _ _ _ _ (proj1 CBs0)) as LKs0. cbn [cells_wf cell_wf] in LKs0. destruct LKs0 as [LKs0 _].
  clear WRs ACCs.

  (* deflateInit2_'s zmemzero, memset(s + 8, 0, 5960) at 0x8bfbc (1.3.1 has none):
     WA_DInit2's di_w2a walks to it, MSET steps it, and di_w2z goes on from its return 0x8bfc0. The block is then one
     junk cell of the zeroed contents [jks14 jks0], the post's jks witness. *)
  pose proof (di_w2a RT AF S lo sp_ (lvz lv) st V gp s2 G_LO G_LOS G_SPH RS (unbox _ SEP9) HlvZ Hst HV As (wz TP_A)
                (unbox _ RAs) (unbox _ SEPs) (unbox _ SEPzs) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s7 s9 u3 u4 u5 u6 F2 fc m2a) as W.
  unfold diR in W.
  walk_cps W c2 Hc2a Σ1 MST. intros c2m Hc2m0. clear Hc2a.
  destruct (ASTA_unpack RT Σ1 _ _ c2m Hc2m0) as (ms2m & -> & Hc2m). clear Hc2m0.
  apply (MSET Σ1 PMc (wz DI_RA1M) (wz (sp_ + -176)) gp (wz TP_A) u0 u1 u2 (wz (S + 48)) (wz (S + 64)) (wz (As + 8)) (wz 0) (wz 5960) b3 b4 b5 b6 b7
           (wz As) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (S + 80)) (wz 2) (wz 15) (wz (As + 8)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB))
           u3 u4 u5 u6 F2 fc m2a (As + 8) 5960 (Z_to_bv 8 0) lo FDO MST).
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + lia.
  + lia.
  + exact (checked_dst_live RT AF Σ1 m2a (wz (sp_ + -176)) As 5968 (As + 8) 5960 ART2a INs1 ltac:(lia) ltac:(lia) ltac:(lia)).
  + exact ART2a.
  + exact MI2a.
  + unfold call_ok. rewrite EU176. split; [exact ST2a|]. split; [exact LOW1|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
    clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
  + exact Hc2m.
  + intros c2z Hc2z. clear Hc2m.
  destruct (ASTA_unpack RT Σ1 _ _ c2z Hc2z) as (ms2z & (m2 & RSM & (ART2 & MI2 & WM2m & ST2) & PRESM & BZM) & Hc2'). clear Hc2z.
  destruct RSM as (mz0 & mz1 & mz2 & ma1 & ma2 & ma3 & ma4 & ma5 & ma6 & ma7 & mz3 & mz4 & mz5 & mz6 & F2m & ->).
  rewrite EU176 in ST2, PRESM. rewrite (ret_pc_even DI_RA1M) in Hc2' by (unfold DI_RA1M; lia).
  assert (PWM : forall a : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -176) (bv_unsigned a) -> ~ (As + 8 <= bv_unsigned a < As + 8 + 5960) -> m2 a = m2a a)
    by (intros a H1 H2; exact (PRESM a H1 H2)).
  assert (CBs : rw_cells asegs m2 As [CB (Z.to_nat 5968) (jks14 jks0)]).
  { apply (zmemzero_cells m2a m2 As jks0 CBs0 WM2m); [| exact BZM].
    intros a Ha. apply PWM; [right; right; left; exists As, 5968; split; [exact INs1| lia]| lia]. }
  remember (jks14 jks0) as jks eqn:Ejks.
  assert (LKs : length jks = Z.to_nat 5968) by (subst jks; exact (jks14_len jks0 LKs0)).
  assert (HZs : forall k, 8 <= Z.of_nat k < 5968 -> nth k jks (Z_to_bv 8 0) = Z_to_bv 8 0) by (subst jks; exact (jks14_zero jks0 LKs0)).
  assert (GZ0 : jw jks 56 = wz 0) by (subst jks; exact (jks14_jw56 jks0 LKs0)).
  (* the witness's shape, for the post's last conjunct *)
  assert (EJs : jks = firstn 8 jks ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)).
  { subst jks. unfold jks14. f_equal. rewrite firstn_app, firstn_firstn, firstn_length.
    replace (8 - Nat.min 8 (length jks0))%nat with 0%nat by (rewrite LKs0; reflexivity).
    cbn [firstn]. rewrite app_nil_r. reflexivity. }
  clear Ejks CBs0 LKs0.
  pose proof (recast_A0 m2 As jks CBs) as GA2. pose proof (recast_D0 m2 As jks CBs HZs) as GD2.
  pose proof (recast_Bi asegs m2 As jks 0%N dinit_cs CBs) as RBi. pose proof (recast_C asegs m2 As jks 0%N dinit_cs CBs) as RC.
  pose proof (recast_lt asegs m2 As jks 0%N dinit_cs CBs) as Rlt. pose proof (recast_dt asegs m2 As jks 0%N dinit_cs CBs) as Rdt.
  pose proof (recast_bt asegs m2 As jks 0%N dinit_cs CBs) as Rbt. pose proof (recast_blc asegs m2 As jks 0%N dinit_cs CBs) as Rblc.
  pose proof (recast_heap asegs m2 As jks 0%N dinit_cs CBs) as Rheap. pose proof (recast_dep asegs m2 As jks 0%N dinit_cs CBs) as Rdep.
  clear CBs.

  pose proof (unbox _ SEPs) as SEPu. unfold apart in SEPu. pose proof (unbox _ SEPzs) as SEPzu. unfold sh_apart in SEPzu.
  assert (KEEP2 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -176) x /\ ~ (As + 8 <= x < As + 5968)) -> agree_on P m1 m2).
  { intros P HP a Ha. destruct (HP _ Ha) as [H1 H2].
    rewrite (PWM a); [| apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -176)); [exact H1| intros e He; rewrite LV1; right; exact He| rewrite FRS1; auto| lia] | lia].
    exact (agree_of_pres _ _ _ _ _ (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -176) x) PRES2a (fun x Hx => Hx) a H1). }
  assert (FR2 : rw_cells asegs m2 (sp_ + -176) (diA_frame j0 j1 j2 j3 j4 (wz st) (wz (lvz lv)) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). apply KEEP2. intros x Hx. unfold diA_frame in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP in *; lia| lia]. }
  assert (ZS2 : rw_cells asegs m2 S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ ZS1). apply KEEP2. intros x Hx. unfold zs_rawJ, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    split; [home_ac| lia]. }
  assert (ZSH2 : zsh asegs m2 S 14).
  { apply (shome_zsh_keep RT AF Σ1 m1 m2 (rt_live RT Σ) (rt_frames RT Σ) [] S HOME S8 ZSH1 ART2); [home_incl|].
    intros a Ha Hfs. apply (KEEP2 (fun x => shad S <= x < shad S + 14 /\ in_fframe_shadow (rt_frames RT Σ) x)).
    + intros x [Hx1 Hx]. split; [right; right; right; right; exact Hx| try rewrite SH14 in SEPzu; lia].
    + unfold wa; rewrite unsigned_lit by lia. split; [lia| exact Hfs]. }
  assert (LIB2 : LIB_A m2).
  { pose proof (unbox _ RAs) as (_ & _ & _ & RA4u & _).
    apply (LIB_A_loc m1 m2 LIB1). apply KEEP2. intros x Hx. pose proof (LIB_FP_range x Hx). split; [right; left; exact (proj1 (LIB_img _ Hx))|].
    unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  assert (CP2 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m2 a = m a).
  { intros a Ha Ho. pose proof (NCs _ Ha) as NCa.
    rewrite (PWM a); [| apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; rewrite LV1; right; exact He| rewrite FRS1; auto| lia] | lia].
    rewrite (PRES2a a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]). exact (CP1 a Ha Ho). }
  clear KEEP2 FR1 ZS1 ZSH1 PRES2a PWM CP1 SEPu SEPzu.

  assert (WC2 : wclient [(lo, sp_); (S, S + 112); (As, As + 212)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; home_ac|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 5968. split; [exact INs1| lia]. }
  assert (AM2 : forall m', munch [(lo, sp_); (S, S + 112); (As, As + 212)] m2 m' -> wmono asegs m2 m' -> ART RT Σ1 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ1 m2 m' _ lo ART2 LOW1 MU WM WC2)).
  pose proof (di_w2z RT AF S lo sp_ (lvz lv) st V gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 p3 adl resv G_LO G_LOS G_SPH RS (unbox _ SEP9) HlvZ Hst HV As jks (wz TP_A) dt
                (unbox _ RAs) (unbox _ SEPs) (unbox _ SEPzs)
                Σ1 mz0 mz1 mz2 (wz (As + 8)) ma1 ma2 ma3 ma4 ma5 ma6 ma7 s9 mz3 mz4 mz5 mz6 F2m fc m2 j0 j1 j2 j3 j4 ra jstate MI2 AM2 INs1 FR2 ZS2 ZSH2 GA2) as W.
  unfold diR in W.
  walk_cps W c2z Hc2' Σ1 MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & (m3 & x17 & -> & MU3 & WM3 & MI3 & FR3 & ZS3 & ZSH3 & GA3) & Hc3'). clear Hc3.
  rewrite GZ0 in GA3.
  cbn [skipn diA_frame app] in FR3.
  pose proof (unbox _ SEPs) as SEP1. unfold apart in SEP1.
  pose proof (agree_iv_of_munch _ m2 m3 (As + 212) 5669 MU3 ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia)) as AGS3.
  pose proof (rw_cells_agree asegs m2 m3 _ _ GD2 ltac:(apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| unfold diD0; cbn [cells_size csize Nat.add]; lia| unfold diD0; cbn [cells_size csize Nat.add disjoint_from]; lia])) as GD3.
  clear SEP1.
  assert (LIB3 : LIB_A m3).
  { apply (LIB_A_of_munch m2 m3 _ LIB2 MU3). intros x Hx. pose proof (LIB_FP_range x Hx). pose proof (unbox _ RAs) as (_ & _ & _ & RA4 & _).
    cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  pose proof (stk_wmono' m2 m3 _ _ ST2 WM3) as ST3.
  assert (CP3 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m3 a = m a).
  { intros a Ha Ho. rewrite (MU3 a) by (pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha); pose proof (NCs _ Ha); cbn [outside]; repeat split; lia). exact (CP2 a Ha Ho). }
  clear GD2 LIB2 ST2 CP2.

  eapply (cps_realizes asegs _ _ T c3).
  { apply (MAL Σ1 PMc (wz DI_RA2) (wz (sp_ + -176)) gp (wz TP_A) mz0 mz1 mz2 (wz (S + 48)) (wz (S + 64)) (wz 65536) (wz 32768) (wz 2) (wz ZA_ZCALLOC) (wz 0) (wz (Z.shiftr (As + 8) 3 + SHB)) (wz (As + 132)) x17
             (wz As) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (S + 80)) (wz 2) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB))
             (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) mz3 mz4 mz5 mz6 F2m fc m3 65536 lo FDO MST).
    - lia.
    - reflexivity.
    - reflexivity.
    - rewrite LV1. cbn [length]. lia.
    - rewrite CR1. lia.
    - exact (AM2 m3 MU3 WM3).
    - exact MI3.
    - unfold call_ok. rewrite EU176. split; [exact ST3|]. split; [exact LOW1|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU176, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DI_RA2; lia). unfold DI_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc3'. }
  clear Hc3'. intros c4 (Σ2 & Aw & Hc4 & LV2 & FRS2 & SP2 & VS2 & CR2 & Aw0 & Aw16 & AwT).
  destruct (ASTA_unpack RT Σ2 _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & WRw & _) & Hc4'). clear Hc4.
  destruct RS4 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F4 & ->).
  rewrite EU176 in ST4, PRES4. rewrite (ret_pc_even DI_RA2) in Hc4' by (unfold DI_RA2; lia).
  rewrite LV1 in LV2. rewrite FRS1 in FRS2. rewrite SP1 in SP2. rewrite VS1 in VS2. rewrite CR1 in CR2.
  assert (INw2 : In (Aw, 65536) (rt_live RT Σ2)) by (rewrite LV2; left; reflexivity).
  assert (INs2 : In (As, 5968) (rt_live RT Σ2)) by (rewrite LV2; right; left; reflexivity).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof (af_live_range RT AF Σ2 m4 Aw 65536 ART4 INw2) as (_ & WR1 & _). rewrite SP2 in WR1. assert (WLO : Aw + 65536 <= lo) by lia. clear WR1.
  pose proof (box _ (af_live_disj RT AF Σ2 m4 Aw 65536 As 5968 [] _ ART4 LV2 ltac:(left; reflexivity))) as DJw.
  assert (NCw : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (Aw <= a < Aw + 65536)).
  { intros a Ha. apply (fresh_chunk_nclient RT AF Σ2 m4 Aw 65536 _ sp_ a ART4 LV2 ltac:(lia)). rewrite FRS2, <- FRS1.
    apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; right; exact He| rewrite FRS1; auto| lia]. }
  destruct (wr_at_rw_CB m4 Aw 65536 WRw ltac:(lia)) as (jkw & CBw).
  pose proof (cells_at_wf _ _ _ _ (proj1 CBw)) as LKw. cbn [cells_wf cell_wf] in LKw. destruct LKw as [LKw _].
  pose proof (recast_bytes asegs m4 Aw jkw 65536 CBw ltac:(lia)) as WIN4. clear CBw WRw.
  assert (KEEP4 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -176) x) -> agree_on P m3 m4)
    by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES4 HP)).
  assert (FR4 : rw_cells asegs m4 (sp_ + -176) ([C8 (wz (As + 132)); CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); CB 8 j4; C8 (wz st); C8 (wz (lvz lv)); C8 (wz 8); C8 (wz S)]
                                           ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (lvz lv)) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))).
  { cbn [skipn diA_frame app]. apply (rw_cells_agree_nw asegs m3 m4 _ _ FR3). apply KEEP4. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP in *. lia. }
  assert (ZS4 : rw_cells asegs m4 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv)).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ ZS3). apply KEEP4. intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    home_ac. }
  assert (ZSH4 : zsh asegs m4 S 14).
  { apply (shome_zsh_keep RT AF Σ2 m3 m4 (rt_live RT Σ) (rt_frames RT Σ) [] S HOME S8 ZSH3 ART4); [home_incl|].
    intros a Ha Hfs. apply (KEEP4 (fun x => shad S <= x < shad S + 14 /\ in_fframe_shadow (rt_frames RT Σ) x)).
    + intros x [_ Hx]. right; right; right; right. rewrite FRS1. exact Hx.
    + unfold wa; rewrite unsigned_lit by lia. split; [lia| exact Hfs]. }
  assert (LIB4 : LIB_A m4) by (apply (LIB_A_loc m3 m4 LIB3); apply KEEP4; intros x Hx; right; left; exact (proj1 (LIB_img _ Hx))).
  assert (GA4 : rw_cells asegs m4 As (diA2z (orc jks) jks (wz S) (jw jks 16) (jw jks 32) (wz 0) (jw jks 96) (jw jks 112) (jw jks 120))).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ GA3). apply KEEP4. intros x Hx. unfold diA2z in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs1| lia]. }
  assert (GD4 : rw_cells asegs m4 (As + 5881) (diD0 (orc jks) jks (jw jks 5888))).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ GD3). apply KEEP4. intros x Hx. unfold diD0 in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs1| lia]. }
  assert (AGS4 : agree_iv (As + 212) (As + 212 + 5669) m2 m4).
  { apply (agree_iv_trans _ _ m2 m3 m4 AGS3). apply (agree_iv_of_pw _ m3 m4 _ _ (KEEP4 _ (fun x Hx => Hx))); [lia| lia|].
    intros x Hx. right; right; left. exists As, 5968. split; [exact INs1| lia]. }
  pose proof (stk_wmono' m3 m4 _ _ ST3 ltac:(exact WM4)) as ST4'. clear ST4. rename ST4' into ST4.
  assert (CP4 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m4 a = m a).
  { intros a Ha Ho. rewrite (PRES4 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; rewrite LV1; right; exact He| rewrite FRS1; auto| lia]). exact (CP3 a Ha Ho). }
  clear KEEP4 FR3 ZS3 ZSH3 LIB3 GA3 GD3 AGS3 PRES4 ST3 CP3.

  assert (WC3 : wclient [(lo, sp_); (As, As + 212)] (rt_live RT Σ2) (rt_frames RT Σ2) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 5968. split; [exact INs2| lia]. }
  assert (AM4 : forall m', munch [(lo, sp_); (As, As + 212)] m4 m' -> wmono asegs m4 m' -> ART RT Σ2 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ2 m4 m' _ lo ART4 LOW2 MU WM WC3)).
  pose proof (di_w3z RT AF S lo sp_ (lvz lv) st V gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 p3 adl resv G_LO G_LOS G_SPH RS (unbox _ SEP9) HlvZ Hst HV As jks (wz TP_A) dt
                (unbox _ RAs) (unbox _ SEPs) (unbox _ SEPzs)
                Σ2 Aw v0 v1 v2 d1 d2 d3 d4 d5 d6 d7 v3 v4 v5 v6 F4 fc m4 j1 j4 ra (wz 0) (jw jks 112) (jw jks 120) MI4 AM4 INs2 ltac:(lia) FR4 ZSH4 ZS4 GA4) as W.
  unfold diR in W.
  walk_cps W c4 Hc4' Σ2 MST. intros c5 Hc5. clear Hc4'.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & FR5 & ZSH5 & GA5) & Hc5'). clear Hc5.
  cbn [skipn diA_frame app] in FR5.
  pose proof (agree_iv_trans _ _ m2 m4 m5 AGS4 (agree_iv_of_munch _ m4 m5 (As + 212) 5669 MU5 ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia))) as AGS5.
  pose proof (rw_cells_agree asegs m4 m5 _ _ GD4 ltac:(apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| unfold diD0; cbn [cells_size csize Nat.add]; lia| unfold diD0; cbn [cells_size csize Nat.add disjoint_from]; lia])) as GD5.
  pose proof (rw_cells_agree asegs m4 m5 _ _ ZS4 ltac:(apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add app]; lia|
               pose proof (unbox _ SEPs) as SEP1; unfold apart in SEP1; unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add disjoint_from app]; lia])) as ZS5.
  pose proof (u8arr_agree asegs m4 m5 _ _ WIN4 ltac:(rewrite av8_length; pose proof (unbox _ DJw) as DJ; apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| lia| cbn [disjoint_from]; lia])) as WIN5.
  assert (LIB5 : LIB_A m5).
  { apply (LIB_A_of_munch m4 m5 _ LIB4 MU5). intros x Hx. pose proof (LIB_FP_range x Hx). pose proof (unbox _ RAs) as (_ & _ & _ & RA4 & _).
    cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  pose proof (stk_wmono' m4 m5 _ _ ST4 WM5) as ST5.
  assert (CP5 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m5 a = m a).
  { intros a Ha Ho. rewrite (MU5 a) by (pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha); pose proof (NCs _ Ha); cbn [outside]; repeat split; lia). exact (CP4 a Ha Ho). }
  clear GD4 ZS4 WIN4 LIB4 ST4 AGS4 CP4.

  eapply (cps_realizes asegs _ _ T c5).
  { apply (MAL Σ2 PMc (wz DI_RA3) (wz (sp_ + -176)) gp (wz TP_A) v0 v1 v2 (wz (S + 48)) (wz (S + 64)) (wz 65536) (wz 32768) (wz 2) (wz ZA_ZCALLOC) d4 d5 d6 d7
             (wz As) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (S + 80)) (wz (As + 96)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB))
             (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) v3 v4 v5 v6 F4 fc m5 65536 lo FDO MST).
    - lia.
    - reflexivity.
    - reflexivity.
    - rewrite LV2. cbn [length]. lia.
    - rewrite CR2. lia.
    - exact (AM4 m5 MU5 WM5).
    - exact MI5.
    - unfold call_ok. rewrite EU176. split; [exact ST5|]. split; [exact LOW2|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU176, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DI_RA3; lia). unfold DI_RA3, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc5'. }
  clear Hc5'. intros c6 (Σ3 & Ap & Hc6 & LV3 & FRS3 & SP3 & VS3 & CR3 & Ap0 & Ap16 & ApT).
  destruct (ASTA_unpack RT Σ3 _ _ c6 Hc6) as (ms6 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & WRp & _) & Hc6'). clear Hc6.
  destruct RS6 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F6 & ->).
  rewrite EU176 in ST6, PRES6. rewrite (ret_pc_even DI_RA3) in Hc6' by (unfold DI_RA3; lia).
  rewrite LV2 in LV3. rewrite FRS2 in FRS3. rewrite SP2 in SP3. rewrite VS2 in VS3. rewrite CR2 in CR3.
  assert (INp3 : In (Ap, 65536) (rt_live RT Σ3)) by (rewrite LV3; left; reflexivity).
  assert (INw3 : In (Aw, 65536) (rt_live RT Σ3)) by (rewrite LV3; right; left; reflexivity).
  assert (INs3 : In (As, 5968) (rt_live RT Σ3)) by (rewrite LV3; right; right; left; reflexivity).
  assert (LOW3 : rt_sp0 RT Σ3 - STACK_WIN <= lo) by (rewrite SP3; exact LOW).
  pose proof (af_live_range RT AF Σ3 m6 Ap 65536 ART6 INp3) as (_ & PR1 & _). rewrite SP3 in PR1. assert (PLO : Ap + 65536 <= lo) by lia. clear PR1.
  pose proof (box _ (af_live_disj RT AF Σ3 m6 Ap 65536 As 5968 [] _ ART6 LV3 ltac:(right; left; reflexivity))) as DJp.
  assert (NCp : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (Ap <= a < Ap + 65536)).
  { intros a Ha. apply (fresh_chunk_nclient RT AF Σ3 m6 Ap 65536 _ sp_ a ART6 LV3 ltac:(lia)). rewrite FRS3, <- FRS1.
    apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; right; right; exact He| rewrite FRS1; auto| lia]. }
  destruct (wr_at_rw_CB m6 Ap 65536 WRp ltac:(lia)) as (jkp & CBp).
  pose proof (cells_at_wf _ _ _ _ (proj1 CBp)) as LKp. cbn [cells_wf cell_wf] in LKp. destruct LKp as [LKp _].
  pose proof (recast_ush asegs m6 Ap jkp 32768 ltac:(exact CBp) ltac:(lia)) as PRV6. clear CBp WRp.
  assert (KEEP6 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ2) (rt_frames RT Σ2) (sp_ + -176) x) -> agree_on P m5 m6)
    by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES6 HP)).
  assert (FR6 : rw_cells asegs m6 (sp_ + -176) ([C8 (wz (As + 132)); CB 8 j1; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (lvz lv)); C8 (wz 8); C8 (wz S)]
                                           ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (lvz lv)) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))).
  { cbn [skipn diA_frame app]. apply (rw_cells_agree_nw asegs m5 m6 _ _ FR5). apply KEEP6. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP in *. lia. }
  assert (ZS6 : rw_cells asegs m6 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv)).
  { apply (rw_cells_agree_nw asegs m5 m6 _ _ ZS5). apply KEEP6. intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    home_ac. }
  assert (ZSH6 : zsh asegs m6 S 14).
  { apply (shome_zsh_keep RT AF Σ3 m5 m6 (rt_live RT Σ) (rt_frames RT Σ) [] S HOME S8 ZSH5 ART6); [home_incl|].
    intros a Ha Hfs. apply (KEEP6 (fun x => shad S <= x < shad S + 14 /\ in_fframe_shadow (rt_frames RT Σ) x)).
    + intros x [_ Hx]. right; right; right; right. rewrite FRS2. exact Hx.
    + unfold wa; rewrite unsigned_lit by lia. split; [lia| exact Hfs]. }
  assert (LIB6 : LIB_A m6) by (apply (LIB_A_loc m5 m6 LIB5); apply KEEP6; intros x Hx; right; left; exact (proj1 (LIB_img _ Hx))).
  assert (GA6 : rw_cells asegs m6 As (diA2z (orc jks) jks (wz S) (jw jks 16) (jw jks 32) (wz 0) (wz Aw) (jw jks 112) (jw jks 120))).
  { apply (rw_cells_agree_nw asegs m5 m6 _ _ GA5). apply KEEP6. intros x Hx. unfold diA2z in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs2| lia]. }
  assert (GD6 : rw_cells asegs m6 (As + 5881) (diD0 (orc jks) jks (jw jks 5888))).
  { apply (rw_cells_agree_nw asegs m5 m6 _ _ GD5). apply KEEP6. intros x Hx. unfold diD0, diD5 in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs2| lia]. }
  assert (AGS6 : agree_iv (As + 212) (As + 212 + 5669) m2 m6).
  { apply (agree_iv_trans _ _ m2 m5 m6 AGS5). apply (agree_iv_of_pw _ m5 m6 _ _ (KEEP6 _ (fun x Hx => Hx))); [lia| lia|].
    intros x Hx. right; right; left. exists As, 5968. split; [exact INs2| lia]. }
  pose proof (u8arr_agree asegs m5 m6 _ _ WIN5 ltac:(rewrite av8_length; apply (agree_iv_of_pw _ m5 m6 _ _ (KEEP6 _ (fun x Hx => Hx))); [lia| lia|];
               intros x Hx; right; right; left; exists Aw, 65536; split; [exact INw2| lia])) as WIN6.
  pose proof (stk_wmono' m5 m6 _ _ ST5 ltac:(exact WM6)) as ST6'. clear ST6. rename ST6' into ST6.
  assert (CP6 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m6 a = m a).
  { intros a Ha Ho. rewrite (PRES6 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; rewrite LV2; right; right; exact He| rewrite FRS2; auto| lia]). exact (CP5 a Ha Ho). }
  clear KEEP6 FR5 ZS5 ZSH5 LIB5 GA5 GD5 AGS5 PRES6 ST5 WIN5 CP5.

  assert (WC4 : wclient [(lo, sp_); (As, As + 212)] (rt_live RT Σ3) (rt_frames RT Σ3) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 5968. split; [exact INs3| lia]. }
  assert (AM6 : forall m', munch [(lo, sp_); (As, As + 212)] m6 m' -> wmono asegs m6 m' -> ART RT Σ3 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ3 m6 m' _ lo ART6 LOW3 MU WM WC4)).
  pose proof (di_w4z RT AF S lo sp_ (lvz lv) st V gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 p3 adl resv G_LO G_LOS G_SPH RS (unbox _ SEP9) HlvZ Hst HV As jks (wz TP_A) dt
                (unbox _ RAs) (unbox _ SEPs) (unbox _ SEPzs)
                Σ3 Aw Ap w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 F6 fc m6 j1 j4 ra (wz 0) (jw jks 120) MI6 AM6 INs3 ltac:(lia) FR6 ZSH6 ZS6 GA6) as W.
  unfold diR in W.
  walk_cps W c6 Hc6' Σ3 MST. intros c7 Hc7. clear Hc6'.
  destruct (ASTA_unpack RT Σ3 _ _ c7 Hc7) as (ms7 & (m7 & -> & MU7 & WM7 & MI7 & FR7 & ZSH7 & GA7) & Hc7'). clear Hc7.
  cbn [skipn diA_frame app] in FR7.
  pose proof (agree_iv_trans _ _ m2 m6 m7 AGS6 (agree_iv_of_munch _ m6 m7 (As + 212) 5669 MU7 ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia))) as AGS7.
  pose proof (rw_cells_agree asegs m6 m7 _ _ GD6 ltac:(apply (agree_iv_of_munch _ m6 m7 _ _ MU7); [lia| unfold diD0; cbn [cells_size csize Nat.add]; lia| unfold diD0; cbn [cells_size csize Nat.add disjoint_from]; lia])) as GD7.
  pose proof (rw_cells_agree asegs m6 m7 _ _ ZS6 ltac:(apply (agree_iv_of_munch _ m6 m7 _ _ MU7); [lia| unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add app]; lia|
               pose proof (unbox _ SEPs) as SEP1; unfold apart in SEP1; unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add disjoint_from app]; lia])) as ZS7.
  pose proof (u8arr_agree asegs m6 m7 _ _ WIN6 ltac:(rewrite av8_length; pose proof (unbox _ DJw) as DJ; apply (agree_iv_of_munch _ m6 m7 _ _ MU7); [lia| lia| cbn [disjoint_from]; lia])) as WIN7.
  pose proof (u16arr_agree asegs m6 m7 _ _ PRV6 ltac:(rewrite av16_length; pose proof (unbox _ DJp) as DJ; apply (agree_iv_of_munch _ m6 m7 _ _ MU7); [lia| lia| cbn [disjoint_from]; lia])) as PRV7.
  assert (LIB7 : LIB_A m7).
  { apply (LIB_A_of_munch m6 m7 _ LIB6 MU7). intros x Hx. pose proof (LIB_FP_range x Hx). pose proof (unbox _ RAs) as (_ & _ & _ & RA4 & _).
    cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  pose proof (stk_wmono' m6 m7 _ _ ST6 WM7) as ST7.
  assert (CP7 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m7 a = m a).
  { intros a Ha Ho. rewrite (MU7 a) by (pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha); pose proof (NCs _ Ha); cbn [outside]; repeat split; lia). exact (CP6 a Ha Ho). }
  clear ZS6 LIB6 ST6 AGS6 GD6 WIN6 PRV6 CP6.

  eapply (cps_realizes asegs _ _ T c7).
  { apply (MAL Σ3 PMc (wz DI_RA4) (wz (sp_ + -176)) gp (wz TP_A) w0 w1 w2 (wz (S + 48)) (wz (S + 64)) (wz 65536) (wz 32768) (wz 2) (wz ZA_ZCALLOC) e4 e5 e6 e7
             (wz As) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (S + 80)) (wz (As + 96)) (wz (As + 112)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB))
             (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) w3 w4 w5 w6 F6 fc m7 65536 lo FDO MST).
    - lia.
    - reflexivity.
    - reflexivity.
    - rewrite LV3. cbn [length]. lia.
    - rewrite CR3. lia.
    - exact (AM6 m7 MU7 WM7).
    - exact MI7.
    - unfold call_ok. rewrite EU176. split; [exact ST7|]. split; [exact LOW3|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU176, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DI_RA4; lia). unfold DI_RA4, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc7'. }
  clear Hc7'. intros c8 (Σ4 & Ah & Hc8 & LV4 & FRS4 & SP4 & VS4 & CR4 & Ah0 & Ah16 & AhT).
  destruct (ASTA_unpack RT Σ4 _ _ c8 Hc8) as (ms8 & (m8 & RS8 & (ART8 & MI8 & WM8 & ST8) & PRES8 & WRh & _) & Hc8'). clear Hc8.
  destruct RS8 as (y0 & y1 & y2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & y3 & y4 & y5 & y6 & F8 & ->).
  rewrite EU176 in ST8, PRES8. rewrite (ret_pc_even DI_RA4) in Hc8' by (unfold DI_RA4; lia).
  rewrite LV3 in LV4. rewrite FRS3 in FRS4. rewrite SP3 in SP4. rewrite VS3 in VS4. rewrite CR3 in CR4.
  assert (INh4 : In (Ah, 65536) (rt_live RT Σ4)) by (rewrite LV4; left; reflexivity).
  assert (INp4 : In (Ap, 65536) (rt_live RT Σ4)) by (rewrite LV4; right; left; reflexivity).
  assert (INw4 : In (Aw, 65536) (rt_live RT Σ4)) by (rewrite LV4; right; right; left; reflexivity).
  assert (INs4 : In (As, 5968) (rt_live RT Σ4)) by (rewrite LV4; right; right; right; left; reflexivity).
  assert (LOW4 : rt_sp0 RT Σ4 - STACK_WIN <= lo) by (rewrite SP4; exact LOW).
  pose proof (af_live_range RT AF Σ4 m8 Ah 65536 ART8 INh4) as (_ & HR1 & _). rewrite SP4 in HR1. assert (HLO : Ah + 65536 <= lo) by lia. clear HR1.
  pose proof (box _ (af_live_disj RT AF Σ4 m8 Ah 65536 As 5968 [] _ ART8 LV4 ltac:(right; right; left; reflexivity))) as DJh.
  assert (NCh : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (Ah <= a < Ah + 65536)).
  { intros a Ha. apply (fresh_chunk_nclient RT AF Σ4 m8 Ah 65536 _ sp_ a ART8 LV4 ltac:(lia)). rewrite FRS4, <- FRS1.
    apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; right; right; right; exact He| rewrite FRS1; auto| lia]. }
  destruct (wr_at_rw_CB m8 Ah 65536 WRh ltac:(lia)) as (jkh & CBh).
  pose proof (cells_at_wf _ _ _ _ (proj1 CBh)) as LKh. cbn [cells_wf cell_wf] in LKh. destruct LKh as [LKh _].
  pose proof (recast_ush asegs m8 Ah jkh 32768 ltac:(exact CBh) ltac:(lia)) as HD8. clear CBh WRh.
  assert (KEEP8 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ3) (rt_frames RT Σ3) (sp_ + -176) x) -> agree_on P m7 m8)
    by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES8 HP)).
  assert (FR8 : rw_cells asegs m8 (sp_ + -176) ([C8 (wz (As + 132)); C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (lvz lv)); C8 (wz 8); C8 (wz S)]
                                           ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (lvz lv)) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))).
  { cbn [skipn diA_frame app]. apply (rw_cells_agree_nw asegs m7 m8 _ _ FR7). apply KEEP8. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP in *. lia. }
  assert (ZS8 : rw_cells asegs m8 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv)).
  { apply (rw_cells_agree_nw asegs m7 m8 _ _ ZS7). apply KEEP8. intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    home_ac. }
  assert (ZSH8 : zsh asegs m8 S 14).
  { apply (shome_zsh_keep RT AF Σ4 m7 m8 (rt_live RT Σ) (rt_frames RT Σ) [] S HOME S8 ZSH7 ART8); [home_incl|].
    intros a Ha Hfs. apply (KEEP8 (fun x => shad S <= x < shad S + 14 /\ in_fframe_shadow (rt_frames RT Σ) x)).
    + intros x [_ Hx]. right; right; right; right. rewrite FRS3. exact Hx.
    + unfold wa; rewrite unsigned_lit by lia. split; [lia| exact Hfs]. }
  assert (LIB8 : LIB_A m8) by (apply (LIB_A_loc m7 m8 LIB7); apply KEEP8; intros x Hx; right; left; exact (proj1 (LIB_img _ Hx))).
  assert (GA8 : rw_cells asegs m8 As (diA2z (orc jks) jks (wz S) (jw jks 16) (jw jks 32) (wz 0) (wz Aw) (wz Ap) (jw jks 120))).
  { apply (rw_cells_agree_nw asegs m7 m8 _ _ GA7). apply KEEP8. intros x Hx. unfold diA2z in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs3| lia]. }
  assert (GD8 : rw_cells asegs m8 (As + 5881) (diD0 (orc jks) jks (jw jks 5888))).
  { apply (rw_cells_agree_nw asegs m7 m8 _ _ GD7). apply KEEP8. intros x Hx. unfold diD0, diD5 in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs3| lia]. }
  assert (AGS8 : agree_iv (As + 212) (As + 212 + 5669) m2 m8).
  { apply (agree_iv_trans _ _ m2 m7 m8 AGS7). apply (agree_iv_of_pw _ m7 m8 _ _ (KEEP8 _ (fun x Hx => Hx))); [lia| lia|].
    intros x Hx. right; right; left. exists As, 5968. split; [exact INs3| lia]. }
  pose proof (u8arr_agree asegs m7 m8 _ _ WIN7 ltac:(rewrite av8_length; apply (agree_iv_of_pw _ m7 m8 _ _ (KEEP8 _ (fun x Hx => Hx))); [lia| lia|];
               intros x Hx; right; right; left; exists Aw, 65536; split; [exact INw3| lia])) as WIN8.
  pose proof (u16arr_agree asegs m7 m8 _ _ PRV7 ltac:(rewrite av16_length; apply (agree_iv_of_pw _ m7 m8 _ _ (KEEP8 _ (fun x Hx => Hx))); [lia| lia|];
               intros x Hx; right; right; left; exists Ap, 65536; split; [exact INp3| lia])) as PRV8.
  pose proof (stk_wmono' m7 m8 _ _ ST7 ltac:(exact WM8)) as ST8'. clear ST8. rename ST8' into ST8.
  assert (CP8 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m8 a = m a).
  { intros a Ha Ho. rewrite (PRES8 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; rewrite LV3; right; right; right; exact He| rewrite FRS3; auto| lia]). exact (CP7 a Ha Ho). }
  clear KEEP8 FR7 ZS7 ZSH7 LIB7 GA7 GD7 AGS7 PRES8 ST7 WIN7 PRV7 CP7.

  assert (WC5 : wclient [(lo, sp_); (As, As + 212); (As + 5881, As + 5968)] (rt_live RT Σ4) (rt_frames RT Σ4) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists As, 5968; split; [exact INs4| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 5968. split; [exact INs4| lia]. }
  assert (AM8 : forall m', munch [(lo, sp_); (As, As + 212); (As + 5881, As + 5968)] m8 m' -> wmono asegs m8 m' -> ART RT Σ4 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ4 m8 m' _ lo ART8 LOW4 MU WM WC5)).
  pose proof (di_w5z RT AF S lo sp_ (lvz lv) st V gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 p3 adl resv G_LO G_LOS G_SPH RS (unbox _ SEP9) HlvZ Hst HV As jks (wz TP_A) dt
                (unbox _ RAs) (unbox _ SEPs) (unbox _ SEPzs)
                Σ4 Aw Ap Ah y0 y1 y2 g1 g2 g3 g4 g5 g6 g7 y3 y4 y5 y6 F8 fc m8 j4 ra (wz 0) MI8 AM8 INs4 ltac:(lia) FR8 ZSH8 ZS8 GA8 GD8) as W.
  unfold diR in W.
  walk_cps W c8 Hc8' Σ4 MST. intros c9 Hc9. clear Hc8'.
  destruct (ASTA_unpack RT Σ4 _ _ c9 Hc9) as (ms9 & (m9 & -> & MU9 & WM9 & MI9 & FR9 & ZSH9 & GA9 & GD9) & Hc9'). clear Hc9.
  cbn [skipn diA_frame app] in FR9.
  pose proof (agree_iv_trans _ _ m2 m8 m9 AGS8 (agree_iv_of_munch _ m8 m9 (As + 212) 5669 MU9 ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia))) as AGS9.
  pose proof (rw_cells_agree asegs m8 m9 _ _ ZS8 ltac:(apply (agree_iv_of_munch _ m8 m9 _ _ MU9); [lia| unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add app]; lia|
               pose proof (unbox _ SEPs) as SEP1; unfold apart in SEP1; unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add disjoint_from app]; lia])) as ZS9.
  pose proof (u8arr_agree asegs m8 m9 _ _ WIN8 ltac:(rewrite av8_length; pose proof (unbox _ DJw) as DJ; apply (agree_iv_of_munch _ m8 m9 _ _ MU9); [lia| lia| cbn [disjoint_from]; lia])) as WIN9.
  pose proof (u16arr_agree asegs m8 m9 _ _ PRV8 ltac:(rewrite av16_length; pose proof (unbox _ DJp) as DJ; apply (agree_iv_of_munch _ m8 m9 _ _ MU9); [lia| lia| cbn [disjoint_from]; lia])) as PRV9.
  pose proof (u16arr_agree asegs m8 m9 _ _ HD8 ltac:(rewrite av16_length; pose proof (unbox _ DJh) as DJ; apply (agree_iv_of_munch _ m8 m9 _ _ MU9); [lia| lia| cbn [disjoint_from]; lia])) as HD9.
  assert (LIB9 : LIB_A m9).
  { apply (LIB_A_of_munch m8 m9 _ LIB8 MU9). intros x Hx. pose proof (LIB_FP_range x Hx). pose proof (unbox _ RAs) as (_ & _ & _ & RA4 & _).
    cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  pose proof (stk_wmono' m8 m9 _ _ ST8 WM9) as ST9.
  assert (CP9 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m9 a = m a).
  { intros a Ha Ho. rewrite (MU9 a) by (pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha); pose proof (NCs _ Ha); cbn [outside]; repeat split; lia). exact (CP8 a Ha Ho). }
  clear ZS8 LIB8 ST8 AGS8 WIN8 PRV8 HD8 CP8.

  eapply (cps_realizes asegs _ _ T c9).
  { apply (MAL Σ4 PMc (wz DI_RA5) (wz (sp_ + -176)) gp (wz TP_A) y0 y1 y2 (wz (S + 48)) (wz (S + 64)) (wz 65536) (wz 16384) (wz 4) (wz ZA_ZCALLOC) (wz (As + 120)) (wz (Z.shiftr (As + 120) 3 + SHB)) g6 g7
             (wz As) (wz (Z.shiftr (As + 120) 3 + SHB)) (wz (S + 80)) (wz (As + 96)) (wz (As + 112)) (wz (As + 5888)) (wz (Z.shiftr (As + 5896) 3 + SHB)) (wz (As + 5896))
             (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) y3 y4 y5 y6 F8 fc m9 65536 lo FDO MST).
    - lia.
    - reflexivity.
    - reflexivity.
    - rewrite LV4. cbn [length]. lia.
    - rewrite CR4. lia.
    - exact (AM8 m9 MU9 WM9).
    - exact MI9.
    - unfold call_ok. rewrite EU176. split; [exact ST9|]. split; [exact LOW4|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU176, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DI_RA5; lia). unfold DI_RA5, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc9'. }
  clear Hc9'. intros c10 (Σ5 & Ab & Hc10 & LV5 & FRS5 & SP5 & VS5 & CR5 & Ab0 & Ab16 & AbT).
  destruct (ASTA_unpack RT Σ5 _ _ c10 Hc10) as (ms10 & (m10 & RS10 & (ART10 & MI10 & WM10 & ST10) & PRES10 & WRb & _) & Hc10'). clear Hc10.
  destruct RS10 as (z0 & z1 & z2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & z3 & z4 & z5 & z6 & F10 & ->).
  rewrite EU176 in ST10, PRES10. rewrite (ret_pc_even DI_RA5) in Hc10' by (unfold DI_RA5; lia).
  rewrite LV4 in LV5. rewrite FRS4 in FRS5. rewrite SP4 in SP5. rewrite VS4 in VS5. rewrite CR4 in CR5.
  assert (INb5 : In (Ab, 65536) (rt_live RT Σ5)) by (rewrite LV5; left; reflexivity).
  assert (INh5 : In (Ah, 65536) (rt_live RT Σ5)) by (rewrite LV5; right; left; reflexivity).
  assert (INp5 : In (Ap, 65536) (rt_live RT Σ5)) by (rewrite LV5; right; right; left; reflexivity).
  assert (INw5 : In (Aw, 65536) (rt_live RT Σ5)) by (rewrite LV5; right; right; right; left; reflexivity).
  assert (INs5 : In (As, 5968) (rt_live RT Σ5)) by (rewrite LV5; right; right; right; right; left; reflexivity).
  assert (LOW5 : rt_sp0 RT Σ5 - STACK_WIN <= lo) by (rewrite SP5; exact LOW).
  pose proof (af_live_range RT AF Σ5 m10 Ab 65536 ART10 INb5) as (_ & BR1 & _). rewrite SP5 in BR1. assert (BLO : Ab + 65536 <= lo) by lia. clear BR1.
  pose proof (box _ (af_live_disj RT AF Σ5 m10 Ab 65536 As 5968 [] _ ART10 LV5 ltac:(right; right; right; left; reflexivity))) as DJb.
  assert (NCb : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (Ab <= a < Ab + 65536)).
  { intros a Ha. apply (fresh_chunk_nclient RT AF Σ5 m10 Ab 65536 _ sp_ a ART10 LV5 ltac:(lia)). rewrite FRS5, <- FRS1.
    apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; right; right; right; right; exact He| rewrite FRS1; auto| lia]. }
  destruct (wr_at_rw_CB m10 Ab 65536 WRb ltac:(lia)) as (jkb & CBb).
  pose proof (cells_at_wf _ _ _ _ (proj1 CBb)) as LKb. cbn [cells_wf cell_wf] in LKb. destruct LKb as [LKb _].
  pose proof (recast_bytes asegs m10 Ab jkb 65536 CBb ltac:(lia)) as PEND10. clear CBb WRb.
  assert (KEEP10 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ4) (rt_frames RT Σ4) (sp_ + -176) x) -> agree_on P m9 m10)
    by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES10 HP)).
  assert (FR10 : rw_cells asegs m10 (sp_ + -176) ([C8 (wz (As + 132)); C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz st); C8 (wz (lvz lv)); C8 (wz (As + 120)); C8 (wz S)]
                                           ++ skipn 9 (diA_frame j4 j4 j4 j4 j4 (wz st) (wz (lvz lv)) (wz 8) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))).
  { cbn [skipn diA_frame app]. apply (rw_cells_agree_nw asegs m9 m10 _ _ FR9). apply KEEP10. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP in *. lia. }
  assert (ZS10 : rw_cells asegs m10 S (zs_rawA As ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv)).
  { apply (rw_cells_agree_nw asegs m9 m10 _ _ ZS9). apply KEEP10. intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    home_ac. }
  assert (ZSH10 : zsh asegs m10 S 14).
  { apply (shome_zsh_keep RT AF Σ5 m9 m10 (rt_live RT Σ) (rt_frames RT Σ) [] S HOME S8 ZSH9 ART10); [home_incl|].
    intros a Ha Hfs. apply (KEEP10 (fun x => shad S <= x < shad S + 14 /\ in_fframe_shadow (rt_frames RT Σ) x)).
    + intros x [_ Hx]. right; right; right; right. rewrite FRS4. exact Hx.
    + unfold wa; rewrite unsigned_lit by lia. split; [lia| exact Hfs]. }
  assert (LIB10 : LIB_A m10) by (apply (LIB_A_loc m9 m10 LIB9); apply KEEP10; intros x Hx; right; left; exact (proj1 (LIB_img _ Hx))).
  assert (GA10 : rw_cells asegs m10 As (diA2z (orc jks) jks (wz S) (jw jks 16) (jw jks 32) (wz 0) (wz Aw) (wz Ap) (wz Ah))).
  { apply (rw_cells_agree_nw asegs m9 m10 _ _ GA9). apply KEEP10. intros x Hx. unfold diA2z in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs4| lia]. }
  assert (GD10 : rw_cells asegs m10 (As + 5881) (diD5 (orc jks) jks (jw jks 5888))).
  { apply (rw_cells_agree_nw asegs m9 m10 _ _ GD9). apply KEEP10. intros x Hx. unfold diD0, diD5 in Hx. cbn [cells_size csize Nat.add] in Hx.
    right; right; left. exists As, 5968. split; [exact INs4| lia]. }
  assert (AGS10 : agree_iv (As + 212) (As + 212 + 5669) m2 m10).
  { apply (agree_iv_trans _ _ m2 m9 m10 AGS9). apply (agree_iv_of_pw _ m9 m10 _ _ (KEEP10 _ (fun x Hx => Hx))); [lia| lia|].
    intros x Hx. right; right; left. exists As, 5968. split; [exact INs4| lia]. }
  pose proof (u8arr_agree asegs m9 m10 _ _ WIN9 ltac:(rewrite av8_length; apply (agree_iv_of_pw _ m9 m10 _ _ (KEEP10 _ (fun x Hx => Hx))); [lia| lia|];
               intros x Hx; right; right; left; exists Aw, 65536; split; [exact INw4| lia])) as WIN10.
  pose proof (u16arr_agree asegs m9 m10 _ _ PRV9 ltac:(rewrite av16_length; apply (agree_iv_of_pw _ m9 m10 _ _ (KEEP10 _ (fun x Hx => Hx))); [lia| lia|];
               intros x Hx; right; right; left; exists Ap, 65536; split; [exact INp4| lia])) as PRV10.
  pose proof (u16arr_agree asegs m9 m10 _ _ HD9 ltac:(rewrite av16_length; apply (agree_iv_of_pw _ m9 m10 _ _ (KEEP10 _ (fun x Hx => Hx))); [lia| lia|];
               intros x Hx; right; right; left; exists Ah, 65536; split; [exact INh4| lia])) as HD10.
  pose proof (stk_wmono' m9 m10 _ _ ST9 ltac:(exact WM10)) as ST10'. clear ST10. rename ST10' into ST10.
  assert (CP10 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m10 a = m a).
  { intros a Ha Ho. rewrite (PRES10 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; rewrite LV4; do 4 right; exact He| rewrite FRS4; auto| lia]). exact (CP9 a Ha Ho). }
  clear KEEP10 FR9 ZS9 ZSH9 LIB9 GA9 GD9 AGS9 PRES10 ST9 WIN9 PRV9 HD9 CP9.

  assert (WC6 : wclient [(lo, sp_); (As, As + 212); (As + 5881, As + 5968)] (rt_live RT Σ5) (rt_frames RT Σ5) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists As, 5968; split; [exact INs5| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 5968. split; [exact INs5| lia]. }
  assert (AM10 : forall m', munch [(lo, sp_); (As, As + 212); (As + 5881, As + 5968)] m10 m' -> wmono asegs m10 m' -> ART RT Σ5 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ5 m10 m' _ lo ART10 LOW5 MU WM WC6)).
  pose proof (di_w6z RT AF S lo sp_ (lvz lv) st V gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 p3 adl resv G_LO G_LOS G_SPH RS (unbox _ SEP9) HlvZ Hst HV As jks (wz TP_A) dt
                (unbox _ RAs) (unbox _ SEPs) (unbox _ SEPzs)
                Σ5 Aw Ap Ah Ab z0 z1 z2 h1 h2 h3 h4 h5 h6 h7 z3 z4 z5 z6 F10 fc m10 ra (wz 0) MI10 AM10 INs5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold USTACK_TOP in AbT; lia)
                ST10 FR10 ZSH10 ZS10 GA10 GD10) as W.
  unfold diR in W.
  walk_cps W c10 Hc10' Σ5 MST. intros c11 Hc11. clear Hc10'.
  destruct (ASTA_unpack RT Σ5 _ _ c11 Hc11) as (ms11 & (m11 & x17b & -> & MU11 & WM11 & MI11 & ST11 & ZSH11 & ZS11 & GA11 & GD11) & Hc11'). clear Hc11.
  pose proof (agree_iv_trans _ _ m2 m10 m11 AGS10 (agree_iv_of_munch _ m10 m11 (As + 212) 5669 MU11 ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia))) as AGS11.
  pose proof (u8arr_agree asegs m10 m11 _ _ WIN10 ltac:(rewrite av8_length; pose proof (unbox _ DJw) as DJ; apply (agree_iv_of_munch _ m10 m11 _ _ MU11); [lia| lia| cbn [disjoint_from]; lia])) as WIN11.
  pose proof (u16arr_agree asegs m10 m11 _ _ PRV10 ltac:(rewrite av16_length; pose proof (unbox _ DJp) as DJ; apply (agree_iv_of_munch _ m10 m11 _ _ MU11); [lia| lia| cbn [disjoint_from]; lia])) as PRV11.
  pose proof (u16arr_agree asegs m10 m11 _ _ HD10 ltac:(rewrite av16_length; pose proof (unbox _ DJh) as DJ; apply (agree_iv_of_munch _ m10 m11 _ _ MU11); [lia| lia| cbn [disjoint_from]; lia])) as HD11.
  pose proof (u8arr_agree asegs m10 m11 _ _ PEND10 ltac:(rewrite av8_length; pose proof (unbox _ DJb) as DJ; apply (agree_iv_of_munch _ m10 m11 _ _ MU11); [lia| lia| cbn [disjoint_from]; lia])) as PEND11.
  assert (LIB11 : LIB_A m11).
  { apply (LIB_A_of_munch m10 m11 _ LIB10 MU11). intros x Hx. pose proof (LIB_FP_range x Hx). pose proof (unbox _ RAs) as (_ & _ & _ & RA4 & _).
    cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  assert (CP11 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ (bv_unsigned a) -> ~ (S <= bv_unsigned a < S + 112) -> m11 a = m a).
  { intros a Ha Ho. rewrite (MU11 a) by (pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha); pose proof (NCs _ Ha); cbn [outside]; repeat split; lia). exact (CP10 a Ha Ho). }
  clear WIN10 PRV10 HD10 PEND10 LIB10 AGS10 GA10 GD10 ZS10 ZSH10 FR10 ST10 CP10.

  set (L := Z_drep.mkDL S As Aw Ap Ah Ab 0 0).
  set (G := G5 jks jkw jkp jkh jkb). set (po := init_u64 (orc jks) 32 0 - Ab). set (sX := spreG2 G po (lvz lv) st).
  pose proof (AM10 m11 MU11 WM11) as ART11.
  assert (HOME5 : shome (rt_live RT Σ5) (rt_frames RT Σ5) [] S) by (apply (shome_mono _ _ _ _ _ _ HOME); home_incl).
  assert (APB : forall B n, (forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (B <= a < B + n)) -> 0 < n ->
                 apart S 112 B n).
  { intros B n NC Hn. apply apart_of_ncl; [| exact Hn]. intros x Hx. apply (NC x). home_ac. }
  assert (HULL : forall p n, In (p, n) (rt_live RT Σ5) -> p + n <= 0x10000 \/ di_top haI <= p).
  { intros p n Hin. cbn [di_top haI]. unfold ZA_SEGTOP. pose proof (af_live_range RT AF Σ5 m11 p n ART11 Hin) as (_ & _ & HR). unfold SEGTOP_A in HR. exact HR. }
  assert (DJ : forall p1 n1 p2 n2 l1 l2, rt_live RT Σ5 = l1 ++ (p1, n1) :: l2 -> In (p2, n2) (l1 ++ l2) -> apart p1 n1 p2 n2).
  { intros q1 n1 q2 n2 l1 l2 E Hin. unfold apart. exact (af_live_disj RT AF Σ5 m11 q1 n1 q2 n2 l1 l2 ART11 E Hin). }
  assert (LAYL : dlay_okA haI L).
  {
    unfold ZA_SEGTOP in RS. destruct RS as (RS1 & RS2 & RS3 & RS4 & RS5).
    constructor; unfold L; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab]; unfold apart, sh_apart.
    - split; [clear - As0; lia| split; [clear - As16; lia| split; [clear - AsT; unfold USTACK_TOP in AsT; lia| exact (HULL As 5968 INs5)]]].
    - split; [clear - Aw0; lia| split; [clear - Aw16; lia| split; [clear - AwT; unfold USTACK_TOP in AwT; lia| exact (HULL Aw 65536 INw5)]]].
    - split; [clear - Ap0; lia| split; [clear - Ap16; lia| split; [clear - ApT; unfold USTACK_TOP in ApT; lia| exact (HULL Ap 65536 INp5)]]].
    - split; [clear - Ah0; lia| split; [clear - Ah16; lia| split; [clear - AhT; unfold USTACK_TOP in AhT; lia| exact (HULL Ah 65536 INh5)]]].
    - split; [clear - Ab0; lia| split; [clear - Ab16; lia| split; [clear - AbT; unfold USTACK_TOP in AbT; lia| exact (HULL Ab 65536 INb5)]]].
    - cbn [di_top haI]. unfold ZA_SEGTOP. clear - RS1 RS2 RS3 RS4 S8. lia.
    - pose proof (DJ Aw 65536 As 5968 [(Ab, 65536); (Ah, 65536); (Ap, 65536)] _ LV5 ltac:(right; right; right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ap 65536 As 5968 [(Ab, 65536); (Ah, 65536)] _ LV5 ltac:(right; right; right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ah 65536 As 5968 [(Ab, 65536)] _ LV5 ltac:(right; right; right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ab 65536 As 5968 [] _ LV5 ltac:(right; right; right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ap 65536 Aw 65536 [(Ab, 65536); (Ah, 65536)] _ LV5 ltac:(right; right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ah 65536 Aw 65536 [(Ab, 65536)] _ LV5 ltac:(right; right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ab 65536 Aw 65536 [] _ LV5 ltac:(right; right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ah 65536 Ap 65536 [(Ab, 65536)] _ LV5 ltac:(right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ab 65536 Ap 65536 [] _ LV5 ltac:(right; left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (DJ Ab 65536 Ah 65536 [] _ LV5 ltac:(left; reflexivity)) as D. unfold apart in D. clear - D. lia.
    - pose proof (APB As 5968 NCs ltac:(lia)) as D. unfold apart in D. clear - D. lia.
    - pose proof (APB Aw 65536 NCw ltac:(lia)) as D. unfold apart in D. clear - D. lia.
    - pose proof (APB Ap 65536 NCp ltac:(lia)) as D. unfold apart in D. clear - D. lia.
    - pose proof (APB Ah 65536 NCh ltac:(lia)) as D. unfold apart in D. clear - D. lia.
    - pose proof (APB Ab 65536 NCb ltac:(lia)) as D. unfold apart in D. clear - D. lia.
    - pose proof (shome_shadow_apart RT AF Σ5 m11 [] S As 5968 ART11 HOME5 S8 INs5 ltac:(lia)) as D.
      rewrite SH14 in D. clear - D. lia.
    - pose proof (shome_shadow_apart RT AF Σ5 m11 [] S Aw 65536 ART11 HOME5 S8 INw5 ltac:(lia)) as D.
      rewrite SH14 in D. clear - D. lia.
    - pose proof (shome_shadow_apart RT AF Σ5 m11 [] S Ap 65536 ART11 HOME5 S8 INp5 ltac:(lia)) as D.
      rewrite SH14 in D. clear - D. lia.
    - pose proof (shome_shadow_apart RT AF Σ5 m11 [] S Ah 65536 ART11 HOME5 S8 INh5 ltac:(lia)) as D.
      rewrite SH14 in D. clear - D. lia.
    - pose proof (shome_shadow_apart RT AF Σ5 m11 [] S Ab 65536 ART11 HOME5 S8 INb5 ltac:(lia)) as D.
      rewrite SH14 in D. clear - D. lia.
    - pose proof (unbox _ SEP9) as D. clear - D. lia. }

  assert (AGr : forall lo' hi', As + 212 <= lo' -> hi' <= As + 5881 -> agree_iv lo' hi' m2 m11) by (intros lo' hi' H1 H2; eapply agree_iv_sub; [exact AGS11| lia| lia]).
  assert (DSTI : DSTi haI asegs m11 L sX).
  { subst sX. constructor.
    - exists (jp jks 12 4), (jp jks 52 4), (jp jks 73 3), (jp jks 92 4), (jp jks 148 4).
      rewrite (spreG2_A_cells G po (lvz lv) st L). unfold L, G, po. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab G5]. unfold diA6z, jw in GA11. close_cells GA11.
    - exists (jw jks 2904), (jw jks 2920), (jw jks 2928), (jw jks 2944), (jw jks 2952), (jw jks 2968), (jp jks 2916 4), (jp jks 2940 4), (jp jks 2964 4).
      rewrite (spreG2_Bi_cells G po (lvz lv) st). unfold L, G, s_raw. cbn [dl_As G5]. apply (rw_cells_agree asegs m2 m11 _ _ RBi). apply AGr; cbn [cells_size csize Nat.add dsBi_cells]; lia.
    - unfold dsC. rewrite (spreG2_C_cells G po (lvz lv) st). unfold L, G, s_raw. cbn [dl_As G5]. apply (rw_cells_agree asegs m2 m11 _ _ RC). apply AGr; cbn [cells_size csize Nat.add dsC_cells]; lia.
    - exists (jp jks 5881 7), (jp jks 5908 4), (jp jks 5938 2), (jp jks 5944 4), (jp jks 5960 4).  (* r2x: 1.4's 5-list dsD_cells *)
      rewrite (spreG2_D_cells G po (lvz lv) st L). unfold L, G, po. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab G5]. unfold diD6, jw in GD11. close_cells GD11.
    - apply (spreG2A_lt asegs). apply (dlt_agree asegs m2 m11 L); [unfold L, G, s_raw; cbn [G5]; exact Rlt| unfold L; cbn [dl_As]; apply AGr; lia].
    - apply (spreG2A_dt asegs). apply (ddt_agree asegs m2 m11 L); [unfold L, G, s_raw; cbn [G5]; exact Rdt| unfold L; cbn [dl_As]; apply AGr; lia].
    - apply (spreG2A_bt asegs). apply (dbt_agree asegs m2 m11 L); [unfold L, G, s_raw; cbn [G5]; exact Rbt| unfold L; cbn [dl_As]; apply AGr; lia].
    - apply (spreG2A_blc asegs). apply (dblc_agree asegs m2 m11 L); [unfold L, G, s_raw; cbn [G5]; exact Rblc| unfold L; cbn [dl_As]; apply AGr; lia].
    - apply (spreG2A_heap asegs). apply (dheap_agree asegs m2 m11 L); [unfold L, G, s_raw; cbn [G5]; exact Rheap| unfold L; cbn [dl_As]; apply AGr; lia].
    - apply (spreG2A_dep asegs). apply (ddep_agree asegs m2 m11 L); [unfold L, G, s_raw; cbn [G5]; exact Rdep| unfold L; cbn [dl_As]; apply AGr; lia].
    - apply (spreG2A_win asegs). unfold L, G. cbn [dl_Aw G5]. exact WIN11.
    - apply (spreG2A_prev asegs). unfold L, G. cbn [dl_Ap G5]. exact PRV11.
    - apply (spreG2A_head asegs). unfold L, G. cbn [dl_Ah G5]. exact HD11.
    - apply (spreG2A_pend asegs). unfold L, G. cbn [dl_Ab G5]. exact PEND11.
    - apply spreG2_lens.
    - exact LAYL. }

  assert (EU : bv_unsigned (wz sp_) = sp_) by (apply unsigned_lit; lia).
  assert (ENV11 : denvA RT Σ5 m11 L (bv_unsigned (wz sp_)) lo).
  { rewrite EU. constructor.
    + exact ART11.
    + exact MI11.
    + exact ST11.
    + exact LOW5.
    + exact SPT.
    + exact SPA.
    + unfold rt_ceil in SP0 |- *. rewrite VS5. exact SP0.
    + intros ch Hch. rewrite LV5. unfold L, dchunks in Hch. cbn [dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in Hch.
      destruct Hch as [<-|[<-|[<-|[<-|[<-|[]]]]]]; [left| right; left| right; right; left| do 3 right; left| do 4 right; left]; reflexivity.
    + unfold L. cbn [dl_S]. pose proof HOME5 as H5. destruct H5 as [HF|(p & n & INp & _ & P1 & P2 & P3 & P4)]; [left; exact HF| right].
      exists p, n. split; [exact INp|]. split; [| split; [exact P1| split; [exact P2| split; [exact P3| exact P4]]]].
      unfold dchunks. cbn [dl_As dl_Aw dl_Ap dl_Ah dl_Ab]. intros Hin.
      destruct Hin as [E|[E|[E|[E|[E|[]]]]]]; injection E as <- <-;
        [pose proof (APB Ab 65536 NCb ltac:(lia)) | pose proof (APB Ah 65536 NCh ltac:(lia)) | pose proof (APB Ap 65536 NCp ltac:(lia))
        | pose proof (APB Aw 65536 NCw ltac:(lia)) | pose proof (APB As 5968 NCs ltac:(lia))]; unfold apart in *; lia.
    + unfold L. cbn [dl_S]. exact ZSH11.
    + rewrite FRS5. exact FRM.
    + exact LIB11. }
  pose proof (spreG2_facts G po (lvz lv) st) as (CHK & WRP & HLV & HW & HH). fold sX in CHK, WRP, HLV, HW, HH.

  eapply (cps_realizes asegs _ _ T c11).
  { apply (deflateReset_proofG_gz RT AF AXF MSET TRINIT Σ5 PMc ra (wz sp_) gp (wz TP_A) z0 z1 z2 s0 s1 (wz S) (wz (As + 72)) (wz 8) (wz st) (wz (lvz lv)) (wz 49149) (wz 65536) x17b
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6 F10 fc m11 L sX ni ai ti no ao to p1 p2 (wz 0) dt p3 adl resv lo FDO MST eq_refl eq_refl DSTI).
    - unfold L. cbn [dl_S dl_As]. exact ZS11.
    - exact CHK.
    - rewrite WRP. lia.
    - rewrite HLV. exact HlvZ.
    - exact HW.
    - exact HH.
    - exact ENV11.
    - rewrite EU. unfold ZA_DR_STACK, RT_STACK in *. lia. }
  { exact Hc11'. }
  clear Hc11'. intros c12 (Σ6 & Hc12 & SAME6).
  destruct (ASTA_unpack RT Σ6 _ _ c12 Hc12) as (ms12 & (v12 & m12 & RS12 & (ART12 & MI12 & WM12 & ST12) & PRES12 & -> & ZS12 & DST12) & Hc12'). clear Hc12.
  rewrite EU in ST12, PRES12. pose proof SAME6 as (LV6 & FRS6 & SP6 & CR6).

  apply Hk. exists Σ6, As, Aw, Ap, Ah, Ab, jks, jkw, jkp, jkh, jkb. split.
  - eapply ASTA_conseq; [exact Hc12'|]. intros ms <-.
    destruct RS12 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & F12 & fc12 & ->).
    exists m12. split; [rewrite ESP; unfold ret_stF; do 16 eexists; change (wint Z_OK) with (wz 0); reflexivity|].
    split.
    { split; [exact ART12| split; [exact MI12| split; [| exact ST12]]].
      apply (wmono_trans _ _ _ _ WM1). apply (wmono_trans _ _ _ _ WM2a). apply (wmono_trans _ _ _ _ WM2m). apply (wmono_trans _ _ _ _ WM3). apply (wmono_trans _ _ _ _ WM4).
      apply (wmono_trans _ _ _ _ WM5). apply (wmono_trans _ _ _ _ WM6). apply (wmono_trans _ _ _ _ WM7). apply (wmono_trans _ _ _ _ WM8).
      apply (wmono_trans _ _ _ _ WM9). apply (wmono_trans _ _ _ _ WM10). apply (wmono_trans _ _ _ _ WM11). exact WM12. }
    split.
    { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
      pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha) as AL. pose proof (NCs _ Ha) as N1. pose proof (NCh _ Ha) as N2.
      rewrite (PRES12 a).
      - exact (CP11 a Ha Ho).
      - rewrite LV5, FRS5. apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; do 5 right; exact He| auto| lia].
      - unfold dr_W, L. cbn [dl_S dl_As dl_Ah outside]. repeat split; first [exact I| lia]. }
    unfold zs_rawA in ZS12. apply rw_cells_app in ZS12. destruct ZS12 as [ZP ZQ]. unfold L in ZP, ZQ. cbn [dl_S dl_As] in ZP, ZQ.
    split; [exact ZP|].

    split.
    * unfold dzq. cbn [zs_msg zs_data_type zs_adler zsG2]. exists p3, resv.
      unfold zs_pub in ZQ. cbn [cells_size csize Nat.add app] in ZQ. unfold zs_priv_cells, L, MSG_NULL, msg_ptr. cbn [dl_S dl_As di_zcalloc di_zcfree haI Z.ltb].
      unfold ZA_ZCALLOC, ZA_ZCFREE in ZQ |- *. close_cells ZQ.
    * (* r1x: the reset's 1.4 state is 1.3.1's at gzhead 0 (deflateInit2_'s Z_NULL) *)
      rewrite (WA_DResetBr14.dreset14_as_131 sX CHK ltac:(unfold sX; reflexivity)) in DST12.
      rewrite (rk_wrap_pos sX) in DST12 by (rewrite WRP; lia). unfold sX in DST12.
      rewrite (dinitG2_state_eq G po (lvz lv) st) in DST12. exact DST12.
  - rewrite LV6, FRS6, SP6, LV5, FRS5, SP5. unfold d_chunks. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite (proj1 CR6), VS5; reflexivity|].
    split; [unfold ZA_DINITG_COST; rewrite CR5 in CR6; lia|].
    exact (conj LKs (conj LKw (conj LKp (conj LKh (conj LKb (conj As16 (conj Aw16 (conj Ap16 (conj Ah16 (conj Ab16 EJs)))))))))).
Qed.
End DINITZ.

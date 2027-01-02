(* SPDX-License-Identifier: MIT *)
(** * GzWA.WA_DInit2rt: deflateInit2_'s rejection arm at gz_init's call, the theorem

    [deflateInit2_rejGZ : deflateInit2_rej_cpsGZ RT lv st V]: gz_init's call of deflateInit2_ (0x8b208) at windowBits
    31 with a bad level / strategy ([dinit2_bad]) returns Z_STREAM_ERROR with no allocation (the runtime state
    unchanged), the stream's public part as it was and its private 64 bytes some bytes, nothing else of the client's
    changed: plain GzW's dinit2 spec, its [inr] case.  The stream lies where denvA's home pass says
    ([shome .. [] S]: gzio's z_stream in the gz_state, a live chunk; or a fake frame).  States over the combined stage
    with the denvA pass (ret_st with the caller's fcsr). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzWA Require Import WA_DInit2 WA_DInit2a WA_DInit2r.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ApiR.
Variable RT : rt_sig.

(** gz_init's call with a bad level / strategy (A.Zg_dinit_ifaceGA's [deflateInit_cpsG] layout): Z_STREAM_ERROR *)
Definition deflateInit2_rej_cpsGZ (lv st V : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wint lv -> a2 = wz 8 -> a3 = wz 31 -> a4 = wz 8 -> a5 = wint st -> a6 = wz V -> a7 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  S mod 8 = 0 -> ZA_SEGTOP <= S -> shome (rt_live RT Σ) (rt_frames RT Σ) [] S -> acc asegs m S ZS_SIZEOF ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 176 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  ro_cells asegs m V [C1 (Z_to_bv 8 49)] -> acc asegs m V 1 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DEFLATE_INIT2 m)))
    (ASTA RT Σ PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_STREAM_ERROR) fc m' ms
         /\ rt_after RT Σ (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ rw_cells asegs m' S (zs_pub ni ai ti no ao to p1 p2) /\ (exists j, rw_cells asegs m' (S + 48) [CB 64 j]))).

End ApiR.

Section DINITR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the stream's own shadow lies apart from its bytes *)
Lemma shome_self_shadow : forall Σ (m : mem) ex S, ART RT Σ m -> shome (rt_live RT Σ) (rt_frames RT Σ) ex S -> S mod 8 = 0 ->
  S + 112 <= shad S \/ shad S + 14 <= S.
Proof using AF.
  intros Σ m ex S HA HOME S8.
  pose proof (shad_add8 S 14 S8) as E14. change (8 * 14) with 112 in E14.
  destruct HOME as [(f & k & IN & H1 & H2)|(p & n & IN & NE & H1 & H2 & H3 & H4)].
  - pose proof (proj2 (af_fshadow_apart RT AF Σ m f k HA IN) f k IN) as D. pose proof (fs_size_nonneg k).
    pose proof (shad_mono f S H1). pose proof (shad_mono (S + 112) (f + fs_size k) ltac:(lia)). lia.
  - destruct (Z_le_gt_dec (S + 112) (shad S)) as [L1|L1]; [left; exact L1|].
    destruct (Z_le_gt_dec (shad S + 14) S) as [L2|L2]; [right; exact L2|].
    exfalso. pose proof (shad_mono p S H1). pose proof (shad_mono (S + 112) (p + n) H2).
    destruct (Z_le_gt_dec S (shad S)) as [L3|L3].
    + apply (live_shadow_not_live RT AF Σ m p n (shad S) HA IN H3); [lia|]. exists p, n. split; [exact IN| lia].
    + apply (live_shadow_not_live RT AF Σ m p n S HA IN H3); [lia|]. exists p, n. split; [exact IN| lia].
Qed.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem deflateInit2_rejGZ : forall lv st, - 2^31 <= lv < 2^31 -> - 2^31 <= st < 2^31 -> dinit2_bad lv st ->
  forall V, 0 < V -> V + 8 <= ZA_SEGTOP -> V mod 8 = 0 -> deflateInit2_rej_cpsGZ RT lv st V.
Proof.
  intros lv st HLV HST BAD V HV0 HV1 HV8. unfold deflateInit2_rej_cpsGZ.
  assert (HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0) by (split; [exact HV0| split; [exact HV1| exact HV8]]).
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2 jmsg jstate jrest lo.
  intros FDO MST -> -> -> -> -> -> -> -> -> STRM S8 SLO HOME ACC ART0 MI0 ST0 LOW LOR SPT VBY VACC. intros T c Hc Hk.
  unfold ZS_SIZEOF in STRM, ACC |- *.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (shome_range RT AF Σ m _ _ ART0 HOME) as (S0 & SHI).
  unfold STACK_WIN, USTACK_TOP in *.
  assert (G_LO : lo + 176 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo) by (unfold ZA_SEGTOP, SEGTOP_A in *; lia).
  pose proof (shome_self_shadow Σ m [] S ART0 HOME S8) as SEP9.
  destruct (zs_tail_recast asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0)]) jrest ltac:(rewrite <- app_assoc; exact STRM))
    as (dt & p3 & adl & resv & ZS0). clear STRM.
  rewrite <- app_assoc in ZS0. cbn [app] in ZS0.
  assert (ZSH0 : zsh asegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  pose proof (proj1 (af_got_lib RT AF Σ m ART0)) as GOTL.
  destruct (VACC 0 ltac:(lia)) as (vb & VBSH & VBOK). rewrite Z.add_0_r in VBSH, VBOK. clear VACC.
  assert (VB : ro_cells asegs m (shad V) [C1 vb]).
  { split; [cbn; split; [reflexivity| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact VBSH. }
  assert (VBOK' : bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) by (unfold sh_ok in VBOK; rewrite HV8 in VBOK; lia).

  pose proof (di_w1rz S lo sp_ lv st V gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 p3 adl resv G_LO G_LOS G_SPH RS SEP9 HLV HST BAD HV
                ra (wz TP_A) t0 t1 t2 t3 t4 t5 t6 F fc m jmsg jstate dt vb ST0 MI0 (af_client_consts RT AF Σ m ART0) GOTL VB VBOK' VBY ZSH0 ZS0) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  apply Hk. eapply ASTA_conseq; [exact Hc1|]. intros ms (m1 & RS1 & MU1 & WM1 & MI1 & ST1 & ZS1 & ZSH1).
  exists m1. split; [rewrite ESP; exact RS1|].
  split.
  { split; [| split; [exact MI1| split; [exact WM1| exact ST1]]].
    apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1).
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. home_ac. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _).
    pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha) as AL.
    apply MU1. cbn [outside]. split; [| split; [| exact I]].
    - intros H. destruct AL as [AL|AL]; lia.
    - exact Ho. }
  unfold zs_rawJ in ZS1. apply rw_cells_app in ZS1. destruct ZS1 as [ZP ZQ].
  split; [exact ZP|].
  destruct (rw_cells_forget asegs m1 _ _ ZQ) as (j & Hj). exists j.
  unfold zs_pub in Hj. cbn [cells_size csize Nat.add app length] in Hj |- *. exact Hj.
Qed.
End DINITR.

(** * ZL2W.RtM2RunInit — run_init's contract (RtM2MemDefs.rt_run_init_spec) at the concrete run core of RtM2Run,
      from run_init's walks (U_run_init s1 .. s6) and the contracts of memset, deflateInit2_ and inflateInit2_
      (RtM2ZDefs) and malloc (RtM2Defs).

    run_init(r, pl): memset(r + 8, 0, 312); r->pl, r->efd and the streams' allocator fields stored;
    deflateInit2_(&r->ds, ...), checked; r->is's fields stored; inflateInit2_(&r->is, ...), checked;
    r->cbuf = rt_xmalloc(65536); r->obuf = rt_xmalloc(65536).  The calls run at run_init's frame (sp - 48).  The run
    is the caller's memory the call is given ([client]); run_init's own stores into it are client writes. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImage asan_ubsan_agrees.ZL2W.U_rt_settings_decode asan_ubsan_agrees.ZL2W.U_rt_plan_chain asan_ubsan_agrees.ZL2W.RtM2Defs asan_ubsan_agrees.ZL2W.RtM2Kit
  asan_ubsan_agrees.ZL2W.RtM2Whole asan_ubsan_agrees.ZL2W.RtM2MemDefs asan_ubsan_agrees.ZL2W.RtM2Run asan_ubsan_agrees.ZL2W.RtM2ZDefs asan_ubsan_agrees.ZL2W.RtM2RunEnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_run_init U_cells_conv.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation zb := U_run_init.zb.

(** ** Zero runs *)

Lemma skipn_rep : forall (x : byte) n k, skipn k (repeat x n) = repeat x (n - k).
Proof. intros x. induction n as [|n IH]; intros [|k]; cbn; try reflexivity. apply IH. Qed.

Lemma firstn_rep : forall (x : byte) n j, (j <= n)%nat -> firstn j (repeat x n) = repeat x j.
Proof. intros x. induction n as [|n IH]; intros [|j] H; cbn; try reflexivity; [lia| f_equal; apply IH; lia]. Qed.

Lemma rwc_zcut : forall m A n k j, rw_cells psegs m A [CB n (zb n)] -> (k + j <= n)%nat ->
  rw_cells psegs m (A + Z.of_nat k) [CB j (zb j)].
Proof.
  intros m A n k j H Hk. pose proof (rwc_cut m A n (zb n) k j H Hk) as E. unfold U_run_init.zb in *.
  rewrite skipn_rep, firstn_rep in E by lia. exact E.
Qed.

Lemma zb8_w : le_bytes_to_word (zb 8) = wz 0.
Proof. reflexivity. Qed.

Lemma zb4_w : le_bytes_to_word (zb 4) = wz 0.
Proof. reflexivity. Qed.

Lemma rwc_z8 : forall m A, rw_cells psegs m A [CB 8 (zb 8)] -> rw_cells psegs m A [C8 (wz 0)].
Proof. intros m A H. rewrite <- zb8_w. exact (U_cells_conv.cc_cb8 psegs m A [] [] _ H). Qed.

Lemma rwc_z4 : forall m A, rw_cells psegs m A [CB 4 (zb 4)] -> rw_cells psegs m A [C4 (wz 0)].
Proof. intros m A H. rewrite <- zb4_w. exact (U_cells_conv.cc_cb4 psegs m A [] [] _ H). Qed.

(** any cells, as the bytes they are *)
Lemma rwc_flat : forall m A cs, rw_cells psegs m A cs -> rw_cells psegs m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros m A cs [[Hwf Hb] Hw]. split; [split|].
  - cbn. split; [apply cells_bytes_length; exact Hwf| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Hw.
Qed.

(** ** Memory unchanged above [A] outside [W] *)

Definition agree_out (W : list (Z * Z)) (A : Z) (m m' : mem) : Prop :=
  forall x : word, A <= bv_unsigned x -> outside W (bv_unsigned x) -> m' x = m x.

Lemma outside_app_inv : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H; cbn in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

Lemma ao_carry : forall W A m m' B cs, agree_out W A m m' -> rw_cells psegs m B cs -> A <= B ->
  disjoint_from W B (Z.of_nat (cells_size cs)) -> rw_cells psegs m' B cs.
Proof.
  intros W A m m' B cs AO H HA D. apply (rw_cells_agree psegs m m' B cs H).
  intros x Hx. apply AO; [lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Lemma ao_munch : forall W A (m m' : mem), munch W m m' -> agree_out W A m m'.
Proof. intros W A m m' MU x _ Hx. exact (MU x Hx). Qed.

Lemma ao_trans : forall W1 W2 A m1 m2 m3, agree_out W1 A m1 m2 -> agree_out W2 A m2 m3 -> agree_out (W1 ++ W2) A m1 m3.
Proof.
  intros W1 W2 A m1 m2 m3 H1 H2 x HA Ho. destruct (outside_app_inv W1 W2 _ Ho) as [O1 O2].
  rewrite (H2 x HA O2). exact (H1 x HA O1).
Qed.

(** ** Kept footprints *)

Lemma outside_In : forall (W : list (Z * Z)) x, outside W x <-> (forall l h, In (l, h) W -> ~ (l <= x < h)).
Proof.
  induction W as [|[l0 h0] W IH]; intros x; cbn; split.
  - intros _ l h [].
  - intros _. exact I.
  - intros [H1 H2] l h [E|Hin]; [inversion E; subst; exact H1| exact (proj1 (IH x) H2 l h Hin)].
  - intros H. split; [apply H; left; reflexivity| apply (proj2 (IH x)); intros l h Hin; apply H; right; exact Hin].
Qed.

Lemma keeps_incl : forall (V V' : list (Z * Z)) (m m' : mem), keeps psegs V m m' -> incl V' V -> keeps psegs V' m m'.
Proof.
  intros V V' m m' H HI. eapply keeps_sub; [exact H|]. intros a Ha Ho. apply Ha. apply (proj2 (outside_In V' a)).
  intros l h Hin. exact (proj1 (outside_In V a) Ho l h (HI _ Hin)).
Qed.

(** a client region lies apart from every owned block *)
Lemma apart_of_sep : forall (V : list (Z * Z)) E n l h,
  Forall (fun iv => E + n <= fst iv \/ snd iv <= E) V -> E <= l -> h <= E + n -> apart_iv [(l, h)] V.
Proof.
  intros V E n l h HV H1 H2. unfold apart_iv. constructor; [| constructor].
  eapply Forall_impl; [| exact HV]. intros [a b] H; cbn in *; lia.
Qed.

(** ** The run as segment 2 leaves it, in pieces *)

Lemma ri_run1_parts : forall m R PL, rw_cells psegs m R (U_run_init.ri_run1 PL) ->
  rw_cells psegs m R [C8 (wz PL)]
  /\ rw_cells psegs m (R + 8) [CB 64 (zb 64); C8 (wz U_run_init.ri_zalloc_fn); C8 (wz U_run_init.ri_zfree_fn)]
  /\ rw_cells psegs m (R + 88) [CB 200 (zb 200)]
  /\ rw_cells psegs m (R + 288) [C4 (wz (-1))]
  /\ rw_cells psegs m (R + 292) [CB 28 (zb 28)].
Proof.
  intros m R PL H.
  assert (H' : rw_cells psegs m R
                 ([C8 (wz PL)] ++ [CB 64 (zb 64); C8 (wz U_run_init.ri_zalloc_fn); C8 (wz U_run_init.ri_zfree_fn)]
                  ++ [CB 200 (zb 200)] ++ [C4 (wz (-1))] ++ [CB 28 (zb 28)])) by exact H.
  apply rwc_app in H'. destruct H' as [H0 H']. apply rwc_app in H'. destruct H' as [H1 H'].
  apply rwc_app in H'. destruct H' as [H2 H']. apply rwc_app in H'. destruct H' as [H3 H4].
  cbn [cells_size csize] in *.
  split; [exact H0|]. split; [eapply rwc_eq; [exact H1| lia]|]. split; [eapply rwc_eq; [exact H2| lia]|].
  split; [eapply rwc_eq; [exact H3| lia]| eapply rwc_eq; [exact H4| lia]].
Qed.

(** inflateInit2_'s window bits, the settings' last int *)
Lemma set_iwb : forall m PL st, rw_cells psegs m PL (settings_cells st) ->
  ro_cells psegs m (PL + 24) [C4 (wz (s_iwbits st))].
Proof.
  intros m PL st H.
  assert (H' : rw_cells psegs m PL
                 ([C4 (wz (s_level st)); C4 (wz (s_strategy st)); C4 (wz (s_format st)); C4 (wz (s_window st));
                   C4 (wz (s_wbits st)); C4 (wz (s_mem st))] ++ [C4 (wz (s_iwbits st))])) by exact H.
  apply rwc_app in H'. destruct H' as [_ H']. cbn [cells_size csize] in H'.
  eapply roc_eq; [exact (proj1 H')| lia].
Qed.

Lemma bytes_at_nil : forall (m : mem) A, 0 <= A <= 2 ^ 64 -> bytes_at psegs m A [].
Proof. intros m A H. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

Ltac dj := cbn [disjoint_from app cells_size csize zpub U_run_init.ri_frame settings_cells]; repeat split; lia.

Section RunInit.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
(* r8 (         ): no output-total budget (RtM2OBud leaves the build) *)
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
(** the caller's memory a call is given stays its, at a lower stack pointer and whatever the state *)
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cstate : forall c s s' sp a n, client c s sp a n -> client c s' sp a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis MEMSET : rt_memset_spec env frame client zstk.
Hypothesis DINIT : rt_dinit_spec z addr env frame client zstk dsr dsown.
Hypothesis IINIT : rt_iinit_spec z addr env frame client zstk isr isown.
Hypothesis MALLOC : rt_malloc_spec e addr env frame cstk.
Hypothesis HRI : 0 <= zstk ZMemset /\ 0 <= zstk ZDInit /\ 0 <= zstk ZIInit /\ 0 <= cstk RCMalloc
  /\ 48 + zstk ZMemset <= hstk HRunInit /\ 48 + zstk ZDInit <= hstk HRunInit /\ 48 + zstk ZIInit <= hstk HRunInit
  /\ 48 + cstk RCMalloc <= hstk HRunInit.

Local Notation rcore := (rcore_c z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

Lemma ao_frame : forall c s s' m m' fp X, frame c s s' m m' fp X -> agree_out X (bv_unsigned fp) m m'.
Proof using St ptr Cl addr env frame client LAWS. intros c s s' m m' fp X F x H1 H2. exact (agree_call addr env frame client LAWS c s s' m m' fp X x F H1 H2). Qed.

(** a client write keeps what the owned blocks hold *)
Lemma keeps_cwrite : forall c s m m' O sp tp lo E n l h,
  env c s m O sp tp lo -> client c s sp E n -> munch [(l, h)] m m' -> wmono psegs m m' -> E <= l -> h <= E + n ->
  keeps psegs (fp_of addr O) m m'.
Proof.
  intros c s m m' O sp tp lo E n l h EV CL MU WM H1 H2.
  pose proof LAWS as LW. destruct LW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  eapply keeps_of_munch; [exact MU| exact WM|]. eapply apart_of_sep; [exact (L_csep _ _ _ _ _ _ _ _ _ EV CL)| exact H1| exact H2].
Qed.

Theorem rt_run_init_c : rt_run_init_spec e z addr env frame client hstk rcore rown.
Proof.
  intros O pl R PL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo E (A0 & A1 & (j320 & J) & PC & POK & SPR & SPL & RR & PLR & APL & CLR & RM8) AL ALN FRM.
  subst a0 a1.
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  destruct HRI as (HZ1 & HZ2 & HZ3 & HZ4 & HB1 & HB2 & HB3 & HB4).
  unfold RT_RUN in RR, APL, CLR.
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0. pose proof STK0 as (LO0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  set (sp1 := wz (bv_unsigned sp - 48)).
  assert (HS1 : bv_unsigned sp1 = bv_unsigned sp - 48) by (unfold sp1; apply unsigned_lit; lia).
  assert (AL1 : bv_unsigned sp1 mod 16 = 0) by (rewrite HS1; Z.div_mod_to_equations; lia).
  destruct POK as (_ & _ & _ & _ & _ & (SL & SS & SWB & SML & SIW & DSO & ISO)).
  (* segment 1: the frame, then memset(r + 8, 0, 312) *)
  pose proof U_run_init.run_init_s1_proof as W1. unfold U_run_init.run_init_s1_stmt in W1.
  unfold mrun_init. cbv zeta.
  eapply implM_evt.
  { apply (W1 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo R PL);
      [exact STK0| lia| lia| lia| exact (L_mi _ _ _ _ _ _ _ E)]. }
  intros ms1 (m1 & -> & FRC & STK1 & MU1 & WM1 & MI1).
  fold sp1.
  assert (SUB1 : sub_fp [(bv_unsigned sp - 48, bv_unsigned sp)] ((lo, bv_unsigned sp) :: fp_of addr O)).
  { intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct (L_own c s m m1 O sp tp lo E ltac:(eapply munch_weaken; [exact SUB1| exact MU1]) WM1 MI1) as [E1 FR1].
  assert (J1 : rw_cells psegs m1 R [CB 320 j320])
    by (eapply (carry addr env frame client LAWS); [exact FR1| exact J| lia| exact I]).
  assert (PC1 : plan_cells m1 PL pl)
    by (eapply (plan_cells_carry addr env frame client LAWS); [exact FR1| exact PC| lia| exact I]).
  apply implM_tt. apply implM_bind'. eapply implM_mono.
  { apply (MEMSET O (R + 8) 312).
    - eapply call_env; [exact LAWS| exact E1| rewrite HS1; lia].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists (firstn 312 (skipn 8 j320)); exact (rwc_cut m1 R 320 j320 8 312 J1 ltac:(lia))|].
      split; [rewrite HS1; lia|]. split; [lia|]. split; [lia|].
      eapply L_csub; [eapply L_cmono; [exact CLR| lia]| lia| lia| lia].
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM. }
  intros [] st2 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0M & ZM)).
  cbv beta in ENV2 |- *. subst a0b.
  rewrite ret_pc_even by (unfold U_run_init.run_init_ret1; first [lia| reflexivity]).
  pose proof (ao_frame _ _ _ _ _ _ _ FRAME2) as AO12.
  pose proof (rwc_cut m1 R 320 j320 0 8 J1 ltac:(lia)) as P0. replace (R + Z.of_nat 0) with R in P0 by lia.
  assert (P0m2 : rw_cells psegs m2 R [CB 8 (firstn 8 (skipn 0 j320))])
    by (eapply ao_carry; [exact AO12| exact P0| lia| dj]).
  pose proof PC1 as (PS1 & _).
  assert (PS2 : rw_cells psegs m2 PL (settings_cells (p_set pl)))
    by (eapply ao_carry; [exact AO12| exact PS1| lia| dj]).
  (* segment 2: r->pl, r->efd, ds's allocator; on to deflateInit2_ *)
  pose proof U_run_init.run_init_s2_proof as W2. unfold U_run_init.run_init_s2_stmt in W2.
  eapply implM_evt.
  { apply (W2 (wz U_run_init.run_init_ret1) sp1 gp tp t0b t1b t2b (wz (R + 8)) a1b a2b a3b a4b a5b a6b a7b
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m2 R PL
             (s_level (p_set pl)) (s_strategy (p_set pl)) (s_format (p_set pl)) (s_window (p_set pl))
             (s_wbits (p_set pl)) (s_mem (p_set pl)) (s_iwbits (p_set pl)) (firstn 8 (skipn 0 j320)));
      [lia| lia| lia| lia| lia| | exact (proj1 PS2)| exact SL| exact SS| exact SWB| exact SML|
       exact (L_mi _ _ _ _ _ _ _ ENV2)].
    exact (rwc_join _ _ _ _ _ P0m2 ZM ltac:(cbn [cells_size csize]; lia)). }
  intros ms3 (m3 & -> & RUN1 & MU3 & WM3 & MI3).
  assert (CL2 : client c st2 sp1 R 320) by (apply (L_cstate c s); eapply L_cmono; [exact CLR| lia]).
  destruct (L_cwrite c st2 m2 m3 O sp1 tp lo R 320 ENV2 CL2 MU3 WM3 MI3) as [E3 FR3].
  destruct (ri_run1_parts m3 R PL RUN1) as (RP0 & RP1 & RP2 & RP3 & RP4).
  assert (ZI1 : rw_cells psegs m3 (R + 8) (zinit_cells (zb 52) (zb 8) (zb 8))).
  { assert (H : rw_cells psegs m3 (R + 8)
                  ([CB 64 (zb 64)] ++ [C8 (wz U_run_init.ri_zalloc_fn); C8 (wz U_run_init.ri_zfree_fn)]))
      by exact RP1.
    apply rwc_app in H. destruct H as [H64 HZF].
    pose proof (rwc_z8 _ _ (rwc_zcut _ _ 64 0 8 H64 ltac:(lia))) as Y0.
    replace (R + 8 + Z.of_nat 0) with (R + 8) in Y0 by lia.
    pose proof (rwc_z4 _ _ (rwc_zcut _ _ 64 8 4 H64 ltac:(lia))) as Y1.
    pose proof (rwc_zcut _ _ 64 12 52 H64 ltac:(lia)) as Y2.
    pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 0 8 RP2 ltac:(lia))) as Z0.
    pose proof (rwc_zcut _ _ 200 8 8 RP2 ltac:(lia)) as Z1a.
    pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 16 8 RP2 ltac:(lia))) as Z1b.
    pose proof (rwc_zcut _ _ 200 24 8 RP2 ltac:(lia)) as Z1c.
    exact (rwc_join _ _ _ _ _ Y0
             (rwc_join _ _ _ _ _ Y1
                (rwc_join _ _ _ _ _ Y2
                   (rwc_join _ _ _ _ _ HZF
                      (rwc_join _ _ _ _ _ Z0
                         (rwc_join _ _ _ _ _ Z1a (rwc_join _ _ _ _ _ Z1b Z1c ltac:(cbn [cells_size csize]; lia))
                            ltac:(cbn [cells_size csize]; lia))
                         ltac:(cbn [cells_size csize]; lia))
                      ltac:(cbn [cells_size csize]; lia))
                   ltac:(cbn [cells_size csize]; lia))
                ltac:(cbn [cells_size csize]; lia))
             ltac:(cbn [cells_size csize]; lia)). }
  (* deflateInit2_(&r->ds, level, 8, window_bits, mem_level, strategy, version, 112), checked *)
  apply (implM_ebind e MON).
  eapply implM_mono.
  { apply (DINIT O (R + 8) (s_level (p_set pl)) (s_wbits (p_set pl)) (s_mem (p_set pl)) (s_strategy (p_set pl))).
    - exact E3.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists (zb 52), (zb 8), (zb 8); exact ZI1|].
      split; [lia|]. split; [lia|]. split; [exact SL|]. split; [exact SWB|]. split; [exact SML|].
      split; [exact SS| split; [exact DSO| split; [eapply L_csub; [exact CL2| lia| lia| lia]|
                                                    rewrite Zplus_mod, RM8; reflexivity]]].
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM2. }
  intros [dret ds0] st3 ms4 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & (A0D & DRR & DOK & CB4)).
  cbv beta in ENV4. cbn [fst snd] in A0D, DRR, DOK, ENV4. cbv beta iota. subst a0c. rewrite rwint_wz.
  rewrite ret_pc_even by (unfold U_run_init.run_init_ret2; first [lia| reflexivity]).
  apply (implM_mchk e MON). intros D0. subst dret.
  destruct (DOK eq_refl) as (DS4 & DT0 & DO0 & (dnin & dnout & daout & dp1 & dp2 & DZ4)).
  change (if 0 =? 0 then O ++ dsown ds0 else O) with (O ++ dsown ds0) in ENV4.
  pose proof (ao_frame _ _ _ _ _ _ _ FRAME4) as AO34.
  (* segment 3: r->is's fields; on to inflateInit2_ *)
  assert (Z120 : rw_cells psegs m4 (R + 120) [CB 112 (zb 112)]).
  { eapply ao_carry; [exact AO34| | lia| dj].
    pose proof (rwc_zcut _ _ 200 32 112 RP2 ltac:(lia)) as H. eapply rwc_eq; [exact H| lia]. }
  assert (IWB : ro_cells psegs m4 (PL + 24) [C4 (wz (s_iwbits (p_set pl)))]).
  { apply set_iwb. eapply ao_carry; [exact AO34| | lia| dj].
    eapply ao_carry; [exact (ao_munch _ (bv_unsigned sp1) _ _ MU3)| exact PS2| lia| dj]. }
  pose proof U_run_init.run_init_s3_proof as W3. unfold U_run_init.run_init_s3_stmt in W3.
  eapply implM_evt.
  { apply (W3 (wz U_run_init.run_init_ret2) sp1 gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c (wz (R + 8))
             s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c Fc fcc m4 R PL (s_iwbits (p_set pl)));
      [lia| lia| lia| lia| lia| exact Z120| exact IWB| exact SIW| exact (L_mi _ _ _ _ _ _ _ ENV4)]. }
  intros ms5 (m5 & -> & IS1 & MU5 & WM5 & MI5).
  assert (CL3 : client c st3 sp1 R 320) by (apply (L_cstate c s); eapply L_cmono; [exact CLR| lia]).
  assert (MU5' : munch [(R, R + 320)] m4 m5).
  { eapply munch_weaken; [| exact MU5]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct (L_cwrite c st3 m4 m5 (O ++ dsown ds0) sp1 tp lo R 320 ENV4 CL3 MU5' WM5 MI5) as [E5 FR5].
  pose proof (keeps_cwrite c st3 m4 m5 (O ++ dsown ds0) sp1 tp lo R 320 (R + 120) (R + 232) ENV4 CL3 MU5 WM5
                ltac:(lia) ltac:(lia)) as KP5.
  assert (ZI2 : rw_cells psegs m5 (R + 120) (zinit_cells (zb 52) (zb 8) (zb 8))).
  { assert (H : rw_cells psegs m5 (R + 120)
                  ([C8 (wz 0); C4 (wz 0); CB 52 (zb 52); C8 (wz U_run_init.ri_zalloc_fn); C8 (wz U_run_init.ri_zfree_fn);
                    C8 (wz 0)] ++ [CB 24 (zb 24)])) by exact IS1.
    apply rwc_app in H. destruct H as [I1a I1b].
    pose proof (rwc_zcut _ _ 24 0 8 I1b ltac:(lia)) as V0.
    pose proof (rwc_z8 _ _ (rwc_zcut _ _ 24 8 8 I1b ltac:(lia))) as V1.
    pose proof (rwc_zcut _ _ 24 16 8 I1b ltac:(lia)) as V2.
    exact (rwc_join _ _ _ _ _ I1a
             (rwc_join _ _ _ _ _ V0 (rwc_join _ _ _ _ _ V1 V2 ltac:(cbn [cells_size csize]; lia))
                ltac:(cbn [cells_size csize]; lia))
             ltac:(cbn [cells_size csize]; lia)). }
  (* inflateInit2_(&r->is, inf_window_bits, version, 112), checked *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (IINIT (O ++ dsown ds0) (R + 120) (s_iwbits (p_set pl))).
    - exact E5.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [eexists; eexists; eexists; exact ZI2|]. split; [lia|]. split; [lia|].
      split; [exact SIW| split; [exact ISO| split; [eapply L_csub; [exact CL3| lia| lia| lia]|
                                                    rewrite Zplus_mod, RM8; reflexivity]]].
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM4. }
  intros [iret is0] st4 ms6 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m6 & -> & FRM6 & ENV6 & FRAME6 & KEEP6 & (A0I & IRR & IOK & CB6)).
  cbv beta in ENV6. cbn [fst snd] in A0I, IRR, IOK, ENV6. cbv beta iota. subst a0d. rewrite rwint_wz.
  rewrite ret_pc_even by (unfold U_run_init.run_init_ret3; first [lia| reflexivity]).
  apply (implM_mchk e MON). intros I0. subst iret.
  destruct (IOK eq_refl) as (IS6 & IT0 & IO0 & (inout & iaout & ip1 & ip2 & IZ6)).
  change (if 0 =? 0 then (O ++ dsown ds0) ++ isown is0 else O ++ dsown ds0) with ((O ++ dsown ds0) ++ isown is0)
    in ENV6.
  pose proof (ao_frame _ _ _ _ _ _ _ FRAME6) as AO56.
  (* segment 4: on to malloc(65536) *)
  pose proof U_run_init.run_init_s4_proof as W4. unfold U_run_init.run_init_s4_stmt in W4.
  eapply implM_evt.
  { apply (W4 (wz U_run_init.run_init_ret3) sp1 gp tp t0d t1d t2d (wz R) (wz PL) a1d a2d a3d a4d a5d a6d a7d
             (wz (R + 8)) (wz U_run_init.ri_zalloc_fn) (wz U_run_init.ri_zfree_fn) s5 s6 s7 s8 s9 s10 s11
             t3d t4d t5d t6d Fd fcd m6). }
  intros ms7 ->.
  (* r->cbuf = rt_xmalloc(65536) *)
  apply (implM_ebind e MON). unfold xmalloc.
  replace (if RT_PIECE_MAX =? 0 then 1 else RT_PIECE_MAX) with RT_PIECE_MAX by reflexivity.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (MALLOC ((O ++ dsown ds0) ++ isown is0) RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)).
    - exact ENV6.
    - reflexivity.
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM6. }
  intros [q1|] st5 ms8 POST; [| cbv beta iota; apply (implM_eabort e MON)].
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m7 & -> & FRM7 & ENV7 & FRAME7 & KEEP7 & (A0Q & QPOS & QHI & QWR & (qbs & QL & QB) & QSEP)).
  cbv beta iota in ENV7 |- *. subst a0e.
  apply (implM_eret e MON). apply evt_done. cbv beta.
  rewrite ret_pc_even by (unfold U_run_init.run_init_ret4; first [lia| reflexivity]).
  pose proof (ao_frame _ _ _ _ _ _ _ FRAME7) as AO67.
  pose proof (ao_trans _ _ _ _ _ _ AO34 (ao_trans _ _ _ _ _ _ (ao_munch _ (bv_unsigned sp1) _ _ MU5)
                (ao_trans _ _ _ _ _ _ AO56 AO67))) as AO37.
  (* segment 5: r->cbuf stored; on to malloc(65536) again *)
  assert (C232 : rw_cells psegs m7 (R + 232) [C8 (wz 0)]).
  { eapply ao_carry; [exact AO37| | lia| dj].
    pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 144 8 RP2 ltac:(lia))) as H. eapply rwc_eq; [exact H| lia]. }
  pose proof U_run_init.run_init_s5_proof as W5. unfold U_run_init.run_init_s5_stmt in W5.
  eapply implM_evt.
  { apply (W5 (wz U_run_init.run_init_ret4) sp1 gp tp t0e t1e t2e (wz PL) (wz (addr q1)) a1e a2e a3e a4e a5e a6e a7e
             (wz (R + 8)) (wz U_run_init.ri_zalloc_fn) (wz U_run_init.ri_zfree_fn) s5 s6 s7 s8 s9 s10 s11
             t3e t4e t5e t6e (wz 0) Fe fce m7 R);
      [lia| lia| exact C232| | exact (L_mi _ _ _ _ _ _ _ ENV7)].
    unfold RT_PIECE_MAX in QHI. rewrite unsigned_lit by lia. lia. }
  intros ms9 (m9 & -> & CBUF & MU9 & WM9 & MI9).
  assert (CL5 : client c st5 sp1 R 320) by (apply (L_cstate c s); eapply L_cmono; [exact CLR| lia]).
  assert (MU9' : munch [(R, R + 320)] m7 m9).
  { eapply munch_weaken; [| exact MU9]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct (L_cwrite c st5 m7 m9 _ sp1 tp lo R 320 ENV7 CL5 MU9' WM9 MI9) as [E9 FR9].
  pose proof (keeps_cwrite c st5 m7 m9 _ sp1 tp lo R 320 (R + 232) (R + 240) ENV7 CL5 MU9 WM9
                ltac:(lia) ltac:(lia)) as KP9.
  (* r->obuf = rt_xmalloc(65536) (unfolded with the first) *)
  apply (implM_ebind e MON). apply (implM_ebind e MON). eapply implM_mono.
  { apply (MALLOC ((q1, RT_PIECE_MAX) :: (O ++ dsown ds0) ++ isown is0) RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)).
    - exact E9.
    - reflexivity.
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM7. }
  intros [q2|] st6 ms10 POST; [| cbv beta iota; apply (implM_eabort e MON)].
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m10 & -> & FRM10 & ENV10 & FRAME10 & KEEP10 & (A0Q2 & Q2POS & Q2HI & Q2WR & (q2bs & Q2L & Q2B) & Q2SEP)).
  cbv beta iota in ENV10 |- *. subst a0f.
  apply (implM_eret e MON). apply evt_done. cbv beta.
  apply (implM_eret e MON).
  rewrite ret_pc_even by (unfold U_run_init.run_init_ret5; first [lia| reflexivity]).
  pose proof (ao_frame _ _ _ _ _ _ _ FRAME10) as AO9a.
  (* segment 6: r->obuf stored; the frame released; return *)
  pose proof (ao_trans _ _ _ _ _ _ AO12 (ao_trans _ _ _ _ _ _ (ao_munch _ (bv_unsigned sp1) _ _ MU3)
                (ao_trans _ _ _ _ _ _ AO37 (ao_trans _ _ _ _ _ _ (ao_munch _ (bv_unsigned sp1) _ _ MU9) AO9a))))
    as AO1a.
  assert (FRC10 : rw_cells psegs m10 (bv_unsigned sp1) (U_run_init.ri_frame ra s0 s1 s2 s3 s4)).
  { rewrite HS1. eapply ao_carry; [exact AO1a| exact FRC| lia| dj]. }
  pose proof (ao_trans _ _ _ _ _ _ AO37 (ao_trans _ _ _ _ _ _ (ao_munch _ (bv_unsigned sp1) _ _ MU9) AO9a)) as AO3a.
  assert (C240 : rw_cells psegs m10 (R + 240) [C8 (wz 0)]).
  { eapply ao_carry; [exact AO3a| | lia| dj].
    pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 152 8 RP2 ltac:(lia))) as H. eapply rwc_eq; [exact H| lia]. }
  pose proof U_run_init.run_init_s6_proof as W6. unfold U_run_init.run_init_s6_stmt in W6.
  eapply evt_mono.
  { apply (W6 (wz U_run_init.run_init_ret5) sp1 gp tp t0f t1f t2f (wz PL) (wz (addr q2)) a1f a2f a3f a4f a5f a6f a7f
             (wz (R + 8)) (wz U_run_init.ri_zalloc_fn) (wz U_run_init.ri_zfree_fn) s5 s6 s7 s8 s9 s10 s11
             t3f t4f t5f t6f (wz 0) ra s0 s1 s2 s3 s4 Ff fcf m10 lo R);
      [exact (L_stk _ _ _ _ _ _ _ ENV10)| lia| exact FRC10| lia| lia| exact C240| lia| |
       exact (L_mi _ _ _ _ _ _ _ ENV10)].
    unfold RT_PIECE_MAX in Q2HI. rewrite unsigned_lit by lia. lia. }
  intros msf (m11 & -> & OBUF & STK11 & MU11 & WM11 & MI11).
  assert (SPE : wz (bv_unsigned sp1 + 48) = sp).
  { rewrite HS1. replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by lia. apply Z_to_bv_bv_unsigned. }
  rewrite SPE.
  set (O6 := (q2, RT_PIECE_MAX) :: (q1, RT_PIECE_MAX) :: (O ++ dsown ds0) ++ isown is0) in *.
  assert (CL6 : client c st6 sp1 R 320) by (apply (L_cstate c s); eapply L_cmono; [exact CLR| lia]).
  assert (MU11' : munch [(R, R + 320)] m10 m11).
  { eapply munch_weaken; [| exact MU11]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct (L_cwrite c st6 m10 m11 O6 sp1 tp lo R 320 ENV10 CL6 MU11' WM11 MI11) as [E11 FR11].
  pose proof (keeps_cwrite c st6 m10 m11 O6 sp1 tp lo R 320 (R + 240) (R + 248) ENV10 CL6 MU11 WM11
                ltac:(lia) ltac:(lia)) as KP11.
  assert (STKF : stk psegs m11 (bv_unsigned sp1) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp1 + 48) by lia.
    exact (proj2 (stk_split psegs m11 lo (bv_unsigned sp1) (bv_unsigned sp1 + 48) STK11 ltac:(lia))). }
  assert (ENVF : env c st6 m11 O6 sp tp lo)
    by (eapply (ret_env addr env frame client LAWS); [exact E11| exact E| lia| exact STKF]).
  pose proof (ao_trans _ _ _ _ _ _ AO3a (ao_munch _ (bv_unsigned sp1) _ _ MU11)) as AO3f.
  pose proof (ao_trans _ _ _ _ _ _ (ao_munch _ (bv_unsigned sp1) _ _ MU5)
                (ao_trans _ _ _ _ _ _ AO56 (ao_trans _ _ _ _ _ _ AO67
                (ao_trans _ _ _ _ _ _ (ao_munch _ (bv_unsigned sp1) _ _ MU9)
                (ao_trans _ _ _ _ _ _ AO9a (ao_munch _ (bv_unsigned sp1) _ _ MU11)))))) as AO4f.
  pose proof (ao_trans _ _ _ _ _ _ AO67 (ao_trans _ _ _ _ _ _ (ao_munch _ (bv_unsigned sp1) _ _ MU9)
                (ao_trans _ _ _ _ _ _ AO9a (ao_munch _ (bv_unsigned sp1) _ _ MU11)))) as AO6f.
  pose proof (ao_trans _ _ _ _ _ _ AO9a (ao_munch _ (bv_unsigned sp1) _ _ MU11)) as AO9f.
  (* the caller's view: registers, env, frame, kept footprint, and the run *)
  exists t0f, t1f, t2f, (wz (addr q2)), a1f, a2f, a3f, a4f, a5f, a6f, a7f, t3f, t4f, t5f, t6f, Ff, fcf, m11.
  split; [reflexivity|]. split; [exact FRM10|].
  split.
  { eapply L_perm; [| exact ENVF]. unfold O6, rown_c. cbn [m_ds m_is m_cbuf m_obuf].
    rewrite !app_assoc. eapply Permutation_trans; [apply perm_swap|]. apply Permutation_cons_app.
    apply Permutation_cons_append. }
  split.
  { (* the frame: the push, the calls and the client writes at run_init's frame *)
    assert (OX : forall l h, R <= l -> h <= R + RT_RUN -> forall x, outside [(R, R + RT_RUN)] x -> outside [(l, h)] x).
    { intros l h H1 H2 x [Hx _]. split; [lia| exact I]. }
    assert (O0 : forall x, outside [(R, R + RT_RUN)] x -> outside [] x) by (intros; exact I).
    assert (OR : forall x, outside [(R, R + RT_RUN)] x -> outside [(R, R + 320)] x)
      by (apply OX; unfold RT_RUN; lia).
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR1 ltac:(lia) O0) as G1.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME2 ltac:(lia)
                  (OX (R + 8) (R + 8 + 312) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G2.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR3 ltac:(lia) OR) as G3.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME4 ltac:(lia)
                  (OX (R + 8) (R + 8 + 112) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G4.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR5 ltac:(lia) OR) as G5.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME6 ltac:(lia)
                  (OX (R + 120) (R + 120 + 112) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G6.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME7 ltac:(lia) O0) as G7.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR9 ltac:(lia) OR) as G8.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME10 ltac:(lia) O0) as G9.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR11 ltac:(lia) OR) as G10.
    eapply L_ftr; [exact G1|]. eapply L_ftr; [exact G2|]. eapply L_ftr; [exact G3|]. eapply L_ftr; [exact G4|].
    eapply L_ftr; [exact G5|]. eapply L_ftr; [exact G6|]. eapply L_ftr; [exact G7|]. eapply L_ftr; [exact G8|].
    eapply L_ftr; [exact G9| exact G10]. }
  split; [intros x Hx; exfalso; apply Hx; exact I|].
  cbv beta. unfold rcore_c, rcells. cbn [m_ds m_is m_din m_iin m_ik m_end m_es m_cbuf m_obuf].
  (* the run's cells as the model's first run *)
  assert (C0f : rw_cells psegs m11 R [C8 (wz PL)]) by (eapply ao_carry; [exact AO3f| exact RP0| lia| dj]).
  assert (DZf : rw_cells psegs m11 (R + 8) (zpub dnin 0 (zc_dtin z ds0) dnout daout (zc_dtout z ds0) dp1 dp2))
    by (eapply ao_carry; [exact AO4f| exact DZ4| lia| dj]).
  assert (IZf : rw_cells psegs m11 (R + 120) (zpub 0 0 (zc_itin z is0) inout iaout (zc_itout z is0) ip1 ip2))
    by (eapply ao_carry; [exact AO6f| exact IZ6| lia| dj]).
  assert (CBf : rw_cells psegs m11 (R + 232) [C8 (wz (addr q1))]) by (eapply ao_carry; [exact AO9f| exact CBUF| lia| dj]).
  assert (ZKf : rw_cells psegs m11 (R + 248) [C8 (wz 0)]).
  { eapply ao_carry; [exact AO3f| | lia| dj].
    pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 160 8 RP2 ltac:(lia))) as H. eapply rwc_eq; [exact H| lia]. }
  assert (ZEf : rw_cells psegs m11 (R + 256) [C4 (wz 0)]).
  { eapply ao_carry; [exact AO3f| | lia| dj].
    pose proof (rwc_z4 _ _ (rwc_zcut _ _ 200 168 4 RP2 ltac:(lia))) as H. eapply rwc_eq; [exact H| lia]. }
  assert (DSf : dsr ds0 m11 (R + 8)).
  { eapply DSR_K; [exact DS4|].
    change ((R + 8 + 48, R + 8 + 112) :: fp_of addr (dsown ds0)) with ([(R + 8 + 48, R + 8 + 112)] ++ fp_of addr (dsown ds0)).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1 in Hx. apply AO4f; [lia| cbn [outside app]; repeat split; lia].
    - assert (I1 : incl (fp_of addr (dsown ds0)) (fp_of addr (O ++ dsown ds0)))
        by (unfold fp_of; apply incl_map; intros y Hy; apply in_or_app; right; exact Hy).
      assert (I2 : incl (fp_of addr (dsown ds0)) (fp_of addr ((O ++ dsown ds0) ++ isown is0)))
        by (unfold fp_of; apply incl_map; intros y Hy; rewrite !in_app_iff; tauto).
      assert (I3 : incl (fp_of addr (dsown ds0)) (fp_of addr ((q1, RT_PIECE_MAX) :: (O ++ dsown ds0) ++ isown is0)))
        by (unfold fp_of; apply incl_map; intros y Hy; cbn [In]; rewrite !in_app_iff; tauto).
      assert (I4 : incl (fp_of addr (dsown ds0)) (fp_of addr O6))
        by (unfold O6, fp_of; apply incl_map; intros y Hy; cbn [In]; rewrite !in_app_iff; tauto).
      eapply keeps_trans; [eapply keeps_incl; [exact KP5| exact I1]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP6| exact I1]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP7| exact I2]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KP9| exact I3]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP10| exact I3]|].
      eapply keeps_incl; [exact KP11| exact I4]. }
  assert (ISf : isr is0 m11 (R + 120)).
  { eapply ISR_K; [exact IS6|].
    change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown is0))
      with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown is0)).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1 in Hx. apply AO6f; [lia| cbn [outside app]; repeat split; lia].
    - assert (I2 : incl (fp_of addr (isown is0)) (fp_of addr ((O ++ dsown ds0) ++ isown is0)))
        by (unfold fp_of; apply incl_map; intros y Hy; rewrite !in_app_iff; tauto).
      assert (I3 : incl (fp_of addr (isown is0)) (fp_of addr ((q1, RT_PIECE_MAX) :: (O ++ dsown ds0) ++ isown is0)))
        by (unfold fp_of; apply incl_map; intros y Hy; cbn [In]; rewrite !in_app_iff; tauto).
      assert (I4 : incl (fp_of addr (isown is0)) (fp_of addr O6))
        by (unfold O6, fp_of; apply incl_map; intros y Hy; cbn [In]; rewrite !in_app_iff; tauto).
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP7| exact I2]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KP9| exact I3]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP10| exact I3]|].
      eapply keeps_incl; [exact KP11| exact I4]. }
  split.
  { split; [| split].
    - (* rcells *)
      split; [exact C0f|].
      split; [exists dnin, dnout, daout, dp1, dp2; exact DZf|].
      split; [exists 0, inout, iaout, ip1, ip2; split; [exact IZf|]; split; [apply bytes_at_nil; lia|]; split; [constructor| left; split; reflexivity]|].
      split.
      { exact (rwc_join _ _ _ _ _ CBf (rwc_join _ _ _ _ _ OBUF (rwc_join _ _ _ _ _ ZKf ZEf
                 ltac:(cbn [cells_size csize]; lia)) ltac:(cbn [cells_size csize]; lia)) ltac:(cbn [cells_size csize]; lia)). }
      change (rlen (@nil Z)) with 0. split; [lia|]. split; [lia|]. pose proof (Forall_inv Q2SEP) as Q12.
      cbn [fst snd] in Q12.
      (* r-R: both buffers' writability, from the two malloc posts, kept to m11 *)
      assert (WQ1 : wr_at psegs m11 (addr q1) RT_PIECE_MAX).
      { eapply wr_at_transport; [| exact WM11].
        eapply (wr_at_keeps_r _ m9 m10 (addr q1) RT_PIECE_MAX (addr q1) (addr q1 + RT_PIECE_MAX));
          [exact KEEP10| left; reflexivity| lia| lia|].
        exact (wr_at_transport psegs m7 m9 _ _ QWR WM9). }
      assert (WQ2 : wr_at psegs m11 (addr q2) RT_PIECE_MAX) by exact (wr_at_transport psegs m10 m11 _ _ Q2WR WM11).
      split; [unfold bufs_ok, RT_PIECE_MAX in *; lia|]. split; [exact WQ1| exact WQ2].
    - exact DSf.
    - exact ISf. }
  split.
  { (* the comparison             = NULL, exp_n = 0, exp_off = 0, efd = -1, ebuf / e_have / e_off = 0 *)
    cbn [es_rel]. split; [| split; [| change (rlen (@nil Z)) with 0; lia]].
    - assert (EX : rw_cells psegs m3 (R + 264) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]).
      { pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 176 8 RP2 ltac:(lia))) as X0.
        pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 184 8 RP2 ltac:(lia))) as X1.
        pose proof (rwc_z8 _ _ (rwc_zcut _ _ 200 192 8 RP2 ltac:(lia))) as X2.
        eapply rwc_eq; [exact (rwc_join _ _ _ _ _ X0 (rwc_join _ _ _ _ _ X1 X2 ltac:(cbn [cells_size csize]; lia))
                                 ltac:(cbn [cells_size csize]; lia))| lia]. }
      exact (rwc_join _ _ _ _ _ (ao_carry _ _ _ _ _ _ AO3f EX ltac:(lia) ltac:(dj))
               (ao_carry _ _ _ _ _ _ AO3f RP3 ltac:(lia) ltac:(dj)) ltac:(cbn [cells_size csize]; lia)).
    - assert (EB : rw_cells psegs m3 (R + 296) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]).
      { pose proof (rwc_z8 _ _ (rwc_zcut _ _ 28 4 8 RP4 ltac:(lia))) as X0.
        pose proof (rwc_z8 _ _ (rwc_zcut _ _ 28 12 8 RP4 ltac:(lia))) as X1.
        pose proof (rwc_z8 _ _ (rwc_zcut _ _ 28 20 8 RP4 ltac:(lia))) as X2.
        eapply rwc_eq; [exact (rwc_join _ _ _ _ _ X0 (rwc_join _ _ _ _ _ X1 X2 ltac:(cbn [cells_size csize]; lia))
                                 ltac:(cbn [cells_size csize]; lia))| lia]. }
      exact (ao_carry _ _ _ _ _ _ AO3f EB ltac:(lia) ltac:(dj)). }
  split; [reflexivity|]. split; [exact IO0|]. split; [exact DT0|]. split; [reflexivity|].
  (* the run's 320 bytes *)
  destruct CB4 as [jd CB4]. destruct CB6 as [ji CB6].
  assert (P1f : rw_cells psegs m11 (R + 8) [CB 112 jd]) by (eapply ao_carry; [exact AO4f| exact CB4| lia| dj]).
  assert (P2f : rw_cells psegs m11 (R + 120) [CB 112 ji]) by (eapply ao_carry; [exact AO6f| exact CB6| lia| dj]).
  assert (P3f : rw_cells psegs m11 (R + 248) [CB 40 (zb 40)]).
  { eapply ao_carry; [exact AO3f| | lia| dj].
    pose proof (rwc_zcut _ _ 200 160 40 RP2 ltac:(lia)) as H. eapply rwc_eq; [exact H| lia]. }
  assert (P4f : rw_cells psegs m11 (R + 288) [C4 (wz (-1))]) by (eapply ao_carry; [exact AO3f| exact RP3| lia| dj]).
  assert (P5f : rw_cells psegs m11 (R + 292) [CB 28 (zb 28)]) by (eapply ao_carry; [exact AO3f| exact RP4| lia| dj]).
  pose proof (rwc_join _ _ _ _ _ C0f
               (rwc_join _ _ _ _ _ P1f
                 (rwc_join _ _ _ _ _ P2f
                   (rwc_join _ _ _ _ _ CBf
                     (rwc_join _ _ _ _ _ OBUF
                       (rwc_join _ _ _ _ _ P3f
                         (rwc_join _ _ _ _ _ P4f P5f ltac:(cbn [cells_size csize]; lia))
                         ltac:(cbn [cells_size csize]; lia))
                       ltac:(cbn [cells_size csize]; lia))
                     ltac:(cbn [cells_size csize]; lia))
                   ltac:(cbn [cells_size csize]; lia))
                 ltac:(cbn [cells_size csize]; lia))
               ltac:(cbn [cells_size csize]; lia)) as ALL.
  eexists; exact (rwc_flat _ _ _ ALL).
Qed.

End RunInit.

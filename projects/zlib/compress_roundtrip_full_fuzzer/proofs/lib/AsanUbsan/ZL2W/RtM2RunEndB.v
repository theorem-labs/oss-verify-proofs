(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2RunEndB.v from ZL2W/RtM2RunEndA.v, stage md5                                  *)
(** * ZL2W.RtM2RunEndB — PILOT (g-residue,           ;       's ASan composition): run_end's contract on the
      round-trip ASan image (RtM2MemDefsB.rta_run_end_spec, DRAFT r1) at the concrete core RtM2CoreB.rcore_cA, from
      run_end's ASan walks (UB_run_end s1 .. s4) and the ASan contracts of deflateEnd, inflateEnd (RtM2ZDefsB) and
      free (RtM2DefsB).  RtM2RunEnd's proof, re-cut: the run's shadow (pre) rides through the calls by
      law_sha_frame and gives the z_streams' addressability and the walks' zero granules at r+232 / r+240. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs AsanUbsan.ZL2W.RtM2ShB
  AsanUbsan.ZL2W.RtM2KitB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2ZDefsB
  AsanUbsan.ZL2W.RtM2CoreB AsanUbsan.ZL2W.RtM2KitB2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_run_end.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** RtM2RunEnd's image-free helpers (RtM2RunEnd itself is not Required: it would wait on the plain chain) *)
Lemma rwint_wzA : forall x, rwint x = wz x.
Proof. intros x. unfold rwint. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Zmod_mod. Qed.

Lemma fp_of_appA : forall {ptr} (addr : ptr -> Z) (O1 O2 : list (ptr * Z)),
  fp_of addr (O1 ++ O2) = fp_of addr O1 ++ fp_of addr O2.
Proof. intros ptr addr O1 O2. unfold fp_of. apply map_app. Qed.

Lemma not_outside_app_rA : forall (V1 V2 : list (Z * Z)) a, ~ outside V2 a -> ~ outside (V1 ++ V2) a.
Proof.
  intros V1 V2 a H Hn. apply H. clear H. induction V1 as [|[l h] V1 IH]; cbn in *; [exact Hn| exact (IH (proj2 Hn))].
Qed.

Lemma not_outside_app_lA : forall (V1 V2 : list (Z * Z)) a, ~ outside V1 a -> ~ outside (V1 ++ V2) a.
Proof.
  intros V1 V2 a H Hn. apply H. clear H. induction V1 as [|[l h] V1 IH]; cbn in *; [exact I|].
  destruct Hn as [A B]. split; [exact A| exact (IH B)].
Qed.

Lemma not_outside1A : forall l h x, ~ outside [(l, h)] x -> l <= x < h.
Proof.
  intros l h x H. destruct (Z_le_gt_dec l x) as [H1|H1]; [destruct (Z_lt_ge_dec x h) as [H2|H2]|].
  - lia.
  - exfalso. apply H. cbn [outside]. split; [lia| exact I].
  - exfalso. apply H. cbn [outside]. split; [lia| exact I].
Qed.

(** r->cbuf and r->obuf, read from the run's buffer cells *)
Lemma bufs_readA : forall m A (a b c : word) d, rw_cells psegs m A [C8 a; C8 b; C8 c; C4 d] ->
  ro_cells psegs m A [C8 a] /\ ro_cells psegs m (A + 8) [C8 b].
Proof.
  intros m A a b c d [H _]. change [C8 a; C8 b; C8 c; C4 d] with ([C8 a] ++ [C8 b] ++ [C8 c; C4 d]) in H.
  apply roc_app in H. destruct H as [HA H]. apply roc_app in H. destruct H as [HB _].
  split; [exact HA| eapply roc_eq; [exact HB| cbn [cells_size csize]; lia]].
Qed.

(** two byte runs side by side are one *)
Lemma rwc_cb2A : forall m A n1 n2 l1 l2,
  rw_cells psegs m A [CB n1 l1; CB n2 l2] -> rw_cells psegs m A [CB (n1 + n2) (l1 ++ l2)].
Proof.
  intros m A n1 n2 l1 l2 [[Hwf Hb] Hw]. cbn in Hwf.
  split; [split|].
  - cbn. rewrite length_app. split; [lia| exact I].
  - cbn [cells_bytes cbytes] in *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in *. replace (n1 + n2 + 0)%nat with (n1 + (n2 + 0))%nat by lia. exact Hw.
Qed.

Section RunEndA.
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
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Hypothesis FREE : rta_free_spec e addr env frame cstk.
Hypothesis DEND : rta_dend_spec z addr env frame client zstk dsr dsown.
Hypothesis IEND : rta_iend_spec z addr env frame client zstk isr isown.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cstate : forall c s s' sp a n, client c s sp a n -> client c s' sp a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
(** the ASan laws (RtM2ShB) *)
Hypothesis LSE : law_sha_env env.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSP : law_sha_place env client.
(** r3: LA5, and the client laws (the run may lie in a fake frame below lo) *)
Hypothesis LSA : law_sha_apart env client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis HRE : 0 <= zstk ZDEnd /\ 0 <= zstk ZIEnd /\ 0 <= cstk RCFree
  /\ 32 + zstk ZDEnd <= hstk HRunEnd /\ 32 + zstk ZIEnd <= hstk HRunEnd /\ 32 + cstk RCFree <= hstk HRunEnd.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** r3: a carried cell list lies inside the run *)
Local Ltac szr := cbn [cells_size csize zpub]; unfold RT_RUN; lia.

(** the two checks run_end makes of deflateEnd's code *)
Lemma implM_dend_chkA : forall {B} (fin : bool) dret (k : @M St B) s Q ms,
  (dret = 0 \/ (fin = false /\ dret = -3) -> implM psegs k s Q ms) ->
  implM psegs (e_bind e (if fin then mchk e dret RZ_OK RZ_OK RZ_OK else mchk e dret RZ_OK RZ_DATA_ERROR RZ_DATA_ERROR)
                 (fun _ => k)) s Q ms.
Proof.
  intros B fin dret k s Q ms H. apply (implM_ebind e MON). unfold mchk, RZ_OK, RZ_DATA_ERROR.
  destruct fin.
  - destruct (Z.eqb_spec dret 0) as [->|NE]; cbn [orb].
    + apply (implM_eret e MON). apply evt_done. apply H. left. reflexivity.
    + apply (implM_eabort e MON).
  - destruct (Z.eqb_spec dret 0) as [->|NE]; cbn [orb].
    + apply (implM_eret e MON). apply evt_done. apply H. left. reflexivity.
    + destruct (Z.eqb_spec dret (-3)) as [->|NE3]; cbn [orb].
      * apply (implM_eret e MON). apply evt_done. apply H. right. split; reflexivity.
      * apply (implM_eabort e MON).
Qed.

Theorem rta_run_end_c : rta_run_end_spec e z env frame client hstk rcore rown.
Proof.
  intros Ob r R PL fin ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo E (A0 & A1 & RC & SPR & RR & J320 & (CLR & RM8) & (_ & ZR)) AL ALN FRM.
  subst a0 a1.
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above & _).
  pose proof CLAWS as CLW. destruct CLW as (_ & CLK & LCS).
  assert (CLE : client c s sp R RT_ES) by (eapply L_csub; [exact CLR| lia| unfold RT_ES, RT_RUN; lia| unfold RT_ES; lia]).
  pose proof (rlp_of env client _ _ _ _ _ _ _ R RT_RUN LCS E CLR) as RLO.
  assert (CLR0 : forall sq, client c sq sp R RT_RUN) by (intros sq; eapply L_cstate; exact CLR).
  destruct HRE as (HZ1 & HZ2 & HZ3 & HB1 & HB2 & HB3).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0. pose proof STK0 as (LO0 & SPHI & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  destruct (LSE _ _ _ _ _ _ _ E) as ((SHC & _) & DYN).  (* r5: LA1 has no free-stack conjunct *)
  (* the run's shadow lies below lo: law_sha_place on the run's client bytes *)
  pose proof (sha_place_al env client _ _ _ _ _ _ _ R RT_ES LSP E CLE RM8 ltac:(unfold RT_ES; lia)) as SHL.
  unfold RT_ES in SHL. replace ((264 + 7) / 8) with 33 in SHL by reflexivity.
  (* the run's first 33 granules (its client bytes) *)
  assert (Z33 : zshR psegs m R 33).
  { pose proof (zshR_sub m R 40 0 33 RM8 ltac:(lia) ZR ltac:(lia)) as H. replace (R + 8 * Z.of_nat 0) with R in H by lia.
    exact H. }
  set (ds := m_ds z r) in *. set (is := m_is z r) in *.
  set (B2 := [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)]) in *.
  assert (EO : rown r = dsown ds ++ isown is ++ B2) by reflexivity.
  set (sp1 := wz (bv_unsigned sp - 32)).
  assert (HS1 : bv_unsigned sp1 = bv_unsigned sp - 32) by (unfold sp1; apply unsigned_lit; lia).
  assert (AL1 : bv_unsigned sp1 mod 16 = 0) by (rewrite HS1; Z.div_mod_to_equations; lia).
  assert (CLRs : forall sq, client c sq sp1 R RT_RUN) by (intros sq; eapply L_cstate; eapply L_cmono; [exact CLR| rewrite HS1; lia]).
  destruct RC as (RCL & DS & IS).
  pose proof RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (n2 & o2 & q2 & p2 & p2' & C2 & _) & C3 & _).
  (* run_end's frame: ra, s0, s1, s2 saved below sp; the shadow offset loaded *)
  pose proof UB_run_end.rtb_run_end_s1_proof as W1. unfold UB_run_end.rtb_run_end_s1_stmt in W1.
  unfold mrun_end.
  eapply implM_evt.
  { apply (W1 ra sp gp tp t0 t1 t2 s0 s1 (wz (Z.b2z fin)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m lo R); [exact STK0| lia| exact DYN| lia| unfold RT_RUN in RR; lia| exact RM8| exact SHC|
                            exact (L_mi _ _ _ _ _ _ _ E)]. }
  intros ms1 (m1 & -> & FRC & STK1 & MU1 & WM1 & MI1).
  fold sp1.
  assert (SUB1 : sub_fp [(bv_unsigned sp - 32, bv_unsigned sp)] ((lo, bv_unsigned sp) :: fp_of addr (Ob ++ rown r))).
  { intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct (L_own c s m m1 (Ob ++ rown r) sp tp lo E ltac:(eapply munch_weaken; [exact SUB1| exact MU1]) WM1 MI1)
    as [E1 FR1].
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP.
  assert (AP1 : apart_iv [(bv_unsigned sp - 32, bv_unsigned sp)] ((R, R + RT_ES) :: fp_of addr (rown r))).
  { unfold apart_iv. constructor; [| constructor]. constructor; [cbn [fst snd]; unfold rlp, RT_RUN in RLO; unfold RT_ES; lia|].
    rewrite fp_of_appA in SSEP. apply Forall_app in SSEP. destruct SSEP as [_ SS].
    eapply Forall_impl; [| exact SS]. intros [l h]; cbn [fst snd]; lia. }
  assert (RC1 : rcore r s m1 R PL)
    by (eapply (rcore_cA_xport z addr dsr isr dsown isown DSR_K ISR_K); [split; [exact RCL| split; assumption]| exact MU1| exact WM1| exact MI1| exact AP1]).
  destruct J320 as [j320 J320].
  assert (J1 : rw_cells psegs m1 R [CB 320 j320]).
  { eapply rw_cells_transport; [exact J320| exact MU1| exact WM1|]. cbn [cells_size csize]. apply apart_iv_disjoint with (lo := R) (hi := R + 320);
      [| lia| lia]. unfold apart_iv. constructor; [| constructor]. constructor; [cbn [fst snd]; unfold rlp, RT_RUN in RLO; lia| constructor]. }
  (* the run's shadow, past the frame writes (all above lo, the shadow below) *)
  assert (Z33m1 : zshR psegs m1 R 33)
    by (eapply zshR_munch; [exact Z33| exact MU1| cbn [disjoint_from]; split; [lia| exact I]]).
  pose proof (rwc_cut m1 R 320 j320 0 8 J1 ltac:(lia)) as P0. replace (R + Z.of_nat 0) with R in P0 by lia.
  pose proof (rwc_cut m1 R 320 j320 232 88 J1 ltac:(lia)) as P3. replace (R + Z.of_nat 232) with (R + 232) in P3 by lia.
  destruct RC1 as (RCL1 & DS1 & IS1).
  pose proof RCL1 as (_ & (n1' & o1' & q1' & r1' & r1'' & C1') & (n2' & o2' & q2' & r2' & r2'' & C2' & _) & C3' & _).
  (* deflateEnd(&r->ds) at run_end's frame *)
  assert (PD : Permutation (Ob ++ rown r) ((Ob ++ isown is ++ B2) ++ dsown ds)).
  { rewrite EO. rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm. }
  pose proof (L_perm _ _ _ _ _ _ _ _ PD E1) as E1d.
  assert (E1s : env c s m1 (Ob ++ rown r) sp1 tp lo)
    by (eapply (call_env addr env frame client LAWS); [exact E1| rewrite HS1; lia]).
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (DEND (Ob ++ isown is ++ B2) ds (R + 8)).
    - eapply (call_env addr env frame client LAWS); [exact E1d| rewrite HS1; lia].
    - split; [reflexivity|]. split; [exact DS1|].
      split; [exists n1', (rlen (m_din z r)), (zc_dtin z ds), o1', q1', (zc_dtout z ds), r1', r1''; exact C1'|].
      split; [lia|].
      split; [split; [eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLE| rewrite HS1; lia]| lia| unfold RT_ES; lia| lia]|
                      rewrite Zplus_mod, RM8; reflexivity]|].
      eapply acc_of_zshR; [exact RM8| lia| exact Z33m1| lia| lia].
    - lia.
    - exact AL1.
    - exact FRM. }
  intros dret st2 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0D & DRR & CB2)).
  cbv beta in ENV2 |- *. subst a0b. rewrite rwint_wzA.
  rewrite ret_pc_even by (unfold UB_run_end.rtb_run_end_ret1; first [lia| reflexivity]).
  (* the run's shadow past deflateEnd: client bytes, law_sha_frame *)
  assert (CLE1 : client c s sp1 R RT_ES) by (eapply L_cmono; [exact CLE| rewrite HS1; lia]).
  assert (Z33m2 : zshR psegs m2 R 33)
    by (eapply (zshR_keep m1 m2 R 33 R RT_ES
                  (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ R RT_ES LSF LSA E1s FRAME2
                     (xin1 client c s sp1 R RT_ES (R + 8) (R + 8 + 112) CLE1 ltac:(lia) ltac:(unfold RT_ES; lia)) CLE1) RM8);
        [lia| unfold RT_ES; lia| exact Z33m1]).
  (* the code check, then inflateEnd(&r->is) *)
  apply implM_dend_chkA. intros DOK.
  pose proof UB_run_end.rtb_run_end_s2_proof as W2. unfold UB_run_end.rtb_run_end_s2_stmt in W2.
  eapply implM_evt.
  { apply (W2 (wz UB_run_end.rtb_run_end_ret1) sp1 gp tp t0b t1b t2b (wz (Z.b2z fin)) a1b a2b a3b a4b a5b a6b a7b
             (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m2 R dret); [lia| unfold RT_RUN in RR; lia| lia|].
    destruct DOK as [D|[Ef D]]; [left; exact D| right; subst fin; split; [reflexivity| exact D]]. }
  intros ms3 (a1c & ->).
  assert (PI : Permutation (Ob ++ isown is ++ B2) ((Ob ++ B2) ++ isown is)).
  { rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm. }
  assert (C2m2 : rw_cells psegs m2 (R + 120) (zpub n2' (rlen (m_iin z r)) (zc_itin z is) o2' q2' (zc_itout z is) r2' r2''))
    by (eapply (carry_cl frame client); [exact CLK| exact FRAME2| apply CLRs| exact C2'| lia| szr| cbn; repeat split; lia]).
  assert (IS2 : isr is m2 (R + 120)).
  { eapply ISR_K; [exact IS1|]. change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown is))
      with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown is)).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1A in Hx.
      eapply CLK; [exact FRAME2| apply CLRs| unfold RT_RUN; lia| cbn; split; [lia| exact I]].
    - eapply keeps_sub; [exact KEEP2|]. intros a Ha. rewrite !fp_of_appA.
      apply not_outside_app_rA. apply not_outside_app_lA. exact Ha. }
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (IEND (Ob ++ B2) is (R + 120)).
    - exact (L_perm _ _ _ _ _ _ _ _ PI ENV2).
    - split; [reflexivity|]. split; [exact IS2|].
      split; [exists n2', (rlen (m_iin z r)), (zc_itin z is), o2', q2', (zc_itout z is), r2', r2''; exact C2m2|].
      split; [lia|].
      split; [split; [eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLE| rewrite HS1; lia]| lia| unfold RT_ES; lia| lia]|
                      rewrite Zplus_mod, RM8; reflexivity]|].
      eapply acc_of_zshR; [exact RM8| lia| exact Z33m2| lia| lia].
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM2. }
  intros iret st3 ms4 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1d & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & (A0I & IRR & CB3)).
  cbv beta in ENV3 |- *. subst a0c. rewrite rwint_wzA.
  rewrite ret_pc_even by (unfold UB_run_end.rtb_run_end_ret2; first [lia| reflexivity]).
  apply (implM_mchk e MON). intros I0. subst iret.
  assert (CLE2 : client c st2 sp1 R RT_ES) by (eapply L_cstate; exact CLE1).
  assert (Z33m3 : zshR psegs m3 R 33)
    by (eapply (zshR_keep m2 m3 R 33 R RT_ES
                  (sha_keep env frame client c st2 st3 m2 m3 sp1 _ _ _ _ R RT_ES LSF LSA ENV2 FRAME3
                     (xin1 client c st2 sp1 R RT_ES (R + 120) (R + 120 + 112) CLE2 ltac:(lia) ltac:(unfold RT_ES; lia)) CLE2) RM8);
        [lia| unfold RT_ES; lia| exact Z33m2]).
  (* free(r->cbuf) at run_end's frame *)
  assert (C3m3 : rw_cells psegs m3 (R + 232) [C8 (wz (addr (m_cbuf z r))); C8 (wz (addr (m_obuf z r)));
                                               C8 (wz (Z.of_nat (m_ik z r))); C4 (wz (Z.b2z (m_end z r)))]).
  { eapply (carry_cl frame client); [exact CLK| exact FRAME3| apply CLRs| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME2| apply CLRs| exact C3'| lia| szr| cbn; repeat split; lia]. }
  destruct (bufs_readA _ _ _ _ _ _ C3m3) as [CBF _].
  pose proof UB_run_end.rtb_run_end_s3_proof as W3. unfold UB_run_end.rtb_run_end_s3_stmt in W3.
  eapply implM_evt.
  { apply (W3 (wz UB_run_end.rtb_run_end_ret2) sp1 gp tp t0c t1c t2c (wz (Z.b2z fin)) a1d a2c a3c a4c a5c a6c a7c
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz (addr (m_cbuf z r))) Fc fcc m3 R);
      [lia| unfold RT_RUN in RR; lia| exact RM8| exact (zshR_sub m3 R 33 29 1 RM8 ltac:(lia) Z33m3 ltac:(lia))
      | exact CBF| exact (L_mi _ _ _ _ _ _ _ ENV3)]. }
  intros ms5 (a1e0 & ->).
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE Ob [(m_obuf z r, RT_PIECE_MAX)] (m_cbuf z r) RT_PIECE_MAX).
    - exact ENV3.
    - reflexivity.
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM3. }
  intros [] st4 ms6 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1e & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & _).
  cbv beta in ENV4 |- *.
  rewrite ret_pc_even by (unfold UB_run_end.rtb_run_end_ret3; first [lia| reflexivity]).
  assert (CLE3 : client c st3 sp1 R RT_ES) by (eapply L_cstate; exact CLE1).
  assert (Z33m4 : zshR psegs m4 R 33)
    by (eapply (zshR_keep m3 m4 R 33 R RT_ES
                  (sha_keep env frame client c st3 st4 m3 m4 sp1 _ _ _ _ R RT_ES LSF LSA ENV3 FRAME4
                     (xin0 client c st3 sp1) CLE3) RM8);
        [lia| unfold RT_ES; lia| exact Z33m3]).
  (* run_end's frame cells and r->obuf, carried over the three calls *)
  assert (FRC4 : rw_cells psegs m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply (carry addr env frame client LAWS); [exact FRAME4| | lia| cbn; repeat split; unfold rlp, RT_RUN in RLO; lia].
    eapply (carry addr env frame client LAWS); [exact FRAME3| | lia| cbn; repeat split; unfold rlp, RT_RUN in RLO; lia].
    eapply (carry addr env frame client LAWS); [exact FRAME2| exact FRC| lia| cbn; repeat split; unfold rlp, RT_RUN in RLO; lia]. }
  assert (C3m4 : rw_cells psegs m4 (R + 232) [C8 (wz (addr (m_cbuf z r))); C8 (wz (addr (m_obuf z r)));
                                               C8 (wz (Z.of_nat (m_ik z r))); C4 (wz (Z.b2z (m_end z r)))])
    by (eapply (carry_cl frame client); [exact CLK| exact FRAME4| apply CLRs| exact C3m3| lia| szr| cbn; repeat split; lia]).
  destruct (bufs_readA _ _ _ _ _ _ C3m4) as [_ OBF4].
  (* the frame released, free(r->obuf) tail-called *)
  pose proof UB_run_end.rtb_run_end_s4_proof as W4. unfold UB_run_end.rtb_run_end_s4_stmt in W4.
  pose proof (L_stk _ _ _ _ _ _ _ ENV4) as STK4.
  eapply implM_evt.
  { apply (W4 (wz UB_run_end.rtb_run_end_ret3) sp1 gp tp t0d t1d t2d (wz (Z.b2z fin)) a0d a1e a2d a3d a4d a5d a6d a7d
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d ra s0 s1 s2 (wz (addr (m_obuf z r))) Fd fcd m4 lo R);
      [exact STK4| lia| rewrite HS1; exact FRC4| lia| unfold RT_RUN in RR; lia| exact RM8
      | exact (zshR_sub m4 R 33 30 1 RM8 ltac:(lia) Z33m4 ltac:(lia))
      | eapply roc_eq; [exact OBF4| lia]| exact (L_mi _ _ _ _ _ _ _ ENV4)]. }
  intros ms7 (a1f0 & -> & STK5).
  assert (SPE : wz (bv_unsigned sp1 + 32) = sp).
  { rewrite HS1. replace (bv_unsigned sp - 32 + 32) with (bv_unsigned sp) by lia. apply Z_to_bv_bv_unsigned. }
  rewrite SPE.
  assert (STKF : stk psegs m4 (bv_unsigned sp1) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp1 + 32) by lia.
    exact (proj2 (stk_split psegs m4 lo (bv_unsigned sp1) (bv_unsigned sp1 + 32) STK5 ltac:(lia))). }
  assert (ENV5 : env c st4 m4 (Ob ++ [(m_obuf z r, RT_PIECE_MAX)]) sp tp lo)
    by (eapply (ret_env addr env frame client LAWS); [exact ENV4| exact E| lia| exact STKF]).
  eapply implM_mono.
  { apply (FREE Ob [] (m_obuf z r) RT_PIECE_MAX).
    - exact ENV5.
    - reflexivity.
    - lia.
    - exact ALN.
    - exact FRM4. }
  intros [] st5 ms8 POST.
  destruct POST as (t0e & t1e & t2e & a0e & a1g & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m5 & -> & FRM5 & ENV6 & FRAME5 & KEEP5 & _).
  cbv beta in ENV6. rewrite app_nil_r in ENV6.
  (* the run's frame: the push, the three calls at run_end's frame, the tail call *)
  assert (FT : frame c s st5 m m5 sp [(R, R + RT_ES)]).
  { assert (OX : forall l h, R <= l -> h <= R + RT_ES -> forall x, outside [(R, R + RT_ES)] x -> outside [(l, h)] x).
    { intros l h H1 H2 x [Hx _]. split; [lia| exact I]. }
    assert (O0 : forall x, outside [(R, R + RT_ES)] x -> outside [] x) by (intros; exact I).
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR1 ltac:(lia) O0) as G1.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME2 ltac:(lia)
                  (OX (R + 8) (R + 8 + 112) ltac:(lia) ltac:(unfold RT_ES; lia))) as G2.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME3 ltac:(lia)
                  (OX (R + 120) (R + 120 + 112) ltac:(lia) ltac:(unfold RT_ES; lia))) as G3.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME4 ltac:(lia) O0) as G4.
    pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME5 ltac:(lia) O0) as G5.
    eapply L_ftr; [exact G1|]. eapply L_ftr; [exact G2|]. eapply L_ftr; [exact G3|]. eapply L_ftr; [exact G4| exact G5]. }
  exists t0e, t1e, t2e, a0e, a1g, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, Fe, fce, m5.
  split; [reflexivity|]. split; [exact FRM5|]. split; [exact ENV6|]. split; [exact FT|]. split.
  { intros x Hx. exfalso. apply Hx. exact I. }
  (* the run's 320 bytes, from the four pieces *)
  cbv beta. destruct CB2 as [jd CB2]. destruct CB3 as [ji CB3].
  assert (P0m : rw_cells psegs m5 R [CB 8 (firstn 8 (skipn 0 j320))]).
  { eapply (carry_cl frame client); [exact CLK| exact FRAME5| apply CLR0| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME4| apply CLRs| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME3| apply CLRs| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME2| apply CLRs| exact P0| lia| szr| cbn; repeat split; lia]. }
  assert (P1m : rw_cells psegs m5 (R + 8) [CB 112 jd]).
  { eapply (carry_cl frame client); [exact CLK| exact FRAME5| apply CLR0| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME4| apply CLRs| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME3| apply CLRs| exact CB2| lia| szr| cbn; repeat split; lia]. }
  assert (P2m : rw_cells psegs m5 (R + 120) [CB 112 ji]).
  { eapply (carry_cl frame client); [exact CLK| exact FRAME5| apply CLR0| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME4| apply CLRs| exact CB3| lia| szr| cbn; repeat split; lia]. }
  assert (P3m : rw_cells psegs m5 (R + 232) [CB 88 (firstn 88 (skipn 232 j320))]).
  { eapply (carry_cl frame client); [exact CLK| exact FRAME5| apply CLR0| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME4| apply CLRs| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME3| apply CLRs| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME2| apply CLRs| exact P3| lia| szr| cbn; repeat split; lia]. }
  pose proof (rwc_cb2A _ _ _ _ _ _ (rwc_join _ _ _ _ _ P0m P1m ltac:(cbn; lia))) as Q1.
  pose proof (rwc_cb2A _ _ _ _ _ _ (rwc_join _ _ _ _ _ Q1 P2m ltac:(cbn; lia))) as Q2.
  pose proof (rwc_cb2A _ _ _ _ _ _ (rwc_join _ _ _ _ _ Q2 P3m ltac:(cbn; lia))) as Q3.
  eexists. exact Q3.
Qed.

End RunEndA.

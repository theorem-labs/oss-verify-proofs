(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2RunEndJKB.v from ZL2W/RtM2RunEndJK.v, stage md5                                  *)
(** * ZL2W.RtM2RunEndJKB — run_end's contract at K, the budget-indexed J (              ,           ;           s2,
      the JM half).  NEW.  g-residue's RtM2RunEndB proof, word for word, at       's JM in place of implM, with two
      things carried beside env:
    - the walk's ghost invariant envGJ at the link [glk k rrm] (each env step by its J companion law, RtEnvLawsJB;
      after each call the post's link restarts it, GzCallJB.envGJ_of_gl);
    - the credit floor k: kcr at the start, lowered by each call's cost (deflateEnd, inflateEnd, free, free), and
      lowered once more at the end to kcr - cost_re by the link's monotonicity.
    The callees are taken in their K form (RtM2ZDefsJKB dend / iend, RtM2DefsJKB free) by GzCallJB.call_contractJ2_eq;
    one hypothesis ties run_end's cost to the four call costs. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs AsanUbsan.ZL2W.RtM2ShB
  AsanUbsan.ZL2W.RtM2KitB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2ZDefsB
  AsanUbsan.ZL2W.RtM2CoreB AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2RunEndB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtM2KitB2J AsanUbsan.ZL2W.RtM2DefsJKB AsanUbsan.ZL2W.RtM2ZDefsJKB AsanUbsan.ZL2W.RtM2MemDefsJKB.
(** K r2 (g-residue           , sole editor of the 8 walks by               's        offer): env_lawsJ2; the
    callees take ffr ffheld and their shome conjunct; the walk's pre carries the run's shome, which the
    walk's fixed part keeps and its frame carries to each call (run_home). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvLawsJB
  AsanUbsan.ZL2W.RtEnvLawsJ2B AsanUbsan.ZL2W.RtShomeB AsanUbsan.ZL2W.RtM2FsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_run_end.
(* r-cf4: the unwinder's chain and the memory-agreement lemma *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.R_unwind_chain Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section RunEndJK.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Hypothesis JMEVT : JM_evt_stmt step nexit silent MR RT (St := St).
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
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cstate : forall c s s' sp a n, client c s sp a n -> client c s' sp a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis LSE : law_sha_env env.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis HRE : 0 <= zstk ZDEnd /\ 0 <= zstk ZIEnd /\ 0 <= cstk RCFree
  /\ 32 + zstk ZDEnd <= hstk HRunEnd /\ 32 + zstk ZIEnd <= hstk HRunEnd /\ 32 + cstk RCFree <= hstk HRunEnd.
(** the budget-indexed link family: the J laws at every index, monotone in the credit floor *)
Variable glk : Z -> Z -> RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
(** K r2 (g-residue): the stream home's held predicate, the slot's runtime cells, and the three fake-stack
    laws the run's home needs along the walk (RtShomeB.shome_frame: LF3, LF8; the cells miss the run: LF9) *)
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Hypothesis LF3 : RtM2FsB.law_ff_frame frame ffr.
Hypothesis LF8 : RtM2FsB.law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : RtM2FsB.law_ffcells_apart env client ffr ffcells.
(** r-cf2 (g-residue           , census       ): LF1.  The held slot lies below lo, so the run state R (run_end's
    s0 at its direct free) is a stop for the ASan unwinder there *)
Hypothesis LFP : RtM2FsB.law_ff_place env ffr.
Hypothesis LAWSJK : forall k R, RtEnvLawsJ2B.env_lawsJ2 RT addr env client ffr (glk k R).
Hypothesis GLK_MONO : forall k k' R Σ c s m O sp tp lo, k' <= k ->
  glk k R Σ c s m O sp tp lo -> glk k' R Σ c s m O sp tp lo.
(** the callees in their K form, at the instance's costs *)
Variable cost_free : list (ptr * Z) -> list (ptr * Z) -> ptr -> Z -> Z.
Variable cost_dend : list (ptr * Z) -> zDS z -> Z -> Z.
Variable cost_iend : list (ptr * Z) -> zIS z -> Z -> Z.
Variable cost_re : list (ptr * Z) -> mrun z -> Z -> Z -> bool -> Z.
(* r-cf6: free's restated pre asks the held slot *)
Hypothesis FREEK : rta_free_specJK step nexit silent MR RT e addr env frame cstk glk cost_free ffr ffheld.
Hypothesis DENDK : rta_dend_specJK step nexit silent MR RT z addr env frame client zstk dsr dsown glk cost_dend ffr ffheld.
Hypothesis IENDK : rta_iend_specJK step nexit silent MR RT z addr env frame client zstk isr isown glk cost_iend ffr ffheld.
Hypothesis CNN : (forall O1 O2 p n, 0 <= cost_free O1 O2 p n) /\ (forall O ds S, 0 <= cost_dend O ds S)
  /\ (forall O is S, 0 <= cost_iend O is S).
(** run_end's cost pays for its four calls *)
Hypothesis CTIE : forall Ob r R PL fin,
  cost_dend (Ob ++ isown (m_is z r) ++ [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)]) (m_ds z r) (R + 8)
  + cost_iend (Ob ++ [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)]) (m_is z r) (R + 120)
  + cost_free Ob [(m_obuf z r, RT_PIECE_MAX)] (m_cbuf z r) RT_PIECE_MAX
  + cost_free Ob [] (m_obuf z r) RT_PIECE_MAX
  <= cost_re Ob r R PL fin.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).
Local Notation envG k R := (envGJ RT (glk k R)).

Local Ltac szr := cbn [cells_size csize zpub]; unfold RT_RUN; lia.

(** the two checks run_end makes of deflateEnd's code, at JM *)
Lemma JM_dend_chk : forall {B} (fin : bool) dret (k : @M St B) s Q Σ ms,
  (dret = 0 \/ (fin = false /\ dret = -3) -> JM step nexit silent MR RT k s Q Σ ms) ->
  JM step nexit silent MR RT
    (e_bind e (if fin then mchk e dret RZ_OK RZ_OK RZ_OK else mchk e dret RZ_OK RZ_DATA_ERROR RZ_DATA_ERROR)
       (fun _ => k)) s Q Σ ms.
Proof.
  intros B fin dret k s Q Σ ms H. apply (JM_ebind step nexit silent MR RT e MON). unfold mchk, RZ_OK, RZ_DATA_ERROR.
  destruct fin.
  - destruct (Z.eqb_spec dret 0) as [->|NE]; cbn [orb].
    + apply (JM_eret step nexit silent MR RT e MON JMEVT). apply evt_done. apply H. left. reflexivity.
    + apply (JM_eabort step nexit silent MR RT e MON).
  - destruct (Z.eqb_spec dret 0) as [->|NE]; cbn [orb].
    + apply (JM_eret step nexit silent MR RT e MON JMEVT). apply evt_done. apply H. left. reflexivity.
    + destruct (Z.eqb_spec dret (-3)) as [->|NE3]; cbn [orb].
      * apply (JM_eret step nexit silent MR RT e MON JMEVT). apply evt_done. apply H. right. split; reflexivity.
      * apply (JM_eabort step nexit silent MR RT e MON).
Qed.

(** the frame push of a call, at the invariant *)
Lemma envG_call : forall k R Σg c s m O sp0 fp tp lo,
  envG k R Σg c s m O sp0 tp lo -> env c s m O sp0 tp lo -> lo <= bv_unsigned fp <= bv_unsigned sp0 ->
  envG k R Σg c s m O fp tp lo.
Proof.
  intros k R Σg c s m O sp0 fp tp lo G E H.
  destruct (LAWSJK k R) as (_ & _ & _ & LJ_push & _).
  destruct LAWS as (L_mi & _).
  eapply LJ_push; [exact G| exact H| apply munch_refl| apply wmono_refl| eapply L_mi; exact E].
Qed.

(** K r2 (g-residue): one step of the walk keeps the stream home: a frame whose footprint is client ranges of the
    step's start env at or above lo misses the slot's runtime cells (LF9), so RtShomeB.shome_frame applies *)
Lemma home_step : forall c s s' m m' (sp : word) X O (sp0 tp0 : word) lo O' (sp' tp' : word) lo' A n,
  frame c s s' m m' sp X -> env c s m O sp0 tp0 lo -> lo <= bv_unsigned sp0 ->
  Forall (fun iv => client c s sp0 (fst iv) (snd iv - fst iv)) X -> env c s' m' O' sp' tp' lo' ->
  RtShomeB.shome ffr ffheld c s m A n -> RtShomeB.shome ffr ffheld c s' m' A n.
Proof.
  intros c s s' m m' sp X O sp0 tp0 lo O' sp' tp' lo' A n FR E LOS CX E' HOME.
  eapply (RtShomeB.shome_frame ffr ffheld env frame ffcells LF3 LF8); [exact FR| exact E'| exact HOME|].
  intros FF HF. pose proof (LF9 _ _ _ _ _ _ _ FF E HF) as AP.
  eapply Forall_impl; [| exact AP]. intros [l h] (_ & _ & _ & HC & _) a Ha. cbn [fst snd] in *.
  clear - CX HC Ha LOS. induction CX as [|[xl xh] X0 HX _ IH]; cbn [outside]; [exact I|].
  split; [| exact IH]. intros [B1 B2]. cbn [fst snd] in HX.
  destruct (HC sp0 xl (xh - xl) LOS HX); lia.
Qed.

(** r-cf2 / r-cf4 (g-residue           , census       ): the caller-frame facts of run_end's two free calls *)
Lemma re_cf : forall (r : Z) (sp1 : word) (m : mem) (R : Z),
  In r RT_iface.ALLOC_RAS -> 0 <= r < 2 ^ 64 -> 0 <= R -> R < bv_unsigned sp1 ->
  RtM2DefsJKB.cf_uw (wz r) sp1 (wz R) m.
Proof.
  intros r sp1 m R HI HR H0 HL. unfold RtM2DefsJKB.cf_uw. apply RT_iface.unwind_ok_ch. unfold RT_iface.unwind_ok.
  pose proof (bv_unsigned_in_range 64 sp1) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  rewrite !unsigned_lit by lia. split; [exact HI| left; lia].
Qed.

(** the unwinder's chain read is kept by any memory that agrees from the frame pointer up *)
Lemma re_uwc_agree : forall (m m' : mem) ras (f fp : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.R_unwind_chain.uw_chain RT_iface.USTACK_TOP m
    f fp ras ->
  (forall x : word, f <= bv_unsigned x -> m' x = m x) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.R_unwind_chain.uw_chain RT_iface.USTACK_TOP
    m' f fp ras.
Proof.
  intros m m' ras. induction ras as [|r ras IH]; intros f fp HU HA; [exact HU|].
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.R_unwind_chain.uw_chain] in HU |- *.
  destruct HU as (H1 & H2 & H3 & fp' & H4 & HC & HU).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. exists fp'. split; [exact H4|]. split.
  - eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzP.GzCall.rw_cells_agree; [exact HC|]. intros
    x Hx. apply HA. lia.
  - apply (IH fp fp' HU). intros x Hx. apply HA. lia.
Qed.
Local Ltac re_ras := unfold UB_run_end.rtb_run_end_ret3, RT_iface.ALLOC_RAS; cbn [In];
  repeat (first [left; reflexivity| right]).
Local Ltac re_lit := unfold UB_run_end.rtb_run_end_ret3; lia.

Theorem rta_run_end_cJK : rta_run_end_specJK step nexit silent MR RT e z env frame client hstk rcore rown glk
  cost_re ffr ffheld.
Proof.
  intros kcr rrm Ob r R PL fin Hcost ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Σ E HG (A0 & A1 & RC & SPR & RR & J320 & (CLR & RM8) & (_ & ZR) & RHOME) HCF AL ALN FRM.
  subst a0 a1.
  apply (JM_post_ghost step nexit silent MR RT).
  (* the credit: the four call costs, each non-negative, and their sum below run_end's *)
  destruct CNN as (CF & CD & CI).
  set (ds := m_ds z r) in *. set (is := m_is z r) in *.
  set (B2 := [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)]) in *.
  pose proof (CTIE Ob r R PL fin) as TIE. fold ds is B2 in TIE.
  set (cd := cost_dend (Ob ++ isown is ++ B2) ds (R + 8)) in *.
  set (ci := cost_iend (Ob ++ B2) is (R + 120)) in *.
  set (cf1 := cost_free Ob [(m_obuf z r, RT_PIECE_MAX)] (m_cbuf z r) RT_PIECE_MAX) in *.
  set (cf2 := cost_free Ob [] (m_obuf z r) RT_PIECE_MAX) in *.
  pose proof (CD (Ob ++ isown is ++ B2) ds (R + 8)) as Ncd. pose proof (CI (Ob ++ B2) is (R + 120)) as Nci.
  pose proof (CF Ob [(m_obuf z r, RT_PIECE_MAX)] (m_cbuf z r) RT_PIECE_MAX) as Ncf1.
  pose proof (CF Ob [] (m_obuf z r) RT_PIECE_MAX) as Ncf2. fold cd ci cf1 cf2 in Ncd, Nci, Ncf1, Ncf2.
  pose proof (envGJ_of_gl RT (glk kcr rrm) Σ c s m (Ob ++ rown r) sp tp lo HG) as EG0.
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above & _).
  pose proof CLAWS as CLW. destruct CLW as (_ & CLK & LCS).
  assert (CLE : client c s sp R RT_ES) by (eapply L_csub; [exact CLR| lia| unfold RT_ES, RT_RUN; lia| unfold RT_ES; lia]).
  pose proof (rlp_of env client _ _ _ _ _ _ _ R RT_RUN LCS E CLR) as RLO.
  (* r-cf2: the run state lies below lo (its home is the held slot: LF1) *)
  assert (RBLO : R + 320 <= lo).
  { pose proof RHOME as (FF & FFR & _ & F1 & F2). destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (P1 & _ & _).
    unfold RT_RUN in F2. lia. }
  assert (CLR0 : forall sq, client c sq sp R RT_RUN) by (intros sq; eapply L_cstate; exact CLR).
  destruct HRE as (HZ1 & HZ2 & HZ3 & HB1 & HB2 & HB3).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0. pose proof STK0 as (LO0 & SPHI & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  destruct (LSE _ _ _ _ _ _ _ E) as ((SHC & _) & DYN).
  pose proof (sha_place_al env client _ _ _ _ _ _ _ R RT_ES LSP E CLE RM8 ltac:(unfold RT_ES; lia)) as SHL.
  unfold RT_ES in SHL. replace ((264 + 7) / 8) with 33 in SHL by reflexivity.
  assert (Z33 : zshR psegs m R 33).
  { pose proof (zshR_sub m R 40 0 33 RM8 ltac:(lia) ZR ltac:(lia)) as H. replace (R + 8 * Z.of_nat 0) with R in H by lia.
    exact H. }
  assert (EO : rown r = dsown ds ++ isown is ++ B2) by reflexivity.
  set (sp1 := wz (bv_unsigned sp - 32)).
  assert (HS1 : bv_unsigned sp1 = bv_unsigned sp - 32) by (unfold sp1; apply unsigned_lit; lia).
  assert (AL1 : bv_unsigned sp1 mod 16 = 0) by (rewrite HS1; Z.div_mod_to_equations; lia).
  assert (CLRs : forall sq, client c sq sp1 R RT_RUN) by (intros sq; eapply L_cstate; eapply L_cmono; [exact CLR| rewrite HS1; lia]).
  destruct RC as (RCL & DS & IS).
  pose proof RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (n2 & o2 & q2 & p2 & p2' & C2 & _) & C3 & _).
  pose proof UB_run_end.rtb_run_end_s1_proof as W1. unfold UB_run_end.rtb_run_end_s1_stmt in W1.
  unfold mrun_end.
  eapply JMEVT.
  { apply (W1 ra sp gp tp t0 t1 t2 s0 s1 (wz (Z.b2z fin)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m lo R); [exact STK0| lia| exact DYN| lia| unfold RT_RUN in RR; lia| exact RM8| exact SHC|
                            exact (L_mi _ _ _ _ _ _ _ E)]. }
  intros ms1 (m1 & -> & FRC & STK1 & MU1 & WM1 & MI1).
  fold sp1.
  assert (SUB1 : sub_fp [(bv_unsigned sp - 32, bv_unsigned sp)] ((lo, bv_unsigned sp) :: fp_of addr (Ob ++ rown r))).
  { intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (Ob ++ rown r)) m m1)
    by (eapply munch_weaken; [exact SUB1| exact MU1]).
  destruct (L_own c s m m1 (Ob ++ rown r) sp tp lo E MU1' WM1 MI1) as [E1 FR1].
  (* K r2: the run's home past segment 1 *)
  assert (HOME1 : RtShomeB.shome ffr ffheld c s m1 R RT_RUN)
    by (eapply home_step; [exact FR1| exact E| lia| constructor| exact E1| exact RHOME]).
  destruct (LAWSJK kcr rrm) as (_ & LJ_perm0 & LJ_own0 & _).
  pose proof (LJ_own0 Σ c s m m1 (Ob ++ rown r) sp tp lo EG0 MU1' WM1 MI1) as EG1.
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
  assert (Z33m1 : zshR psegs m1 R 33)
    by (eapply zshR_munch; [exact Z33| exact MU1| cbn [disjoint_from]; split; [lia| exact I]]).
  pose proof (rwc_cut m1 R 320 j320 0 8 J1 ltac:(lia)) as P0. replace (R + Z.of_nat 0) with R in P0 by lia.
  pose proof (rwc_cut m1 R 320 j320 232 88 J1 ltac:(lia)) as P3. replace (R + Z.of_nat 232) with (R + 232) in P3 by lia.
  destruct RC1 as (RCL1 & DS1 & IS1).
  pose proof RCL1 as (_ & (n1' & o1' & q1' & r1' & r1'' & C1') & (n2' & o2' & q2' & r2' & r2'' & C2' & _) & C3' & _).
  (* deflateEnd(&r->ds) at run_end's frame, at the floor kcr *)
  assert (PD : Permutation (Ob ++ rown r) ((Ob ++ isown is ++ B2) ++ dsown ds)).
  { rewrite EO. rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm. }
  pose proof (L_perm _ _ _ _ _ _ _ _ PD E1) as E1d.
  pose proof (LJ_perm0 Σ c s m1 _ _ sp tp lo PD EG1) as EG1d.
  assert (E1s : env c s m1 (Ob ++ rown r) sp1 tp lo)
    by (eapply (call_env addr env frame client LAWS); [exact E1| rewrite HS1; lia]).
  apply (JM_ebind step nexit silent MR RT e MON). eapply JM_mono.
  { eapply call_contractJ2_eq.
    - exact (DENDK kcr rrm (Ob ++ isown is ++ B2) ds (R + 8) ltac:(fold cd; lia)).
    - eapply envG_call; [exact EG1d| exact E1d| rewrite HS1; lia].
    - eapply (call_env addr env frame client LAWS); [exact E1d| rewrite HS1; lia].
    - split; [reflexivity|]. split; [exact DS1|].
      split; [exists n1', (rlen (m_din z r)), (zc_dtin z ds), o1', q1', (zc_dtout z ds), r1', r1''; exact C1'|].
      split; [lia|].
      split; [split; [eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLE| rewrite HS1; lia]| lia| unfold RT_ES; lia| lia]|
                      rewrite Zplus_mod, RM8; reflexivity]|].
      split; [eapply RtShomeB.shome_sub; [exact HOME1| lia| unfold RT_RUN; lia]|].
      eapply acc_of_zshR; [exact RM8| lia| exact Z33m1| lia| lia].
    - lia.
    - exact AL1.
    - exact FRM. }
  intros dret st2 Σ2 ms2 [POST HG2].
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0D & DRR & CB2)).
  cbn [ms_mem] in HG2. cbv beta in ENV2, HG2 |- *. subst a0b. rewrite rwint_wzA.
  pose proof (envGJ_of_gl RT (glk (kcr - cd) rrm) Σ2 c st2 m2 (Ob ++ isown is ++ B2) sp1 tp lo HG2) as EG2.
  rewrite ret_pc_even by (unfold UB_run_end.rtb_run_end_ret1; first [lia| reflexivity]).
  assert (CLE1 : client c s sp1 R RT_ES) by (eapply L_cmono; [exact CLE| rewrite HS1; lia]).
  assert (Z33m2 : zshR psegs m2 R 33)
    by (eapply (zshR_keep m1 m2 R 33 R RT_ES
                  (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ R RT_ES LSF LSA E1s FRAME2
                     (xin1 client c s sp1 R RT_ES (R + 8) (R + 8 + 112) CLE1 ltac:(lia) ltac:(unfold RT_ES; lia)) CLE1) RM8);
        [lia| unfold RT_ES; lia| exact Z33m1]).
  (* the code check, then inflateEnd(&r->is), at the floor kcr - cd *)
  apply JM_dend_chk. intros DOK.
  pose proof UB_run_end.rtb_run_end_s2_proof as W2. unfold UB_run_end.rtb_run_end_s2_stmt in W2.
  eapply JMEVT.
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
  destruct (LAWSJK (kcr - cd) rrm) as (_ & LJ_perm1 & _).
  apply (JM_ebind step nexit silent MR RT e MON). eapply JM_mono.
  { eapply call_contractJ2_eq.
    - exact (IENDK (kcr - cd) rrm (Ob ++ B2) is (R + 120) ltac:(fold ci; lia)).
    - exact (LJ_perm1 Σ2 c st2 m2 _ _ sp1 tp lo PI EG2).
    - exact (L_perm _ _ _ _ _ _ _ _ PI ENV2).
    - split; [reflexivity|]. split; [exact IS2|].
      split; [exists n2', (rlen (m_iin z r)), (zc_itin z is), o2', q2', (zc_itout z is), r2', r2''; exact C2m2|].
      split; [lia|].
      split; [split; [eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLE| rewrite HS1; lia]| lia| unfold RT_ES; lia| lia]|
                      rewrite Zplus_mod, RM8; reflexivity]|].
      split; [eapply RtShomeB.shome_sub;
                [eapply home_step; [exact FRAME2| exact E1s| rewrite HS1; lia|
                   constructor; [cbn [fst snd]; eapply L_csub; [eapply L_cmono; [exact CLE| rewrite HS1; lia]| lia|
                                 unfold RT_ES; lia| lia]| constructor]| exact ENV2| exact HOME1]|
                 lia| unfold RT_RUN; lia]|].
      eapply acc_of_zshR; [exact RM8| lia| exact Z33m2| lia| lia].
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM2. }
  intros iret st3 Σ3 ms4 [POST HG3].
  destruct POST as (t0c & t1c & t2c & a0c & a1d & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & (A0I & IRR & CB3)).
  cbn [ms_mem] in HG3. cbv beta in ENV3, HG3 |- *. subst a0c. rewrite rwint_wzA.
  pose proof (envGJ_of_gl RT (glk (kcr - cd - ci) rrm) Σ3 c st3 m3 (Ob ++ B2) sp1 tp lo HG3) as EG3.
  rewrite ret_pc_even by (unfold UB_run_end.rtb_run_end_ret2; first [lia| reflexivity]).
  apply (JM_mchk step nexit silent MR RT e MON JMEVT). intros I0. subst iret.
  assert (CLE2 : client c st2 sp1 R RT_ES) by (eapply L_cstate; exact CLE1).
  assert (Z33m3 : zshR psegs m3 R 33)
    by (eapply (zshR_keep m2 m3 R 33 R RT_ES
                  (sha_keep env frame client c st2 st3 m2 m3 sp1 _ _ _ _ R RT_ES LSF LSA ENV2 FRAME3
                     (xin1 client c st2 sp1 R RT_ES (R + 120) (R + 120 + 112) CLE2 ltac:(lia) ltac:(unfold RT_ES; lia)) CLE2) RM8);
        [lia| unfold RT_ES; lia| exact Z33m2]).
  (* r-cf6: the run's home past deflateEnd and inflateEnd (the held slot for free's pre) *)
  assert (HOME2 : RtShomeB.shome ffr ffheld c st2 m2 R RT_RUN).
  { eapply home_step; [exact FRAME2| exact E1s| rewrite HS1; lia| | exact ENV2| exact HOME1].
    constructor; [| constructor]. cbn [fst snd].
    eapply L_csub; [eapply L_cmono; [exact CLE| rewrite HS1; lia]| lia| unfold RT_ES; lia| lia]. }
  assert (HOME3 : RtShomeB.shome ffr ffheld c st3 m3 R RT_RUN).
  { eapply home_step; [exact FRAME3| exact ENV2| rewrite HS1; lia| | exact ENV3| exact HOME2].
    constructor; [| constructor]. cbn [fst snd].
    eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLE| rewrite HS1; lia]| lia| unfold RT_ES; lia| lia]. }
  (* free(r->cbuf) at run_end's frame, at the floor kcr - cd - ci *)
  assert (C3m3 : rw_cells psegs m3 (R + 232) [C8 (wz (addr (m_cbuf z r))); C8 (wz (addr (m_obuf z r)));
                                               C8 (wz (Z.of_nat (m_ik z r))); C4 (wz (Z.b2z (m_end z r)))]).
  { eapply (carry_cl frame client); [exact CLK| exact FRAME3| apply CLRs| | lia| szr| cbn; repeat split; lia].
    eapply (carry_cl frame client); [exact CLK| exact FRAME2| apply CLRs| exact C3'| lia| szr| cbn; repeat split; lia]. }
  destruct (bufs_readA _ _ _ _ _ _ C3m3) as [CBF _].
  pose proof UB_run_end.rtb_run_end_s3_proof as W3. unfold UB_run_end.rtb_run_end_s3_stmt in W3.
  eapply JMEVT.
  { apply (W3 (wz UB_run_end.rtb_run_end_ret2) sp1 gp tp t0c t1c t2c (wz (Z.b2z fin)) a1d a2c a3c a4c a5c a6c a7c
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz (addr (m_cbuf z r))) Fc fcc m3 R);
      [lia| unfold RT_RUN in RR; lia| exact RM8| exact (zshR_sub m3 R 33 29 1 RM8 ltac:(lia) Z33m3 ltac:(lia))
      | exact CBF| exact (L_mi _ _ _ _ _ _ _ ENV3)]. }
  intros ms5 (a1e0 & ->).
  apply (JM_ebind step nexit silent MR RT e MON). eapply JM_mono.
  { eapply call_contractJ2c_eq.
    - exact (FREEK (kcr - cd - ci) rrm Ob [(m_obuf z r, RT_PIECE_MAX)] (m_cbuf z r) RT_PIECE_MAX ltac:(fold cf1; lia)).
    - exact EG3.
    - exact ENV3.
    - split; [reflexivity| destruct HOME3 as (FF & FFR & FFH & _); exists FF; split; [exact FFR| exact FFH]].
    (* r-cf2: the one-element allocation site        ; s0 = R, below sp *)
    - apply re_cf; [re_ras| re_lit| lia| rewrite HS1; lia].
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM3. }
  intros [] st4 Σ4 ms6 [POST HG4].
  destruct POST as (t0d & t1d & t2d & a0d & a1e & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & _).
  cbn [ms_mem] in HG4. cbv beta in ENV4, HG4 |- *.
  pose proof (envGJ_of_gl RT (glk (kcr - cd - ci - cf1) rrm) Σ4 c st4 m4 (Ob ++ [(m_obuf z r, RT_PIECE_MAX)]) sp1 tp lo HG4)
    as EG4.
  rewrite ret_pc_even by (unfold UB_run_end.rtb_run_end_ret3; first [lia| reflexivity]).
  assert (CLE3 : client c st3 sp1 R RT_ES) by (eapply L_cstate; exact CLE1).
  assert (Z33m4 : zshR psegs m4 R 33)
    by (eapply (zshR_keep m3 m4 R 33 R RT_ES
                  (sha_keep env frame client c st3 st4 m3 m4 sp1 _ _ _ _ R RT_ES LSF LSA ENV3 FRAME4
                     (xin0 client c st3 sp1) CLE3) RM8);
        [lia| unfold RT_ES; lia| exact Z33m3]).
  assert (FRC4 : rw_cells psegs m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply (carry addr env frame client LAWS); [exact FRAME4| | lia| cbn; repeat split; unfold rlp, RT_RUN in RLO; lia].
    eapply (carry addr env frame client LAWS); [exact FRAME3| | lia| cbn; repeat split; unfold rlp, RT_RUN in RLO; lia].
    eapply (carry addr env frame client LAWS); [exact FRAME2| exact FRC| lia| cbn; repeat split; unfold rlp, RT_RUN in RLO; lia]. }
  assert (C3m4 : rw_cells psegs m4 (R + 232) [C8 (wz (addr (m_cbuf z r))); C8 (wz (addr (m_obuf z r)));
                                               C8 (wz (Z.of_nat (m_ik z r))); C4 (wz (Z.b2z (m_end z r)))])
    by (eapply (carry_cl frame client); [exact CLK| exact FRAME4| apply CLRs| exact C3m3| lia| szr| cbn; repeat split; lia]).
  destruct (bufs_readA _ _ _ _ _ _ C3m4) as [_ OBF4].
  pose proof UB_run_end.rtb_run_end_s4_proof as W4. unfold UB_run_end.rtb_run_end_s4_stmt in W4.
  pose proof (L_stk _ _ _ _ _ _ _ ENV4) as STK4.
  eapply JMEVT.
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
  destruct (LAWSJK (kcr - cd - ci - cf1) rrm) as (_ & _ & _ & _ & LJ_pop3 & _).
  pose proof (LJ_pop3 Σ4 c st4 m4 _ sp sp1 tp lo s m (Ob ++ rown r) EG4 E ltac:(lia) STKF) as EG5.
  (* r-cf6: the run's home past the first free *)
  assert (HOME4 : RtShomeB.shome ffr ffheld c st4 m4 R RT_RUN)
    by (eapply home_step; [exact FRAME4| exact ENV3| rewrite HS1; lia| constructor| exact ENV4| exact HOME3]).
  (* free(r->obuf), the tail call, at the floor kcr - cd - ci - cf1 *)
  eapply JM_mono.
  { eapply call_contractJ2c_eq.
    - exact (FREEK (kcr - cd - ci - cf1) rrm Ob [] (m_obuf z r) RT_PIECE_MAX ltac:(fold cf2; lia)).
    - exact EG5.
    - exact ENV5.
    - split; [reflexivity| destruct HOME4 as (FF & FFR & FFH & _); exists FF; split; [exact FFR| exact FFH]].
    (* r-cf4 (F2): the tail call is entered with run_end's own ra, sp and s0, so its caller-frame fact is run_end's
       (HCF), carried to m4: the chain cells lie above sp, which the push and the three calls keep *)
    - unfold RtM2DefsJKB.cf_uw in HCF |- *. destruct HCF as (ras & HIN & HUW). exists ras. split; [exact HIN|].
      eapply re_uwc_agree; [exact HUW|]. intros x Hx.
      rewrite (agree_call addr env frame client LAWS _ _ _ _ _ _ _ x FRAME4 ltac:(rewrite HS1; lia) I).
      rewrite (agree_call addr env frame client LAWS _ _ _ _ _ _ _ x FRAME3 ltac:(rewrite HS1; lia)
                 ltac:(cbn [outside]; split; [lia| exact I])).
      rewrite (agree_call addr env frame client LAWS _ _ _ _ _ _ _ x FRAME2 ltac:(rewrite HS1; lia)
                 ltac:(cbn [outside]; split; [lia| exact I])).
      exact (agree_call addr env frame client LAWS _ _ _ _ _ _ _ x FR1 ltac:(lia) I).
    - lia.
    - exact ALN.
    - exact FRM4. }
  intros [] st5 Σ5 ms8 [POST HG5].
  destruct POST as (t0e & t1e & t2e & a0e & a1g & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m5 & -> & FRM5 & ENV6 & FRAME5 & KEEP5 & _).
  cbn [ms_mem] in HG5. cbv beta in ENV6, HG5. rewrite app_nil_r in ENV6, HG5.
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
  (* the post's ghost is the last call's, its link lowered to the floor kcr - cost_re *)
  exists Σ5. split; [apply GHeq_refl|]. split;
    [| cbn [ms_mem]; apply (GLK_MONO (kcr - cd - ci - cf1 - cf2)); [fold cd ci cf1 cf2 in TIE; lia| exact HG5]].
  exists t0e, t1e, t2e, a0e, a1g, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, Fe, fce, m5.
  split; [reflexivity|]. split; [exact FRM5|]. split; [exact ENV6|]. split; [exact FT|]. split.
  { intros x Hx. exfalso. apply Hx. exact I. }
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
End RunEndJK.

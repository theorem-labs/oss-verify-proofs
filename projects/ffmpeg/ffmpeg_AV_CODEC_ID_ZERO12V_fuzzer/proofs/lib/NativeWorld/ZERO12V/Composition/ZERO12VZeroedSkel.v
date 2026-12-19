(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2ZeroedSkel.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-SKEL4 SCRATCH (runs/zero12v-skel4, job zero12v-skel4, B109 link 4, 2026-11-27; PLAYBOOK
   rule 9: built in a scratch root, unreviewed, not a checked result).
   ZERO12VZeroedSkel: the C_zeroed class (dimensions rejected by the harness check, bits_per_coded_sample >= 0) over named
   walk verdicts, ported from CLJR's zeroed composition (in-progress-proofs/ffmpeg-cljr-main/theories/Harness/Structure:
   CljrZeroEnv.zeroed_index / first_failing / flipcond_ok, CljrZeroedRange.zero_branch_at / zeroed_range_at /
   zeroed_of_full_range, CljrZeroedComplete.cljr_zeroed_on_image), and the top theorem with the class premise
   zero12v_P_zeroed replaced by those verdicts.
     - Branch index: a C_zeroed payload fails one of the four checks of CF_CHECK first; the start conditions of branch i
       are ZERO12VZeroedDefs.z12_zero_conds i (CLJR zero_conds over this root's ZERO12VClassData).  Class truth from
       ZERO12VClassEnv.check_implies_dims / bpcs_nonneg_cond (CLJR's, ported in link 1).
     - Per branch: first and later entry verdicts to the branch's heads HZ i (one range 1025..268435455, as the
       A2Zeroed jobs' START0), and one body verdict per head, through ZERO12VRangeClasses.zero12v_contract_from_range_entriesK
       at Mh = 45 (z12_Mg_held: the zeroed bodies' live ghost count reaches 32 > 30; the body boolean is re-checked at
       tracked limit 45 in runs/zero12v-skel4).
   Native-first (PLAYBOOK stage 11): every verdict is a named hypothesis; certificates and heads are quantified
   parameters.  The data each parameter is meant for (HZ i = forgetA of the A2Zeroed_first emitted heads of branch i,
   zf / zl = the A2Zeroed_first / _later certificates, zb i j = the body zAX-(3i+j)) and the native checks of every
   premise instance are in runs/zero12v-skel4/STATUS-draft.md. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Classical_Prop.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvWDefs DrvPDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs DrvBDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop ZERO12VClasses ZERO12VOpenCond ZERO12VSkel ZERO12VShortSkel ZERO12VCoverage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VFullSkel ZERO12VZeroedDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VHarnessFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.
Import ListNotations. Open Scope Z_scope.

Section Image.
Context `{image : NativeRunImage}.

(** The branch index (CLJR CljrZeroEnv). *)
Lemma z12_flipcond_ok : forall E c, ~ acond_ok E c -> acond_ok E (z12_flipcond c).
Proof.
intros E [bc a b] H. unfold acond_ok, z12_flipcond in *; cbn [ac_c ac_a ac_b] in *. rewrite branch_taken_neg.
destruct (branch_taken bc _ _); cbn in *; tauto.
Qed.
Lemma z12_first_failing : forall E l, ~ conds_ok E l -> exists i, (i < length l)%nat /\
  conds_ok E (firstn i l ++ map z12_flipcond (firstn 1 (skipn i l))).
Proof.
intros E l. induction l as [|a l IH]; intros H; [exfalso; apply H; exact I|].
destruct (classic (acond_ok E a)) as [A|A].
- destruct IH as [i [K C]]; [intro Q; apply H; split; assumption|].
  exists (S i); split; [cbn; clear - K; lia|]. cbn [firstn skipn app]. split; assumption.
- exists O; split; [cbn; clear; lia|]. cbn [firstn skipn app map conds_ok]. split; [apply z12_flipcond_ok; exact A|exact I].
Qed.
Lemma z12_small_conds_valid : forall E,
  conds_ok E [mkAC BC_LTU (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_prod (SLit 0) (SLit 0)) (SLit (2 ^ 28))].
Proof. intros E. vm_compute; auto. Qed.

Lemma z12_zeroed_index : forall pl, C_zeroed (Z.of_nat (length pl)) pl ->
  exists i, (i < 4)%nat /\ forall regs fregs v40 v41 v43 p,
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VHarnessFacts.conditions_hold (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.l_envJ regs fregs v40 v41 v43 pl p) (z12_zero_conds i).
Proof.
intros pl (Hn & HD & HB).
set (zregs := bvmap_empty : bvmap 5 word).
set (E := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.l_envJ zregs zregs 0 0 0 pl 0).
assert (F : ~ conds_ok E OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.CF_CHECK).
{ intro H. apply HD. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv.check_implies_dims zregs zregs 0 0 0 pl 0 Hn H). }
destruct (z12_first_failing E _ F) as [i [Ki Ci]]. change (i < 4)%nat in Ki.
assert (HB' : acond_ok E (mkAC BC_GE OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.TBPCS (SLit 0)))
  by (apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv.bpcs_nonneg_cond; assumption).
pose proof (z12_small_conds_valid E) as HP.
assert (C : conds_ok E (z12_zero_conds i)).
{ assert (V : z12_zero_conds i =
    (firstn i OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.CF_CHECK ++
     map z12_flipcond (firstn 1 (skipn i OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.CF_CHECK))) ++
    (mkAC BC_GE OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.TBPCS (SLit 0) ::
     [mkAC BC_LTU (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_prod (SLit 0) (SLit 0)) (SLit (2 ^ 28))])).
  { destruct i as [|[|[|[|i]]]]; try reflexivity; clear - Ki; lia. }
  rewrite V. apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv.conds_ok_app zregs zregs 0 0 0 pl 0); [exact Ci|]. split; assumption. }
exists i; split; [exact Ki|]. intros regs fregs v40 v41 v43 p.
destruct i as [|[|[|[|i]]]]; try (exfalso; clear - Ki; lia); exact C.
Qed.
End Image.

(** C_zeroed over its walks (CLJR CljrZeroedRange / CljrZeroedComplete). *)
Section Zeroed.
Variables (xsZE xsZB : list Z) (HZ : nat -> list walk_head) (zf zl : nat -> certC) (zb : nat -> nat -> certC).
(* kernel verdicts (pending): branch i's first / later entry to its heads HZ i, and head j's body *)
Hypothesis VZ_first : forall i, (i < 4)%nat -> forall image : NativeRunImage,
  entry_onA xsZE (HZ i) (zf i) (first_startA z12_zw_lo z12_zw_hi (z12_zero_conds i)).
Hypothesis VZ_later : forall i, (i < 4)%nat -> forall image : NativeRunImage,
  entry_onA xsZE (HZ i) (zl i) (later_startA z12_zw_lo z12_zw_hi (z12_zero_conds i)).
Hypothesis VZ_body : forall i j P k g, (i < 4)%nat -> nth_error (HZ i) j = Some (P, k, g) ->
  forall image : NativeRunImage, z12_walk_on xsZB z12_Mg_held [] (zb i j) P k g.
(* side conditions and head atom bounds (computations on the same data) *)
Hypothesis SZ_first : forall i, (i < 4)%nat -> sideA z12_Mg_entry (zf i) [].
Hypothesis SZ_later : forall i, (i < 4)%nat -> sideA z12_Mg_entry (zl i) [].
Hypothesis SZ_body : forall i j P k g, (i < 4)%nat -> nth_error (HZ i) j = Some (P, k, g) -> sideA z12_Mg_held (zb i j) g.
Hypothesis KZ : forall i j P k g, (i < 4)%nat -> nth_error (HZ i) j = Some (P, k, g) -> (KLR <= k)%nat.

Definition z12_zero_branch_range (i : nat) (n : Z) (pl : list byte) : Prop :=
  C_zeroed n pl /\ z12_zw_lo <= n <= z12_zw_hi /\
  forall regs fregs v40 v41 v43 p,
    OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VHarnessFacts.conditions_hold (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.l_envJ regs fregs v40 v41 v43 pl p) (z12_zero_conds i).

Theorem zero12v_zero_branch : forall (image : NativeRunImage) i, (i < 4)%nat ->
  @zero12v_contract_nl_onQ image RIa BdA (z12_zero_branch_range i).
Proof.
intros image i Hi.
apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses.zero12v_contract_from_range_entriesK image (z12_zero_branch_range i)
  z12_zw_lo z12_zw_hi (z12_zero_conds i) (HZ i) (zf i) (zl i) xsZE xsZB 45 ltac:(clear; lia) z12_room45).
- intros n pl _ _ [_ [R _]]. split; [exact R|]. right. unfold z12_zw_lo, z12_zw_hi. clear. split; lia.
- intros regs fregs v40 v41 v43 pl p [_ [_ C]]. apply C.
- exact (VZ_first i Hi image).
- exact (VZ_later i Hi image).
- exact (SZ_first i Hi).
- exact (SZ_later i Hi).
- intros j P k g H. split; [exact (KZ i j P k g Hi H)|].
  exists (zb i j). split; [exact (VZ_body i j P k g Hi H image) | exact (SZ_body i j P k g Hi H)].
Qed.

Theorem zero12v_P_zeroed_of_verdicts : zero12v_P_zeroed.
Proof.
intros image rc fx L A regs mem md p n pl b K HQ Hpre Hf HK.
assert (Hlen : n = Z.of_nat (length pl)).
{ destruct Hpre as [[HP _] _]. destruct HP as [_ [Hlen _]]. exact Hlen. }
assert (R : n < 2 ^ 28).
{ destruct Hpre as [[HP _] _]. destruct HP as [_ [_ [_ [_ [HR _]]]]]. exact HR. }
destruct (z12_zeroed_index pl ltac:(rewrite <- Hlen; exact HQ)) as [i [Hi C]].
assert (Hr : z12_zw_lo <= n <= z12_zw_hi).
{ unfold z12_zw_lo, z12_zw_hi. destruct HQ as [H1 _]. change (n < 268435456) in R. clear - H1 R. lia. }
exact (zero12v_zero_branch image i Hi rc fx L A regs mem md p n pl b K (conj HQ (conj Hr C)) Hpre Hf HK).
Qed.
End Zeroed.

(** The top theorem over every input class with every class premise discharged: plain_halts /\ exact per-call
    preservation of the live (address, size) multiset, for every harness input, from walk verdicts and their data
    side conditions only (ZERO12VFullSkel.zero12v_top_full's premises, with zero12v_P_zeroed replaced by the zeroed
    verdicts above). *)
Theorem zero12v_top_all :
  forall (xsE xsH : list Z) (HS : list walk_head) (cf cl : certC)
         (P0 P1 P2 : sstate) (k0 k1 k2 : nat) (g0 g1 g2 : list (nat * sv)) (n0 n1 n2 : certC)
         (ysE ysB : list Z) (sf sl sb : certC) (Q : sstate) (kq : nat) (gq : list (nat * sv)) (HQ : list walk_head)
         (xs0 : list Z) (ef el : certU)
         (xsD xsDT : list Z) (df dl dtf dtl : certC) (xsB xsBT : list Z) (bf bl btf btl : certC)
         (xsTE xsTH : list Z) (HT : list walk_head) (tf tl : certC)
         (T0 T1 T2 : sstate) (j0 j1 j2 : nat) (h0 h1 h2 : list (nat * sv)) (t0 t1 t2 : certC)
         (xsZE xsZB : list Z) (HZ : nat -> list walk_head) (zf zl : nat -> certC) (zb : nat -> nat -> certC),
  (* positive class *)
  HS = [(P0, k0, g0); (P1, k1, g1); (P2, k2, g2)] ->
  (KLR <= k0)%nat /\ (KLR <= k1)%nat /\ (KLR <= k2)%nat ->
  (forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 1025 268435449 z12_pos_cs)) ->
  (forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 1025 268435449 z12_pos_cs)) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n0 P0 k0 g0) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n1 P1 k1 g1) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n2 P2 k2 g2) ->
  sideA z12_Mg_entry cf [] -> sideA z12_Mg_entry cl [] ->
  sideA z12_Mg_held n0 g0 -> sideA z12_Mg_held n1 g1 -> sideA z12_Mg_held n2 g2 ->
  (* small class, 1..1024 bytes *)
  HQ = [(Q, kq, gq)] -> (KLR <= kq)%nat ->
  (forall image : NativeRunImage, z12_short_on ysE (map tjA HQ) sf (first_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 []) ->
  (forall image : NativeRunImage, z12_short_on ysE (map tjA HQ) sl (later_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 []) ->
  (forall image : NativeRunImage, z12_short_on ysB [] sb Q kq gq) ->
  sideA z12_Mg_entry sf [] -> sideA z12_Mg_entry sl [] -> sideA z12_Mg_entry sb gq ->
  (* empty payload *)
  (forall image : NativeRunImage, z12_empty_on xs0 ef OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_first0) ->
  (forall image : NativeRunImage, z12_empty_on xs0 el OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_later0) ->
  z12_zero_side ef -> z12_zero_side el ->
  (* dimensions over max_pixels: main range, tail *)
  (forall image : NativeRunImage, entry_onA xsD [] df (first_startA 1025 268435449 z12_dims_cs)) ->
  (forall image : NativeRunImage, entry_onA xsD [] dl (later_startA 1025 268435449 z12_dims_cs)) ->
  (forall image : NativeRunImage, entry_onA xsDT [] dtf (first_startA z12_tail_lo z12_tail_hi z12_dims_cs)) ->
  (forall image : NativeRunImage, entry_onA xsDT [] dtl (later_startA z12_tail_lo z12_tail_hi z12_dims_cs)) ->
  sideA z12_Mg_entry df [] -> sideA z12_Mg_entry dl [] -> sideA z12_Mg_entry dtf [] -> sideA z12_Mg_entry dtl [] ->
  (* negative bpcs: main range, tail *)
  (forall image : NativeRunImage, entry_onA xsB [] bf (first_startA 1025 268435449 z12_bpcs_cs)) ->
  (forall image : NativeRunImage, entry_onA xsB [] bl (later_startA 1025 268435449 z12_bpcs_cs)) ->
  (forall image : NativeRunImage, entry_onA xsBT [] btf (first_startA z12_tail_lo z12_tail_hi z12_bpcs_cs)) ->
  (forall image : NativeRunImage, entry_onA xsBT [] btl (later_startA z12_tail_lo z12_tail_hi z12_bpcs_cs)) ->
  sideA z12_Mg_entry bf [] -> sideA z12_Mg_entry bl [] -> sideA z12_Mg_entry btf [] -> sideA z12_Mg_entry btl [] ->
  (* open-class tail *)
  HT = [(T0, j0, h0); (T1, j1, h1); (T2, j2, h2)] ->
  (KLR <= j0)%nat /\ (KLR <= j1)%nat /\ (KLR <= j2)%nat ->
  (forall image : NativeRunImage, entry_onA xsTE HT tf (first_startA z12_tail_lo z12_tail_hi z12_pos_cs)) ->
  (forall image : NativeRunImage, entry_onA xsTE HT tl (later_startA z12_tail_lo z12_tail_hi z12_pos_cs)) ->
  (forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t0 T0 j0 h0) ->
  (forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t1 T1 j1 h1) ->
  (forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t2 T2 j2 h2) ->
  sideA z12_Mg_entry tf [] -> sideA z12_Mg_entry tl [] ->
  sideA z12_Mg_held t0 h0 -> sideA z12_Mg_held t1 h1 -> sideA z12_Mg_held t2 h2 ->
  (* zeroed: four branches, three heads each *)
  (forall i, (i < 4)%nat -> forall image : NativeRunImage, entry_onA xsZE (HZ i) (zf i) (first_startA z12_zw_lo z12_zw_hi (z12_zero_conds i))) ->
  (forall i, (i < 4)%nat -> forall image : NativeRunImage, entry_onA xsZE (HZ i) (zl i) (later_startA z12_zw_lo z12_zw_hi (z12_zero_conds i))) ->
  (forall i j P k g, (i < 4)%nat -> nth_error (HZ i) j = Some (P, k, g) -> forall image : NativeRunImage, z12_walk_on xsZB z12_Mg_held [] (zb i j) P k g) ->
  (forall i, (i < 4)%nat -> sideA z12_Mg_entry (zf i) []) ->
  (forall i, (i < 4)%nat -> sideA z12_Mg_entry (zl i) []) ->
  (forall i j P k g, (i < 4)%nat -> nth_error (HZ i) j = Some (P, k, g) -> sideA z12_Mg_held (zb i j) g) ->
  (forall i j P k g, (i < 4)%nat -> nth_error (HZ i) j = Some (P, k, g) -> (KLR <= k)%nat) ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros xsE xsH HS cf cl P0 P1 P2 k0 k1 k2 g0 g1 g2 n0 n1 n2 ysE ysB sf sl sb Q kq gq HQ xs0 ef el
  xsD xsDT df dl dtf dtl xsB xsBT bf bl btf btl xsTE xsTH HT tf tl T0 T1 T2 j0 j1 j2 h0 h1 h2 t0 t1 t2
  xsZE xsZB HZ zf zl zb
  HE HK VF VL V0 V1 V2 SF SL S0 S1 S2 HQE HQK WF WL WB TF TL TB EF EL ZF ZL
  DF DL DTF DTL SDF SDL SDTF SDTL BF BL BTF BTL SBF SBL SBTF SBTL
  HTE HTK OF OL O0 O1 O2 SOF SOL SO0 SO1 SO2
  VZF VZL VZB SZF SZL SZB KZ.
exact (zero12v_top_full xsE xsH HS cf cl P0 P1 P2 k0 k1 k2 g0 g1 g2 n0 n1 n2 ysE ysB sf sl sb Q kq gq HQ xs0 ef el
  xsD xsDT df dl dtf dtl xsB xsBT bf bl btf btl xsTE xsTH HT tf tl T0 T1 T2 j0 j1 j2 h0 h1 h2 t0 t1 t2
  HE HK VF VL V0 V1 V2 SF SL S0 S1 S2 HQE HQK WF WL WB TF TL TB EF EL ZF ZL
  DF DL DTF DTL SDF SDL SDTF SDTL BF BL BTF BTL SBF SBL SBTF SBTL
  HTE HTK OF OL O0 O1 O2 SOF SOL SO0 SO1 SO2
  (zero12v_P_zeroed_of_verdicts xsZE xsZB HZ zf zl zb VZF VZL VZB SZF SZL SZB KZ)).
Qed.

Print Assumptions z12_zeroed_index.
Print Assumptions zero12v_P_zeroed_of_verdicts.
Print Assumptions zero12v_top_all.

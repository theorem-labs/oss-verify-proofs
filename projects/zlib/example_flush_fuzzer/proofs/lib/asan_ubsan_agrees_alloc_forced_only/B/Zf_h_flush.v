(* SPDX-License-Identifier: MIT *)
(* reloc_lits: moved to the unpatched link (hb-fA2fB) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiC ZInstC ZApiF ZHarnessF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zf_iface Zf_needs Zf_h_flushw.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZInstF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZIface ZApiInst ZApiInstC HarnessSmall HarnessCompress ZDeflBridgeF ZDeflateRc Deflate ZApiOk BoundArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section TF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (PMc : Model -> Prop) (gp s11 : word).
Variables (usp spa lo Fr C P sp00 : Z).
Variables (c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word).

Hypothesis G_low : sp00 - STACK_WIN <= lo.
Hypothesis G_room : lo + ZHF_TEST_STACK <= usp.
Hypothesis G_top : usp + 16 <= USTACK_TOP.
Hypothesis G_sp0 : usp <= sp00.
Hypothesis G_sp0w : 0x7fff80000000 <= sp00 <= USTACK_TOP.
Hypothesis G_spa : usp + -144 <= spa <= usp + -128.
Hypothesis G_spa32 : spa mod 32 = 0.
Hypothesis G_F64 : Fr mod 64 = 0.
Hypothesis G_Fseg : SEGTOP_A <= Fr.
Hypothesis G_Fhi : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis G_Flo : Fr + 256 <= lo.
Hypothesis G_C0 : 0 <= C < 2^64.
Hypothesis G_P : P = usp + 8.
Hypothesis MST : mat_stable PMc.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHF_TEST_STACK, ZA_STACK in *; lia.

Lemma W_F0 : 0x61c000 <= Fr. Proof. unfold SEGTOP_A in *. lia. Qed.
Lemma W_FH : Fr + 256 < 2^47. Proof. ul. Qed.
Lemma W_SPA : 0x7fff7f800000 <= spa < 2^63. Proof. ul. Qed.
Lemma W_USP : 0 <= usp < 2^63. Proof. ul. Qed.
Lemma W_SEPS : Fr + 256 <= spa. Proof. ul. Qed.
Lemma W_CL0 : 0 < P. Proof. ul. Qed.
Lemma W_CLH : P + 8 <= 2^47. Proof. ul. Qed.

Lemma SEPH : Fr + 256 <= shad Fr \/ shad Fr + 32 <= Fr.
Proof. unfold shad, SHB, SEGTOP_A in *. Z.div_mod_to_equations. lia. Qed.
Lemma SHLO : shad Fr + 32 <= lo.
Proof. unfold shad, SHB, SEGTOP_A, STACK_WIN in *. Z.div_mod_to_equations. lia. Qed.

(* the machine state from memset's return on (the walks' TFST with tp = TP_A, comprLen at P) *)
Definition TFS (pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR x1 (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
          (wz Fr) (wz P) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) s9v s10v s11v t3 t4 t5 t6) F pc fc None m (seg_rom bsegs).

(* the frame cells the exit needs *)
Definition TFI (m : mem) : Prop :=
  (exists cs, rw_cells bsegs m spa cs /\ Z.of_nat (cells_size cs) = usp + -104 - spa)
  /\ rw_cells bsegs m (usp + -104) (tf_saved s11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)
  /\ (exists h0 h1 h2, rw_cells bsegs m Fr [C8 h0; C8 h1; C8 h2])
  /\ rw_cells bsegs m (shad Fr) tf_sh0 /\ (exists js2, rw_cells bsegs m (shad Fr + 24) [CB 8 js2]).

(* what the exit keeps: client memory of the caller (live chunks, statics, the stack from usp up) *)
Definition SURV (live : list (Z * Z)) (x : Z) : Prop :=
  aclient live [] usp x /\ ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32).

Lemma tf_tail_cps : forall (Σ : rts RT) (m : mem) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc,
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa ->
  rt_frames RT Σ = [(Fr, 2%nat)] -> rt_sp0 RT Σ = sp00 -> TFI m ->
  cps bsegs (ASTA RT Σ PMc (eq (TFS (wz TF_EXIT) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 s11 (wz 0) m' ms
          /\ rt_after_f RT Σ' usp lo m m' /\ agree_on (SURV (rt_live RT Σ)) m m') c
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = sp00 /\ rt_credit RT Σ' = rt_credit RT Σ).
Proof.
  intros Σ m x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc ART1 MI ST FRS SP0 INV T c Hc Hk.
  destruct INV as ((cs0 & LOW0 & LSZ0) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2)).
  assert (HDR0 : rw_cells bsegs m Fr [C8 h0]) by (apply (rw_cells_app m Fr [C8 h0] [C8 h1; C8 h2]) in HDR; exact (proj1 HDR)).
  pose proof (tf_wX1 usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH tf_sh0 js2 h0
                x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m eq_refl SH SH2 HDR0 MI) as W.
  to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a0v & -> & MU1 & WM1 & MI1) & Hc1'). clear Hc1.
  assert (AG1 : agree_on (SURV (rt_live RT Σ)) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros y (_ & N1 & N2). cbn [outside]. split; [exact N2| split; [lia| exact I]]. }
  assert (ART2 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 spa ART1); [rewrite SP0; ul| | exact WM1]. intros a Ha. apply MU1. cbn [outside].
    split; [| split; [| exact I]]; intros Hin; apply Ha; rewrite FRS.
    - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). exact Hin.
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia]. }
  destruct (af_frame_release RT AF Σ m1 Fr 2%nat [] ART2 FRS) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 2) with 256 in FLP. replace (Fr + 256 - 8) with (Fr + 248) in FLP by lia. rewrite FRS in FLN. rewrite SP0 in FLB.
  pose proof (tf_wX2 usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH fl (Z_to_bv 8 1)
                x1 t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m1 ltac:(ul) FLP FLC MI1) as W2.
  to_cps RT AF W2 cf1 Hc1' Σ MST. intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (m2 & -> & MU2 & WM2 & MI2 & FLC2) & Hc2'). clear Hc2.
  destruct (REL m2 MU2 WM2 FLC2) as (ART3 & FRS3 & LV3 & SP3 & CR3 & AL3 & ARTM3).
  assert (AG2 : agree_on (SURV (rt_live RT Σ)) m1 m2).
  { apply (agree_of_munch _ _ _ _ MU2). intros y (Hy & _ & _). cbn [outside]. split; [| exact I].
    intros Hf. apply FLN. assert (y = fl) by lia. subst y.
    destruct Hy as [H|[H|[H|[H|H]]]].
    - exfalso. clear - H FLB G_low G_room. ul.
    - right; left. exact H.
    - right; right; left. exact H.
    - destruct H as (f & k & [] & _).
    - destruct H as (f & k & [] & _). }
  assert (AGS : agree_on (SURV (rt_live RT Σ)) m m2) by (exact (agree_trans _ m m1 m2 AG1 AG2)).
  assert (AGF : agree_on (fun y => lo <= y < usp) m m2).
  { apply (agree_trans _ m m1 m2).
    - apply (agree_of_munch _ _ _ _ MU1). intros y Hy. cbn [outside].
      pose proof SEPH. pose proof SHLO. split; [lia| split; [lia| exact I]].
    - apply (agree_of_munch _ _ _ _ MU2). intros y Hy. cbn [outside]. split; [| exact I]. clear - Hy FLB G_low G_room G_spa. ul. }
  assert (SAV2 : rw_cells bsegs m2 (usp + -104) (tf_saved s11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ SAV). eapply agree_sub; [exact AGF|]. intros y Hy. cbv beta. unfold tf_saved in Hy.
    cbn [cells_size csize Nat.add] in Hy. ul. }
  pose proof (tf_wX3 usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH
                x1 t0 t1 t2 (wz fl) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 s11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra F fc m2 SAV2 MI2) as W3.
  to_cps RT AF W3 cf2 Hc2' Σ MST. intros cf3 Hc3. apply Hk.
  exists Σ2. split; [| split; [exact LV3| split; [exact FRS3| split; [rewrite SP3; exact SP0| exact CR3]]]].
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ Σ2 _ _ cf3 Hc3 AL3 ARTM3)|]. intros ms RS. exists m2. split; [exact RS|].
  split; [split; [exact ART3| split; [exact MI2|]]| exact AGS].
  assert (ST2 : stk bsegs m2 lo spa) by (apply (stk_agree_nw bsegs m m2 _ _ ST); eapply agree_sub; [exact AGF|]; intros y Hy; cbv beta; ul).
  assert (LOW2 : rw_cells bsegs m2 spa cs0) by (apply (rw_cells_agree_nw bsegs m m2 _ _ LOW0); eapply agree_sub; [exact AGF|]; intros y Hy; cbv beta; ul).
  pose proof (stk_release bsegs m2 lo spa _ ST2 LOW2 ltac:(ul)) as ST3. rewrite LSZ0 in ST3. replace (spa + (usp + -104 - spa)) with (usp + -104) in ST3 by lia.
  pose proof (stk_release bsegs m2 lo (usp + -104) _ ST3 SAV2 ltac:(ul)) as ST4. unfold tf_saved in ST4. cbn [cells_size csize Nat.add] in ST4.
  replace (usp + -104 + Z.of_nat 104) with usp in ST4 by lia. exact ST4.
Qed.

(** ** the end of every path: the exit's tail, then the caller's view of memory *)
Variables (m0 : mem) (live0 : list (Z * Z)) (cl cr0 : Z).
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis G_C : In (C, cl) live0.
Hypothesis G_liveF : forall p n, In (p, n) live0 -> (Fr + 256 <= p \/ p + n <= Fr) /\ (p + n <= shad Fr \/ shad Fr + 32 <= p).

Definition CPX (x : Z) : Prop := aclient live0 [] usp x /\ ~ (C <= x < C + cl) /\ ~ (P <= x < P + 8) /\ outside IO_FP x.

Definition QF (buf : list Z) (clen : Z) : config -> Prop := fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)),
  ASTA RT Σ' PMc (fun ms => exists m', ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 s11 (wz 0) m' ms
      /\ rt_after_f RT Σ' usp lo m0 m'
      /\ rt_pres_fp live0 [] usp ([(C, C + cl); (P, P + 8)] ++ IO_FP) m0 m'
      /\ bytes_at bsegs m' C (to_bytes buf) /\ rw_cells bsegs m' P [C8 (wz clen)]
      /\ ERR_rep m' /\ (forall so, OUT_rep so m0 -> OUT_rep so m')) c
  /\ rt_live RT Σ' = leaked ++ live0 /\ Z.of_nat (length leaked) <= 5 /\ (forall p n, In (p, n) leaked -> 0 < n)
  /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = sp00 /\ cr0 <= rt_credit RT Σ'.

Definition INVX (Σ : rts RT) (m : mem) (buf : list Z) (clen : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo spa /\ rt_frames RT Σ = [(Fr, 2%nat)] /\ rt_sp0 RT Σ = sp00 /\ TFI m
  /\ agree_on CPX m0 m /\ bytes_at bsegs m C (to_bytes buf) /\ Prelim.zlength buf = cl /\ rw_cells bsegs m P [C8 (wz clen)]
  /\ ERR_rep m /\ (forall so, OUT_rep so m0 -> OUT_rep so m)
  /\ (exists leaked, rt_live RT Σ = leaked ++ live0 /\ Z.of_nat (length leaked) <= 5 /\ (forall p n, In (p, n) leaked -> 0 < n))
  /\ cr0 <= rt_credit RT Σ.

Lemma surv_of_client : forall x, aclient live0 [] usp x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32).
Proof.
  intros x [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]].
  - pose proof SHLO. split; ul.
  - pose proof (client_static_range x H). unfold shad, SHB, SEGTOP_A in *. split; lia.
  - destruct (G_liveF p k Hin) as (A1 & A2). split; lia.
Qed.

Lemma tf_end_cps : forall (Σ : rts RT) (m : mem) (buf : list Z) (clen : Z) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc,
  INVX Σ m buf clen ->
  cps bsegs (ASTA RT Σ PMc (eq (TFS (wz TF_EXIT) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m))) (QF buf clen).
Proof.
  intros Σ m buf clen x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc INV.
  destruct INV as (ART1 & MI & ST & FRS & SP0 & TF & CPm & CBY & CLEN & PC & ERR & OUT & (leaked & LV & LN & LP) & CR).
  eapply cps_conseq; [apply (tf_tail_cps Σ m x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc ART1 MI ST FRS SP0 TF)| auto|].
  intros c (Σ' & Hc & LV' & FRS' & SP' & CR'). exists Σ', leaked.
  split; [| rewrite LV', LV; split; [reflexivity| split; [exact LN| split; [exact LP| split; [exact FRS'| split; [exact SP'| rewrite CR'; exact CR]]]]]].
  eapply ASTA_conseq; [exact Hc|]. intros ms (m' & RS & AFT & AGS). exists m'.
  assert (SV : forall x, aclient live0 [] usp x -> SURV (rt_live RT Σ) x).
  { intros x Hx. split; [apply (aclient_mono _ _ _ _ _ _ _ Hx); [rewrite LV; intros e He; apply in_or_app; right; exact He| auto| lia]|].
    exact (surv_of_client x Hx). }
  assert (CLC : forall x, C <= x < C + cl -> aclient live0 [] usp x).
  { intros x Hx. right; right; left. exists C, cl. split; [exact G_C| lia]. }
  split; [exact RS|]. split; [exact AFT|]. split.
  { intros a Ha Ho. cbn [app outside] in Ho. destruct Ho as (O1 & O2 & O3). rewrite (AGS a (SV _ Ha)).
    exact (CPm a (conj Ha (conj O1 (conj O2 O3)))). }
  split.
  { apply (D_kit.bytes_at_agree bsegs m m' _ _ CBY). intros a Ha. apply AGS. apply SV. apply CLC.
    unfold to_bytes in Ha. rewrite length_map in Ha. unfold Prelim.zlength in CLEN. lia. }
  split.
  { apply (rw_cells_agree_nw bsegs m m' _ _ PC). intros a Ha. apply AGS. apply SV. cbn [cells_size csize Nat.add] in Ha. left. ul. }
  split.
  { apply (ERR_loc m m' ERR). intros a Ha. apply AGS. apply SV. right; left. exact (proj1 (IO_img _ Ha)). }
  intros so HO. apply (OUT_loc so m m' (OUT so HO)). intros a Ha. apply AGS. apply SV. right; left. exact (proj1 (IO_img _ Ha)).
Qed.

(** ** keeping the invariant across a runtime / zlib call made at sp = spa *)
Definition TFIF (x : Z) : Prop := spa <= x < usp \/ Fr <= x < Fr + 24 \/ shad Fr <= x < shad Fr + 32.

Lemma TFI_agree : forall m m', TFI m -> agree_on TFIF m m' -> TFI m'.
Proof.
  intros m m' ((cs0 & LOW0 & LSZ0) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2)) AG.
  split. { exists cs0. split; [| exact LSZ0]. apply (rw_cells_agree_nw bsegs m m' _ _ LOW0). eapply agree_sub; [exact AG|]. intros x Hx. left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SAV). eapply agree_sub; [exact AG|]. intros x Hx. unfold tf_saved in Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }
  split. { exists h0, h1, h2. apply (rw_cells_agree_nw bsegs m m' _ _ HDR). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SH). eapply agree_sub; [exact AG|]. intros x Hx. unfold tf_sh0 in Hx. cbn [cells_size csize Nat.add] in Hx. right; right. lia. }
  exists js2. apply (rw_cells_agree_nw bsegs m m' _ _ SH2). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; right. lia.
Qed.

Lemma static_not_high : forall x, client_static x -> x < SEGTOP_A.
Proof. intros x H. pose proof (client_static_range x H). lia. Qed.

Lemma io_outside : forall x, (SEGTOP_A <= x \/ x < 0x10000) -> outside IO_FP x.
Proof.
  intros x Hx. assert (N : ~ in_ranges IO_FP x).
  { intros Hin. pose proof (client_static_range x (proj1 (IO_img x Hin))). lia. }
  clear - N. induction IO_FP as [|[a b] W IH]; cbn [outside]; [exact I|]. split.
  - intros Hab. apply N. exists a, b. split; [left; reflexivity| exact Hab].
  - apply IH. intros (a' & b' & Hin & Hab). apply N. exists a', b'. split; [right; exact Hin| exact Hab].
Qed.

Lemma tfif_client : forall live x, TFIF x -> aclient live [(Fr, 2%nat)] spa x /\ outside IO_FP x.
Proof.
  intros live x Hx. split.
  - destruct Hx as [H|[H|H]].
    + left. ul.
    + right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
    + right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. exact H.
  - apply io_outside. destruct Hx as [H|[H|H]]; [left; ul| left; lia|]. left. unfold shad, SHB, SEGTOP_A in *. lia.
Qed.

(** ** an error path: fprintf (stderr, "%s error: %d\n", what, rc), then the exit *)
Hypothesis NEEDS_FP : fprintf_zhf_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis IOSSP : forall Σ m, ART RT Σ m -> agree_on CPX m0 m -> io_ssp m.

Lemma tf_err_end : forall (Σ : rts RT) (m : mem) (buf : list Z) (wa : Z) (what : list Z) (rc : Z)
    (t0 t1 t2 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc F0 fs0,
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  In (wa, what) zhf_whats -> - 2^31 <= rc < 2^31 ->
  INVX Σ m buf cl ->
  cpsE bsegs (ASTA RT Σ PMc (eq (TFS (wz e_fprintf) (wz TF_EXIT) t0 t1 t2 (wz STDERR_FILE) (wz ZHF_FMT_ERR) (wz wa) (wint rc) a4 a5 a6 a7
                                  s9v s10v s11v t3 t4 t5 t6 F fc m)))
    (evw 2 (msg_err what rc)) (QF buf cl).
Proof.
  intros Σ m buf wa what rc t0 t1 t2 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc F0 fs0 EPM FD2 WIN RCR INV T c Hc Hk.
  pose proof INV as (ART1 & MI & ST & FRS & SP0 & TF & CPm & CBY & CLEN & PC & ERR & OUT & (leaked & LV & LN & LP) & CR).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  rewrite EPM in Hc.
  apply (NEEDS_FP Σ F0 fs0 (wz TF_EXIT) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz STDERR_FILE) (wz ZHF_FMT_ERR) (wz wa) (wint rc) a4 a5 a6 a7
           (wz Fr) (wz P) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) s9v s10v s11v t3 t4 t5 t6 F fc m wa what rc lo
           eq_refl eq_refl eq_refl eq_refl WIN RCR FD2 ERR (IOSSP Σ m ART1 CPm) ART1 MI) with (T := T) (c := c).
  - unfold call_ok. rewrite EUS. split; [exact ST|]. split; [rewrite SP0; exact G_low|]. split; [ul|]. split; [ul|]. clear - G_spa32. Z.div_mod_to_equations. lia.
  - unfold TFS, entry_st in *. exact Hc.
  - intros c' Hc'.
    destruct (ASTA_unpack RT Σ _ _ c' Hc') as (ms & (v & m' & RS & (ART2 & MI2 & WM2 & ST2) & PRES & ERR2 & OUT2) & Hc2). clear Hc'.
    destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EUS in ST2, PRES. rewrite FRS in PRES.
    rewrite <- EPM in Hc2.
    replace (ret_pc (wz TF_EXIT)) with (wz TF_EXIT) in Hc2 by (symmetry; apply ret_pc_even; [unfold TF_EXIT; lia | reflexivity]).
    assert (AGT : agree_on TFIF m m') by (apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES); intros y Hy; exact (tfif_client _ y Hy)).
    assert (AGC : agree_on CPX m m').
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y (Hy & _ & _ & Ho). split; [| exact Ho].
      apply (aclient_mono _ _ _ _ _ _ _ Hy); [rewrite LV; intros e He; apply in_or_app; right; exact He| intros e []| ul]. }
    assert (LCC : forall y, C <= y < C + cl -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa y /\ outside IO_FP y).
    { intros y Hy. pose proof (af_live_range RT AF Σ m C cl ART1 ltac:(rewrite LV; apply in_or_app; right; exact G_C)) as (_ & _ & R2).
      split; [right; right; left; exists C, cl; split; [rewrite LV; apply in_or_app; right; exact G_C| exact Hy]|].
      apply io_outside. lia. }
    eapply (cps_realizes bsegs _ _ T _ (tf_end_cps Σ m' buf cl (wz TF_EXIT) t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7' s9v s10v s11v t3' t4' t5' t6' F' fc' _)).
    + unfold TFS. exact Hc2.
    + exact Hk.
    Unshelve.
    split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact FRS|]. split; [exact SP0|].
    split; [exact (TFI_agree m m' TF AGT)|].
    split; [exact (agree_trans _ m0 m m' CPm AGC)|].
    split.
    { apply (D_kit.bytes_at_agree bsegs m m' _ _ CBY). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. apply LCC.
      unfold to_bytes in Hy. rewrite length_map in Hy. unfold Prelim.zlength in CLEN. lia. }
    split; [exact CLEN|].
    split.
    { apply (rw_cells_agree_nw bsegs m m' _ _ PC). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy.
      cbn [cells_size csize Nat.add] in Hy. split; [left; ul| apply io_outside; left; ul]. }
    split; [exact ERR2|]. split; [intros so HO; exact (OUT2 so (OUT so HO))|].
    split; [exists leaked; split; [exact LV| split; assumption]| exact CR].
Qed.

Hypothesis HSO : zhf_stderr_ok RT.
Hypothesis HSA : forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc bsegs m STDERR_VAR 8.

Lemma HSTD : forall (Σ : rts RT) m, ART RT Σ m ->
  ro_cells bsegs m TF_STDERR [C8 (wz STDERR_FILE)] /\ ro_cells bsegs m (shad TF_STDERR) [C1 (Z_to_bv 8 0)]
  /\ ro_cells bsegs m TF_GOT_STDERR [C8 (wz TF_STDERR)].
Proof.
  intros Σ m HA. destruct (HSO Σ m HA) as (G & V). pose proof (HSA Σ m HA) as ACC.
  assert (A8 : STDERR_VAR mod 8 = 0) by (unfold STDERR_VAR; reflexivity).
  pose proof (acc_granule0 m STDERR_VAR A8 ACC) as PSH.
  assert (SH : ro_cells bsegs m (shad STDERR_VAR) [C1 z8]).
  { split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact PSH]. pose proof (proj1 PSH). lia. }
  unfold TF_STDERR, TF_GOT_STDERR. unfold GOT_STDERR, STDERR_VAR in *.
  split; [exact V|]. split; [exact SH| exact G].
Qed.

Ltac err_site W Σ m c Hc :=
  to_cps RT AF W c Hc Σ MST; intros cf1 Hc1;
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & -> & Hc1'); clear Hc1.

Lemma tf_rd1_end : forall (Σ : rts RT) (m : mem) (buf : list Z) (rc : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc F0 fs0,
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  - 2^31 <= rc < 2^31 -> rc <> 0 -> INVX Σ m buf cl ->
  cpsE bsegs (ASTA RT Σ PMc (eq (TFS (ret_pc (wz TF_RA_D1)) (wz TF_RA_D1) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)))
    (evw 2 (msg_err NF_deflate1 rc)) (QF buf cl).
Proof.
  intros Σ m buf rc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc F0 fs0 EPM FD2 RCR NZ INV T c Hc Hk.
  pose proof INV as (ART1 & MI & _). destruct (HSTD Σ m ART1) as (SFC & SFS & GOT).
  pose proof (tf_wRD1 usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH rc (wz STDERR_FILE)
                t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m RCR NZ SFC SFS GOT MI) as W.
  err_site W Σ m c Hc.
  exact (tf_err_end Σ m buf TF_MSG_D1 NF_deflate1 rc t0 t1 t2 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc F0 fs0 EPM FD2
           ltac:(unfold zhf_whats, TF_MSG_D1; cbn; tauto) RCR INV T cf1 Hc1' Hk).
Qed.

Lemma tf_rd2_end : forall (Σ : rts RT) (m : mem) (buf : list Z) (rc : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc F0 fs0,
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  - 2^31 <= rc < 2^31 -> rc <> 0 -> rc <> 1 -> INVX Σ m buf cl ->
  cpsE bsegs (ASTA RT Σ PMc (eq (TFS (ret_pc (wz TF_RA_D2)) (wz TF_RA_D2) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)))
    (evw 2 (msg_err NF_deflate2 rc)) (QF buf cl).
Proof.
  intros Σ m buf rc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc F0 fs0 EPM FD2 RCR NZ NZ1 INV T c Hc Hk.
  pose proof INV as (ART1 & MI & _). destruct (HSTD Σ m ART1) as (SFC & SFS & GOT).
  pose proof (tf_wRD2 usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH rc (wz STDERR_FILE)
                t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m RCR NZ NZ1 SFC SFS GOT MI) as W.
  err_site W Σ m c Hc.
  exact (tf_err_end Σ m buf TF_MSG_D2 NF_deflate2 rc t0 t1 t2 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc F0 fs0 EPM FD2
           ltac:(unfold zhf_whats, TF_MSG_D2; cbn; tauto) RCR INV T cf1 Hc1' Hk).
Qed.

Lemma tf_rde_end : forall (Σ : rts RT) (m : mem) (buf : list Z) (rc : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc F0 fs0,
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  - 2^31 <= rc < 2^31 -> rc <> 0 -> INVX Σ m buf cl ->
  cpsE bsegs (ASTA RT Σ PMc (eq (TFS (ret_pc (wz TF_RA_DE)) (wz TF_RA_DE) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)))
    (evw 2 (msg_err NF_deflateEnd rc)) (QF buf cl).
Proof.
  intros Σ m buf rc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc F0 fs0 EPM FD2 RCR NZ INV T c Hc Hk.
  pose proof INV as (ART1 & MI & _). destruct (HSTD Σ m ART1) as (SFC & SFS & GOT).
  pose proof (tf_wRDE usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH rc (wz STDERR_FILE)
                t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m RCR NZ SFC SFS GOT MI) as W.
  err_site W Σ m c Hc.
  exact (tf_err_end Σ m buf TF_MSG_DE NF_deflateEnd rc t0 t1 t2 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc F0 fs0 EPM FD2
           ltac:(unfold zhf_whats, TF_MSG_DE; cbn; tauto) RCR INV T cf1 Hc1' Hk).
Qed.

(** ** the success exit: deflateEnd's Z_OK, *comprLen := total_out, then the exit *)
Hypothesis G_usp16 : usp mod 16 = 0.

Lemma P_shadow : forall (Σ : rts RT) m, ART RT Σ m -> rt_sp0 RT Σ = sp00 -> ro_cells bsegs m (shad P) [C1 z8].
Proof.
  intros Σ m HA SP.
  assert (PL8 : P mod 8 = 0) by (rewrite G_P; clear - G_usp16; Z.div_mod_to_equations; lia).
  assert (ACC : acc bsegs m P 8) by (apply (af_acc_stack RT AF Σ m P 8 HA); try rewrite SP; ul).
  pose proof (acc_granule0 m P PL8 ACC) as PSH. split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact PSH].
  pose proof (proj1 PSH). lia.
Qed.

Lemma tf_g_end : forall (Σ : rts RT) (m : mem) (buf : list Z) (to : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 : word) F fc,
  0 <= to < 2^64 -> INVX Σ m buf cl -> rw_cells bsegs m (Fr + 72) [C8 (wz to)] ->
  cps bsegs (ASTA RT Σ PMc (eq (TFS (ret_pc (wz TF_RA_DE)) (wz TF_RA_DE) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s9v (wz (shad P)) s11v t3 t4 t5 t6 F fc m)))
    (QF buf to).
Proof.
  intros Σ m buf to t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 F fc TO INV TOC T c Hc Hk.
  pose proof INV as (ART1 & MI & ST & FRS & SP0 & TF & CPm & CBY & CLEN & PC & ERR & OUT & (leaked & LV & LN & LP) & CR).
  pose proof (P_shadow Σ m ART1 SP0) as PLS.
  pose proof (tf_wG usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH to (wz cl)
                t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 F fc m TO ltac:(right; ul) TOC PLS PC MI) as W.
  to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a0v & -> & MU1 & WM1 & MI1 & PC1) & Hc1'). clear Hc1.
  assert (AG1 : agree_on (fun y => ~ (P <= y < P + 8)) m m1) by (apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [exact Hy| exact I]).
  assert (ART2 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 spa ART1); [rewrite SP0; ul| | exact WM1]. intros a Ha. apply AG1. intros Hin. apply Ha. left. ul. }
  eapply (cps_realizes bsegs _ _ T _ (tf_end_cps Σ m1 buf to (wz TF_RA_DE) t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s9v (wz (shad P)) s11v t3 t4 t5 t6 F fc _)).
  + unfold TFS. exact Hc1'.
  + exact Hk.
  Unshelve.
  split; [exact ART2|]. split; [exact MI1|].
  split; [apply (stk_agree_nw bsegs m m1 _ _ ST); eapply agree_sub; [exact AG1|]; intros y Hy; cbv beta; ul|].
  split; [exact FRS|]. split; [exact SP0|].
  split; [apply (TFI_agree m m1 TF); eapply agree_sub; [exact AG1|]; intros y Hy; cbv beta; unfold TFIF in Hy; pose proof SEPH; pose proof SHLO; ul|].
  split; [apply (agree_trans _ m0 m m1 CPm); eapply agree_sub; [exact AG1|]; intros y (_ & _ & Hy & _); exact Hy|].
  split.
  { apply (D_kit.bytes_at_agree bsegs m m1 _ _ CBY). eapply agree_sub; [exact AG1|]. intros y Hy. cbv beta.
    unfold to_bytes in Hy. rewrite length_map in Hy. unfold Prelim.zlength in CLEN.
    pose proof (af_live_range RT AF Σ m C cl ART1 ltac:(rewrite LV; apply in_or_app; right; exact G_C)) as (_ & R1 & _). rewrite SP0 in R1. ul. }
  split; [exact CLEN|]. split; [exact PC1|].
  split.
  { apply (ERR_loc m m1 ERR). intros a Ha. apply AG1. pose proof (client_static_range _ (proj1 (IO_img _ Ha))). ul. }
  split.
  { intros so HO. apply (OUT_loc so m m1 (OUT so HO)). intros a Ha. apply AG1. pose proof (client_static_range _ (proj1 (IO_img _ Ha))). ul. }
  split; [exists leaked; split; [exact LV| split; assumption]| exact CR].
Qed.

(** ** the stream's environment for the zlib calls *)
Lemma TFI_acc : forall m, TFI m -> acc bsegs m (Fr + 32) ZS_SIZEOF.
Proof.
  intros m (_ & _ & _ & SH & _). unfold tf_sh0 in SH.
  change [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
          C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]
    with ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))] ++
          [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ++
          [C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]) in SH.
  apply rw_cells_app in SH as (_ & SH). apply rw_cells_app in SH as (SH & _). cbn [cells_size csize Nat.add] in SH.
  apply rw_cells_bytes in SH. cbn [cells_bytes cbytes app] in SH.
  change ZS_SIZEOF with (8 * Z.of_nat 14). apply acc_of_zero_bytes; [clear - G_F64; Z.div_mod_to_equations; lia| unfold SEGTOP_A in *; lia|].
  rewrite (shad_add Fr 32) by (clear - G_F64; Z.div_mod_to_equations; lia). exact SH.
Qed.

Lemma tf_za_env : forall (Σ : rts RT) m, ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa ->
  rt_frames RT Σ = [(Fr, 2%nat)] -> rt_sp0 RT Σ = sp00 -> za_env RT Σ m (wz spa) lo.
Proof.
  intros Σ m HA MI ST FRS SP. unfold za_env. rewrite (unsigned_lit spa) by ul. rewrite FRS, SP.
  split; [exact HA|]. split; [exact MI|]. split; [exact ST|]. split; [exact G_low|]. split; [ul|]. split; [ul|].
  split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|]. cbn [length]. unfold FRAMES_MAX, ZA_FRAMES. lia.
Qed.

Lemma tf_strm_ok : forall (Σ : rts RT) m, rt_frames RT Σ = [(Fr, 2%nat)] -> TFI m -> strm_ok RT Σ m (Fr + 32).
Proof.
  intros Σ m FRS TF. split; [clear - G_F64; Z.div_mod_to_equations; lia|].
  split; [exists Fr, 2%nat; rewrite FRS; split; [left; reflexivity| change (fs_size 2) with 256; unfold ZS_SIZEOF; lia]|].
  exact (TFI_acc m TF).
Qed.

(** ** deflateEnd (after deflate (Z_FINISH) returned Z_OK or Z_STREAM_END), both outcomes *)
Variable R : zrepsA.
Hypothesis HDEND : deflateEnd_cpsF RT R.
Hypothesis RE_rng : forall ds, - 2^31 <= d_end the_zapi ds < 2^31.
Hypothesis FDO : fdfs_only PMc.
Hypothesis G_cr0 : 0 <= cr0.

Definition INVD (Σ : rts RT) (m : mem) (buf : list Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo spa /\ rt_frames RT Σ = [(Fr, 2%nat)] /\ rt_sp0 RT Σ = sp00 /\ TFI m
  /\ agree_on CPX m0 m /\ bytes_at bsegs m C (to_bytes buf) /\ Prelim.zlength buf = cl /\ rw_cells bsegs m P [C8 (wz cl)]
  /\ ERR_rep m /\ (forall so, OUT_rep so m0 -> OUT_rep so m) /\ cr0 + ZA_END_COST <= rt_credit RT Σ.

Lemma tfif_not_strm : forall x, TFIF x -> ~ (Fr + 32 <= x < Fr + 32 + ZS_SIZEOF).
Proof. intros x [H|[H|H]]; unfold ZS_SIZEOF; [ul| lia| pose proof SEPH; lia]. Qed.

Lemma cpx_not_strm : forall x, CPX x -> ~ (Fr + 32 <= x < Fr + 32 + ZS_SIZEOF).
Proof. intros x (H & _). destruct (surv_of_client x H) as (N1 & _). unfold ZS_SIZEOF. lia. Qed.

Lemma tf_dend_cps : forall (Σ : rts RT) (m : mem) (buf : list Z) (ds : DS the_zapi) (As Aw Ap Ah Ab : Z) (ni ai ti no ao to : Z)
    (p1 p2 : list byte) (rc2 : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 : word) F fc F0 fs0,
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  rc2 = 0 \/ rc2 = 1 -> 0 <= to < 2^64 ->
  INVD Σ m buf -> rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ live0 ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> zr_dA R m (Fr + 32) (d_chunks As Aw Ap Ah Ab) ds ->
  cpsE bsegs (ASTA RT Σ PMc (eq (TFS (ret_pc (wz TF_RA_D2)) (wz TF_RA_D2) t0 t1 t2 (wint rc2) a1 a2 a3 a4 a5 a6 a7 s9v (wz (shad P)) s11v t3 t4 t5 t6 F fc m)))
    (evw 2 (if d_end the_zapi ds =? Z_OK then [] else msg_err NF_deflateEnd (d_end the_zapi ds)))
    (QF buf (if d_end the_zapi ds =? Z_OK then to else cl)).
Proof.
  intros Σ m buf ds As Aw Ap Ah Ab ni ai ti no ao to p1 p2 rc2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 F fc F0 fs0
    EPM FD2 RC2 TO INV LV PUB ZR T c Hc Hk.
  pose proof INV as (ART1 & MI & ST & FRS & SP0 & TF & CPm & CBY & CLEN & PC & ERR & OUT & CR).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  pose proof (tf_wF usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH rc2
                t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v (wz (shad P)) s11v t3 t4 t5 t6 F fc m RC2) as W.
  to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & -> & Hc1'). clear Hc1.
  apply (HDEND Σ PMc (wz TF_RA_DE) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 32)) (wz 2) a2 a3 a4 a5 a6 a7
           (wz Fr) (wz P) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) s9v (wz (shad P)) s11v t3 t4 t5 t6 F fc m
           (Fr + 32) As Aw Ap Ah Ab live0 ds ni ai ti no ao to p1 p2 lo FDO MST eq_refl eq_refl PUB ZR LV
           (tf_strm_ok Σ m FRS TF) (tf_za_env Σ m ART1 MI ST FRS SP0) ltac:(lia)) with (T := t_emit _ T) (c := cf1).
  - unfold TFS, entry_st in *. exact Hc1'.
  - intros cf2 (Σ1 & Hc2 & LV1 & FRS1 & SP1 & CR1).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS & (ART2 & MI2 & ST2) & PRES & (j1 & j2 & STC)) & Hc2'). clear Hc2.
    destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EUS in ST2, PRES. rewrite FRS in PRES, FRS1.
    assert (AGT : agree_on TFIF m m2).
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. destruct (tfif_client live0 y Hy) as (Hcl & _). split; [exact Hcl|].
      cbn [outside]. split; [exact (tfif_not_strm y Hy)| exact I]. }
    assert (AGC : agree_on CPX m m2).
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. split.
      - destruct Hy as (Hy & _). apply (aclient_mono _ _ _ _ _ _ _ Hy); [auto| intros e []| ul].
      - cbn [outside]. split; [exact (cpx_not_strm y Hy)| exact I]. }
    assert (INVX2 : forall clen, rw_cells bsegs m2 P [C8 (wz clen)] -> INVX Σ1 m2 buf clen).
    { intros clen PC2.
      split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact FRS1|]. split; [rewrite SP1; exact SP0|].
      split; [exact (TFI_agree m m2 TF AGT)|]. split; [exact (agree_trans _ m0 m m2 CPm AGC)|].
      split.
      { apply (D_kit.bytes_at_agree bsegs m m2 _ _ CBY). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy.
        unfold to_bytes in Hy. rewrite length_map in Hy. unfold Prelim.zlength in CLEN.
        destruct (G_liveF C cl G_C) as (A1 & _).
        split; [right; right; left; exists C, cl; split; [exact G_C| lia]|]. cbn [outside]. split; [unfold ZS_SIZEOF; lia| exact I]. }
      split; [exact CLEN|]. split; [exact PC2|].
      assert (AGIO : agree_on (in_ranges IO_FP) m m2).
      { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. pose proof (client_static_range _ (proj1 (IO_img _ Hy))).
        split; [right; left; exact (proj1 (IO_img _ Hy))|]. cbn [outside]. split; [unfold ZS_SIZEOF, SEGTOP_A in *; lia| exact I]. }
      split; [exact (ERR_loc m m2 ERR AGIO)|]. split; [intros so HO; exact (OUT_loc so m m2 (OUT so HO) AGIO)|].
      split; [exists []; split; [exact LV1| split; [cbn; lia| intros p n []]]| lia]. }
    assert (PC2 : rw_cells bsegs m2 P [C8 (wz cl)]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ PC). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy.
      cbn [cells_size csize Nat.add] in Hy. split; [left; ul|]. cbn [outside]. split; [unfold ZS_SIZEOF; ul| exact I]. }
    destruct (Z.eqb_spec (d_end the_zapi ds) Z_OK) as [E0|NE].
    + (* Z_OK: *comprLen := total_out *)
      rewrite E0 in Hc2'. change (wint Z_OK) with (wz 0) in Hc2'.
      replace (d_end the_zapi ds =? Z_OK) with true in * by (rewrite E0; reflexivity). cbn [evw map].
      apply rw_cells_app with (cs1 := [CB 40 j1]) in STC as (_ & STC). cbn [cells_size csize Nat.add] in STC.
      apply rw_cells_app with (cs1 := [C8 (wz to)]) in STC as (STC & _). replace (Fr + 32 + Z.of_nat 40) with (Fr + 72) in STC by lia.
      apply (cpsE_nil bsegs _ _ (tf_g_end Σ1 m2 buf to t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s9v s11v t3' t4' t5' t6' F' fc' TO (INVX2 cl PC2) STC) T cf2).
      * unfold TFS. exact Hc2'.
      * exact Hk.
    + (* not Z_OK: CHECK_ERR "deflateEnd" *)
      replace (d_end the_zapi ds =? Z_OK) with false in * by (symmetry; apply Z.eqb_neq; exact NE).
      exact (tf_rde_end Σ1 m2 buf (d_end the_zapi ds) t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s9v (wz (shad P)) s11v t3' t4' t5' t6' F' fc' F0 fs0
               EPM FD2 (RE_rng ds) NE (INVX2 cl PC2) T cf2 ltac:(unfold TFS; exact Hc2') Hk).
Qed.

(** ** the head: the stack malloc's return, memset, deflateInit_, to deflate (Z_FULL_FLUSH)'s entry *)
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HDINIT : deflateInit_cpsA RT R.
Hypothesis G_LIB : LIB_A m0.
Hypothesis G_Crange : C + cl <= 0x10000 \/ SEGTOP_A <= C.
Variables (D n : Z).

Lemma outside_of_not_in : forall W x, ~ in_ranges W x -> outside W x.
Proof.
  induction W as [|[a b] W IH]; intros x N; cbn [outside]; [exact I|]. split.
  - intros Hab. apply N. exists a, b. split; [left; reflexivity| exact Hab].
  - apply IH. intros (a' & b' & Hin & Hab). apply N. exists a', b'. split; [right; exact Hin| exact Hab].
Qed.

Lemma outside_not_in : forall W x, outside W x -> ~ in_ranges W x.
Proof.
  induction W as [|[p q] W IH]; intros x O (a & b & Hin & Hx); [destruct Hin|].
  cbn [outside] in O. destruct O as (O1 & O2). destruct Hin as [E|Hin]; [inversion E; subst; lia|].
  exact (IH x O2 (ex_intro _ a (ex_intro _ b (conj Hin Hx)))).
Qed.

Lemma lib_of_cpx : forall m, agree_on CPX m0 m -> LIB_A m.
Proof.
  intros m AG. apply (LIB_A_loc m0 m G_LIB). intros a Ha. apply AG.
  pose proof (LIB_img _ Ha) as (CS & _). pose proof (client_static_range _ CS).
  split; [right; left; exact CS|]. split; [unfold SEGTOP_A in *; lia|]. split; [ul|].
  apply outside_of_not_in. intros Hio. destruct (IO_img _ Hio) as (_ & _ & O).
  exact (outside_not_in _ _ O Ha).
Qed.

Definition INV1 (Σ : rts RT) (m : mem) (As Aw Ap Ah Ab : Z) (p1 p2 : list byte) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo spa /\ rt_frames RT Σ = [(Fr, 2%nat)] /\ rt_sp0 RT Σ = sp00 /\ TFI m
  /\ agree_on CPX m0 m /\ bytes_at bsegs m C (to_bytes (zrepeat 0 cl)) /\ rw_cells bsegs m P [C8 (wz cl)]
  /\ ERR_rep m /\ (forall so, OUT_rep so m0 -> OUT_rep so m)
  /\ rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ live0
  /\ rw_cells bsegs m (Fr + 32) (zs_pub D 3 0 C cl 0 p1 p2) /\ zr_dA R m (Fr + 32) (d_chunks As Aw Ap Ah Ab) (d_init za).

Lemma sh0_acc : forall m, rw_cells bsegs m (shad Fr) tf_sh0 -> acc bsegs m (Fr + 32) ZS_SIZEOF.
Proof.
  intros m SH. unfold tf_sh0 in SH.
  change [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
          C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]
    with ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))] ++
          [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ++
          [C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]) in SH.
  apply rw_cells_app in SH as (_ & SH). apply rw_cells_app in SH as (SH & _). cbn [cells_size csize Nat.add] in SH.
  apply rw_cells_bytes in SH. cbn [cells_bytes cbytes app] in SH.
  change ZS_SIZEOF with (8 * Z.of_nat 14). apply acc_of_zero_bytes; [clear - G_F64; Z.div_mod_to_equations; lia| unfold SEGTOP_A in *; lia|].
  rewrite (shad_add Fr 32) by (clear - G_F64; Z.div_mod_to_equations; lia). exact SH.
Qed.

Hypothesis G_Dch : in_chunk live0 D n.
Hypothesis G_CD : C + cl <= D \/ D + n <= C.
Hypothesis G_liveL : forall p k, In (p, k) live0 -> p + k <= lo.
Hypothesis G_cl : 0 <= cl < 2^31.

(* every address CPX keeps is outside the frame, its shadow and the stack below usp *)
Lemma cpx_far : forall x, CPX x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32) /\ ~ (lo <= x < usp).
Proof.
  intros x (H & _). destruct (surv_of_client x H) as (N1 & N2). split; [exact N1| split; [exact N2|]].
  destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]].
  - lia.
  - pose proof (client_static_range x H). ul.
  - pose proof (G_liveL p k Hin). lia.
Qed.

Lemma cpx_client : forall live frames sp x, (forall e, In e live0 -> In e live) -> sp <= usp -> CPX x -> aclient live frames sp x /\ outside IO_FP x.
Proof.
  intros live frames sp x HL HS Hx. split; [| exact (proj2 (proj2 (proj2 Hx)))].
  destruct Hx as (H & _). apply (aclient_mono _ _ _ _ _ _ _ H); [exact HL| intros e []| exact HS].
Qed.

Lemma tf_statics_client : forall x, TF_DATA <= x < TF_DATA + 8 -> client_static x /\ x < SEGTOP_A.
Proof.
  intros x Hx. unfold TF_DATA in Hx. split; [split|].
  - (* B twin: the range of CLIENT_STATIC that holds the address is found, not named *)
    unfold in_ranges, CLIENT_STATIC.
    first [ eexists _, _; split; [left; reflexivity| lia]
          | eexists _, _; split; [right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; right; right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; right; right; right; left; reflexivity| lia] ].
  - intros (a & b & Hin & Hab). unfold RT_STATIC in Hin. cbn in Hin.
    repeat (destruct Hin as [E|Hin]; [inversion E; subst; lia|]). destruct Hin.
  - unfold SEGTOP_A. lia.
Qed.

Lemma client_far : forall x, aclient live0 [] usp x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32) /\ ~ (lo <= x < usp).
Proof.
  intros x H. destruct (surv_of_client x H) as (N1 & N2). split; [exact N1| split; [exact N2|]].
  destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]].
  - lia.
  - pose proof (client_static_range x H). ul.
  - pose proof (G_liveL p k Hin). lia.
Qed.

(** ** the head: the stack malloc's return, memset, deflateInit_, to deflate (Z_FULL_FLUSH)'s entry *)
Lemma tf_head_cps : forall (Σ1 : rts RT) (m2 : mem) (cs0 : list cell) (jc : list byte) (csr : list cell)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 t3 t4 t5 t6 : word) F fc,
  ART RT Σ1 m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo spa ->
  rt_live RT Σ1 = live0 -> rt_frames RT Σ1 = [(Fr, 2%nat)] -> rt_sp0 RT Σ1 = sp00 ->
  cr0 + ZA_DINIT_COST <= rt_credit RT Σ1 -> Z.of_nat (length live0) + 5 <= LIVE_MAX ->
  wr_at bsegs m2 Fr 248 -> wr_at bsegs m2 (shad Fr) 32 ->
  rw_cells bsegs m2 spa cs0 -> Z.of_nat (cells_size cs0) = 16 -> rw_cells bsegs m2 (spa + 16) [CB 8 jc] ->
  rw_cells bsegs m2 (spa + 24) csr -> Z.of_nat (cells_size csr) = usp + -104 - (spa + 24) ->
  rw_cells bsegs m2 (usp + -104) (tf_saved s11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  zhf_statics m2 D n -> 0 <= n < 2^64 -> 0 <= D < 2^64 ->
  agree_on CPX m0 m2 -> bytes_at bsegs m2 C (to_bytes (zrepeat 0 cl)) -> rw_cells bsegs m2 P [C8 (wz cl)] ->
  ERR_rep m2 -> (forall so, OUT_rep so m0 -> OUT_rep so m2) ->
  cps bsegs (ASTA RT Σ1 PMc (eq (MS (mkR (wz TF_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
                                   s2 (wz P) (wz C) s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz TF_RA_SM)) fc None m2 (seg_rom bsegs))))
    (fun c => exists (Σ3 : rts RT) (m7 : mem) (As Aw Ap Ah Ab : Z) (p1 p2 : list byte)
                     (w0 w1 w2 x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 : word) (F7 : bvmap 5 word) (fc7 : bv 32),
       ASTA RT Σ3 PMc (eq (TFS (wz e_deflate) (wz TF_RA_D1) w0 w1 w2 (wz (Fr + 32)) (wz 3) x2 x3 x4 x5 x6 x7 (wz n) (wz (shad P)) (wz 3) w3 w4 w5 w6 F7 fc7 m7)) c
       /\ INV1 Σ3 m7 As Aw Ap Ah Ab p1 p2 /\ rt_credit RT Σ1 - ZA_DINIT_COST <= rt_credit RT Σ3).
Proof.
  intros Σ1 m2 cs0 jc csr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 t3 t4 t5 t6 F fc
    ART2 MI2 ST2 LV1 FRS1 SP1 CRED LIVB WF WS LOW0 LSZ0 SLC LOWR LSZR SAV (STD & STL) N0 D0 CP2 CZ2 PC2 ERR2 OUT2 T c Hc Hk.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  pose proof SEPH as SEPH'. pose proof SHLO as SHLO'.
  destruct (wr_at_rw_CB m2 Fr 24 (wr_at_sub m2 Fr 248 Fr 24 WF ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
  destruct (wr_at_rw_CB m2 (shad Fr) 24 (wr_at_sub m2 (shad Fr) 32 (shad Fr) 24 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js & SHA).
  destruct (wr_at_rw_CB m2 (shad Fr + 24) 8 (wr_at_sub m2 (shad Fr) 32 (shad Fr + 24) 8 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js2 & SHA2).
  change (Z.to_nat 24) with 24%nat in HDR, SHA. change (Z.to_nat 8) with 8%nat in SHA2.
  (* tf_wB: header, shadow, dataLen, the slot spa + 16 *)
  pose proof (tf_wB usp spa Fr C P n jh js jc gp (wz TP_A) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 F fc m2
                W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS N0 HDR SHA SLC STL MI2) as W.
  to_cps RT AF W c Hc Σ1 MST. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & a3' & a4' & h0 & h1 & h2 & -> & MU3 & WM3 & MI3 & HDR3 & SH3 & SLC3) & Hc3'). clear Hc3.
  assert (AG3 : agree_on (fun x => ~ (Fr <= x < Fr + 24) /\ ~ (shad Fr <= x < shad Fr + 24) /\ ~ (spa + 16 <= x < spa + 24)) m2 m3).
  { apply (agree_of_munch _ _ _ _ MU3). intros x (H1 & H2 & H3). cbn [outside]. split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact I]. }
  assert (ART3 : ART RT Σ1 m3).
  { apply (af_frame RT AF Σ1 m2 m3 spa ART2); [rewrite SP1; ul| | exact WM3]. intros a Ha. apply AG3. rewrite LV1, FRS1 in Ha.
    split; [| split]; intros Hin; apply Ha.
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
    - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. lia.
    - left. ul. }
  assert (AGF3 : forall (Q : Z -> Prop), (forall x, Q x -> (~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32) /\ ~ (lo <= x < usp)) \/ (lo <= x < spa + 16) \/ (spa + 24 <= x < usp)) -> agree_on Q m2 m3).
  { intros Q HQ. eapply agree_sub; [exact AG3|]. intros x Hx. destruct (HQ x Hx) as [(N1 & N2 & N3)|[Hs|Hs]].
    - split; [lia| split; [lia| ul]].
    - split; [ul| split; [ul| ul]].
    - split; [ul| split; [ul| ul]]. }
  assert (TF3 : TFI m3).
  { split.
    - exists (cs0 ++ [C8 (wz Fr)] ++ csr). split.
      + apply rw_cells_app. split; [apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOW0); apply AGF3; intros x Hx; right; left; ul|].
        rewrite LSZ0. apply rw_cells_app. split; [exact SLC3|]. cbn [cells_size csize Nat.add]. replace (spa + 16 + Z.of_nat 8) with (spa + 24) by lia.
        apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOWR). apply AGF3. intros x Hx. right; right. ul.
      + rewrite !cells_size_app, !Nat2Z.inj_add, LSZ0, LSZR. cbn [cells_size csize Nat.add]. lia.
    - split; [apply (rw_cells_agree_nw bsegs m2 m3 _ _ SAV); apply AGF3; intros x Hx; unfold tf_saved in Hx; cbn [cells_size csize Nat.add] in Hx; right; right; ul|].
      split; [exists h0, h1, h2; exact HDR3|]. split; [exact SH3|].
      exists js2. apply (rw_cells_agree_nw bsegs m2 m3 _ _ SHA2). eapply agree_sub; [exact AG3|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      split; [lia| split; [lia| ul]]. }
  (* memset (Fr + 96, 0, 24) *)
  assert (COK3 : call_ok RT Σ1 m3 (wz spa) lo).
  { unfold call_ok. rewrite EUS, SP1. split; [apply (stk_agree_nw bsegs m2 m3 _ _ ST2); apply AGF3; intros x Hx; right; left; ul|].
    split; [exact G_low|]. split; [ul|]. split; [ul|]. clear - G_spa32. Z.div_mod_to_equations. lia. }
  assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T cf3).
  { apply (MSET Σ1 PMc (wz TF_RA_MS) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) a3' a4' a5 a6 a7
             (wz Fr) (wz P) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) (wz n) s10 s11 t3 t4 t5 t6 F fc m3 (Fr + 96) 24 z8 lo FDO MST
             eq_refl eq_refl eq_refl); [ul| lia| | exact ART3| exact MI3| exact COK3].
    split; [intros _; split|split].
    - apply (acc_sub _ m3 (Fr + 32) ZS_SIZEOF); [exact (sh0_acc m3 SH3)| lia| unfold ZS_SIZEOF; lia].
    - right; left. exists Fr, 2%nat. split; [exact INF| change (fs_size 2) with 256; lia].
    - intros i Hi. rewrite FRS1. right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
    - apply (wr_at_wmono' m2 m3 _ _ (wr_at_sub m2 Fr 248 (Fr + 96) 24 WF ltac:(lia) ltac:(lia) ltac:(lia)) WM3). }
  { unfold entry_st. exact Hc3'. }
  clear Hc3'. intros cf4 Hc4. unfold icpt_post in Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & ZB4) & Hc4'). clear Hc4.
  rewrite EUS in ST4, PRES4. rewrite LV1, FRS1 in PRES4.
  destruct RS4 as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F4 & fc4 & ->).
  assert (AG4 : forall (Q : Z -> Prop), (forall x, Q x -> aclient live0 [(Fr, 2%nat)] spa x /\ ~ (Fr + 96 <= x < Fr + 120)) -> agree_on Q m3 m4).
  { intros Q HQ. apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4). intros x Hx. destruct (HQ x Hx) as (A & B). split; [exact A| lia]. }
  assert (TF4 : TFI m4).
  { apply (TFI_agree m3 m4 TF3). apply AG4. intros x Hx. split; [exact (proj1 (tfif_client live0 x Hx))|].
    destruct Hx as [H|[H|H]]; [ul| lia| lia]. }
  (* tf_wC to deflateInit_ *)
  pose proof (tf_wC usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH u0 u1 u2 (wz (Fr + 96)) v1 v2 v3 v4 v5 v6 v7
                (wz n) s10 s11 u3 u4 u5 u6 F4 fc4 m4) as W4.
  to_cps RT AF W4 cf4 Hc4' Σ1 MST.
  intros cf5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & (a1x & -> & EA1) & Hc5'). clear Hc5.
  assert (WS4 : wr_at bsegs m4 (Fr + 32) 112).
  { apply (wr_at_wmono' m3 m4 _ _ (wr_at_wmono' m2 m3 _ _ (wr_at_sub m2 Fr 248 (Fr + 32) 112 WF ltac:(lia) ltac:(lia) ltac:(lia)) WM3) WM4). }
  destruct (wr_at_rw_CB m4 (Fr + 32) 112 WS4 ltac:(lia)) as (jst & STRM4). change (Z.to_nat 112) with 112%nat in STRM4.
  replace (Fr + 96) with (Fr + 32 + 64) in ZB4 by lia. change (Z.to_nat 24) with 24%nat in ZB4.
  destruct (strm_cells_of_junk m4 (Fr + 32) jst STRM4 ZB4) as (ni & ai & ti & no & ao & to & p1 & p2 & jmsg & jstate & jrest & STRM).
  assert (CP4 : agree_on CPX m0 m4).
  { apply (agree_trans _ m0 m2 m4 CP2). apply (agree_trans _ m2 m3 m4); [apply AGF3; intros x Hx; left; exact (cpx_far x Hx)|].
    apply AG4. intros x Hx. split; [exact (proj1 (cpx_client live0 [(Fr, 2%nat)] spa x (fun e H => H) ltac:(ul) Hx))|]. destruct (cpx_far x Hx) as (N1 & _). lia. }
  eapply (cps_realizes bsegs _ _ T cf5).
  { apply (HDINIT Σ1 PMc (wz TF_RA_DI) (wz spa) gp (wz TP_A) u0 u1 u2 (wz usp) (wz spa) (wz (Fr + 32)) a1x (wz TF_ZVERSION) (wz ZS_SIZEOF) v4 v5 v6 v7
             (wz Fr) (wz P) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) (wz n) s10 s11 u3 u4 u5 u6 F4 fc4 m4 (Fr + 32) ni ai ti no ao to p1 p2
             jmsg jstate jrest lo FDO MST eq_refl EA1 eq_refl eq_refl eq_refl STRM (tf_strm_ok Σ1 m4 FRS1 TF4) (tf_za_env Σ1 m4 ART4 MI4 ST4 FRS1 SP1)
             (lib_of_cpx m4 CP4)).
    - rewrite LV1. exact LIVB.
    - lia. }
  { unfold TFS, entry_st in *. exact Hc5'. }
  clear Hc5'. intros cf6 (Σ2 & As & Aw & Ap & Ah & Ab & Hc6 & LV2 & FRS2 & SP2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf6 Hc6) as (ms6 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & PUB6 & ZR6) & Hc6'). clear Hc6.
  rewrite EUS in ST6, PRES6. rewrite LV1, FRS1 in PRES6. rewrite LV1 in LV2. rewrite FRS1 in FRS2. rewrite SP1 in SP2.
  destruct RS6 as (w0 & w1 & w2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & w3 & w4 & w5 & w6 & F6 & fc6 & ->).
  change (wint Z_OK) with (wz 0) in Hc6'.
  assert (AG6 : forall (Q : Z -> Prop), (forall x, Q x -> aclient live0 [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)) -> agree_on Q m4 m6).
  { intros Q HQ. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES6). intros x Hx. destruct (HQ x Hx) as (A & B). split; [exact A|].
    cbn [outside]. split; [unfold ZS_SIZEOF; lia| exact I]. }
  assert (TF6 : TFI m6).
  { apply (TFI_agree m4 m6 TF4). apply AG6. intros x Hx. split; [exact (proj1 (tfif_client live0 x Hx))|].
    destruct Hx as [H|[H|H]]; [ul| lia| lia]. }
  assert (CP6 : agree_on CPX m0 m6).
  { apply (agree_trans _ m0 m4 m6 CP4). apply AG6. intros x Hx. split; [exact (proj1 (cpx_client live0 [(Fr, 2%nat)] spa x (fun e H => H) ltac:(ul) Hx))|].
    destruct (cpx_far x Hx) as (N1 & _). lia. }
  assert (PS6 : ro_cells bsegs m6 (shad P) [C1 z8]) by (apply (P_shadow Σ2 m6 ART6); exact SP2).
  assert (PC6 : rw_cells bsegs m6 P [C8 (wz cl)]).
  { apply (rw_cells_agree_nw bsegs m2 m6 _ _ PC2). apply (agree_trans _ m2 m4 m6).
    - apply (agree_trans _ m2 m3 m4); [apply AGF3; intros x Hx; cbn [cells_size csize Nat.add] in Hx; left; split; [ul| split; [ul| ul]]|].
      apply AG4. intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; ul| ul].
    - apply AG6. intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; ul| ul]. }
  (* the data static, carried to m6 *)
  assert (DT6 : rw_cells bsegs m6 TF_DATA [C8 (wz D)]).
  { pose proof tf_statics_client as SR.
    apply (rw_cells_agree_nw bsegs m2 m6 _ _ STD). apply (agree_trans _ m2 m4 m6).
    - apply (agree_trans _ m2 m3 m4).
      + apply AGF3. intros x Hx. cbn [cells_size csize Nat.add] in Hx. destruct (SR x ltac:(unfold ZHF_DATA_A, TF_DATA in *; lia)) as (_ & SX).
        left. split; [unfold SEGTOP_A in *; lia|]. split; [unfold shad, SHB, SEGTOP_A in *; Z.div_mod_to_equations; lia| ul].
      + apply AG4. intros x Hx. cbn [cells_size csize Nat.add] in Hx. destruct (SR x ltac:(unfold ZHF_DATA_A, TF_DATA in *; lia)) as (SC & SX).
        split; [right; left; exact SC| lia].
    - apply AG6. intros x Hx. cbn [cells_size csize Nat.add] in Hx. destruct (SR x ltac:(unfold ZHF_DATA_A, TF_DATA in *; lia)) as (SC & SX).
      split; [right; left; exact SC| lia]. }
  pose proof (tf_wD usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH D cl ni ai 0 no ao 0 p1 p2
                w0 w1 w2 x1 x2 x3 x4 x5 x6 x7 (wz n) s10 s11 w3 w4 w5 w6 F6 fc6 m6 D0 ltac:(lia) ltac:(rewrite G_P; clear - G_usp16; Z.div_mod_to_equations; lia) ltac:(right; ul)
                ltac:(unfold shad, SHB in *; destruct G_Fhi; [right| left]; clear - H G_P G_top G_room G_low G_sp0w; unfold USTACK_TOP, ZHF_TEST_STACK, ZA_STACK, STACK_WIN in *; Z.div_mod_to_equations; lia)
                PUB6 DT6 PC6 PS6 MI6) as W6.
  to_cps RT AF W6 cf6 Hc6' Σ2 MST. intros cf7 Hc7.
  destruct (ASTA_unpack RT Σ2 _ _ cf7 Hc7) as (ms7 & (m7 & -> & MU7 & WM7 & MI7 & PUB7) & Hc7'). clear Hc7.
  assert (AG7 : agree_on (fun x => ~ (Fr + 32 <= x < Fr + 80)) m6 m7) by (apply (agree_of_munch _ _ _ _ MU7); intros y Hy; cbn [outside]; split; [exact Hy| exact I]).
  apply Hk. exists Σ2, m7, As, Aw, Ap, Ah, Ab, p1, p2, w0, w1, w2, x2, x3, x4, x5, x6, x7, w3, w4, w5, w6, F6, fc6.
  split; [unfold TFS; exact Hc7'|]. split; [| lia].
  split.
  { apply (af_frame RT AF Σ2 m6 m7 spa ART6); [rewrite SP2; ul| | exact WM7]. intros a Ha. apply AG7. intros Hin. apply Ha. rewrite FRS2.
    right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia]. }
  split; [exact MI7|].
  split; [apply (stk_agree_nw bsegs m6 m7 _ _ ST6); eapply agree_sub; [exact AG7|]; intros y Hy; cbv beta; ul|].
  split; [exact FRS2|]. split; [exact SP2|].
  split; [apply (TFI_agree m6 m7 TF6); eapply agree_sub; [exact AG7|]; intros y Hy; cbv beta; unfold TFIF in Hy; pose proof SEPH; pose proof SHLO; ul|].
  split; [apply (agree_trans _ m0 m6 m7 CP6); eapply agree_sub; [exact AG7|]; intros y Hy; cbv beta; destruct (cpx_far y Hy) as (N1 & _); lia|].
  assert (AGC27 : forall (Q : Z -> Prop), (forall x, Q x -> aclient live0 [] usp x) -> agree_on Q m2 m7).
  { intros Q HQ. apply (agree_trans _ m2 m6 m7); [apply (agree_trans _ m2 m4 m6); [apply (agree_trans _ m2 m3 m4)|]|].
    - apply AGF3. intros x Hx. left. exact (client_far x (HQ x Hx)).
    - apply AG4. intros x Hx. destruct (client_far x (HQ x Hx)) as (N1 & _).
      split; [apply (aclient_mono _ _ _ _ _ _ _ (HQ x Hx)); [auto| intros e []| ul]| lia].
    - apply AG6. intros x Hx. destruct (client_far x (HQ x Hx)) as (N1 & _).
      split; [apply (aclient_mono _ _ _ _ _ _ _ (HQ x Hx)); [auto| intros e []| ul]| lia].
    - eapply agree_sub; [exact AG7|]. intros x Hx. destruct (client_far x (HQ x Hx)) as (N1 & _). cbv beta. lia. }
  split.
  { apply (D_kit.bytes_at_agree bsegs m2 m7 _ _ CZ2). apply AGC27. intros x Hx. right; right; left. exists C, cl. split; [exact G_C|].
    unfold to_bytes in Hx. rewrite length_map in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx. rewrite Z2Nat.id in Hx by lia. lia. }
  split; [apply (rw_cells_agree_nw bsegs m2 m7 _ _ PC2); apply AGC27; intros x Hx; cbn [cells_size csize Nat.add] in Hx; left; ul|].
  split; [apply (ERR_loc m2 m7 ERR2); intros a Ha; exact (AGC27 (in_ranges IO_FP) (fun x Hx => or_intror (or_introl (proj1 (IO_img _ Hx)))) a Ha)|].
  split; [intros so HO; apply (OUT_loc so m2 m7 (OUT2 so HO)); intros a Ha; exact (AGC27 (in_ranges IO_FP) (fun x Hx => or_intror (or_introl (proj1 (IO_img _ Hx)))) a Ha)|].
  split; [exact LV2|]. split; [exact PUB7|].
  apply (zr_dA_frame R m6 m7 (Fr + 32) _ _ ZR6). eapply agree_sub; [exact AG7|]. intros x [Hx|(p & k & Hin & Hx)]; cbv beta; [unfold ZS_PUB, ZS_SIZEOF in Hx; lia|].
  assert (INp : In (p, k) (rt_live RT Σ2)) by (rewrite LV2; apply in_or_app; left; exact Hin).
  pose proof (af_frames_range RT AF Σ2 m6 Fr 2 ART6 ltac:(rewrite FRS2; left; reflexivity)) as (_ & _ & _ & FA).
  specialize (FA p k INp). change (fs_size 2) with 256 in FA. lia.
Qed.

(** ** buffers *)
Lemma tf_upd_nat_app : forall (pre post : list Z) x b, upd_nat (pre ++ x :: post) (length pre) b = pre ++ b :: post.
Proof. induction pre as [|a pre IH]; intros post x b; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma tf_zstore_split : forall (bs pre post : list Z), (length bs <= length post)%nat ->
  zstore (pre ++ post) (Z.of_nat (length pre)) bs = pre ++ bs ++ skipn (length bs) post.
Proof.
  induction bs as [|b bs IH]; intros pre post HL; cbn; [reflexivity|].
  destruct post as [|x post]; [cbn in HL; lia|]. cbn in HL.
  unfold zupd. replace (Z.of_nat (length pre) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id, tf_upd_nat_app.
  replace (pre ++ b :: post) with ((pre ++ [b]) ++ post) by (rewrite <- app_assoc; reflexivity).
  replace (Z.of_nat (length pre) + 1) with (Z.of_nat (length (pre ++ [b]))) by (rewrite length_app; cbn; lia).
  rewrite IH by lia. rewrite <- app_assoc. reflexivity.
Qed.

Lemma tf_zstore_mid : forall (buf bs : list Z) k, 0 <= k -> k + zlength bs <= zlength buf ->
  zstore buf k bs = ztake k buf ++ zstore (zdrop k buf) 0 bs.
Proof.
  intros buf bs k K0 KL. unfold ztake, zdrop, Prelim.zlength in *.
  pose proof (tf_zstore_split bs (firstn (Z.to_nat k) buf) (skipn (Z.to_nat k) buf) ltac:(rewrite length_skipn; lia)) as E.
  rewrite firstn_skipn, length_firstn, Nat.min_l, Z2Nat.id in E by lia. rewrite E. f_equal.
  pose proof (tf_zstore_split bs [] (skipn (Z.to_nat k) buf) ltac:(rewrite length_skipn; lia)) as E0. cbn [app length Z.of_nat] in E0.
  rewrite E0. reflexivity.
Qed.

Lemma to_bytes_len : forall l, Z.of_nat (length (to_bytes l)) = Prelim.zlength l.
Proof. intros l. unfold to_bytes, Prelim.zlength. rewrite length_map. reflexivity. Qed.

(** ** deflate (Z_FINISH) and everything after it *)
Hypothesis HDEFL : deflate_cpsF RT R.
Hypothesis RC_rng : forall inp ds ao fl ds' c bs rc, dc_deflate the_zapiC inp ds ao fl = (ds', c, bs, rc) -> - 2^31 <= rc < 2^31.
Hypothesis G_Drange : D + n <= 0x10000 \/ SEGTOP_A <= D.

Lemma d_chunks_pos : forall As Aw Ap Ah Ab p k, In (p, k) (d_chunks As Aw Ap Ah Ab) -> 0 < k.
Proof.
  intros As Aw Ap Ah Ab p k H. unfold d_chunks in H.
  repeat (destruct H as [E|H]; [inversion E; subst; vm_compute; reflexivity|]). destruct H.
Qed.

(* the facts every deflate call needs about where the chunks, the frame, the buffer and the data lie *)
Lemma chunk_apart_frame : forall (Σ : rts RT) m p k, ART RT Σ m -> rt_frames RT Σ = [(Fr, 2%nat)] -> In (p, k) (rt_live RT Σ) ->
  Fr + 256 <= p \/ p + k <= Fr.
Proof.
  intros Σ m p k HA FRS Hin. pose proof (af_frames_range RT AF Σ m Fr 2 HA ltac:(rewrite FRS; left; reflexivity)) as (_ & _ & _ & FA).
  specialize (FA p k Hin). change (fs_size 2) with 256 in FA. exact FA.
Qed.

(* the C buffer and the data are live0 chunks: client, far from the frame and the stack below usp *)
Lemma C_client : forall x, C <= x < C + cl -> aclient live0 [] usp x.
Proof. intros x Hx. right; right; left. exists C, cl. split; [exact G_C| exact Hx]. Qed.

Lemma tf_d2_cps : forall (Σ : rts RT) (m : mem) (buf : list Z) (k : Z) (ds : DSC the_zapiC) (As Aw Ap Ah Ab : Z) (NI : Z) (inp : list Z)
    (p1 p2 : list byte) (ds' : DSC the_zapiC) (consumed : Z) (bs : list Z) (rc : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 : word) F fc F0 fs0,
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  dc_deflate the_zapiC inp ds (cl - k) Z_FINISH = (ds', consumed, bs, rc) ->
  INVD Σ m buf -> cr0 + ZA_END_COST + ZF_DEFLC_COST <= rt_credit RT Σ -> rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ live0 ->
  rw_cells bsegs m (Fr + 32) (zs_pub NI (zlength inp) (zf_dtin ds) (C + k) (cl - k) (zf_dtout ds) p1 p2) ->
  zr_dA R m (Fr + 32) (d_chunks As Aw Ap Ah Ab) ds ->
  bytes_at bsegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> in_chunk live0 NI (zlength inp) ->
  (NI + zlength inp <= C \/ C + cl <= NI) ->
  0 <= k <= cl -> zlength inp <= ZC_MAX ->
  0 <= zf_dtin ds -> zf_dtin ds + zlength inp < 2^63 -> 0 <= zf_dtout ds -> zf_dtout ds + (cl - k) < 2^63 ->
  cpsE bsegs (ASTA RT Σ PMc (eq (TFS (wz e_deflate) (wz TF_RA_D2) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7 s9v (wz (shad P)) s11v t3 t4 t5 t6 F fc m)))
    (evw 2 (if (rc =? Z_OK) || (rc =? Z_STREAM_END)
            then (if d_end the_zapi ds' =? Z_OK then [] else msg_err NF_deflateEnd (d_end the_zapi ds'))
            else msg_err NF_deflate2 rc))
    (QF (zstore buf k bs) (if (rc =? Z_OK) || (rc =? Z_STREAM_END) then (if d_end the_zapi ds' =? Z_OK then zf_dtout ds' else cl) else cl)).
Proof.
  intros Σ m buf k ds As Aw Ap Ah Ab NI inp p1 p2 ds' consumed bs rc t0 t1 t2 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 F fc F0 fs0
    EPM FD2 DEQ INV CR LV PUB ZR INB INF NI0 INC SEPNC K0 ZMAX TI0 TI1 TO0 TO1 T c Hc Hk.
  pose proof INV as (ART1 & MI & ST & FRS & SP0 & TF & CPm & CBY & CLEN & PC & ERR & OUT & _).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  pose proof (af_live_range RT AF Σ m C cl ART1 ltac:(rewrite LV; apply in_or_app; right; exact G_C)) as (CR0 & CR1 & CR2).
  rewrite SP0 in CR1.
  destruct INC as (pd & kd & INd & D1 & D2).
  assert (OLDB : bytes_at bsegs m (C + k) (to_bytes (zdrop k buf))).
  { rewrite <- (firstn_skipn (Z.to_nat k) buf) in CBY. unfold to_bytes in CBY. rewrite map_app in CBY.
    apply bytes_at_app in CBY as (_ & B2). rewrite length_map, length_firstn in B2. unfold Prelim.zlength in CLEN.
    rewrite Nat.min_l in B2 by lia. rewrite Z2Nat.id in B2 by lia. exact B2. }
  assert (OLDL : Prelim.zlength (zdrop k buf) = cl - k).
  { unfold zdrop, Prelim.zlength in *. rewrite length_skipn. lia. }
  assert (CHL : forall e0, In e0 (d_chunks As Aw Ap Ah Ab) -> In e0 (rt_live RT Σ)) by (intros e0 Hin; rewrite LV; apply in_or_app; left; exact Hin).
  assert (CHapart : forall e0, In e0 (d_chunks As Aw Ap Ah Ab) -> forall q j, In (q, j) live0 -> fst e0 + snd e0 <= q \/ q + j <= fst e0).
  { intros [q0 j0] Hin q j Hq. cbn [fst snd].
    destruct (in_split _ _ Hq) as (L1 & L2 & EL).
    assert (LV' : rt_live RT Σ = (d_chunks As Aw Ap Ah Ab ++ L1) ++ (q, j) :: L2) by (rewrite LV, EL, app_assoc; reflexivity).
    pose proof (af_live_disj RT AF Σ m q j q0 j0 (d_chunks As Aw Ap Ah Ab ++ L1) L2 ART1 LV'
                  ltac:(rewrite <- app_assoc; apply in_or_app; left; exact Hin)) as X. lia. }
  assert (NCF : forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) ->
            0 < q /\ q + j <= lo /\ (Fr + 256 <= q \/ q + j <= Fr) /\ (q + j <= shad Fr \/ shad Fr + 32 <= q) /\ (q + j <= 0x10000 \/ SEGTOP_A <= q)).
  { intros q j Hin. assert (Hq : In (q, j) (rt_live RT Σ)) by (apply CHL; exact Hin).
    pose proof (af_live_range RT AF Σ m q j ART1 Hq) as (Q0 & Q1 & Q2). rewrite SP0 in Q1.
    pose proof (chunk_apart_frame Σ m q j ART1 FRS Hq) as Q3.
    pose proof (af_fshadow_apart RT AF Σ m Fr 2 ART1 ltac:(rewrite FRS; left; reflexivity)) as (Q4 & _). specialize (Q4 q j Hq).
    change (fs_size 2) with 256 in Q4. rewrite (shad_add Fr 256) in Q4 by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in Q4.
    split; [exact Q0|]. split; [ul|]. split; [exact Q3|]. split; [exact Q4| exact Q2]. }
  apply (HDEFL Σ PMc (wz TF_RA_D2) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7
           (wz Fr) (wz P) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) s9v (wz (shad P)) s11v t3 t4 t5 t6 F fc m
           (Fr + 32) NI (C + k) (d_chunks As Aw Ap Ah Ab) inp (zdrop k buf) ds (cl - k) Z_FINISH p1 p2 lo FDO MST
           eq_refl eq_refl eq_refl (or_intror (or_introl eq_refl)) PUB ZR CHL (tf_strm_ok Σ m FRS TF) (tf_za_env Σ m ART1 MI ST FRS SP0)
           (lib_of_cpx m CPm) INB INF NI0) with (T := t_emit _ T) (c := c).
  - exists pd, kd. split; [rewrite LV; apply in_or_app; right; exact INd| lia].
  - exact OLDB.
  - exact OLDL.
  - lia.
  - exists C, cl. split; [rewrite LV; apply in_or_app; right; exact G_C| lia].
  - intros [q j] Hin. cbn [fst snd]. destruct (CHapart (q, j) Hin C cl G_C) as [H|H]; cbn [fst snd] in H; lia.
  - intros [q j] Hin. cbn [fst snd]. destruct (CHapart (q, j) Hin pd kd INd) as [H|H]; cbn [fst snd] in H; lia.
  - lia.
  - exact ZMAX.
  - lia.
  - exact TI0.
  - exact TI1.
  - exact TO0.
  - exact TO1.
  - unfold ZA_END_COST in CR. lia.
  - unfold TFS, entry_st in *. exact Hc.
  - intros cf1 (Σ1 & p1' & p2' & Hpost). rewrite DEQ in Hpost. destruct Hpost as (Hc1 & (LV1 & FRS1 & SP1 & CRd)).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS & (ART2 & MI2 & WM2 & ST2) & PRES & (CS0 & CS1) & BSL & BSB & TIN & TOUT & PUB1 & ZR1 & OUTB) & Hc1'). clear Hc1.
    destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EUS in ST2, PRES. rewrite FRS in PRES.
    assert (KEEP : forall (Q : Z -> Prop), (forall x, Q x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                     /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))) -> agree_on Q m m1).
    { intros Q HQ. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx. destruct (HQ x Hx) as (A & B & B2 & B3). split; [exact A|].
      cbn [app outside]. split; [unfold ZS_SIZEOF; lia|]. split; [exact B2|].
      clear - B3. induction (d_chunks As Aw Ap Ah Ab) as [|[q j] ch IH]; [exact I|]. cbn [map outside fst snd].
      split; [exact (B3 q j (or_introl eq_refl))|]. apply IH. intros q' j' Hin. apply (B3 q' j'). right. exact Hin. }
    assert (KC : forall x, CPX x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                     /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
    { intros x Hx. pose proof Hx as (Hcl & NC & _ & _). destruct (cpx_far x Hx) as (N1 & N2 & N3).
      split; [apply (aclient_mono _ _ _ _ _ _ _ Hcl); [rewrite LV; intros e He; apply in_or_app; right; exact He| intros e []| ul]|].
      split; [lia|]. split; [lia|]. intros q j Hin Hqj. destruct (NCF q j Hin) as (Q0 & Q1 & Q3 & Q4 & Q5).
      destruct Hcl as [H|[H|[(p & kk & Hin' & H)|[(f & kk & [] & _)|(f & kk & [] & _)]]]].
      - ul.
      - pose proof (client_static_range x H). unfold SEGTOP_A in *. lia.
      - destruct (CHapart (q, j) Hin p kk Hin') as [Y|Y]; cbn [fst snd] in Y; lia. }
    assert (KT : forall x, TFIF x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                     /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
    { intros x Hx. split; [exact (proj1 (tfif_client _ x Hx))|]. split; [pose proof (tfif_not_strm x Hx) as NS; unfold ZS_SIZEOF in NS; lia|].
      destruct (G_liveF C cl G_C) as (A1 & A2). pose proof (G_liveL C cl G_C) as GLC.
      split; [destruct Hx as [H|[H|H]]; [ul| lia| lia]|].
      intros q j Hin Hqj. destruct (NCF q j Hin) as (Q0 & Q1 & Q3 & Q4 & Q5). destruct Hx as [H|[H|H]]; [ul| lia| lia]. }
    assert (KP : forall x, P <= x < P + 8 -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                     /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
    { intros x Hx. pose proof (G_liveL C cl G_C) as GLC. split; [left; ul|]. split; [ul|]. split; [ul|].
      intros q j Hin Hqj. destruct (NCF q j Hin) as (Q0 & Q1 & _). ul. }
    assert (KIO : forall x, in_ranges IO_FP x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                     /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
    { intros x Hx. pose proof (proj1 (IO_img x Hx)) as CS. pose proof (client_static_range x CS).
      split; [right; left; exact CS|]. split; [unfold SEGTOP_A in *; lia|]. split; [unfold SEGTOP_A in *; lia|].
      intros q j Hin Hqj. destruct (NCF q j Hin) as (_ & _ & _ & _ & Q5). unfold SEGTOP_A in *. lia. }
    assert (TF1 : TFI m1) by (apply (TFI_agree m m1 TF); apply KEEP; exact KT).
    assert (CP1 : agree_on CPX m0 m1) by (apply (agree_trans _ m0 m m1 CPm); apply KEEP; exact KC).
    assert (PC1 : rw_cells bsegs m1 P [C8 (wz cl)]).
    { apply (rw_cells_agree_nw bsegs m m1 _ _ PC). apply KEEP. intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KP. lia. }
    assert (ERR1 : ERR_rep m1) by (apply (ERR_loc m m1 ERR); intros a Ha; exact (KEEP _ KIO a Ha)).
    assert (OUT1 : forall so, OUT_rep so m0 -> OUT_rep so m1) by (intros so HO; apply (OUT_loc so m m1 (OUT so HO)); intros a Ha; exact (KEEP _ KIO a Ha)).
    assert (BSLn : Prelim.zlength bs <= cl - k) by exact BSL.
    assert (CBY1 : bytes_at bsegs m1 C (to_bytes (zstore buf k bs))).
    { rewrite (tf_zstore_mid buf bs k ltac:(lia) ltac:(lia)). unfold to_bytes. rewrite map_app. apply bytes_at_app. split.
      - assert (PRE : bytes_at bsegs m C (to_bytes (ztake k buf))).
        { rewrite <- (firstn_skipn (Z.to_nat k) buf) in CBY. unfold to_bytes in CBY. rewrite map_app in CBY.
          apply bytes_at_app in CBY as (B1 & _). exact B1. }
        apply (D_kit.bytes_at_agree bsegs m m1 _ _ PRE). apply KEEP. intros x Hx. unfold to_bytes, ztake in Hx. rewrite length_map, length_firstn in Hx.
        unfold Prelim.zlength in CLEN. rewrite Nat.min_l in Hx by lia. rewrite Z2Nat.id in Hx by lia.
        pose proof (C_client x ltac:(lia)) as Hcx. destruct (client_far x Hcx) as (N1 & N2 & N3).
        split; [apply (aclient_mono _ _ _ _ _ _ _ Hcx); [rewrite LV; intros e He; apply in_or_app; right; exact He| intros e []| ul]|].
        split; [lia|]. split; [lia|]. intros q j Hin Hqj. destruct (CHapart (q, j) Hin C cl G_C) as [Y|Y]; cbn [fst snd] in Y; lia.
      - unfold ztake. rewrite length_map, length_firstn. unfold Prelim.zlength in CLEN. rewrite Nat.min_l by lia. rewrite Z2Nat.id by lia. exact OUTB. }
    assert (CLEN1 : Prelim.zlength (zstore buf k bs) = cl) by (rewrite zstore_length; exact CLEN).
    assert (BASE : forall leaked, rt_live RT Σ1 = leaked ++ live0 -> Z.of_nat (length leaked) <= 5 -> (forall p n, In (p, n) leaked -> 0 < n) ->
              forall clen, rw_cells bsegs m1 P [C8 (wz clen)] -> cr0 <= rt_credit RT Σ1 -> INVX Σ1 m1 (zstore buf k bs) clen).
    { intros leaked LVl LN LP clen PCl CRl. split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [rewrite FRS1; exact FRS|].
      split; [rewrite SP1; exact SP0|]. split; [exact TF1|]. split; [exact CP1|]. split; [exact CBY1|]. split; [exact CLEN1|]. split; [exact PCl|].
      split; [exact ERR1|]. split; [exact OUT1|]. split; [exists leaked; split; [exact LVl| split; assumption]| exact CRl]. }
    destruct ((rc =? Z_OK) || (rc =? Z_STREAM_END)) eqn:RCK.
    + (* rc in {Z_OK, Z_STREAM_END}: deflateEnd *)
      assert (RC2 : rc = 0 \/ rc = 1) by (apply orb_true_iff in RCK; destruct RCK as [E|E]; apply Z.eqb_eq in E; unfold Z_OK, Z_STREAM_END in E; lia).
      apply (tf_dend_cps Σ1 m1 (zstore buf k bs) ds' As Aw Ap Ah Ab (NI + consumed) (zlength inp - consumed) (zf_dtin ds') (C + k + zlength bs) (cl - k - zlength bs) (zf_dtout ds')
               p1' p2' rc t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s9v s11v t3' t4' t5' t6' F' fc' F0 fs0 EPM FD2 RC2 ltac:(rewrite TOUT; pose proof (Zle_0_nat (length bs)); unfold Prelim.zlength in *; lia)).
      * split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [rewrite FRS1; exact FRS|]. split; [rewrite SP1; exact SP0|].
        split; [exact TF1|]. split; [exact CP1|]. split; [exact CBY1|]. split; [exact CLEN1|]. split; [exact PC1|]. split; [exact ERR1|].
        split; [exact OUT1| lia].
      * rewrite LV1. exact LV.
      * replace (C + k + zlength bs) with (C + k + zlength bs) by reflexivity. replace (cl - k - zlength bs) with (cl - k - zlength bs) by reflexivity. exact PUB1.
      * exact ZR1.
      * unfold TFS. exact Hc1'.
      * exact Hk.
    + (* any other rc: CHECK_ERR "deflate flush 2" *)
      assert (NZ0 : rc <> 0) by (intros E; subst rc; discriminate RCK).
      assert (NZ1 : rc <> 1) by (intros E; subst rc; discriminate RCK).
      exact (tf_rd2_end Σ1 m1 (zstore buf k bs) rc t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s9v (wz (shad P)) s11v t3' t4' t5' t6' F' fc' F0 fs0
               EPM FD2 (RC_rng _ _ _ _ _ _ _ _ DEQ) NZ0 NZ1
               (BASE (d_chunks As Aw Ap Ah Ab) ltac:(rewrite LV1; exact LV) ltac:(cbn; lia) (d_chunks_pos As Aw Ap Ah Ab) cl PC1 ltac:(unfold ZA_END_COST in CR; lia))
               T cf1 ltac:(unfold TFS; exact Hc1') Hk).
Qed.

(** ** compr[3]: its byte and its shadow *)
Lemma tf_ro_C1 : forall (m : mem) a b, bytes_at bsegs m a [b] -> ro_cells bsegs m a [C1 b].
Proof.
  intros m a b H. split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact H]. pose proof (proj1 H). lia.
Qed.

Lemma tf_rw_C1 : forall (m : mem) a b, bytes_at bsegs m a [b] -> wr_at bsegs m a 1 -> rw_cells bsegs m a [C1 b].
Proof. intros m a b H W. split; [exact (tf_ro_C1 m a b H)| exact W]. Qed.

Hypothesis G_cl11 : 11 <= cl.

Lemma shadow_C3 : forall (m : mem), acc bsegs m C cl -> 0 <= C -> ro_cells bsegs m (shad (C + 3)) [C1 (Z_to_bv 8 0)].
Proof.
  intros m ACC C0'. set (x := 8 * ((C + 3) / 8) + 7).
  assert (XR : C + 3 <= x <= C + 10) by (unfold x; Z.div_mod_to_equations; lia).
  destruct (ACC (x - C) ltac:(lia)) as (b & BB & SOK). replace (C + (x - C)) with x in BB, SOK by lia.
  assert (SX : shad x = shad (C + 3)) by (unfold shad, x; f_equal; Z.div_mod_to_equations; lia).
  rewrite SX in BB.
  assert (B0 : bv_unsigned b = 0).
  { destruct SOK as [E|(E1 & E2)]; [exact E|]. exfalso. assert (XM : x mod 8 = 7) by (unfold x; Z.div_mod_to_equations; lia). lia. }
  assert (EB : b = Z_to_bv 8 0) by (apply bv_eq; rewrite B0; reflexivity).
  rewrite EB in BB. exact (tf_ro_C1 m _ _ BB).
Qed.

Lemma bytes_at_nth : forall (m : mem) a (l : list Z) i, bytes_at bsegs m a (to_bytes l) -> 0 <= i < Prelim.zlength l ->
  bytes_at bsegs m (a + i) [Z_to_bv 8 (znth l i)].
Proof.
  intros m a l i H Hi. unfold Prelim.zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) l) in H. unfold to_bytes in H. rewrite map_app in H. apply bytes_at_app in H as (_ & H).
  rewrite length_map, length_firstn, Nat.min_l, Z2Nat.id in H by lia.
  destruct (skipn (Z.to_nat i) l) as [|v rest] eqn:SK.
  - exfalso. pose proof (length_skipn (Z.to_nat i) l) as LS. rewrite SK in LS. cbn in LS. lia.
  - cbn [map] in H. change (Z_to_bv 8 v :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 v] ++ map (Z_to_bv 8) rest) in H.
    apply bytes_at_app in H as (H & _).
    assert (EV : znth l i = v).
    { unfold znth. replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite <- (firstn_skipn (Z.to_nat i) l). rewrite app_nth2 by (rewrite length_firstn; lia).
      rewrite length_firstn, Nat.min_l by lia. rewrite Nat.sub_diag. rewrite SK. reflexivity. }
    rewrite EV. exact H.
Qed.

(** ** deflate (Z_FULL_FLUSH), then compr[3]++ and the rest *)
Variable d : list Z.
Hypothesis G_dlen : Prelim.zlength d = n.
Hypothesis G_dbytes : Forall (fun b => 0 <= b < 256) d.
Hypothesis G_Dby : bytes_at bsegs m0 D (to_bytes d).
Hypothesis G_n4 : 4 <= n <= ZF_MAX.

Lemma D_client : forall x, D <= x < D + n -> aclient live0 [] usp x.
Proof. intros x Hx. destruct G_Dch as (pd & kd & Hin & H1 & H2). right; right; left. exists pd, kd. split; [exact Hin| lia]. Qed.

Lemma D_cpx : forall x, D <= x < D + n -> CPX x.
Proof.
  intros x Hx. split; [exact (D_client x Hx)|]. split; [lia|]. split; [rewrite G_P; pose proof (client_far x (D_client x Hx)) as (_ & _ & N3);
    destruct G_Dch as (pd & kd & Hin & H1 & H2); pose proof (G_liveL pd kd Hin); ul|].
  apply io_outside. destruct G_Drange as [GR|GR]; [right; lia| left; lia].
Qed.

Lemma D_bytes : forall m, agree_on CPX m0 m -> bytes_at bsegs m D (to_bytes d).
Proof.
  intros m AG. apply (D_kit.bytes_at_agree bsegs m0 m _ _ G_Dby). intros a Ha. apply AG. apply D_cpx.
  rewrite to_bytes_len in Ha. lia.
Qed.

Lemma bytes_sub : forall (m : mem) a (l : list Z) i j, bytes_at bsegs m a (to_bytes l) -> 0 <= i -> i + j <= Prelim.zlength l -> 0 <= j ->
  bytes_at bsegs m (a + i) (to_bytes (firstn (Z.to_nat j) (skipn (Z.to_nat i) l))).
Proof.
  intros m a l i j H I0 IJ J0. unfold Prelim.zlength in IJ.
  rewrite <- (firstn_skipn (Z.to_nat i) l) in H. unfold to_bytes in H. rewrite map_app in H. apply bytes_at_app in H as (_ & H).
  rewrite length_map, length_firstn, Nat.min_l, Z2Nat.id in H by lia.
  rewrite <- (firstn_skipn (Z.to_nat j) (skipn (Z.to_nat i) l)) in H. rewrite map_app in H. apply bytes_at_app in H as (H & _). exact H.
Qed.

Lemma forall_sub : forall (l : list Z) i j, Forall (fun b => 0 <= b < 256) l -> Forall (fun b => 0 <= b < 256) (firstn i (skipn j l)).
Proof.
  intros l i j H. rewrite <- (firstn_skipn j l) in H. apply Forall_app in H as (_ & H).
  rewrite <- (firstn_skipn i (skipn j l)) in H. apply Forall_app in H as (H & _). exact H.
Qed.

Lemma bv8_norm : forall z, Z_to_bv 8 (z mod 256) = Z_to_bv 8 z.
Proof.
  intros z. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap8_mod. change (2 ^ 8) with 256. apply Z.mod_mod. lia.
Qed.

Lemma bv8_succ : forall z, Z_to_bv 8 (z mod 256 + 1) = Z_to_bv 8 ((z + 1) mod 256).
Proof. intros z. rewrite <- (bv8_norm (z mod 256 + 1)). rewrite Z.add_mod_idemp_l by lia. reflexivity. Qed.

(* lia first without the context's disjunctions (each one doubles lia's case split: a lia over 10 of them took
   minutes in tc60), then plain lia.  A place that needs a disjunction destructs it first. *)
Local Ltac flia := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
Local Ltac ulf := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHF_TEST_STACK, ZA_STACK in *; flia.

(* the deflate state's chunks: apart from live0, the frame, its shadow and the stack below usp *)
Lemma tf_chunks_apart : forall (Σ : rts RT) m As Aw Ap Ah Ab, ART RT Σ m -> rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ live0 ->
  forall e0, In e0 (d_chunks As Aw Ap Ah Ab) -> forall q j, In (q, j) live0 -> fst e0 + snd e0 <= q \/ q + j <= fst e0.
Proof.
  intros Σ m As Aw Ap Ah Ab ART1 LV [q0 j0] Hin q j Hq. cbn [fst snd].
  destruct (in_split _ _ Hq) as (L1 & L2 & EL).
  assert (LV' : rt_live RT Σ = (d_chunks As Aw Ap Ah Ab ++ L1) ++ (q, j) :: L2) by (rewrite LV, EL, app_assoc; reflexivity).
  pose proof (af_live_disj RT AF Σ m q j q0 j0 (d_chunks As Aw Ap Ah Ab ++ L1) L2 ART1 LV'
                ltac:(rewrite <- app_assoc; apply in_or_app; left; exact Hin)) as X. lia.
Qed.

Lemma tf_chunks_far : forall (Σ : rts RT) m As Aw Ap Ah Ab, ART RT Σ m -> rt_frames RT Σ = [(Fr, 2%nat)] -> rt_sp0 RT Σ = sp00 ->
  rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ live0 -> forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) ->
  0 < q /\ q + j <= lo /\ (Fr + 256 <= q \/ q + j <= Fr) /\ (q + j <= shad Fr \/ shad Fr + 32 <= q) /\ (q + j <= 0x10000 \/ SEGTOP_A <= q).
Proof.
  intros Σ m As Aw Ap Ah Ab ART1 FRS SP0 LV q j Hin. assert (Hq : In (q, j) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; left; exact Hin).
  pose proof (af_live_range RT AF Σ m q j ART1 Hq) as (Q0 & Q1 & Q2). rewrite SP0 in Q1.
  pose proof (chunk_apart_frame Σ m q j ART1 FRS Hq) as Q3.
  pose proof (af_fshadow_apart RT AF Σ m Fr 2 ART1 ltac:(rewrite FRS; left; reflexivity)) as (Q4 & _). specialize (Q4 q j Hq).
  change (fs_size 2) with 256 in Q4. rewrite (shad_add Fr 256) in Q4 by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in Q4.
  split; [exact Q0|]. split; [ul|]. split; [exact Q3|]. split; [exact Q4| exact Q2].
Qed.

(* after one deflate call made at sp = spa: the invariant's memory facts move to the call's result memory *)
Lemma tf_defl_keep : forall (Σ : rts RT) (m m1 : mem) (buf : list Z) (k : Z) (As Aw Ap Ah Ab : Z) (bs : list Z),
  ART RT Σ m -> rt_frames RT Σ = [(Fr, 2%nat)] -> rt_sp0 RT Σ = sp00 -> TFI m -> agree_on CPX m0 m ->
  bytes_at bsegs m C (to_bytes buf) -> Prelim.zlength buf = cl ->
  rw_cells bsegs m P [C8 (wz cl)] -> ERR_rep m -> (forall so, OUT_rep so m0 -> OUT_rep so m) ->
  rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ live0 ->
  rt_pres_fp (rt_live RT Σ) [(Fr, 2%nat)] spa
    ([(Fr + 32, Fr + 32 + ZS_SIZEOF); (C + k, C + k + zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) (d_chunks As Aw Ap Ah Ab)) m m1 ->
  bytes_at bsegs m1 (C + k) (to_bytes (zstore (zdrop k buf) 0 bs)) -> 0 <= k <= cl -> zlength bs <= cl - k ->
  TFI m1 /\ agree_on CPX m0 m1 /\ rw_cells bsegs m1 P [C8 (wz cl)] /\ ERR_rep m1 /\ (forall so, OUT_rep so m0 -> OUT_rep so m1)
  /\ bytes_at bsegs m1 C (to_bytes (zstore buf k bs)) /\ Prelim.zlength (zstore buf k bs) = cl.
Proof.
  intros Σ m m1 buf k As Aw Ap Ah Ab bs ART1 FRS SP0 TF CPm CBY CLEN PC ERR OUT LV PRES OUTB K0 BSL.
  pose proof (af_live_range RT AF Σ m C cl ART1 ltac:(rewrite LV; apply in_or_app; right; exact G_C)) as (CR0 & CR1 & CR2).
  rewrite SP0 in CR1.
  pose proof (tf_chunks_apart Σ m As Aw Ap Ah Ab ART1 LV) as CHapart.
  pose proof (tf_chunks_far Σ m As Aw Ap Ah Ab ART1 FRS SP0 LV) as NCF.
  assert (KEEP : forall (Q : Z -> Prop), (forall x, Q x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                   /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))) -> agree_on Q m m1).
  { intros Q HQ. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx. destruct (HQ x Hx) as (A & B & B2 & B3). split; [exact A|].
    cbn [app outside]. split; [unfold ZS_SIZEOF; flia|]. split; [exact B2|].
    clear - B3. induction (d_chunks As Aw Ap Ah Ab) as [|[q j] ch IH]; [exact I|]. cbn [map outside fst snd].
    split; [exact (B3 q j (or_introl eq_refl))|]. apply IH. intros q' j' Hin. apply (B3 q' j'). right. exact Hin. }
  assert (KC : forall x, CPX x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                   /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
  { intros x Hx. pose proof Hx as (Hcl & NC & _ & _). destruct (cpx_far x Hx) as (N1 & N2 & N3).
    split; [apply (aclient_mono _ _ _ _ _ _ _ Hcl); [rewrite LV; intros e He; apply in_or_app; right; exact He| intros e []| ulf]|].
    split; [flia|]. split; [flia|]. intros q j Hin Hqj. destruct (NCF q j Hin) as (Q0 & Q1 & Q3 & Q4 & Q5).
    destruct Hcl as [H|[H|[(p & kk & Hin' & H)|[(f & kk & [] & _)|(f & kk & [] & _)]]]].
    - ulf.
    - pose proof (client_static_range x H). unfold SEGTOP_A in *. destruct Q5 as [X|X]; flia.
    - destruct (CHapart (q, j) Hin p kk Hin') as [Y|Y]; cbn [fst snd] in Y; flia. }
  assert (KT : forall x, TFIF x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                   /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
  { intros x Hx. split; [exact (proj1 (tfif_client _ x Hx))|]. split; [pose proof (tfif_not_strm x Hx) as NS; unfold ZS_SIZEOF in NS; flia|].
    destruct (G_liveF C cl G_C) as (A1 & A2). pose proof (G_liveL C cl G_C) as GLC.
    split; [destruct Hx as [H|[H|H]]; [ulf| destruct A1 as [X|X]; flia| destruct A2 as [X|X]; flia]|].
    intros q j Hin Hqj. destruct (NCF q j Hin) as (Q0 & Q1 & Q3 & Q4 & Q5). destruct Hx as [H|[H|H]]; [ulf| destruct Q3 as [X|X]; flia| destruct Q4 as [X|X]; flia]. }
  assert (KP : forall x, P <= x < P + 8 -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                   /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
  { intros x Hx. pose proof (G_liveL C cl G_C) as GLC. split; [left; ulf|]. split; [ulf|]. split; [ulf|].
    intros q j Hin Hqj. destruct (NCF q j Hin) as (Q0 & Q1 & _). ulf. }
  assert (KIO : forall x, in_ranges IO_FP x -> aclient (rt_live RT Σ) [(Fr, 2%nat)] spa x /\ ~ (Fr + 32 <= x < Fr + 144)
                   /\ ~ (C + k <= x < C + k + zlength bs) /\ (forall q j, In (q, j) (d_chunks As Aw Ap Ah Ab) -> ~ (q <= x < q + j))).
  { intros x Hx. pose proof (proj1 (IO_img x Hx)) as CS. pose proof (client_static_range x CS).
    split; [right; left; exact CS|]. split; [unfold SEGTOP_A in *; flia|]. split; [unfold SEGTOP_A in *; destruct CR2 as [X|X]; flia|].
    intros q j Hin Hqj. destruct (NCF q j Hin) as (_ & _ & _ & _ & Q5). unfold SEGTOP_A in *. destruct Q5 as [X|X]; flia. }
  split; [apply (TFI_agree m m1 TF); apply KEEP; exact KT|].
  split; [apply (agree_trans _ m0 m m1 CPm); apply KEEP; exact KC|].
  split.
  { apply (rw_cells_agree_nw bsegs m m1 _ _ PC). apply KEEP. intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KP. flia. }
  split; [apply (ERR_loc m m1 ERR); intros a Ha; exact (KEEP _ KIO a Ha)|].
  split; [intros so HO; apply (OUT_loc so m m1 (OUT so HO)); intros a Ha; exact (KEEP _ KIO a Ha)|].
  split; [| rewrite zstore_length; exact CLEN].
  rewrite (tf_zstore_mid buf bs k ltac:(flia) ltac:(flia)). unfold to_bytes. rewrite map_app. apply bytes_at_app. split.
  - assert (PRE : bytes_at bsegs m C (to_bytes (ztake k buf))).
    { rewrite <- (firstn_skipn (Z.to_nat k) buf) in CBY. unfold to_bytes in CBY. rewrite map_app in CBY.
      apply bytes_at_app in CBY as (B1 & _). exact B1. }
    apply (D_kit.bytes_at_agree bsegs m m1 _ _ PRE). apply KEEP. intros x Hx. unfold to_bytes, ztake in Hx. rewrite length_map, length_firstn in Hx.
    unfold Prelim.zlength in CLEN. rewrite Nat.min_l in Hx by flia. rewrite Z2Nat.id in Hx by flia.
    pose proof (C_client x ltac:(flia)) as Hcx. destruct (client_far x Hcx) as (N1 & N2 & N3).
    split; [apply (aclient_mono _ _ _ _ _ _ _ Hcx); [rewrite LV; intros e He; apply in_or_app; right; exact He| intros e []| ulf]|].
    split; [flia|]. split; [flia|]. intros q j Hin Hqj. destruct (CHapart (q, j) Hin C cl G_C) as [Y|Y]; cbn [fst snd] in Y; flia.
  - unfold ztake. rewrite length_map, length_firstn. unfold Prelim.zlength in CLEN. rewrite Nat.min_l by flia. rewrite Z2Nat.id by flia. exact OUTB.
Qed.

(* compr[3]++ in the model's buffer: the store of one byte at 3 *)
Lemma tf_bump_bytes : forall (m m' : mem) (buf : list Z) v, Prelim.zlength buf = cl ->
  bytes_at bsegs m C (to_bytes buf) -> agree_on (fun x => C <= x < C + cl /\ ~ (C + 3 <= x < C + 4)) m m' ->
  bytes_at bsegs m' (C + 3) [Z_to_bv 8 v] ->
  bytes_at bsegs m' C (to_bytes (zstore buf 3 [v])).
Proof.
  intros m m' buf v L B AG B3. unfold Prelim.zlength in L.
  assert (L3 : length (firstn 3 buf) = 3%nat) by (rewrite length_firstn; flia).
  assert (L1' : length (firstn 1 (skipn 3 buf)) = 1%nat) by (rewrite length_firstn, length_skipn; flia).
  pose proof (tf_zstore_split [v] (firstn 3 buf) (skipn 3 buf) ltac:(rewrite length_skipn; cbn [length]; flia)) as E.
  rewrite firstn_skipn, L3 in E. change (Z.of_nat 3) with 3 in E. cbn [length] in E. rewrite E.
  rewrite <- (firstn_skipn 3 buf) in B. rewrite <- (firstn_skipn 1 (skipn 3 buf)) in B.
  unfold to_bytes in B |- *. rewrite !map_app in B |- *.
  apply bytes_at_app in B as (B1 & B2). apply bytes_at_app in B2 as (_ & B2).
  rewrite !length_map, L3, L1' in B2.
  apply bytes_at_app. split.
  - apply (D_kit.bytes_at_agree bsegs m m' _ _ B1). intros a Ha. apply AG. cbv beta. rewrite length_map, L3 in Ha. flia.
  - rewrite length_map, L3. apply bytes_at_app. split.
    + cbn [map]. replace (C + Z.of_nat 3) with (C + 3) by flia. exact B3.
    + rewrite length_map. cbn [length].
      apply (D_kit.bytes_at_agree bsegs m m' _ _ B2). intros a Ha. apply AG. cbv beta. rewrite length_map, !length_skipn in Ha. flia.
Qed.

Definition tf_bump (buf : list Z) : list Z := zstore buf 3 [(znth buf 3 + 1) mod 256].

(** ** deflate (Z_FULL_FLUSH) from INV1; on Z_OK compr[3]++ and deflate (Z_FINISH) (tf_d2_cps) *)
Lemma tf_d1_cps : forall (Σ : rts RT) (m : mem) (As Aw Ap Ah Ab : Z) (p1 p2 : list byte)
    (ds1 : DSC the_zapiC) (cn1 : Z) (bs1 : list Z) (rc1 : Z) (ds2 : DSC the_zapiC) (cn2 : Z) (bs2 : list Z) (rc2 : Z)
    (w0 w1 w2 x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 : word) F fc F0 fs0,
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  dc_deflate the_zapiC (firstn (Z.to_nat 3) (skipn (Z.to_nat 0) d)) (d_init za) cl Z_FULL_FLUSH = (ds1, cn1, bs1, rc1) ->
  dc_deflate the_zapiC (firstn (Z.to_nat (n - 3)) (skipn (Z.to_nat (zf_dtin ds1)) d)) ds1 (cl - zlength bs1) Z_FINISH = (ds2, cn2, bs2, rc2) ->
  INV1 Σ m As Aw Ap Ah Ab p1 p2 -> cr0 + ZA_END_COST + ZF_DEFLC_COST + ZF_DEFLC_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ PMc (eq (TFS (wz e_deflate) (wz TF_RA_D1) w0 w1 w2 (wz (Fr + 32)) (wz 3) x2 x3 x4 x5 x6 x7 (wz n) (wz (shad P)) (wz 3) w3 w4 w5 w6 F fc m)))
    (evw 2 (if rc1 =? Z_OK
            then (if (rc2 =? Z_OK) || (rc2 =? Z_STREAM_END)
                  then (if d_end the_zapi ds2 =? Z_OK then [] else msg_err NF_deflateEnd (d_end the_zapi ds2))
                  else msg_err NF_deflate2 rc2)
            else msg_err NF_deflate1 rc1))
    (QF (if rc1 =? Z_OK then zstore (tf_bump (zstore (zrepeat 0 cl) 0 bs1)) (zf_dtout ds1) bs2 else zstore (zrepeat 0 cl) 0 bs1)
        (if rc1 =? Z_OK
         then (if (rc2 =? Z_OK) || (rc2 =? Z_STREAM_END) then (if d_end the_zapi ds2 =? Z_OK then zf_dtout ds2 else cl) else cl)
         else cl)).
Proof.
  intros Σ m As Aw Ap Ah Ab p1 p2 ds1 cn1 bs1 rc1 ds2 cn2 bs2 rc2 w0 w1 w2 x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 F fc F0 fs0
    EPM FD2 DEQ1 DEQ2 INV CR T c Hc Hk.
  destruct INV as (ART1 & MI & ST & FRS & SP0 & TF & CPm & CBY & PC & ERR & OUT & LV & PUB & ZR).
  set (inp1 := firstn (Z.to_nat 3) (skipn (Z.to_nat 0) d)) in *.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ulf).
  pose proof (@zo_dinit _ the_zapi_ok) as (TI00 & TO00).
  assert (TI0 : zf_dtin (d_init za) = 0) by (unfold zf_dtin; with_strategy transparent [the_zapi] exact TI00).
  assert (TO0 : zf_dtout (d_init za) = 0) by (unfold zf_dtout; with_strategy transparent [the_zapi] exact TO00).
  pose proof G_n4 as GN4. unfold ZF_MAX in GN4.
  assert (IL1 : Prelim.zlength inp1 = 3).
  { unfold inp1, Prelim.zlength. rewrite length_firstn, length_skipn. unfold Prelim.zlength in G_dlen. flia. }
  assert (CLEN0 : Prelim.zlength (zrepeat 0 cl) = cl) by (unfold zrepeat, Prelim.zlength; rewrite repeat_length; flia).
  assert (DBY : bytes_at bsegs m D (to_bytes d)) by exact (D_bytes m CPm).
  assert (INB1 : bytes_at bsegs m D (to_bytes inp1)).
  { pose proof (bytes_sub m D d 0 3 DBY ltac:(flia) ltac:(flia) ltac:(flia)) as B. rewrite Z.add_0_r in B. exact B. }
  assert (INF1 : Forall (fun b => 0 <= b < 256) inp1) by (unfold inp1; apply forall_sub; exact G_dbytes).
  assert (PUB1 : rw_cells bsegs m (Fr + 32) (zs_pub D (zlength inp1) (zf_dtin (d_init za)) (C + 0) cl (zf_dtout (d_init za)) p1 p2))
    by (rewrite TI0, TO0, Z.add_0_r, IL1; exact PUB).
  assert (OLDB : bytes_at bsegs m (C + 0) (to_bytes (zdrop 0 (zrepeat 0 cl)))) by (rewrite Z.add_0_r; exact CBY).
  pose proof G_Dch as (pd & kd & INd & Dd1 & Dd2).
  pose proof (af_live_range RT AF Σ m pd kd ART1 ltac:(rewrite LV; apply in_or_app; right; exact INd)) as (PD0 & _).
  pose proof (af_live_range RT AF Σ m C cl ART1 ltac:(rewrite LV; apply in_or_app; right; exact G_C)) as (CR0 & CR1 & _).
  rewrite SP0 in CR1.
  assert (CHL : forall e0, In e0 (d_chunks As Aw Ap Ah Ab) -> In e0 (rt_live RT Σ)) by (intros e0 Hin; rewrite LV; apply in_or_app; left; exact Hin).
  pose proof (tf_chunks_apart Σ m As Aw Ap Ah Ab ART1 LV) as CHapart.
  pose proof (tf_chunks_far Σ m As Aw Ap Ah Ab ART1 FRS SP0 LV) as NCF.
  apply (HDEFL Σ PMc (wz TF_RA_D1) (wz spa) gp (wz TP_A) w0 w1 w2 (wz usp) (wz spa) (wz (Fr + 32)) (wz 3) x2 x3 x4 x5 x6 x7
           (wz Fr) (wz P) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) (wz n) (wz (shad P)) (wz 3) w3 w4 w5 w6 F fc m
           (Fr + 32) D (C + 0) (d_chunks As Aw Ap Ah Ab) inp1 (zdrop 0 (zrepeat 0 cl)) (d_init za) cl Z_FULL_FLUSH p1 p2 lo FDO MST
           eq_refl eq_refl eq_refl (or_intror (or_intror eq_refl)) PUB1 ZR CHL (tf_strm_ok Σ m FRS TF) (tf_za_env Σ m ART1 MI ST FRS SP0)
           (lib_of_cpx m CPm) INB1 INF1 ltac:(flia)) with (T := t_emit _ T) (c := c).
  - exists pd, kd. split; [rewrite LV; apply in_or_app; right; exact INd| flia].
  - exact OLDB.
  - exact CLEN0.
  - flia.
  - exists C, cl. split; [rewrite LV; apply in_or_app; right; exact G_C| flia].
  - intros [q j] Hin. cbn [fst snd]. destruct (CHapart (q, j) Hin C cl G_C) as [H|H]; cbn [fst snd] in H; flia.
  - intros [q j] Hin. cbn [fst snd]. destruct (CHapart (q, j) Hin pd kd INd) as [H|H]; cbn [fst snd] in H; flia.
  - pose proof G_CD as GCD. destruct GCD as [X|X]; [right| left]; flia.
  - unfold ZC_MAX. flia.
  - flia.
  - flia.
  - flia.
  - flia.
  - flia.
  - unfold ZA_END_COST, ZF_DEFLC_COST in *. flia.
  - unfold TFS, entry_st in *. exact Hc.
  - intros cf1 (Σ1 & p1' & p2' & Hpost). rewrite DEQ1 in Hpost. destruct Hpost as (Hc1 & (LV1 & FRS1 & SP1 & CRd)).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS & (ART2 & MI2 & WM2 & ST2) & PRES & (CS0 & CS1) & BSL & BSB & TIN & TOUT & PUB2 & ZR1 & OUTB) & Hc1'). clear Hc1.
    destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EUS in ST2, PRES. rewrite FRS in PRES.
    rewrite TI0 in TIN. rewrite TO0 in TOUT.
    destruct (tf_defl_keep Σ m m1 (zrepeat 0 cl) 0 As Aw Ap Ah Ab bs1 ART1 FRS SP0 TF CPm CBY CLEN0 PC ERR OUT LV PRES OUTB ltac:(flia) ltac:(flia))
      as (TF1 & CP1 & PC1 & ERR1 & OUT1 & CBY1 & CLEN1).
    assert (FRS1' : rt_frames RT Σ1 = [(Fr, 2%nat)]) by (rewrite FRS1; exact FRS).
    assert (SP1' : rt_sp0 RT Σ1 = sp00) by (rewrite SP1; exact SP0).
    assert (LV1' : rt_live RT Σ1 = d_chunks As Aw Ap Ah Ab ++ live0) by (rewrite LV1; exact LV).
    set (buf1 := zstore (zrepeat 0 cl) 0 bs1) in *.
    revert Hk. destruct (rc1 =? Z_OK) eqn:RC1; intros Hk.
    +
      apply Z.eqb_eq in RC1. unfold Z_OK in RC1. subst rc1.
      pose proof (af_acc_live RT AF Σ1 m1 C cl ART2 ltac:(rewrite LV1'; apply in_or_app; right; exact G_C)) as (WRC & ACC).
      set (xv := znth buf1 3 mod 256).
      assert (XV : 0 <= xv < 256) by (unfold xv; apply Z.mod_pos_bound; flia).
      assert (RW3 : rw_cells bsegs m1 (C + 3) [C1 (Z_to_bv 8 xv)]).
      { apply tf_rw_C1; [unfold xv; rewrite bv8_norm; apply bytes_at_nth; [exact CBY1| flia]|].
        apply (Zh_kit.wr_at_sub m1 C cl (C + 3) 1 WRC); flia. }
      pose proof (shadow_C3 m1 ACC ltac:(flia)) as SH3.
      destruct (G_liveF C cl G_C) as (GF1 & GF2). pose proof (G_liveL C cl G_C) as GLC.
      pose proof (tf_wE usp spa Fr C P gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS G_C0 W_CL0 W_CLH
                    n xv (D + cn1) (zlength inp1 - cn1) (zf_dtin ds1) (C + 0 + zlength bs1) (cl - zlength bs1) (zf_dtout ds1) p1' p2'
                    t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' (wz (shad P)) t3' t4' t5' t6' F' fc' m1
                    ltac:(flia) XV ltac:(ulf) CR0 ltac:(destruct GF1 as [X|X]; [right| left]; flia) PUB2 RW3 SH3 MI2) as W.
      change (wint 0) with (wz 0) in Hc1'.
      to_cps RT AF W cf1 Hc1' Σ1 MST. intros cf2 Hc2.
      destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & -> & MU2 & WM3 & MI3 & PUB3 & C3') & Hc2'). clear Hc2.
      assert (AG2 : agree_on (fun y => ~ (Fr + 32 <= y < Fr + 80) /\ ~ (C + 3 <= y < C + 4)) m1 m2).
      { apply (agree_of_munch _ _ _ _ MU2). intros y (Y1 & Y2). cbn [outside]. split; [exact Y1| split; [exact Y2| exact I]]. }
      assert (ART3 : ART RT Σ1 m2).
      { apply (af_frame RT AF Σ1 m1 m2 spa ART2); [rewrite SP1'; ulf| | exact WM3]. intros a Ha. apply AG2. rewrite FRS1' in Ha.
        split; intros Hin; apply Ha.
        - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; flia].
        - right; right; left. exists C, cl. split; [rewrite LV1'; apply in_or_app; right; exact G_C| flia]. }
      assert (ST3 : stk bsegs m2 lo spa) by (apply (stk_agree_nw bsegs m1 m2 _ _ ST2); eapply agree_sub; [exact AG2|]; intros y Hy; cbv beta; ulf).
      assert (TF3 : TFI m2).
      { apply (TFI_agree m1 m2 TF1). eapply agree_sub; [exact AG2|]. intros y Hy. cbv beta. unfold TFIF in Hy. pose proof SHLO.
        destruct Hy as [Hy|[Hy|Hy]].
        - split; ulf.
        - split; [flia| destruct GF1 as [X|X]; flia].
        - split; [destruct SEPH as [X|X]; flia| destruct GF2 as [X|X]; flia]. }
      assert (CP3 : agree_on CPX m0 m2).
      { apply (agree_trans _ m0 m1 m2 CP1). eapply agree_sub; [exact AG2|]. intros y Hy. cbv beta. pose proof Hy as (_ & NC & _).
        destruct (cpx_far y Hy) as (N1 & _). split; flia. }
      assert (PC3 : rw_cells bsegs m2 P [C8 (wz cl)]).
      { apply (rw_cells_agree_nw bsegs m1 m2 _ _ PC1). eapply agree_sub; [exact AG2|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. split; ulf. }
      assert (KIO : forall y, in_ranges IO_FP y -> ~ (Fr + 32 <= y < Fr + 80) /\ ~ (C + 3 <= y < C + 4)).
      { intros y Hy. pose proof (client_static_range y (proj1 (IO_img y Hy))). unfold SEGTOP_A in *. split; [flia| pose proof G_Crange as X; unfold SEGTOP_A in X; destruct X as [X|X]; flia]. }
      assert (ERR3 : ERR_rep m2) by (apply (ERR_loc m1 m2 ERR1); intros a Ha; exact (AG2 a (KIO _ Ha))).
      assert (OUT3 : forall so, OUT_rep so m0 -> OUT_rep so m2) by (intros so HO; apply (OUT_loc so m1 m2 (OUT1 so HO)); intros a Ha; exact (AG2 a (KIO _ Ha))).
      assert (B3 : bytes_at bsegs m2 (C + 3) [Z_to_bv 8 ((znth buf1 3 + 1) mod 256)]).
      { pose proof (proj2 (proj1 C3')) as B3. cbn [cells_bytes cbytes] in B3. rewrite app_nil_r in B3. unfold xv in B3. rewrite bv8_succ in B3. exact B3. }
      assert (CBY3 : bytes_at bsegs m2 C (to_bytes (tf_bump buf1))).
      { unfold tf_bump. apply (tf_bump_bytes m1 m2 buf1 _ CLEN1 CBY1); [| exact B3]. eapply agree_sub; [exact AG2|]. intros y (Y1 & Y2). cbv beta. split; [destruct GF1 as [X|X]; flia| exact Y2]. }
      assert (CLEN3 : Prelim.zlength (tf_bump buf1) = cl) by (unfold tf_bump; rewrite zstore_length; exact CLEN1).
      assert (ZR3 : zr_dA R m2 (Fr + 32) (d_chunks As Aw Ap Ah Ab) ds1).
      { apply (zr_dA_frame R m1 m2 (Fr + 32) _ ds1 ZR1). eapply agree_sub; [exact AG2|]. intros y Hy. cbv beta.
        destruct Hy as [Hy|(q & j & Hin & Hy)]; [unfold ZS_PUB, ZS_SIZEOF in Hy; split; [flia| destruct GF1 as [X|X]; flia]|].
        destruct (NCF q j Hin) as (_ & _ & Q3 & _ & _). destruct (CHapart (q, j) Hin C cl G_C) as [Y|Y]; cbn [fst snd] in Y;
          destruct Q3 as [Q3|Q3]; split; flia. }
      set (inp2 := firstn (Z.to_nat (n - 3)) (skipn (Z.to_nat (zf_dtin ds1)) d)) in *.
      assert (IL2 : Prelim.zlength inp2 = n - 3).
      { unfold inp2, Prelim.zlength. rewrite length_firstn, length_skipn. unfold Prelim.zlength in G_dlen. rewrite TIN. flia. }
      assert (INB2 : bytes_at bsegs m2 (D + cn1) (to_bytes inp2)).
      { unfold inp2. replace (zf_dtin ds1) with cn1 by flia. apply bytes_sub; [exact (D_bytes m2 CP3)| flia| flia| flia]. }
      assert (INF2 : Forall (fun b => 0 <= b < 256) inp2) by (unfold inp2; apply forall_sub; exact G_dbytes).
      assert (PUB4 : rw_cells bsegs m2 (Fr + 32) (zs_pub (D + cn1) (zlength inp2) (zf_dtin ds1) (C + zlength bs1) (cl - zlength bs1) (zf_dtout ds1) p1' p2')).
      { replace (zlength inp2) with (n - 3) by flia. replace (C + zlength bs1) with (C + 0 + zlength bs1) by flia. exact PUB3. }
      assert (TO1 : zf_dtout ds1 = zlength bs1) by flia.
      rewrite TO1 in Hk.
      refine (tf_d2_cps Σ1 m2 (tf_bump buf1) (zlength bs1) ds1 As Aw Ap Ah Ab (D + cn1) inp2 p1' p2' ds2 cn2 bs2 rc2
                t0' t1' t2' a2' a3' a4' a5' a6' a7' (wz (n - 3)) (wz 3) t3' t4' t5' t6' F' fc' F0 fs0 EPM FD2 DEQ2 _ _ LV1' PUB4 ZR3 INB2 INF2
                ltac:(flia) _ ltac:(pose proof G_CD as GCD; destruct GCD as [X|X]; [right| left]; flia) ltac:(unfold Prelim.zlength in *; flia) ltac:(unfold ZC_MAX; flia) ltac:(flia) ltac:(flia) ltac:(unfold Prelim.zlength in *; flia) ltac:(flia)
                T cf2 Hc2' Hk).
      * split; [exact ART3|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact FRS1'|]. split; [exact SP1'|].
        split; [exact TF3|]. split; [exact CP3|]. split; [exact CBY3|]. split; [exact CLEN3|]. split; [exact PC3|]. split; [exact ERR3|].
        split; [exact OUT3| unfold ZA_END_COST, ZF_DEFLC_COST in *; flia].
      * unfold ZA_END_COST, ZF_DEFLC_COST in *. flia.
      * exists pd, kd. split; [exact INd| flia].
    +
      assert (NZ0 : rc1 <> 0) by (intros E; subst rc1; discriminate RC1).
      assert (INVX1 : INVX Σ1 m1 buf1 cl).
      { split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact FRS1'|]. split; [exact SP1'|].
        split; [exact TF1|]. split; [exact CP1|]. split; [exact CBY1|]. split; [exact CLEN1|]. split; [exact PC1|]. split; [exact ERR1|].
        split; [exact OUT1|]. split; [exists (d_chunks As Aw Ap Ah Ab); split; [exact LV1'| split; [cbn; flia| exact (d_chunks_pos As Aw Ap Ah Ab)]]|].
        unfold ZA_END_COST, ZF_DEFLC_COST in *. flia. }
      exact (tf_rd1_end Σ1 m1 buf1 rc1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' (wz n) (wz (shad P)) (wz 3) t3' t4' t5' t6' F' fc' F0 fs0
               EPM FD2 (RC_rng _ _ _ _ _ _ _ _ DEQ1) NZ0 INVX1 T cf1 ltac:(unfold TFS; exact Hc1') Hk).
Qed.

(** ** the body: from the stack malloc's return to test_flush's return, every path *)
Lemma tf_body_cps : forall (Σ1 : rts RT) (m2 : mem) (cs0 : list cell) (jc : list byte) (csr : list cell)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 t3 t4 t5 t6 : word) F fc F0 fs0
    (ds1 : DSC the_zapiC) (cn1 : Z) (bs1 : list Z) (rc1 : Z) (ds2 : DSC the_zapiC) (cn2 : Z) (bs2 : list Z) (rc2 : Z),
  PMc = PMfd F0 fs0 -> fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  dc_deflate the_zapiC (firstn (Z.to_nat 3) (skipn (Z.to_nat 0) d)) (d_init za) cl Z_FULL_FLUSH = (ds1, cn1, bs1, rc1) ->
  dc_deflate the_zapiC (firstn (Z.to_nat (n - 3)) (skipn (Z.to_nat (zf_dtin ds1)) d)) ds1 (cl - zlength bs1) Z_FINISH = (ds2, cn2, bs2, rc2) ->
  ART RT Σ1 m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo spa ->
  rt_live RT Σ1 = live0 -> rt_frames RT Σ1 = [(Fr, 2%nat)] -> rt_sp0 RT Σ1 = sp00 ->
  cr0 + ZA_DINIT_COST + ZA_END_COST + ZF_DEFLC_COST + ZF_DEFLC_COST <= rt_credit RT Σ1 -> Z.of_nat (length live0) + 5 <= LIVE_MAX ->
  wr_at bsegs m2 Fr 248 -> wr_at bsegs m2 (shad Fr) 32 ->
  rw_cells bsegs m2 spa cs0 -> Z.of_nat (cells_size cs0) = 16 -> rw_cells bsegs m2 (spa + 16) [CB 8 jc] ->
  rw_cells bsegs m2 (spa + 24) csr -> Z.of_nat (cells_size csr) = usp + -104 - (spa + 24) ->
  rw_cells bsegs m2 (usp + -104) (tf_saved s11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  zhf_statics m2 D n -> 0 <= n < 2^64 -> 0 <= D < 2^64 ->
  agree_on CPX m0 m2 -> bytes_at bsegs m2 C (to_bytes (zrepeat 0 cl)) -> rw_cells bsegs m2 P [C8 (wz cl)] ->
  ERR_rep m2 -> (forall so, OUT_rep so m0 -> OUT_rep so m2) ->
  cpsE bsegs (ASTA RT Σ1 PMc (eq (MS (mkR (wz TF_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
                                   s2 (wz P) (wz C) s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz TF_RA_SM)) fc None m2 (seg_rom bsegs))))
    (evw 2 (if rc1 =? Z_OK
            then (if (rc2 =? Z_OK) || (rc2 =? Z_STREAM_END)
                  then (if d_end the_zapi ds2 =? Z_OK then [] else msg_err NF_deflateEnd (d_end the_zapi ds2))
                  else msg_err NF_deflate2 rc2)
            else msg_err NF_deflate1 rc1))
    (QF (if rc1 =? Z_OK then zstore (tf_bump (zstore (zrepeat 0 cl) 0 bs1)) (zf_dtout ds1) bs2 else zstore (zrepeat 0 cl) 0 bs1)
        (if rc1 =? Z_OK
         then (if (rc2 =? Z_OK) || (rc2 =? Z_STREAM_END) then (if d_end the_zapi ds2 =? Z_OK then zf_dtout ds2 else cl) else cl)
         else cl)).
Proof.
  intros Σ1 m2 cs0 jc csr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 t3 t4 t5 t6 F fc F0 fs0 ds1 cn1 bs1 rc1 ds2 cn2 bs2 rc2
    EPM FD2 DEQ1 DEQ2 ART2 MI2 ST2 LV1 FRS1 SP1 CRED LIVB WF WS LOW0 LSZ0 SLC LOWR LSZR SAV STA N0 D0 CP2 CZ2 PC2 ERR2 OUT2.
  eapply cps_cpsE.
  { exact (tf_head_cps Σ1 m2 cs0 jc csr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 t3 t4 t5 t6 F fc
             ART2 MI2 ST2 LV1 FRS1 SP1 ltac:(unfold ZA_END_COST, ZF_DEFLC_COST in *; lia) LIVB WF WS LOW0 LSZ0 SLC LOWR LSZR SAV
             STA N0 D0 CP2 CZ2 PC2 ERR2 OUT2). }
  intros T c (Σ3 & m7 & As & Aw & Ap & Ah & Ab & p1 & p2 & w0 & w1 & w2 & x2 & x3 & x4 & x5 & x6 & x7 & w3 & w4 & w5 & w6 & F7 & fc7 & Hc & INV & CR3) Hk.
  exact (tf_d1_cps Σ3 m7 As Aw Ap Ah Ab p1 p2 ds1 cn1 bs1 rc1 ds2 cn2 bs2 rc2 w0 w1 w2 x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 F7 fc7 F0 fs0
           EPM FD2 DEQ1 DEQ2 INV ltac:(unfold ZA_END_COST, ZF_DEFLC_COST in *; lia) T c Hc Hk).
Qed.

End TF.

(** ** the model side: flush's instance computes test_flush_pure by the two dc_deflate calls *)
Lemma tf_init_eq : d_init the_zapi = ZApiInstC.zdc_init (-1).
Proof.
  with_strategy transparent [the_zapi] (change (d_init the_zapi) with ZApiInst.zd_init).
  unfold ZApiInst.zd_init, ZApiInstC.zdc_init, ZApiInst.ds0, ZApiInst.dz0, HarnessCompress.dsC, HarnessCompress.dzC,
    HarnessCompress.dinitC, HarnessCompress.dinitC_run, ZApiInst.dinit0, HarnessSmall.dinit_run.
  try change ZIface.Z_DEFAULT_COMPRESSION with (-1).
  reflexivity.
Qed.

Lemma tf_dc_eq : forall inp (x : DSC the_zapiC) ao fl, dc_deflate the_zapiC inp x ao fl = ZApiInstC.zdc_deflate inp x ao fl.
Proof. intros inp x ao fl. with_strategy transparent [the_zapiC] reflexivity. Qed.

Lemma tf_rc_rng : forall inp ds ao fl ds' c bs rc, dc_deflate the_zapiC inp ds ao fl = (ds', c, bs, rc) -> - 2^31 <= rc < 2^31.
Proof.
  intros inp ds ao fl ds' c bs rc H. rewrite tf_dc_eq in H.
  pose proof (ZDeflateRc.zdc_deflate_rc inp ds ao fl) as X. rewrite H in X. exact (ZDeflateRc.drc4_cint rc X).
Qed.

Lemma tf_re_rng : forall ds, - 2^31 <= d_end the_zapi ds < 2^31.
Proof.
  intros ds. with_strategy transparent [the_zapi] (change (d_end the_zapi ds) with (HarnessSmall.dend_rc (ZApiInst.dz_s ds))).
  unfold HarnessSmall.dend_rc. repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    split; vm_compute; first [reflexivity| discriminate| intro H; discriminate H].
Qed.

Lemma tf_init_tot : zf_dtin (d_init the_zapi) = 0 /\ zf_dtout (d_init the_zapi) = 0.
Proof.
  pose proof (@zo_dinit _ the_zapi_ok) as (A & B). unfold zf_dtin, zf_dtout.
  with_strategy transparent [the_zapi] (split; [exact A| exact B]).
Qed.

Lemma tf_pure_eq : forall (d : list Z) (cl : Z) (ds1 : DSC the_zapiC) (cn1 : Z) (bs1 : list Z) (rc1 : Z)
    (ds2 : DSC the_zapiC) (cn2 : Z) (bs2 : list Z) (rc2 : Z),
  dc_deflate the_zapiC (firstn (Z.to_nat 3) (skipn (Z.to_nat 0) d)) (d_init za) cl Z_FULL_FLUSH = (ds1, cn1, bs1, rc1) ->
  dc_deflate the_zapiC (firstn (Z.to_nat (Prelim.zlength d - 3)) (skipn (Z.to_nat (zf_dtin ds1)) d)) ds1 (cl - zlength bs1) Z_FINISH
    = (ds2, cn2, bs2, rc2) ->
  test_flush_pure the_zapiF d cl =
    ((if rc1 =? Z_OK
      then (if (rc2 =? Z_OK) || (rc2 =? Z_STREAM_END)
            then (if d_end the_zapi ds2 =? Z_OK then [] else msg_err NF_deflateEnd (d_end the_zapi ds2))
            else msg_err NF_deflate2 rc2)
      else msg_err NF_deflate1 rc1),
     (if rc1 =? Z_OK
      then (if (rc2 =? Z_OK) || (rc2 =? Z_STREAM_END) then (if d_end the_zapi ds2 =? Z_OK then zf_dtout ds2 else cl) else cl)
      else cl),
     (if rc1 =? Z_OK then zstore (tf_bump (zstore (zrepeat 0 cl) 0 bs1)) (zf_dtout ds1) bs2 else zstore (zrepeat 0 cl) 0 bs1)).
Proof.
  intros d cl ds1 cn1 bs1 rc1 ds2 cn2 bs2 rc2 DEQ1 DEQ2.
  rewrite tf_dc_eq in DEQ1, DEQ2. destruct tf_init_tot as (TI0 & TO0). unfold zf_dtin, zf_dtout in TI0, TO0.
  unfold test_flush_pure.
  change (df_init the_zapiF) with (ZApiInstC.zdc_init (-1)). rewrite <- tf_init_eq.
  change (df_deflate the_zapiF) with ZApiInst.zd_deflate.
  change (df_total_out the_zapiF) with (fun x : ZApiInst.dstream => ZIface.zs_total_out (ZApiInst.dz_z x)).
  cbv beta zeta.
  rewrite ZDeflBridgeF.zd_deflate_zdc.
  replace (ZDeflBridgeF.zd_inp d (d_init the_zapi) 3) with (firstn (Z.to_nat 3) (skipn (Z.to_nat 0) d))
    by (unfold ZDeflBridgeF.zd_inp, ZIface.zfirstn, ZIface.zskipn; rewrite TI0; reflexivity).
  rewrite DEQ1. cbv beta iota zeta. rewrite TO0.
  change (ZIface.zlength bs1) with (Prelim.zlength bs1).
  rewrite ZDeflBridgeF.zd_deflate_zdc.
  replace (ZDeflBridgeF.zd_inp d ds1 (Prelim.zlength d - 3)) with (firstn (Z.to_nat (Prelim.zlength d - 3)) (skipn (Z.to_nat (zf_dtin ds1)) d))
    by reflexivity.
  rewrite DEQ2. cbv beta iota zeta.
  with_strategy transparent [the_zapi] (change (df_end the_zapiF ds2) with (d_end the_zapi ds2)).
  unfold tf_bump, zf_dtout.
  destruct (rc1 =? Z_OK); cbn [negb]; [| reflexivity].
  destruct (rc2 =? Z_OK); destruct (rc2 =? Z_STREAM_END); cbn [negb andb orb]; try reflexivity;
    destruct (d_end the_zapi ds2 =? Z_OK); reflexivity.
Qed.

Lemma tf_clenf : forall n, ZF_MIN <= n <= ZF_MAX -> 126 <= CLENF the_zapiF n <= 4 * n + 126.
Proof.
  intros n Hn. unfold CLENF. change (zf_bound the_zapiF n) with (Deflate.compressBound_m n).
  unfold ZF_MIN, ZF_MAX in Hn. rewrite ZApiOk.cbound_eq by lia. pose proof (BoundArith.cbound_range n ltac:(lia)). lia.
Qed.

Lemma tf_statics_client' : forall x, (0x5f9cc0 <= x < 0x5f9cc8 \/ 0x5f9ce0 <= x < 0x5f9ce8) -> client_static x /\ x < SEGTOP_A.
Proof.
  intros x Hx. split; [split|].
  - (* B twin: the range of CLIENT_STATIC that holds the address is found, not named *)
    unfold in_ranges, CLIENT_STATIC.
    first [ eexists _, _; split; [left; reflexivity| lia]
          | eexists _, _; split; [right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; right; right; left; reflexivity| lia]
          | eexists _, _; split; [right; right; right; right; right; left; reflexivity| lia] ].
  - intros (a & b & Hin & Hab). unfold RT_STATIC in Hin. cbn in Hin.
    repeat (destruct Hin as [E|Hin]; [inversion E; subst; lia|]). destruct Hin.
  - unfold SEGTOP_A. lia.
Qed.

Lemma tf_rw_at : forall (m : mem) a a' cs, rw_cells bsegs m a cs -> a = a' -> rw_cells bsegs m a' cs.
Proof. intros m a a' cs H <-. exact H. Qed.

Lemma cpsE_use : forall P evs Q T c, cpsE bsegs P evs Q -> P c -> (forall c', Q c' -> rz bsegs c' T) -> rz bsegs c (t_emit evs T).
Proof. intros P evs Q T c H HP HQ. exact (H T c HP HQ). Qed.

(** ** test_flush: rtest_flush_cpsA over flush's instance *)
Section Main.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (IO_FP : list (Z * Z)).
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis NEEDS : zf_needs RT OUT_rep ERR_rep IO_FP.
Hypothesis SM2 : stack_malloc_contract RT 2.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variable R : zrepsA.
Hypothesis HDINIT : deflateInit_cpsA RT R.
Hypothesis HDEFL : deflate_cpsF RT R.
Hypothesis HDEND : deflateEnd_cpsF RT R.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHF_TEST_STACK, ZA_STACK in *; lia.

Theorem rtest_flush_proofF : rtest_flush_cpsA the_zapiF RT OUT_rep ERR_rep IO_FP.
Proof.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C P D n cl d lo.
  intros FD2 -> -> TP Gn Gdl Gdb Gcl STA DBY D0 INN CBY C0 INC EP PC HSO SEPCD SEPPC ER0 ENV LIB LIVB CRED.
  destruct (dc_deflate the_zapiC (firstn (Z.to_nat 3) (skipn (Z.to_nat 0) d)) (d_init za) cl Z_FULL_FLUSH) as [[[ds1 cn1] bs1] rc1] eqn:DEQ1.
  destruct (dc_deflate the_zapiC (firstn (Z.to_nat (n - 3)) (skipn (Z.to_nat (zf_dtin ds1)) d)) ds1 (cl - zlength bs1) Z_FINISH)
    as [[[ds2 cn2] bs2] rc2] eqn:DEQ2.
  destruct (test_flush_pure the_zapiF d cl) as [[msg clen'] buf] eqn:TFP.
  rewrite (tf_pure_eq d cl ds1 cn1 bs1 rc1 ds2 cn2 bs2 rc2 DEQ1 ltac:(rewrite Gdl; exact DEQ2)) in TFP.
  injection TFP as Emsg Eclen Ebuf.
  intros T c Hc Hk.
  destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRN & IOS0).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc. rewrite TP in Hc.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_live_range RT AF Σ m C cl ART0 INC) as (PC0 & PC1 & PC2).
  pose proof INN as (pd & kd & INd & Dd1 & Dd2).
  pose proof (af_live_range RT AF Σ m pd kd ART0 INd) as (PD0 & PD1 & PD2).
  pose proof (tf_clenf n Gn) as CLB. rewrite <- Gcl in CLB.
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m ART0).
  pose proof (zfn_fprintf _ _ _ _ NEEDS) as NEEDS_FP.
  assert (HSA : forall (Σ' : rts RT) (m' : mem), ART RT Σ' m' -> acc bsegs m' STDERR_VAR 8) by exact (zfn_stderr_acc _ _ _ _ NEEDS).
  assert (IOSSP' : forall (Σ' : rts RT) (m' : mem), ART RT Σ' m' ->
            agree_on (fun x => aclient (rt_live RT Σ) [] usp x /\ ~ (C <= x < C + cl) /\ ~ (P <= x < P + 8) /\ outside IO_FP x) m m' -> io_ssp m').
  { intros Σ' m' A' AG'. apply (io_ssp_pres_fp ([(C, C + cl); (P, P + 8)] ++ IO_FP) (rt_live RT Σ) [] usp m m'); [| exact IOS0| exact (AF_DRV Σ' m' A')|].
    - intros x Hx. cbn [app outside]. split; [| split].
      + clear - Hx PC2 PC1 SP0R. unfold D_iface.SSP_GUARD, SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
      + rewrite EP. clear - Hx LOR LOW SP0W. unfold D_iface.SSP_GUARD in *. ul.
      + apply outside_of_not_in. intros Hio. destruct (IO_img x Hio) as (_ & ND & _). apply ND. right; left. exact Hx.
    - intros a Ha Ho. apply AG'. cbn [app outside] in Ho. split; [exact Ha|]. exact Ho. }
  assert (LO0 : 0x7fff7f800000 <= lo) by (clear - LOW SP0W; ul).
  assert (DIC : ZA_DINIT_COST <= ZF_DINIT_COST) by (vm_compute; first [discriminate| intro H; discriminate H]).
  assert (DFC : 256 <= ZF_DEFL_COST ZF_MAXN) by (vm_compute; first [discriminate| intro H; discriminate H]).
  (* from the stack malloc call to the return *)
  assert (MID : forall (spa : Z) (m1 : mem) (a1' : word) (csl csr : list cell) (jsl : list byte),
            usp + -144 <= spa <= usp + -128 -> spa mod 32 = 0 -> agree_on (fun y => y < spa \/ usp <= y) m m1 -> wmono bsegs m m1 ->
            mem_inv bsegs m1 -> stk bsegs m1 lo spa ->
            rw_cells bsegs m1 spa csl -> Z.of_nat (cells_size csl) = 16 -> rw_cells bsegs m1 (spa + 16) [CB 8 jsl] ->
            rw_cells bsegs m1 (spa + 24) csr -> Z.of_nat (cells_size csr) = usp + -104 - (spa + 24) ->
            rw_cells bsegs m1 (usp + -104) (tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
            forall cf, ASTA RT Σ (PMfd F0 fs0) (eq (entry_st (wz TF_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa)
                                            (wz 192) a1' (wz 1) a3 a4 a5 a6 a7 s2 (wz P) (wz C) s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6
                                            F fc (e_stack_malloc 2) m1)) cf ->
            rz bsegs cf (t_emit (evw 2 msg) T)).
  { intros spa m1 a1' csl csr jsl SPA1 SPA2 AG1 WM1 MI1 ST1 LOW0 LSZ0 SLOT LOWR LSZR SAV cf Hcf.
    assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; clear - SPA1 LOR LOW SP0W SP0R SPT; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 spa ART0 ltac:(clear - SPA1 LOR LOW; ul)); [| exact WM1].
      intros a Ha. apply AG1. destruct (Z_lt_le_dec (bv_unsigned a) spa) as [H|H]; [left; exact H|].
      destruct (Z_lt_le_dec (bv_unsigned a) usp) as [H'|H']; [exfalso; apply Ha; left; clear - H H' SPT; ul| right; exact H']. }
    eapply (cps_realizes bsegs _ _ _ cf).
    { eapply (SM2 Σ (PMfd F0 fs0) (wz TF_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 192) a1' (wz 1) a3 a4 a5 a6 a7
                s2 (wz P) (wz C) s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6 F fc m1 lo (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0)); try reflexivity.
      - right; left; reflexivity.
      - rewrite FRN. cbn. unfold FRAMES_MAX. lia.
      - clear - CRED DFC. unfold ZHF_TF_COST, ZF_DINIT_COST, ZF_BLK_COST, ZA_END_COST in *. lia.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUS. split; [exact ST1|]. split; [exact LOW|]. split; [clear - SPA1 LOR; ul|]. split; [clear - SPA1 SPT; ul|].
        clear - SPA2. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & CR1 & FP0 & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2'). clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & fc2 & ->).
    rewrite EUS in ST2, PR2. rewrite FRN in FRS1.
    change (fs_size 2) with 256 in WF2, WS2. change (256 - 8) with 248 in WF2. change (256 / 8) with 32 in WS2.
    assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FR1' & _ & FRA). change (fs_size 2) with 256 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_align RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FSEG).
    pose proof (af_frames_hi RT AF Σ1 m2 Fr 2 ART2 INF) as FPL. change (fs_size 2) with 256 in FPL.
    pose proof (af_fshadow_apart RT AF Σ1 m2 Fr 2 ART2 INF) as (FSA & _). change (fs_size 2) with 256 in FSA.
    rewrite (shad_add Fr 256) in FSA by (clear - F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in FSA.
    assert (GLVF : forall p k, In (p, k) (rt_live RT Σ) -> (Fr + 256 <= p \/ p + k <= Fr) /\ (p + k <= shad Fr \/ shad Fr + 32 <= p)).
    { intros p k Hin. rewrite <- LV1 in Hin. split; [exact (FRA p k Hin)| exact (FSA p k Hin)]. }
    assert (GLVL : forall p k, In (p, k) (rt_live RT Σ) -> p + k <= lo).
    { intros p k Hin. destruct (af_live_range RT AF Σ m p k ART0 Hin) as (_ & R1 & _). clear - R1 LOW. lia. }
    assert (AGC2 : forall (Q : Z -> Prop), (forall y, Q y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y) -> agree_on Q m1 m2).
    { intros Q H. exact (agree_of_pres _ _ _ _ _ _ PR2 H). }
    assert (AG02 : forall (Q : Z -> Prop), (forall y, Q y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y /\ (y < spa \/ usp <= y)) -> agree_on Q m m2).
    { intros Q H. apply (agree_trans _ m m1 m2); [eapply agree_sub; [exact AG1|]; intros y Hy; exact (proj2 (H y Hy))| apply AGC2; intros y Hy; exact (proj1 (H y Hy))]. }
    assert (LOW2 : rw_cells bsegs m2 spa csl) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOW0); apply AGC2; intros y Hy; left; clear - Hy SPA1 SPT LSZ0; ul).
    assert (SLOT2 : rw_cells bsegs m2 (spa + 16) [CB 8 jsl]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ SLOT); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; clear - Hy SPA1 SPT; ul).
    assert (LOWR2 : rw_cells bsegs m2 (spa + 24) csr) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOWR); apply AGC2; intros y Hy; left; clear - Hy SPA1 SPT LSZR; ul).
    assert (SAV2 : rw_cells bsegs m2 (usp + -104) (tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV). apply AGC2. intros y Hy. unfold tf_saved in Hy. cbn [cells_size csize Nat.add] in Hy. left. clear - Hy SPA1 SPT; ul. }
    assert (CBY2 : bytes_at bsegs m2 C (to_bytes (zrepeat 0 cl))).
    { apply (D_kit.bytes_at_agree bsegs m m2 _ _ CBY). apply AG02. intros y Hy. unfold to_bytes, zrepeat in Hy. rewrite length_map, repeat_length in Hy.
      split; [right; right; left; exists C, cl; split; [exact INC| clear - Hy CLB; lia]| left; clear - Hy CLB PC1 SPA1 LOW LOR; ul]. }
    assert (PC2' : rw_cells bsegs m2 P [C8 (wz cl)]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ PC). apply AG02. intros y Hy. cbn [cells_size csize Nat.add] in Hy.
      rewrite EP in Hy. split; [left; clear - Hy SPA1 SPT; ul| right; clear - Hy; lia]. }
    assert (STA2 : zhf_statics m2 D n).
    { destruct STA as (S1 & S2). split.
      - apply (rw_cells_agree_nw bsegs m m2 _ _ S1). apply AG02. intros y Hy. cbn [cells_size csize Nat.add] in Hy. unfold ZHF_DATA_A in Hy.
        destruct (tf_statics_client' y ltac:(lia)) as (CS & LT). split; [right; left; exact CS| left; clear - LT SPA1 LOR LOW SP0W; ul].
      - apply (rw_cells_agree_nw bsegs m m2 _ _ S2). apply AG02. intros y Hy. cbn [cells_size csize Nat.add] in Hy. unfold ZHF_DATALEN_A in Hy.
        destruct (tf_statics_client' y ltac:(lia)) as (CS & LT). split; [right; left; exact CS| left; clear - LT SPA1 LOR LOW SP0W; ul]. }
    assert (CP2 : agree_on (fun x => aclient (rt_live RT Σ) [] usp x /\ ~ (C <= x < C + cl) /\ ~ (P <= x < P + 8) /\ outside IO_FP x) m m2).
    { apply AG02. intros y (Hy & _ & _). rewrite FRN. split; [apply (aclient_mono _ _ _ _ _ _ _ Hy); [auto| auto| clear - SPA1; lia]|].
      destruct Hy as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
      - right; clear - H; lia.
      - left. pose proof (client_static_range y H). clear - H0 SPA1 LOR LOW SP0R; ul.
      - destruct (af_live_range RT AF Σ m p k ART0 Hin) as (_ & R1 & _). left. clear - H R1 SPA1 LOW LOR; ul.
      - destruct Hin.
      - destruct Hin. }
    assert (ER2 : ERR_rep m2).
    { apply (ERR_loc m m2 ER0). intros a Ha. apply (AG02 (in_ranges IO_FP)); [| exact Ha]. intros y Hy. pose proof (IO_img y Hy) as (CS & _).
      split; [right; left; exact CS| left; pose proof (client_static_range y CS); clear - H SPA1 LOR LOW SP0R; ul]. }
    assert (OU2 : forall so, OUT_rep so m -> OUT_rep so m2).
    { intros so H0. apply (OUT_loc so m m2 H0). intros a Ha. apply (AG02 (in_ranges IO_FP)); [| exact Ha]. intros y Hy. pose proof (IO_img y Hy) as (CS & _).
      split; [right; left; exact CS| left; pose proof (client_static_range y CS); clear - H SPA1 LOR LOW SP0R; ul]. }
    assert (SP0W' : 0x7fff80000000 <= rt_sp0 RT Σ <= USTACK_TOP) by (split; [exact SP0W| exact (proj2 SP0R)]).
    assert (FLO : Fr + 256 <= lo) by (clear - FR1' LOW; lia).
    assert (GC0 : 0 <= C < 2^64) by (clear - PC0 PC1 SP0R CLB; ul).
    assert (GDR : D + n <= 0x10000 \/ SEGTOP_A <= D) by (clear - PD2 Dd1 Dd2; lia).
    assert (GCR0 : 0 <= rt_credit RT Σ - ZHF_TF_COST) by (clear - CRED; lia).
    assert (GCL : 0 <= cl < 2^31) by (clear - CLB Gn; unfold ZF_MIN, ZF_MAX in *; lia).
    assert (GCL11 : 11 <= cl) by (clear - CLB; lia).
    assert (GN4 : 4 <= n <= ZF_MAX) by (clear - Gn; unfold ZF_MIN in *; lia).
    assert (N64 : 0 <= n < 2^64) by (clear - Gn; unfold ZF_MIN, ZF_MAX in *; lia).
    assert (D64 : 0 <= D < 2^64) by (clear - D0 Dd1 Dd2 PD1 SP0R Gn; unfold ZF_MIN, ZF_MAX in Gn; ul).
    assert (CRB : rt_credit RT Σ - ZHF_TF_COST + ZA_DINIT_COST + ZA_END_COST + ZF_DEFLC_COST + ZF_DEFLC_COST <= rt_credit RT Σ1).
    { rewrite CR1. clear - CRED DIC DFC. unfold ZHF_TF_COST, ZA_END_COST, ZF_DEFLC_COST in *. lia. }
    pose proof (PMfd_fdfs_only F0 fs0) as FDO. pose proof (PMfd_mat_stable F0 fs0) as MST.
    pose proof tf_rc_rng as RC_rng. pose proof tf_re_rng as RE_rng.
    subst msg.
    eapply cpsE_use.
    { eapply tf_body_cps with (RT := RT) (PMc := PMfd F0 fs0) (gp := gp) (s11 := s11) (usp := usp) (spa := spa) (lo := lo) (Fr := Fr)
        (C := C) (P := P) (sp00 := rt_sp0 RT Σ) (c10 := s10) (c9 := s9) (c8 := s8) (c7 := s7) (c6 := s6) (c5 := s5) (c4 := s4) (c3 := s3)
        (c2 := s2) (c1 := s1) (c0 := s0) (cra := ra) (m0 := m) (live0 := rt_live RT Σ) (cl := cl) (cr0 := rt_credit RT Σ - ZHF_TF_COST)
        (OUT_rep := OUT_rep) (ERR_rep := ERR_rep) (IO_FP := IO_FP) (R := R) (D := D) (n := n) (d := d)
        (Σ1 := Σ1) (m2 := m2) (cs0 := csl) (jc := jsl) (csr := csr) (F0 := F0) (fs0 := fs0)
        (ds1 := ds1) (cn1 := cn1) (bs1 := bs1) (rc1 := rc1) (ds2 := ds2) (cn2 := cn2) (bs2 := bs2) (rc2 := rc2).
      all: try eassumption.
      all: try reflexivity. }
    { exact Hc2'. }
    intros cf3 (Σ' & lk & HA & LVq & LNq & LPq & FRq & SPq & CRq). apply Hk. exists Σ', lk, (wz 0).
    subst clen' buf.
    split.
    { apply (ASTA_conseq RT Σ' _ _ _ cf3 HA). intros ms (m' & RS & AFT & CPF & CBY' & PC' & ER' & OU'). exists m'. rewrite ESP, TP.
      split; [exact RS|]. split; [exact AFT|]. split.
      - intros a Ha Ho. apply CPF; [rewrite FRN in Ha; exact Ha| exact Ho].
      - split; [exact CBY'|]. split; [exact PC'|]. split; [exact ER'| exact OU']. }
    split; [exact LVq|]. split; [exact LNq|]. split; [exact LPq|]. split; [exact FRq|]. split; [exact SPq| exact CRq]. }
  (* the prologue: tf_wA0 / tf_wA16 by the stack alignment *)
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - SPA; Z.div_mod_to_equations; lia).
  destruct A32 as [A32|A32].
  - pose proof (tf_wA0 usp lo C P ra gp (wz TP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(clear - LOR; ul) LO0 ltac:(clear - SPT; ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ (PMfd_mat_stable F0 fs0). intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & j1 & j2 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([C8 (wz 0); CB 8 j1; CB 8 j2] ++ tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([C8 (wz 0); CB 8 j1] ++ [CB 8 j2] ++ [] ++ tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    assert (FRb' : rw_cells bsegs m1 (usp + -128 + 16) [CB 8 j2]) by (apply (tf_rw_at m1 _ _ _ FRb); cbn; lia).
    assert (FRc' : rw_cells bsegs m1 (usp + -128 + 24) []) by (apply (tf_rw_at m1 _ _ _ FRc); cbn; lia).
    assert (FR1' : rw_cells bsegs m1 (usp + -104) (tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) by (apply (tf_rw_at m1 _ _ _ FR1); cbn; lia).
    exact (MID (usp + -128) m1 a1' [C8 (wz 0); CB 8 j1] [] j2 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)
             ltac:(apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [clear - Hy; lia| exact I])
             WM1 MI1 ST1 FRa ltac:(reflexivity) FRb' FRc' ltac:(cbn; lia) FR1' cf1 Hc1').
  - pose proof (tf_wA16 usp lo C P ra gp (wz TP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(clear - LOR; ul) LO0 ltac:(clear - SPT; ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ (PMfd_mat_stable F0 fs0). intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & jg0 & jg1 & j1 & j2 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([CB 8 jg0; CB 8 jg1; C8 (wz 0); CB 8 j1; CB 8 j2] ++ tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([CB 8 jg0; CB 8 jg1] ++ [C8 (wz 0)] ++ [CB 8 j1; CB 8 j2] ++ tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    assert (FRb0 : rw_cells bsegs m1 (usp + -144 + 16) [C8 (wz 0)]) by (apply (tf_rw_at m1 _ _ _ FRb); cbn; lia).
    (* B: here the fake frame's slot 16(s1) is the cell the prologue zeroed *)
    destruct (rw_cells_forget bsegs m1 _ _ FRb0) as (jz & FRb'). cbn [cells_size csize Nat.add] in FRb'.
    assert (FRc' : rw_cells bsegs m1 (usp + -144 + 24) [CB 8 j1; CB 8 j2]) by (apply (tf_rw_at m1 _ _ _ FRc); cbn; lia).
    assert (FR1' : rw_cells bsegs m1 (usp + -104) (tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) by (apply (tf_rw_at m1 _ _ _ FR1); cbn; lia).
    exact (MID (usp + -144) m1 a1' [CB 8 jg0; CB 8 jg1] [CB 8 j1; CB 8 j2] jz ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)
             ltac:(apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [clear - Hy; lia| exact I])
             WM1 MI1 ST1 FRa ltac:(reflexivity) FRb' FRc' ltac:(cbn; lia) FR1' cf1 Hc1').
Qed.

End Main.

(*                      (             ,     ;            ,    ): the pure and frame facts the AU arm-5 (OP_DEF_TUNE) proof
   composes with, D17b/DUAU/Tr2/Pf/AU_A05_lib.v. Each an     restatement with its source named:
   - the seven reads on the model (this seat's U_A05_proof.v u5_ds / u5_sim / u5_reads_sim, over A_hsiteS.u8DA,
     A_hsiteA.u8_simA, ArmKitM1A.boundedDA and A_hsiteA.choiceDA);
   - the def_tune line (U_A05_proof.v tune_lineU, the format Printf_zfmts.ZF_def_tune_g at AddrAU.d___str__46);
   - A_ksiteS.mfA as ArmKit25A.mf (the two records have the same fields);
   - the op word's store into target_run's scratch word s1 + A_SCR3 (arm 5's `sd s6,360(s1)`): its cell, and the slots /
     scratch across the store (no 11-15 twin: in 11-15 the op word lived in dsl_step's frame);
   - closeVS5:          's ArmTopKitA v2 closeVS (cut from          's AU_A25 helpers) over the five laws an arm row
     takes (acct_post_r2's lr_frame_lawA / lr_vm_lawA / gs_frame_lawA / aci_file_factA / aci_buf_factA) in place of
     AsanLawsA_r2.asan_lawsA_r2, the hypothesis set of          's AU_A21 row proof. Offered to           for v3. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM1A A_ksiteS A_cstrWA ArmTopKitA ASpKit ASpKitB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 acct_post_r2 dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A05_walkF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.   (* mf, prstep, dkeepA_* *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** the seven reads on the model (U_A05_proof.v l.83-166, over u8DA)  *)
(* ===================================================================== *)
Fixpoint u5_dsA (d : DS) (n : nat) : DS := match n with O => d | S n' => snd (u8DA (u5_dsA d n')) end.
Lemma u5_dsA_S : forall d n, u5_dsA d (S n) = snd (u8DA (u5_dsA d n)). Proof. reflexivity. Qed.
Lemma u5_dsA_0 : forall d, u5_dsA d 0 = d. Proof. reflexivity. Qed.
#[local] Arguments u5_dsA : simpl never.

Fixpoint u5_vsA (c : vmc) (n : nat) : vmc := match n with O => c | S n' => set_pc (u5_vsA c n') (u8_pc (u5_vsA c n')) end.

Lemma mf_of_mfA : forall k (d d' : DS), A_ksiteS.mfA k d d' -> mf k d d'.
Proof. intros k d d' []. constructor; assumption. Qed.

Lemma u5_simA : forall hp PAY CFG (d : DS) c n, vm_rel hp PAY CFG d c -> vm_wf d ->
  vm_rel hp PAY CFG (u5_dsA d n) (u5_vsA c n) /\ vm_wf (u5_dsA d n) /\ A_hsiteA.dkeepA d (u5_dsA d n) /\ mf 0 d (u5_dsA d n)
  /\ (dinv d -> dinv (u5_dsA d n))
  /\ fst (u8DA (u5_dsA d n)) = u8_val (u5_vsA c n) (to_bytes (d_prog d)).
Proof.
  intros hp PAY CFG d c n R W. pose proof (vw_cur _ W) as CUR. induction n as [|n IH].
  - rewrite u5_dsA_0. cbn [u5_vsA]. split; [exact R|]. split; [exact W|]. split; [apply dkeepA_refl|].
    split; [apply mf_refl; lia|]. split; [intros D; exact D|].
    exact (proj1 (u8_simA hp PAY CFG d c R W)).
  - destruct IH as (Rn & Wn & Kn & Mn & Dn & _).
    pose proof (u8_simA hp PAY CFG (u5_dsA d n) (u5_vsA c n) Rn Wn) as (_ & R1 & W1 & K1).
    pose proof (u8D_prstep (u5_dsA d n)) as PS. pose proof (vw_cur _ Wn) as CURn.
    rewrite u5_dsA_S. change (u5_vsA c (S n)) with (set_pc (u5_vsA c n) (u8_pc (u5_vsA c n))).
    assert (PR : d_prog (snd (u8DA (u5_dsA d n))) = d_prog d).
    { destruct K1 as (P1 & _). destruct Kn as (P2 & _). congruence. }
    split; [exact R1|]. split; [exact W1|]. split; [eapply dkeepA_trans; [exact Kn| exact K1]|].
    split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact Mn| apply prstep_mf; [exact PS| lia]| lia| lia]|].
    split; [intros D; eapply prstep_dinv; [exact PS| lia| exact (Dn D)]|].
    pose proof (u8_simA hp PAY CFG _ _ R1 W1) as (V1 & _). rewrite PR in V1. exact V1.
Qed.

(** the arm's four model reads in u8 terms (boundedDA 258 = two u8 mod 259; choiceDA 128 = one u8 mod 128) *)
Lemma u5_boundedA : forall (d : DS), ArmKitM1A.boundedDA 258 d =
  ((Z.to_N (fst (u8DA d) + 256 * fst (u8DA (snd (u8DA d)))) mod 259)%N, snd (u8DA (snd (u8DA d)))).
Proof.
  intros d. unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA. destruct (u8DA d) as [a d1]. cbn [fst snd].
  destruct (u8DA d1) as [b d2]. cbn [fst snd]. reflexivity.
Qed.
Lemma u5_choiceA : forall (d : DS), choiceDA 128 d = ((Z.to_N (fst (u8DA d)) mod 128)%N, snd (u8DA d)).
Proof. intros d. unfold choiceDA. destruct (u8DA d) as [a d1]. reflexivity. Qed.

Lemma u5_bounded_dsA : forall (d : DS) k, ArmKitM1A.boundedDA 258 (u5_dsA d k) =
  ((Z.to_N (fst (u8DA (u5_dsA d k)) + 256 * fst (u8DA (u5_dsA d (S k)))) mod 259)%N, u5_dsA d (S (S k))).
Proof. intros d k. rewrite u5_boundedA, !u5_dsA_S. reflexivity. Qed.
Lemma u5_choice_dsA : forall (d : DS) k, choiceDA 128 (u5_dsA d k) = ((Z.to_N (fst (u8DA (u5_dsA d k))) mod 128)%N, u5_dsA d (S k)).
Proof. intros d k. rewrite u5_choiceA, u5_dsA_S. reflexivity. Qed.

Lemma u5_reads_simA : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  snd (choiceDA 128 (snd (ArmKitM1A.boundedDA 258 (snd (ArmKitM1A.boundedDA 258 (snd (ArmKitM1A.boundedDA 258 (u5_dsA d 0))))))))
    = u5_dsA d 7
  /\ Z.of_N (fst (ArmKitM1A.boundedDA 258 (u5_dsA d 0)))
       = AU_A05_walkF.au5_good (u8_val (u5_vsA c 0) P) (u8_val (u5_vsA c 1) P)
  /\ Z.of_N (fst (ArmKitM1A.boundedDA 258 (snd (ArmKitM1A.boundedDA 258 (u5_dsA d 0)))))
       = AU_A05_walkF.au5_good (u8_val (u5_vsA c 2) P) (u8_val (u5_vsA c 3) P)
  /\ Z.of_N (fst (ArmKitM1A.boundedDA 258 (snd (ArmKitM1A.boundedDA 258 (snd (ArmKitM1A.boundedDA 258 (u5_dsA d 0)))))))
       = AU_A05_walkF.au5_good (u8_val (u5_vsA c 4) P) (u8_val (u5_vsA c 5) P)
  /\ 1 + Z.of_N (fst (choiceDA 128 (snd (ArmKitM1A.boundedDA 258 (snd (ArmKitM1A.boundedDA 258
                   (snd (ArmKitM1A.boundedDA 258 (u5_dsA d 0)))))))))
       = AU_A05_walkF.au5_chain (u8_val (u5_vsA c 6) P).
Proof.
  intros hp PAY CFG d c R W P.
  assert (S : forall n, fst (u8DA (u5_dsA d n)) = u8_val (u5_vsA c n) P)
    by (intros n; destruct (u5_simA hp PAY CFG d c n R W) as (_ & _ & _ & _ & _ & X); exact X).
  (* rewrites only: the kernel must not convert nested u8DA terms *)
  rewrite u5_bounded_dsA. cbn [fst snd]. rewrite u5_bounded_dsA. cbn [fst snd]. rewrite u5_bounded_dsA. cbn [fst snd].
  rewrite u5_choice_dsA. cbn [fst snd].
  rewrite !S.
  pose proof (u8_val_range (u5_vsA c 0) P). pose proof (u8_val_range (u5_vsA c 1) P). pose proof (u8_val_range (u5_vsA c 2) P).
  pose proof (u8_val_range (u5_vsA c 3) P). pose proof (u8_val_range (u5_vsA c 4) P). pose proof (u8_val_range (u5_vsA c 5) P).
  pose proof (u8_val_range (u5_vsA c 6) P).
  unfold AU_A05_walkF.au5_good, AU_A05_walkF.au5_chain.
  split; [reflexivity|].
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
Qed.

(** V's record after the reads keeps all but the cursor *)
Lemma u5_vsA_keep : forall c n, mv_arena (u5_vsA c n) = mv_arena c /\ mv_h (u5_vsA c n) = mv_h c
  /\ mv_frame_end (u5_vsA c n) = mv_frame_end c /\ mv_prog (u5_vsA c n) = mv_prog c /\ mv_prog_len (u5_vsA c n) = mv_prog_len c.
Proof. intros c n. induction n as [|n IH]; [repeat split| cbn [u5_vsA]; exact IH]. Qed.
Lemma u5_pwsA : forall c n, pws (u5_vsA c n) = pws c.
Proof. intros c n. unfold pws. rewrite (proj1 (proj2 (u5_vsA_keep c n))). reflexivity. Qed.
Lemma u5_preA : forall vA c P n, u8_pre vA c P -> u8_pre vA (u5_vsA c n) P.
Proof. intros vA c P n H. induction n as [|n IH]; [exact H| cbn [u5_vsA]; apply u8_pre_next; exact IH]. Qed.
Lemma u5_vsA_S : forall c n, u5_vsA c (S n) = set_pc (u5_vsA c n) (u8_pc (u5_vsA c n)). Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** the def_tune line (U_A05_proof.v l.228-244; dsl.c:968)           *)
(* ===================================================================== *)
Definition tune_lineA (g l n c r : Z) : list Z :=
  s"def_tune g=" ++ sdecZ g ++ s" l=" ++ sdecZ l ++ s" n=" ++ sdecZ n ++ s" c=" ++ sdecZ c ++ s" rc=" ++ sdecZ r ++ nl.
Lemma udigits_aux_length5 : forall f v, (List.length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux List.length]; [lia|].
  destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length5 : forall v, (1 <= List.length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [List.length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [List.length]. pose proof (udigits_aux_length5 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length5 : forall v, (1 <= List.length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length5 (- v)). pose proof (udecZ_length5 v). destruct (v <? 0); cbn [List.length]; lia. Qed.
Lemma tune_lineA_len : forall g l n c r, 1 <= zlength (tune_lineA g l n c r) <= 239.
Proof.
  intros g l n c r. unfold tune_lineA, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length5 g) as L1. pose proof (sdecZ_length5 l) as L2. pose proof (sdecZ_length5 n) as L3.
  pose proof (sdecZ_length5 c) as L4. pose proof (sdecZ_length5 r) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ g). generalize dependent (sdecZ l). generalize dependent (sdecZ n). generalize dependent (sdecZ c).
  generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma tune_lineA_bytes : forall g l n c r, Forall (fun ch => 0 <= ch < 256) (tune_lineA g l n c r).
Proof.
  intros g l n c r. unfold tune_lineA, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma tune_lineA_renders : forall g l n c r, -2^31 <= g < 2^31 -> -2^31 <= l < 2^31 -> -2^31 <= n < 2^31 ->
  -2^31 <= c < 2^31 -> -2^31 <= r < 2^31 ->
  renders ZF_def_tune_g [PA_i g; PA_i l; PA_i n; PA_i c; PA_i r] (tune_lineA g l n c r).
Proof. intros. unfold tune_lineA, nl. apply U_zlinesD.zline_def_tune; assumption. Qed.
(** the format is PenvA's row at AddrAU.d___str__46 *)
Lemma fmt_static_def_tuneA : note_siteA_r2.fmt_staticA AddrAU.d___str__46 ZF_def_tune_g = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_calls_def_tuneA : forall g l n c r,
  fp_calls (List.length ZF_def_tune_g) ZF_def_tune_g [PA_i g; PA_i l; PA_i n; PA_i c; PA_i r] = [].
Proof. intros. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** the op word's store at s1 + A_SCR3 (arm 5's `sd s6,360(s1)`)     *)
(* ===================================================================== *)
Lemma rw_cells_C8_CB8A : forall (m : mem) A (w : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
  exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j].
Proof.
  intros m A w ((WF & BA) & WR). exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w)).
  split; [split|].
  - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell_wf]. split; [|exact I].
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w)). exact I.
  - exact BA.
  - exact WR.
Qed.

Section Store.
  Context {rc : runConstT}.

  (** the slot runs (s1 + 0 .. 112, 176 .. 232, 240 .. 360, 368 .. 480) miss the op word [s1 + 360, s1 + 368) *)
  Lemma pslotsA_store : forall F (m m' : mem), munch [(ac_s1 F + 360, ac_s1 F + 368)] m m' -> wmono psegs m m' ->
    pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' MU WM (sl & SC & R1 & R2 & R3 & R4).
    pose proof (ASpFrame.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    exists sl. split; [exact SC|]. unfold slots_cellsA in *.
    unfold ASpFrame.A_SLOT_RUN1, ASpFrame.A_SLOT_RUN2, ASpFrame.A_SLOT_RUN3, ASpFrame.A_SLOT_RUN4 in *.
    split; [| split; [| split]]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
      rewrite ?Z1, ?Z2, ?Z3, ?Z4; cbn [disjoint_from]; (split; [lia| exact I]).
  Qed.

  (** target_run's scratch across the store: SCR3 is the stored C8 word as CB 8; the rest (other words, the locals band
      in the fake frame, the shadow) lies apart from it *)
  Lemma pscratchA_store : forall F (m m' : mem) (w : word), actx_siteA F -> ac_s1 F = ac_sp F ->
    munch [(ac_s1 F + 360, ac_s1 F + 368)] m m' -> wmono psegs m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
    pscratchA F m -> pscratchA F m'.
  Proof.
    intros F m m' w AS S1 MU WM C3
           ((j1 & C1) & (j2 & C2) & (j3 & C3o) & (j4 & C4) & (j5 & C5) & FB & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof AS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (IH0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (FRB : 0 <= ac_fr F /\ ac_fr F + 480 <= ac_sp F) by (unfold ARM_STACK_A in *; lia).
    assert (SPH : ac_sp F + 368 <= 2 ^ 47) by lia.
    (* every shadow address of the low half lies below the stack *)
    assert (SHL : forall a, 0 <= a < 2 ^ 47 -> shadow_of a + 64 <= ac_sp F).
    { intros a Ha. pose proof (ASpKit.shadow_band a Ha) as (_ & SB). clear - SB AL ALO ALS.
      unfold HIGHMEM_LO, ARM_STACK_A in *. lia. }
    unfold pscratchA.
    unfold ASpFrame.A_SCR1, ASpFrame.A_SCR2, ASpFrame.A_SCR3, ASpFrame.A_SCR4, ASpFrame.A_TR_LOCALS in *.
    split; [exists j1; eapply rw_cells_transport; [exact C1| exact MU| exact WM| cbn; split; [lia| exact I]]|].
    split; [exists j2; eapply rw_cells_transport; [exact C2| exact MU| exact WM| cbn; split; [lia| exact I]]|].
    split; [apply (rw_cells_C8_CB8A m' _ w); exact C3|].
    split; [exists j4; eapply rw_cells_transport; [exact C4| exact MU| exact WM| cbn; split; [lia| exact I]]|].
    split; [exists j5; eapply rw_cells_transport; [exact C5| exact MU| exact WM| cbn; split; [lia| exact I]]|].
    split.
    { eapply rw_cells_transport; [exact FB| exact MU| exact WM|].
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size ASpFrame.fkband_cells)) with 56.
      pose proof (SHL (ac_fr F) ltac:(lia)) as SHf. cbn [disjoint_from]. split; [lia| exact I]. }
    (* a shadow run of P (8-aligned or not) of at most 9 bytes for len <= 64 lies below the stack, apart from the word *)
    assert (SHD : forall P len, 0 <= P -> P < 2 ^ 47 -> 0 < len <= 64 ->
              disjoint_from [(ac_s1 F + 360, ac_s1 F + 368)] (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len P0 P1 L. pose proof (SHL P ltac:(lia)) as SHx. rewrite A_minvA.nshz_val by lia.
      rewrite A_minvA.shadow_of_div in *. cbn [disjoint_from]. split; [| exact I].
      clear - SHx S1 P0 L. Z.div_mod_to_equations. lia. }
    unfold shz0, shw, u8ro in *.
    split; [eapply bytes_at_transport; [exact Z1| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    split; [eapply wr_at_transport; [exact W1| exact WM]|].
    split; [eapply bytes_at_transport; [exact Z2| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    split; [eapply wr_at_transport; [exact W2| exact WM]|].
    split; [eapply bytes_at_transport; [exact Z3| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    split; [eapply wr_at_transport; [exact W3| exact WM]|].
    split; [eapply bytes_at_transport; [exact Z4| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    eapply wr_at_transport; [exact W4| exact WM].
  Qed.

  (** two slot words the arm reads: s1 + 88 (run 1's twelfth word, 0xff80) and s1 + 368 (run 4's first, F + 160) *)
  Lemma slot88A : forall F (m : mem), pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0xff80)].
  Proof.
    intros F m (sl & SC & R1 & _ & _ & _).
    pose proof (ASpKitB.rw_cells_skipB m _ _ 11 R1) as K. apply (ASpKitB.rw_cells_takeB _ _ _ 1) in K.
    unfold ASpFrame.A_SLOT_RUN1 in K.
    match type of K with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?A _ =>
      replace A with (ac_s1 F + 88) in K by (cbn; lia) end.
    cbn [ASpFrame.wcells ASpFrame.slotsA_run1 map firstn skipn] in K.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : ASpFrame.ta_kff80 sl = _ |- _ => rewrite H in K end.
    exact K.
  Qed.
  Lemma slot368A : forall F (m : mem), pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))].
  Proof.
    intros F m (sl & SC & _ & _ & _ & R4).
    apply (ASpKitB.rw_cells_takeB _ _ _ 1) in R4. unfold ASpFrame.A_SLOT_RUN4 in R4.
    cbn [ASpFrame.wcells ASpFrame.slotsA_run4 map firstn] in R4.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : ASpFrame.ta_dlen223 sl = _ |- _ => rewrite H in R4 end.
    exact R4.
  Qed.
End Store.

(* ===================================================================== *)
(** ** the seven dsl_u8 calls (+0x18dc .. +0x1930), machine side         *)
(* ===================================================================== *)
Section Reads.
  Context {rc : runConstT}.

  (** the placed AU site dsl_u8_specA_r2 (its proof), in continuation form *)
  Lemma u8_contA : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (sp vA lo prog plen : Z) (c : vmc)
      (P : list byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mv_prog c = prog -> mv_prog_len c = plen ->
    VAT psegs m vA c -> u8ro psegs m prog P -> Mem.mem_inv psegs m -> u8_pre vA c P -> stk psegs m lo sp ->
    lo + 16 <= sp -> ATOP <= lo -> (sp <= vA \/ vA + VSIZE <= sp - 16) -> prog + plen <= lo -> 0 < plen ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m prog plen ->
    amem_rng vA VSIZE -> amem_rng prog plen -> AddrAU.img_hi <= vA ->
    LibA.ExecF.rng RNG lo (sp - lo) -> LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.rng RNG vA VSIZE -> LibA.ExecF.rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    LibA.ExecF.rng RNG prog plen -> LibA.ExecF.rng RNG (shadow_of prog) (Z.of_nat (nshz prog plen)) ->
    (forall (y1 y11 y12 y13 y14 y15 : word) (m' : mem),
       munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
       VAT psegs m' vA (set_pc c (u8_pc c)) -> u8ro psegs m' prog P -> stk psegs m' lo sp ->
       shbase_ok psegs m' -> shz0 psegs m' vA VSIZE -> shz psegs m' prog plen ->
       LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val c P)) y11 y12 y13 y14 y15 x16 x17
              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
      (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros Q RNG sp vA lo prog plen c P m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 <- <- V PB MI PRE ST L1 L2 VP PL P0 SHB SZV SZP RV RP VIM R1 R2 R3 R4 R5 R6 K.
    eapply LibA.ExecF.evtF_cut.
    { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp vA c P lo m FR fc);
        first [ exact V | exact PB | exact MI | exact PRE | exact ST | exact L1 | exact L2 | exact VP | exact PL | exact P0
              | exact SHB | exact SZV | exact SZP | exact RV | exact RP | exact VIM | exact R1 | exact R2 | exact R3 | exact R4
              | exact R5 | exact R6 ]. }
    intros ms' (y1 & y11 & y12 & y13 & y14 & y15 & m' & -> & MU & WM & MI' & V' & PB' & ST' & SHB' & SZV' & SZP').
    exact (K y1 y11 y12 y13 y14 y15 m' MU WM MI' V' PB' ST' SHB' SZV' SZP').
  Qed.

  #[local] Ltac rpc X := rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even X) by (unfold X; cbn; lia).

  (** the seven reads: from want_def's return (a0 = the stream word) to the NULL test at +0x1930, the bytes in s3 s4 s5
      s6 s8 s9 and a0, V's cursor advanced seven times *)
  Lemma au5_reads : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp vA prog plen : Z) (c : vmc) (P : list byte) (m : mem) (pv : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    mv_prog c = prog -> mv_prog_len c = plen ->
    VAT psegs m vA c -> u8ro psegs m prog P -> Mem.mem_inv psegs m -> u8_pre vA c P -> stk psegs m lo sp ->
    lo + 16 <= sp -> ATOP <= lo -> (sp <= vA \/ vA + VSIZE <= sp - 16) -> prog + plen <= lo -> 0 < plen ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m prog plen ->
    amem_rng vA VSIZE -> amem_rng prog plen -> AddrAU.img_hi <= vA ->
    LibA.ExecF.rng RNG lo (sp - lo) -> LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.rng RNG vA VSIZE -> LibA.ExecF.rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    LibA.ExecF.rng RNG prog plen -> LibA.ExecF.rng RNG (shadow_of prog) (Z.of_nat (nshz prog plen)) ->
    (forall (y1 y11 y12 y13 y14 y15 : word) (m' : mem),
       munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
       VAT psegs m' vA (u5_vsA c 7) -> u8ro psegs m' prog P -> stk psegs m' lo sp -> shbase_ok psegs m' ->
       shz0 psegs m' vA VSIZE -> shz psegs m' prog plen ->
       LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val (u5_vsA c 6) P)) y11 y12 y13 y14 y15 x16 x17
              (wz pv) (wz (u8_val (u5_vsA c 0) P)) (wz (u8_val (u5_vsA c 1) P)) (wz (u8_val (u5_vsA c 2) P))
              (wz (u8_val (u5_vsA c 3) P)) x23
              (wz (u8_val (u5_vsA c 4) P)) (wz (u8_val (u5_vsA c 5) P)) (wz vA) x27 x28 x29 x30 x31)
         FR (wz AU_A05_walkF.P_AU5_TEST) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
      (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
      FR (wz AU_A05_walkF.P_AU5_RET_WD) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros Q RNG FR fc lo sp vA prog plen c P m pv x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x27 x28 x29 x30 x31 Hp Hl V0 PB0 MI0 PRE0 ST0 L1 L2 VP PL P0 SHB0 SZV0 SZP0 RV RP VIM R1 R2 R3 R4 R5 R6 K.
    assert (HPk : forall k, mv_prog (u5_vsA c k) = prog)
      by (intros k; destruct (u5_vsA_keep c k) as (_ & _ & _ & X & _); rewrite X; exact Hp).
    assert (HLk : forall k, mv_prog_len (u5_vsA c k) = plen)
      by (intros k; destruct (u5_vsA_keep c k) as (_ & _ & _ & _ & X); rewrite X; exact Hl).
    pose proof (fun k => u5_preA vA c P k PRE0) as PREk.
    set (W := [(vA + 16, vA + 24); (sp - 16, sp)]).
    (* read 0 *)
    eapply AU_A05_walkF.au5_r0.
    eapply (u8_contA _ RNG sp vA lo prog plen (u5_vsA c 0) P m FR fc);
      [exact (HPk 0%nat)| exact (HLk 0%nat)| exact V0| exact PB0| exact MI0| exact (PREk 0%nat)| exact ST0| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB0| exact SZV0| exact SZP0| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a1 b11 b12 b13 b14 b15 m1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1.
    change (set_pc (u5_vsA c 0) (u8_pc (u5_vsA c 0))) with (u5_vsA c 1) in V1. rpc AU_A05_walkF.P_AU5_R1.
    (* read 1 *)
    eapply AU_A05_walkF.au5_r1.
    eapply (u8_contA _ RNG sp vA lo prog plen (u5_vsA c 1) P m1 FR fc);
      [exact (HPk 1%nat)| exact (HLk 1%nat)| exact V1| exact PB1| exact MI1| exact (PREk 1%nat)| exact ST1| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB1| exact SZV1| exact SZP1| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a2 c11 c12 c13 c14 c15 m2 MU2 WM2 MI2 V2 PB2 ST2 SHB2 SZV2 SZP2.
    change (set_pc (u5_vsA c 1) (u8_pc (u5_vsA c 1))) with (u5_vsA c 2) in V2. rpc AU_A05_walkF.P_AU5_R2.
    (* read 2 *)
    eapply AU_A05_walkF.au5_r2.
    eapply (u8_contA _ RNG sp vA lo prog plen (u5_vsA c 2) P m2 FR fc);
      [exact (HPk 2%nat)| exact (HLk 2%nat)| exact V2| exact PB2| exact MI2| exact (PREk 2%nat)| exact ST2| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB2| exact SZV2| exact SZP2| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a3 d11 d12 d13 d14 d15 m3 MU3 WM3 MI3 V3 PB3 ST3 SHB3 SZV3 SZP3.
    change (set_pc (u5_vsA c 2) (u8_pc (u5_vsA c 2))) with (u5_vsA c 3) in V3. rpc AU_A05_walkF.P_AU5_R3.
    (* read 3 *)
    eapply AU_A05_walkF.au5_r3.
    eapply (u8_contA _ RNG sp vA lo prog plen (u5_vsA c 3) P m3 FR fc);
      [exact (HPk 3%nat)| exact (HLk 3%nat)| exact V3| exact PB3| exact MI3| exact (PREk 3%nat)| exact ST3| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB3| exact SZV3| exact SZP3| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a4 e11 e12 e13 e14 e15 m4 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4.
    change (set_pc (u5_vsA c 3) (u8_pc (u5_vsA c 3))) with (u5_vsA c 4) in V4. rpc AU_A05_walkF.P_AU5_R4.
    (* read 4 *)
    eapply AU_A05_walkF.au5_r4.
    eapply (u8_contA _ RNG sp vA lo prog plen (u5_vsA c 4) P m4 FR fc);
      [exact (HPk 4%nat)| exact (HLk 4%nat)| exact V4| exact PB4| exact MI4| exact (PREk 4%nat)| exact ST4| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB4| exact SZV4| exact SZP4| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a5 f11 f12 f13 f14 f15 m5 MU5 WM5 MI5 V5 PB5 ST5 SHB5 SZV5 SZP5.
    change (set_pc (u5_vsA c 4) (u8_pc (u5_vsA c 4))) with (u5_vsA c 5) in V5. rpc AU_A05_walkF.P_AU5_R5.
    (* read 5 *)
    eapply AU_A05_walkF.au5_r5.
    eapply (u8_contA _ RNG sp vA lo prog plen (u5_vsA c 5) P m5 FR fc);
      [exact (HPk 5%nat)| exact (HLk 5%nat)| exact V5| exact PB5| exact MI5| exact (PREk 5%nat)| exact ST5| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB5| exact SZV5| exact SZP5| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a6 g11 g12 g13 g14 g15 m6 MU6 WM6 MI6 V6 PB6 ST6 SHB6 SZV6 SZP6.
    change (set_pc (u5_vsA c 5) (u8_pc (u5_vsA c 5))) with (u5_vsA c 6) in V6. rpc AU_A05_walkF.P_AU5_R6.
    (* read 6 *)
    eapply AU_A05_walkF.au5_r6.
    eapply (u8_contA _ RNG sp vA lo prog plen (u5_vsA c 6) P m6 FR fc);
      [exact (HPk 6%nat)| exact (HLk 6%nat)| exact V6| exact PB6| exact MI6| exact (PREk 6%nat)| exact ST6| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB6| exact SZV6| exact SZP6| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a7 h11 h12 h13 h14 h15 m7 MU7 WM7 MI7 V7 PB7 ST7 SHB7 SZV7 SZP7.
    change (set_pc (u5_vsA c 6) (u8_pc (u5_vsA c 6))) with (u5_vsA c 7) in V7. rpc AU_A05_walkF.P_AU5_TEST.
    assert (MU : munch W m m7).
    { eapply munch_trans; [| exact MU7]. eapply munch_trans; [| exact MU6]. eapply munch_trans; [| exact MU5].
      eapply munch_trans; [| exact MU4]. eapply munch_trans; [| exact MU3]. eapply munch_trans; [| exact MU2]. exact MU1. }
    assert (WM : wmono psegs m m7).
    { eapply wmono_trans; [| exact WM7]. eapply wmono_trans; [| exact WM6]. eapply wmono_trans; [| exact WM5].
      eapply wmono_trans; [| exact WM4]. eapply wmono_trans; [| exact WM3]. eapply wmono_trans; [| exact WM2]. exact WM1. }
    pose proof (K a7 h11 h12 h13 h14 h15 m7 MU WM MI7 V7 PB7 ST7 SHB7 SZV7 SZP7) as KK.
    exact KK.
  Qed.
End Reads.

(* ===================================================================== *)
(** ** closeVS over the five laws (ArmTopKitA v2's closeVS, its LAWS split) *)
(* ===================================================================== *)
Section Close5.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LRF : acct_post_r2.lr_frame_lawA librep.
  Hypothesis LRV : acct_post_r2.lr_vm_lawA librep.
  Hypothesis GSF : acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : acct_post_r2.aci_buf_factA AI.

  (** MemInvAc after a step that wrote only V and the stack window (A_minvA.minvc_close_armA, its frame facts here) *)
  Lemma closeVS5 : forall F RNG (d d' : DS) s (m m' : mem) W (c c' : vmc) LA LBL errv,
    A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> Forall (ArmTopKitA.VSw F) W ->
    Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s m' c'.
  Proof.
    intros F RNG d d' s m m' W c c' LA LBL errv MO AS MU WM HW MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    pose proof AS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _ & _ & _ & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ATOP) by (unfold V_A, A_V_OFF, A_V_SIZE; lia).
    assert (IMG : forall A n, A + n <= AddrAU.img_hi -> disjoint_from W A n).
    { intros A n H. apply (ArmTopKitA.dj_VS F); [exact HW| left| left]; unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia. }
    assert (SHI : shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= 17594333495296
                  /\ 2147450880 <= shadow_of (ac_sp F - ARM_STACK_A)).
    { rewrite A_minvA.nshz_val by (unfold ARM_STACK_A in *; lia). rewrite A_minvA.shadow_of_div. unfold SHB, ARM_STACK_A in *.
      clear - ALS AAB AB47 ALO AL. Z.div_mod_to_equations. lia. }
    assert (DSH : disjoint_from W (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A))).
    { apply (ArmTopKitA.dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia|].
      destruct FK as [[K1 K2]|[K1 K2]]; [right| left]; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
    assert (SO' : StdioFilesA.stdout_file m' (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| apply IMG| apply IMG];
        apply Z.leb_le; vm_compute; reflexivity. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply (A_hsiteA.scratch_okA_munchA W m m' d d' LA); [exact SCR| exact ET| exact MU| exact WM| | | | |].
      1-4: apply IMG; apply Z.leb_le; vm_compute; reflexivity.
      intros [[p A0] k] Hb.
      assert (HbL : In (p, A0, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (BK & BS & BT).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      apply (ArmTopKitA.dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia| unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
    assert (SZ' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, shz0, u8ro in *.
      eapply Frame.bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length. exact DSH. }
    eapply (A_minvA.minvc_close_armA librep hp AI glob_shzA LRF LRV GSF ACIF ACIB F RNG d d' s s m m' W [] c c' LA LBL errv
              MO AS MU WM (ArmTopKitA.VS_warm F W HW));
      first [ exact MI' | exact ST' | exact SO' | exact SZ' | exact SCR' | exact V' | exact REL' | exact WF'
            | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN
            | reflexivity | intros iv [] ].
  Qed.
End Close5.

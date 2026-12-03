(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Export ShzArithA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.

Lemma nodup_app_neq : forall {B} (l1 l2 : list B) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros B l1 l2 x y ND Hx Hy E. subst y. induction l1 as [|a l1 IH]; [destruct Hx|].
  cbn in ND. inversion ND as [|b l' NI ND']; subst. destruct Hx as [<-|Hx]; [| apply IH; assumption].
  apply NI. apply in_or_app. right. exact Hy.
Qed.

Lemma vhull_okA_mono : forall RNG RNG' (m m' : mem) v,
  vhull_okA RNG m v -> wmono psegsAS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' ->
  vhull_okA RNG' m' v.
Proof.
  intros RNG RNG' m m' v (VW & VR) WM LE. unfold vhull_okA, shw in *. split.
  - eapply wr_at_transport; [exact VW| exact WM].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VR].
Qed.

Lemma fk_fsize_1024 : forall c, 680 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c ->
  1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize in *.
  destruct (Z.le_gt_cases 4 c) as [C|C].
  - change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
  - assert (P : 2 ^ (6 + c) <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in P. lia.
Qed.

Lemma fk_fsize_2048 : forall c, 1128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c ->
  2048 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize in *.
  destruct (Z.le_gt_cases 5 c) as [C|C].
  - change 2048 with (2 ^ 11). apply Z.pow_le_mono_r; lia.
  - assert (P : 2 ^ (6 + c) <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia). change (2 ^ 10) with 1024 in P. lia.
Qed.

Lemma vhullA_in_frame : forall fr fs, fr mod 32 = 0 -> 0 <= fr -> 2048 <= fs ->
  fr <= vhullA_lo (fr + SA_V_OFF) /\ vhullA_lo (fr + SA_V_OFF) mod 64 = 0 /\ vhullA_hi (fr + SA_V_OFF) mod 64 = 0
  /\ vhullA_lo (fr + SA_V_OFF) + 64 <= vhullA_hi (fr + SA_V_OFF) /\ vhullA_hi (fr + SA_V_OFF) <= fr + fs.
Proof.
  intros fr fs F32 F0 FS. unfold vhullA_lo, vhullA_hi, SA_V_OFF, VSIZE. Z.div_mod_to_equations. lia.
Qed.

Lemma vhull_shadow_byte : forall HL HH x, 0 <= HL -> HL mod 64 = 0 -> HH mod 64 = 0 -> HL + 64 <= HH ->
  shadow_of HL <= x < shadow_of HL + Z.of_nat (nshz HL (HH - HL)) ->
  HL <= HL + 8 * (x - shadow_of HL) < HH /\ shadow_of (HL + 8 * (x - shadow_of HL)) = x.
Proof.
  intros HL HH x H0 HL64 HH64 HLH Hx.
  assert (HL8 : HL mod 8 = 0) by (clear - HL64; Z.div_mod_to_equations; lia).
  assert (NH : Z.of_nat (nshz HL (HH - HL)) = (HH - HL) / 8).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (assert (HL / 8 <= (HL + (HH - HL) - 1) / 8) by (apply Z.div_le_mono; lia); lia).
    clear - HL64 HH64 HLH H0. Z.div_mod_to_equations. lia. }
  rewrite NH in Hx. split.
  - clear - Hx HL64 HH64 HLH. Z.div_mod_to_equations. lia.
  - unfold shadow_of at 1. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shr3_add by lia. unfold shadow_of. ring.
Qed.

Lemma ablk3_eq_dec : forall x y : ablk3, {x = y} + {x <> y}.
Proof. intros x y. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr in *. repeat decide equality. Qed.

Definition lib_arenaA (LA : list ablk3) : list ablk3 := firstn (length LA - 3) LA.
Definition scr_tailA (LA : list ablk3) : list ablk3 := skipn (length LA - 3) LA.
Definition arena_blocks_ofA (d : DS) (LA : list ablk3) : Prop := map (fun b : ablk3 => fst (fst b)) LA = map fst (d_arena d).
Lemma lib_scr_tailA : forall LA, LA = lib_arenaA LA ++ scr_tailA LA.
Proof. intros LA. unfold lib_arenaA, scr_tailA. symmetry. apply firstn_skipn. Qed.

Definition scr_ivsA (LA : list ablk3) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b (scr_tailA LA) /\ ab3_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= ab3_addr b + ab3_size b.

Definition LBa (F : actxA) (LA LBL : list ablk3) : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock :=
  map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F.

Lemma vhullA_in_frame1 : forall fr fs, fr mod 32 = 0 -> 0 <= fr -> 1024 <= fs ->
  fr <= vhullA_lo (fr + SA_V_OFF) /\ vhullA_lo (fr + SA_V_OFF) mod 64 = 0 /\ vhullA_hi (fr + SA_V_OFF) mod 64 = 0
  /\ vhullA_lo (fr + SA_V_OFF) + 64 <= vhullA_hi (fr + SA_V_OFF) /\ vhullA_hi (fr + SA_V_OFF) <= fr + fs.
Proof.
  intros fr fs F32 F0 FS. unfold vhullA_lo, vhullA_hi, SA_V_OFF, VSIZE. Z.div_mod_to_equations. lia.
Qed.

Definition A_FK_LSH_LO : Z := 4.
Definition A_FK_LSH_HI : Z := 108.
Definition warm_baseA (F : actxA) (S : list (Z * Z)) (iv : Z * Z) : Prop :=
  (ac_lo F + 4096 <= fst iv /\ snd iv <= ac_sp F)
  \/ (shadow_of (ac_lo F + 4096) <= fst iv /\ snd iv <= shadow_of (ac_sp F))
  \/ (V_A F <= fst iv /\ snd iv <= V_A F + SA_V_SIZE)
  \/ (fst iv = RSTDOUT /\ snd iv = RSTDOUT + 232)
  \/ (fst iv = RSTDOUT_BUF /\ snd iv = RSTDOUT_BUF + 1024)
  \/ In iv S.
Definition warm_bodyA (loc : bool) (F : actxA) (FB : Z) (S : list (Z * Z)) (iv : Z * Z) : Prop :=
  if loc
  then warm_baseA F S iv
       \/ (FB + SA_DS_LOC <= fst iv /\ snd iv <= FB + SA_DS_FKN)
       \/ (shadow_of FB + A_FK_LSH_LO <= fst iv /\ snd iv <= shadow_of FB + A_FK_LSH_HI)
  else warm_baseA F S iv.
Definition warmGA (loc : bool) (F : actxA) (FB : Z) (W : list (Z * Z)) (S : list (Z * Z)) : Prop :=
  Forall (warm_bodyA loc F FB S) W.
Definition warmA (F : actxA) (W : list (Z * Z)) (S : list (Z * Z)) : Prop := warmGA false F 0 W S.
Definition warmLA (F : actxA) (FB : Z) (W : list (Z * Z)) (S : list (Z * Z)) : Prop := warmGA true F FB W S.

Lemma warmA_nil : forall F S, warmA F [] S.  Proof. intros. constructor. Qed.
Lemma warmA_app : forall F W1 W2 S, warmA F W1 S -> warmA F W2 S -> warmA F (W1 ++ W2) S.
Proof. intros. unfold warmA, warmGA in *. apply Forall_app. auto. Qed.
Lemma warmA_cons_stk : forall F l h W S, ac_lo F + 4096 <= l -> h <= ac_sp F -> warmA F W S -> warmA F ((l, h) :: W) S.
Proof. intros. constructor; [left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_stksh : forall F l h W S, shadow_of (ac_lo F + 4096) <= l -> h <= shadow_of (ac_sp F) -> warmA F W S ->
  warmA F ((l, h) :: W) S.
Proof. intros. constructor; [right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_V : forall F l h W S, V_A F <= l -> h <= V_A F + SA_V_SIZE -> warmA F W S -> warmA F ((l, h) :: W) S.
Proof. intros. constructor; [right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_file : forall F W S, warmA F W S -> warmA F ((RSTDOUT, RSTDOUT + 232) :: W) S.
Proof. intros. constructor; [right; right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_buf : forall F W S, warmA F W S -> warmA F ((RSTDOUT_BUF, RSTDOUT_BUF + 1024) :: W) S.
Proof. intros. constructor; [right; right; right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_scr : forall F iv W S, In iv S -> warmA F W S -> warmA F (iv :: W) S.
Proof. intros. constructor; [right; right; right; right; right; assumption| assumption]. Qed.
Lemma warmA_weakS : forall F W S S', warmA F W S -> incl S S' -> warmA F W S'.
Proof.
  intros F W S S' H I. unfold warmA, warmGA in *. eapply Forall_impl; [| exact H].
  intros iv X. cbv beta iota delta [warm_bodyA warm_baseA] in X |- *.
  destruct X as [X|[X|[X|[X|[X|X]]]]]; [left| right; left| right; right; left| right; right; right; left
                                   | right; right; right; right; left| right; right; right; right; right; apply I]; exact X.
Qed.

Lemma warmLA_of : forall F FB W S, warmA F W S -> warmLA F FB W S.
Proof.
  intros F FB W S H. unfold warmA, warmLA, warmGA in *. eapply Forall_impl; [| exact H].
  intros iv X. cbv beta iota delta [warm_bodyA] in X |- *. left. exact X.
Qed.
Lemma warmLA_nil : forall F FB S, warmLA F FB [] S.  Proof. intros. constructor. Qed.
Lemma warmLA_app : forall F FB W1 W2 S, warmLA F FB W1 S -> warmLA F FB W2 S -> warmLA F FB (W1 ++ W2) S.
Proof. intros. unfold warmLA, warmGA in *. apply Forall_app. auto. Qed.

Lemma warmLA_consA : forall F FB iv W S, warmA F [iv] S -> warmLA F FB W S -> warmLA F FB (iv :: W) S.
Proof. intros F FB iv W S H1 H2. exact (warmLA_app F FB [iv] W S (warmLA_of F FB [iv] S H1) H2). Qed.
Lemma warmLA_cons_stk : forall F FB l h W S, ac_lo F + 4096 <= l -> h <= ac_sp F -> warmLA F FB W S -> warmLA F FB ((l, h) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_stk; [assumption| assumption| apply warmA_nil]| assumption]. Qed.
Lemma warmLA_cons_stksh : forall F FB l h W S, shadow_of (ac_lo F + 4096) <= l -> h <= shadow_of (ac_sp F) -> warmLA F FB W S ->
  warmLA F FB ((l, h) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_stksh; [assumption| assumption| apply warmA_nil]| assumption]. Qed.
Lemma warmLA_cons_V : forall F FB l h W S, V_A F <= l -> h <= V_A F + SA_V_SIZE -> warmLA F FB W S -> warmLA F FB ((l, h) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_V; [assumption| assumption| apply warmA_nil]| assumption]. Qed.
Lemma warmLA_cons_file : forall F FB W S, warmLA F FB W S -> warmLA F FB ((RSTDOUT, RSTDOUT + 232) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_file; apply warmA_nil| assumption]. Qed.
Lemma warmLA_cons_buf : forall F FB W S, warmLA F FB W S -> warmLA F FB ((RSTDOUT_BUF, RSTDOUT_BUF + 1024) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_buf; apply warmA_nil| assumption]. Qed.
Lemma warmLA_cons_scr : forall F FB iv W S, In iv S -> warmLA F FB W S -> warmLA F FB (iv :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_scr; [assumption| apply warmA_nil]| assumption]. Qed.

Lemma warmLA_cons_loc : forall F FB l h W S, FB + SA_DS_LOC <= l -> h <= FB + SA_DS_FKN -> warmLA F FB W S ->
  warmLA F FB ((l, h) :: W) S.
Proof.
  intros F FB l h W S H1 H2 H3. constructor; [| exact H3].
  cbv beta iota delta [warm_bodyA]. right. left. cbn [fst snd]. lia.
Qed.
Lemma warmLA_cons_locsh : forall F FB l h W S, shadow_of FB + A_FK_LSH_LO <= l -> h <= shadow_of FB + A_FK_LSH_HI ->
  warmLA F FB W S -> warmLA F FB ((l, h) :: W) S.
Proof.
  intros F FB l h W S H1 H2 H3. constructor; [| exact H3].
  cbv beta iota delta [warm_bodyA]. right. right. cbn [fst snd]. lia.
Qed.

Lemma warmA_disjoint : forall F W S A n, warmA F W S ->
  (A + n <= ac_lo F + 4096 \/ ac_sp F <= A) ->
  (A + n <= shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= A) ->
  (A + n <= V_A F \/ V_A F + SA_V_SIZE <= A) ->
  (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) -> disjoint_from W A n.
Proof.
  intros F W S A n WA H1 H2 H3 H4 H5 H6. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbv beta iota delta [warm_bodyA warm_baseA] in F1. cbn in F1.
  split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. destruct (H6 _ F1); cbn in *; lia.
Qed.

Lemma warmA_outside : forall F W S x, warmA F W S ->
  (x < ac_lo F + 4096 \/ ac_sp F <= x) ->
  (x < shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= x) ->
  ~ (V_A F <= x < V_A F + SA_V_SIZE) ->
  ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  intros F W S x WA H1 H2 H3 H4 H5 H6. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbv beta iota delta [warm_bodyA warm_baseA] in F1. cbn in F1.
  split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. pose proof (H6 _ F1); cbn in *; lia.
Qed.

Lemma warmGA_disjoint : forall loc F FB W S A n, warmGA loc F FB W S ->
  (A + n <= ac_lo F + 4096 \/ ac_sp F <= A) ->
  (A + n <= shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= A) ->
  (A + n <= V_A F \/ V_A F + SA_V_SIZE <= A) ->
  (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) ->
  (loc = true -> (A + n <= FB + SA_DS_LOC \/ FB + SA_DS_FKN <= A)
                 /\ (A + n <= shadow_of FB + A_FK_LSH_LO \/ shadow_of FB + A_FK_LSH_HI <= A)) -> disjoint_from W A n.
Proof.
  intros loc F FB W S A n WA H1 H2 H3 H4 H5 H6 H7. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. split; [| apply IH; exact F2].
  destruct loc; cbv beta iota delta [warm_bodyA warm_baseA] in F1; cbn in F1.
  - destruct (H7 eq_refl) as (H8 & H9).
    destruct F1 as [[F1|[F1|[F1|[F1|[F1|F1]]]]]|[F1|F1]]; try lia. destruct (H6 _ F1); cbn in *; lia.
  - destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. destruct (H6 _ F1); cbn in *; lia.
Qed.

Lemma warmGA_outside : forall loc F FB W S x, warmGA loc F FB W S ->
  (x < ac_lo F + 4096 \/ ac_sp F <= x) ->
  (x < shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= x) ->
  ~ (V_A F <= x < V_A F + SA_V_SIZE) ->
  ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) ->
  (loc = true -> ~ (FB + SA_DS_LOC <= x < FB + SA_DS_FKN)
                 /\ ~ (shadow_of FB + A_FK_LSH_LO <= x < shadow_of FB + A_FK_LSH_HI)) -> outside W x.
Proof.
  intros loc F FB W S x WA H1 H2 H3 H4 H5 H6 H7. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. split; [| apply IH; exact F2].
  destruct loc; cbv beta iota delta [warm_bodyA warm_baseA] in F1; cbn in F1.
  - destruct (H7 eq_refl) as (H8 & H9).
    destruct F1 as [[F1|[F1|[F1|[F1|[F1|F1]]]]]|[F1|F1]]; try lia. pose proof (H6 _ F1); cbn in *; lia.
  - destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. pose proof (H6 _ F1); cbn in *; lia.
Qed.

Section AMinvA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Definition MemInvAo (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) : Prop :=
      VAT psegsAS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsAS m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (pws c) LA LBL
      /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so s)
      /\ bytes_at psegsAS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsAS m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegsAS m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegsAS m /\ stk psegsAS m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m
      /\ stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A /\ stk_shw psegsAS m (ac_sp F) ARM_STACK_A
      /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ glob_shzSA m
      /\ vhull_okA RNG m (V_A F)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m
      /\ errv = Z_to_bv 64 (zt_errno (d_t d))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m (zt_sys (d_t d))
      /\ sbufs_cellsA m
      /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
            GzBoundS.gz_runU (d_steps d) g)
      /\ astr_okSA m.

  Lemma MemInvAc_iff : forall F RNG d s m c,
    MemInvAc librep hp AI F RNG d s m c <-> exists LA LBL errv, MemInvAo F RNG d s m c LA LBL errv.
  Proof. intros. unfold MemInvAc, MemInvAo. reflexivity. Qed.

  Lemma blkA_range : forall L RNG st F LA LBL m b, AHEAPa L RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 1 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros L RNG st F LA LBL m [[p A] n] HP Hb.
    assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A n)
                    (LBa F LA LBL)).
    { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (NB & ABR & _).
    destruct ABR as (ABK & N0 & ATP & _). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [exact ABK|]. lia.
  Qed.

  Lemma blkA_disjoint : forall L RNG st F LA LBL m b1 b2, AHEAPa L RNG st (LBa F LA LBL) m ->
    In b1 (LBa F LA LBL) -> In b2 (LBa F LA LBL) -> b1 <> b2 ->
    ab_addr b1 + ab_size b1 <= ab_addr b2 \/ ab_addr b2 + ab_size b2 <= ab_addr b1.
  Proof. intros. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint; eassumption. Qed.

  Lemma scr_neqA : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b (scr_tailA LA) ->
    In b' (map to_ablock (ac_lb F ++ lib_arenaA LA ++ LBL) ++ ac_fk F) -> to_ablock b <> b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (PERM : Permutation (LBa F LA LBL) (map to_ablock (scr_tailA LA) ++ (map to_ablock (ac_lb F ++ lib_arenaA LA ++ LBL) ++ ac_fk F))).
    { unfold LBa. rewrite (lib_scr_tailA LA) at 1. rewrite !map_app.
      set (x1 := map to_ablock (ac_lb F)). set (x2 := map to_ablock (lib_arenaA LA)). set (x3 := map to_ablock (scr_tailA LA)).
      set (x4 := map to_ablock LBL). set (x5 := ac_fk F).
      transitivity (((x1 ++ x2) ++ x3) ++ (x4 ++ x5)); [rewrite <- !app_assoc; reflexivity|].
      transitivity ((x3 ++ (x1 ++ x2)) ++ (x4 ++ x5)); [apply Permutation_app_tail; apply Permutation_app_comm|].
      rewrite <- !app_assoc. reflexivity. }
    pose proof (Permutation_NoDup PERM ND) as ND'.
    eapply nodup_app_neq; [exact ND'| apply in_map; exact Hb| exact Hb'].
  Qed.

  Lemma In_scr_tailA : forall b LA, In b (scr_tailA LA) -> In b LA.
  Proof. intros b LA H. rewrite (lib_scr_tailA LA). apply in_or_app. right. exact H. Qed.
  Lemma In_lib_arenaA : forall b LA, In b (lib_arenaA LA) -> In b LA.
  Proof. intros b LA H. rewrite (lib_scr_tailA LA). apply in_or_app. left. exact H. Qed.
  Lemma In_LBa_l : forall F LA LBL b, In b (ac_lb F ++ LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL).
  Proof. intros. unfold LBa. apply in_or_app. left. apply in_map. assumption. Qed.
  Lemma In_LBa_fk : forall F LA LBL b, In b (ac_fk F) -> In b (LBa F LA LBL).
  Proof. intros. unfold LBa. apply in_or_app. right. assumption. Qed.

  Record scr_factsA (F : actxA) (LA LBL : list ablk3) (S : list (Z * Z)) : Prop := mkScrFactsA {
    sfa_win : forall iv, In iv S -> ablk (fst iv) (snd iv) /\ fst iv <= snd iv /\ snd iv <= ATOP;
    sfa_blk : forall iv b', In iv S -> In b' (ac_lb F ++ lib_arenaA LA ++ LBL) ->
              snd iv <= ab3_addr b' \/ ab3_addr b' + ab3_size b' <= fst iv;
    sfa_hdr : forall iv b', In iv S -> In b' LA -> 16 <= ab3_size b' -> snd iv <= ab3_addr b' \/ ab3_addr b' + 16 <= fst iv;
    sfa_fk : forall iv b', In iv S -> In b' (ac_fk F) -> snd iv <= ab_addr b' \/ ab_addr b' + ab_size b' <= fst iv }.

  Lemma scr_factsA_of : forall L RNG st F LA LBL m S, AHEAPa L RNG st (LBa F LA LBL) m -> scr_ivsA LA S ->
    scr_factsA F LA LBL S.
  Proof.
    intros L RNG st F LA LBL m S HP SI.
    assert (INL : forall b, In b (scr_tailA LA) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb. }
    constructor.
    - intros iv Hiv. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP (INL _ Hb)) as (R1 & R2 & R3).
      unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *. lia.
    - intros iv b' Hiv Hb'. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> to_ablock b').
      { eapply scr_neqA; [exact HP| exact Hb|]. apply in_or_app. left. apply in_map. exact Hb'. }
      assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)).
      { rewrite (lib_scr_tailA LA). apply in_app_or in Hb'. destruct Hb' as [X|X]; apply in_or_app; [left; exact X| right].
        apply in_app_or in X. rewrite <- app_assoc. apply in_or_app.
        destruct X as [X|X]; [left; exact X| right; apply in_or_app; right; exact X]. }
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (INL _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE) as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - intros iv b' Hiv Hb' S16. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb').
      destruct (ablk3_eq_dec b b') as [<-|NE]; [lia|].
      assert (NE' : to_ablock b <> to_ablock b').
      { destruct b as [[p A] n], b' as [[p' A'] n']. unfold to_ablock. cbn. intros E. inversion E. subst. apply NE. reflexivity. }
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (INL _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE') as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - intros iv b' Hiv Hb'. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> b').
      { eapply scr_neqA; [exact HP| exact Hb|]. apply in_or_app. right. exact Hb'. }
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (INL _ Hb)) (In_LBa_fk _ _ _ _ Hb') NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
  Qed.

  Lemma In_full_of_rest : forall F LA LBL b, In b (ac_lb F ++ lib_arenaA LA ++ LBL) -> In b (ac_lb F ++ LA ++ LBL).
  Proof.
    intros F LA LBL b H. apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; exact H| right].
    apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; apply In_lib_arenaA; exact H| right; exact H].
  Qed.

  Lemma arena_chain_blocks_ofA : forall m head (d : DS) LA, arena_chain psegsAS m head (d_arena d) LA -> arena_blocks_ofA d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_ofA. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (E1 & _ & _ & _ & _ & next & _ & CH'). subst b'. f_equal. exact (IH _ _ CH').
  Qed.

  Lemma cell_munchA : forall W m m' a w v, munch W m m' -> disjoint_from W a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell psegsAS m a w v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell psegsAS m' a w v.
  Proof.
    intros W m m' a w v MU D A0 AW C. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in *. rewrite <- C.
    destruct w as [|w']; [reflexivity|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn_ext.
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by lia. lia.
    - intros x Hx. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small in Hx by lia. apply MU.
      eapply disjoint_outside; [exact D| lia].
  Qed.


  Section Transports.

    Context {loc : bool}.
    Variables (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (W S : list (Z * Z)) (s : PStateA)
      (LA LBL : list ablk3) (m m' : mem).
    Hypothesis WA : warmGA loc F FB W S.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m.
    Hypothesis SI : scr_ivsA LA S.
    Hypothesis AOK : actx_siteA F.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegsAS m m'.
    Hypothesis FBK : loc = true -> In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F.
    Let SF : scr_factsA F LA LBL S := scr_factsA_of _ _ _ F LA LBL m S HP SI.

    #[local] Ltac afacts :=
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC;
      pose proof (@ATOP_lo rc) as AL; pose proof (@ATOP_hi rc) as AH; unfold ARM_STACK_A in ALS;

      pose proof VLOC0 as (cf0 & INF0 & VSZ0); pose proof (FKA _ INF0) as FKB0;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKB0.

    #[local] Ltac nums :=
      unfold amem_rng, ablk, V_A in *;
      unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, SA_V_OFF, SA_V_SIZE, ARM_STACK_A,
        SA_DS_LOC, SA_DS_FKN, A_FK_LSH_LO, A_FK_LSH_HI in *.

    Lemma lsh_bounds : shadow_of (ac_fr F) = ac_fr F / 8 + SHB /\ 8 * (ac_fr F / 8) = ac_fr F.
    Proof.
      afacts. split; [apply shadow_of_div|]. clear - FR32. Z.div_mod_to_equations. lia.
    Qed.

     
    Lemma fb_facts : loc = true -> ablk FB (FB + 1024) /\ 8 * (FB / 8) = FB /\ shadow_of FB = FB / 8 + SHB.
    Proof.
      intros LT. destruct (FBK LT) as (FBI & FB32 & _). afacts.
      pose proof (FKA _ FBI) as FKF. unfold ds_fkblkA in FKF.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in FKF.
      split; [exact FKF|]. split; [clear - FB32; Z.div_mod_to_equations; lia| apply shadow_of_div].
    Qed.

    Lemma FBL_apart_blk : loc = true -> forall b, In b (ac_lb F ++ LA ++ LBL) ->
      ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b.
    Proof.
      intros LT b Hb. destruct (FBK LT) as (FBI & _ & _).
      assert (NE : to_ablock b <> ds_fkblkA FB) by (unfold ds_fkblkA; destruct b as [[p A] n]; discriminate).
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ FBI) NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size, ds_fkblkA in *. cbn in D |- *.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in D. lia.
    Qed.

    Lemma FB_apart_V : loc = true -> forall cf,
      In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
      ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf <= FB \/ FB + 1024 <= ac_fr F.
    Proof.
      intros LT cf INF. destruct (FBK LT) as (FBI & _ & FBN).
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf) <> ds_fkblkA FB).
      { unfold ds_fkblkA. intros E. apply FBN.
        change FB with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_DS_FKC) FB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC))).
        rewrite <- E. reflexivity. }
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF) (In_LBa_fk _ _ _ _ FBI) NE) as D.
      unfold ds_fkblkA in D. cbn in D. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in D. lia.
    Qed.

    Lemma stk_sh_bounds : SHB + ATOP / 8 + 512 <= shadow_of (ac_lo F + 4096) /\ shadow_of (ac_sp F) <= HIGHMEM_LO.
    Proof.
      afacts. rewrite !shadow_of_div. pose proof (div8_bounds (ac_lo F + 4096)). pose proof (div8_bounds ATOP).
      pose proof (div8_bounds (ac_sp F)). nums. lia.
    Qed.

    Lemma S_win : forall iv, In iv S -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= fst iv
        /\ snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv /\ snd iv <= ATOP)
      /\ fst iv <= snd iv.
    Proof. intros iv Hiv. destruct (sfa_win _ _ _ _ SF iv Hiv) as (X1 & X2 & X3). unfold ablk in X1. unfold HIGHMEM_LO. lia. Qed.

    Lemma warmA_disjoint_img : forall A n, AddrAS.img_lo <= A -> A + n <= AddrAS.img_hi -> 0 <= n ->
      (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3 H4 H5. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply warmGA_disjoint; [exact WA| left; lia| left| left; nums; lia| exact H4| exact H5| |].
      - pose proof (div8_bounds ATOP). unfold SHB in *. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
      - intros LT. destruct (fb_facts LT) as (FBA & FB8 & FBS). rewrite FBS. split; nums; lia.
    Qed.

    Lemma VL_apart_blk : forall b, In b (ac_lb F ++ LA ++ LBL) ->
      ab3_addr b + ab3_size b <= V_A F \/ V_A F + SA_V_SIZE <= ab3_addr b.
    Proof.
      intros b Hb. afacts. pose proof (blkA_range _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
      assert (NE : to_ablock b <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf0) (ac_fr F)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf0))
        by (destruct b as [[p A] n]; discriminate).
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF0) NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in D |- *. nums. lia.
    Qed.

    Lemma V_apart_blk : forall b, In b (ac_lb F ++ LA ++ LBL) ->
      ab3_addr b + ab3_size b <= V_A F \/ V_A F + SA_V_SIZE <= ab3_addr b.
    Proof. exact VL_apart_blk. Qed.

    Lemma warmA_disjoint_blk : forall b A n, In b (ac_lb F ++ lib_arenaA LA ++ LBL) ->
      ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros b A n Hb H1 H2 H3. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (In_full_of_rest _ _ _ _ Hb) as HbL.
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (VL_apart_blk b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmGA_disjoint; [exact WA| left; lia| | lia| | | |].
      - unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (sfa_blk _ _ _ _ SF iv b Hiv Hb); lia.
      - intros LT. destruct (fb_facts LT) as (FBA & FB8 & FBS). rewrite FBS. pose proof (FBL_apart_blk LT b HbL) as FBB. split; nums; lia.
    Qed.

    Lemma warmA_disjoint_hdr : forall b, In b LA -> 16 <= ab3_size b -> disjoint_from W (ab3_addr b) 16.
    Proof.
      intros b Hb B16. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (VL_apart_blk b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmGA_disjoint; [exact WA| left; lia| | lia| | | |].
      - unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (sfa_hdr _ _ _ _ SF iv b Hiv Hb B16); lia.
      - intros LT. destruct (fb_facts LT) as (FBA & FB8 & FBS). rewrite FBS. pose proof (FBL_apart_blk LT b HbL) as FBB. split; nums; lia.
    Qed.

    Lemma warmA_disjoint_shadow : forall P len, 0 <= P -> 0 < len -> P + len <= ATOP ->
      (loc = true -> P + len <= FB + SA_DS_LOC \/ FB + SA_DS_FKN <= P) ->
      disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)).
    Proof.
      intros P len H1 H2 H3 HL. afacts. pose proof stk_sh_bounds as (SB1 & SB2). rewrite nshz_val by lia.
      pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
      pose proof (div8_bounds ATOP). pose proof (div8_bounds (ac_sp F)).
      pose proof (proj2 lsh_bounds) as LS2.
      eapply warmGA_disjoint; [exact WA| left| left| | | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB, HIGHMEM_LO in *. lia.
      - unfold SHB in *. lia.
      - nums. lia.
      - right. unfold SHB. lia.
      - right. unfold SHB. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
      - intros LT. destruct (fb_facts LT) as (FBA & FB8 & _). split; [nums; lia|].
        destruct (HL LT) as [HL'|HL']; [left|right]; nums; Z.div_mod_to_equations; lia.
    Qed.

    Lemma warmA_disjoint_Vsh : disjoint_from W (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) SA_V_SIZE)).
    Proof.
      afacts. apply warmA_disjoint_shadow; [nums; lia| unfold SA_V_SIZE; lia| nums; lia|].
      intros LT. pose proof (FB_apart_V LT cf0 INF0) as FV. nums. lia.
    Qed.

    Lemma warmA_disjoint_above : forall A n, ac_ab F <= A -> disjoint_from W A n.
    Proof.
      intros A n H1. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply warmGA_disjoint; [exact WA| right; lia| right| right; lia| right; lia| right; lia| |].
      - unfold HIGHMEM_LO in SB2. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in SW. lia.
      - intros LT. destruct (fb_facts LT) as (FBA & FB8 & FBS). rewrite FBS. pose proof (div8_bounds ATOP). split; nums; lia.
    Qed.

    Lemma warmA_outside_shadow : forall a, 0 <= a -> a + 1 <= ATOP ->
      (loc = true -> a < FB + SA_DS_LOC \/ FB + SA_DS_FKN <= a) ->
      outside W (shadow_of a).
    Proof.
      intros a H1 H2 H3. eapply disjoint_outside;
        [apply (warmA_disjoint_shadow a 1); [lia| lia| lia| intros LT; pose proof (H3 LT); lia]|].
      rewrite nshz_val by lia. replace (a + 1 - 1) with a by lia. lia.
    Qed.

    Lemma warmA_outside_shadow_hi : forall a, ac_sp F <= a -> a < 2 ^ 47 -> outside W (shadow_of a).
    Proof.
      intros a H1 H2. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (div8_bounds a). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds ATOP).
      assert (SPA : ac_sp F / 8 <= a / 8) by (apply Z.div_le_mono; lia).
      pose proof (div8_bounds (ac_fr F)).
      eapply warmGA_outside; [exact WA| left| right| | | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB in *. lia.
      - lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - unfold SHB. nums. lia.
      - unfold SHB. nums. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold SHB. nums. lia.
      - intros LT. destruct (fb_facts LT) as (FBA & FB8 & _). split; nums; lia.
    Qed.

    Lemma arena_chain_frame_armA : forall head ar LA',
      (forall b, In b LA' -> In b LA) -> arena_chain psegsAS m head ar LA' -> arena_chain psegsAS m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn.
        exact (warmA_disjoint_hdr (b', A, sz) (SUB _ (or_introl eq_refl)) ltac:(unfold ab3_size; cbn; lia)).
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma AHEAP_frame_armA : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m'.
    Proof.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X0.

      assert (X : warm_baseA F S (l, h)
                  \/ (loc = true /\ FB + SA_DS_LOC <= l /\ h <= FB + SA_DS_FKN)
                  \/ (loc = true /\ shadow_of FB + A_FK_LSH_LO <= l /\ h <= shadow_of FB + A_FK_LSH_HI)).
      { assert (LC : loc = true \/ loc = false) by (generalize loc; intros [|]; auto).
        destruct LC as [LT|LF].
        - rewrite LT in X0. cbv beta iota delta [warm_bodyA] in X0.
          destruct X0 as [X0|[X0|X0]]; [left; exact X0| right; left; split; [exact LT| exact X0]
                                       | right; right; split; [exact LT| exact X0]].
        - rewrite LF in X0. left. exact X0. }
      clear X0. cbv beta iota delta [warm_baseA] in X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_app_range.
      destruct X as [[X|[X|[X|[X|[X|X]]]]]|[(LT & X)|(LT & X)]].
      - left. left. lia.
      - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds (ac_lo F + 4096)).
        pose proof (div8_bounds (ac_sp F)). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. unfold SHB in X. lia.
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + left. right. right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf).
          split; [exact (In_LBa_fk _ _ _ _ INF)|]. nums. lia.
        + left. left. unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - left. right. left. destruct ACI_FILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - left. right. left. destruct ACI_BUF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - right. left. destruct (SI _ X) as (b & Hb & B1 & B2 & B3). exists (to_ablock b). split.
        + apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb.
        + destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
      -
        destruct (FBK LT) as (FBI & _ & _).
        left. right. right. exists SA_DS_FKC, FB, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC).
        split; [exact (In_LBa_fk _ _ _ _ FBI)|].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024. nums. lia.
      -
        destruct (FBK LT) as (FBI & _ & _). destruct (fb_facts LT) as (FBA & FB8 & FBS).
        right. right. right. right.
        exists SA_DS_FKC, FB, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC).
        split; [exact (In_LBa_fk _ _ _ _ FBI)|].
        rewrite FBS in X. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. nums. lia.
    Qed.

    Lemma librep_frame_armA : forall d ps, librep m d ps LA LBL -> arena_blocks_ofA d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha HA.
      split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia. afacts.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - eapply disjoint_outside; [eapply (warmA_disjoint_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. right. exact Hb.
      - eapply disjoint_outside; [eapply (warmA_disjoint_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. left. exact Hb.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. eapply disjoint_outside; [eapply (warmA_disjoint_img a 1)| ]; lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app; right; apply in_or_app;
            [right; exact Hb| left; apply In_lib_arenaA; exact Hb]. }
        destruct HB as (b & Hb & Hr). pose proof (blkA_range _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
        apply warmA_outside_shadow;
          [unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1; lia
          | unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1; lia
          | intros LT; pose proof (FBL_apart_blk LT b Hb) as FBB; unfold SA_DS_LOC, SA_DS_FKN; lia].
    Qed.

    Lemma glob_shz_frame_armA : glob_shzSA m -> glob_shzSA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.

      assert (Ha : 0 <= a < AddrAS.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. afacts.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia).
      apply warmA_outside_shadow; [lia| lia| intros LT; destruct (fb_facts LT) as (FBA & _ & _); nums; lia].
    Qed.

    Lemma rt_cells_frame_armA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwt H := eapply rw_cells_transport; [exact H| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      #[local] Ltac clt H := eapply cell_munchA; [exact MU| apply warmA_disjoint_img; cbn; lia| lia| cbn; lia| exact H].
      split; [split; [rwt S1| rwt S2]|]. split; [rwt U1|]. split; [rwt U2|].
      split; [split; [clt M1| split; [clt M2| split; [clt M3| clt M4]]]|]. split; [rwt L1| rwt L2].
    Qed.

    Lemma aef_cells_frame_armA : forall (d : DS), aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      -
        exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        match goal with |- disjoint_from _ _ ?n => replace n with 4096 by reflexivity end.
        apply warmA_disjoint_img; cbn; lia.
    Qed.

    Lemma astdout_ptr_cells_frame_armA : astdout_ptr_cells m -> astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
    Qed.

    Lemma errno_frame_armA : forall errv, rw_cells psegsAS m RERRNO_A [C4 errv] -> rw_cells psegsAS m' RERRNO_A [C4 errv].
    Proof. intros errv ERR. unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia]. Qed.

     
    Lemma astr_okSA_frame_armA : astr_okSA m -> astr_okSA m'.
    Proof.
      intros (saK & CK & AOKK). exists saK. split; [| exact AOKK].
      eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
      replace (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40001 saK]))
        with 40001 by (vm_compute; reflexivity).
      apply warmA_disjoint_img; lia.
    Qed.

    Lemma rauxv_ok_frame_armA : rauxv_okA m (ac_ab F) -> rauxv_okA m' (ac_ab F).
    Proof.

      intros (av & vs & r & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, vs, r, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply bytes_at_transport; [exact B1| exact MU| apply warmA_disjoint_above; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply warmA_disjoint_above; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.

    Lemma bytes_at_blk_frame_armA : forall b A bs, In b (ac_lb F ++ lib_arenaA LA ++ LBL) -> ab3_addr b <= A ->
      A + zlength bs <= ab3_addr b + ab3_size b -> bytes_at psegsAS m A bs -> bytes_at psegsAS m' A bs.
    Proof.
      intros b A bs Hb H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply warmA_disjoint_blk; [exact Hb| exact H1| unfold zlength in H2; lia| lia].
    Qed.

    Lemma shz0_V_frame_armA : shz0 psegsAS m (V_A F) SA_V_SIZE -> shz0 psegsAS m' (V_A F) SA_V_SIZE.
    Proof.
      intros H. unfold shz0 in *. eapply u8ro_transport; [exact H| exact MU|]. rewrite repeat_length. exact warmA_disjoint_Vsh.
    Qed.

    Lemma warmA_disjoint_lowsh : forall A n, SHB <= A -> A + n <= SHB + AddrAS.img_hi / 8 -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3. afacts. pose proof stk_sh_bounds as (SB1 & SB2). pose proof (div8_bounds ATOP).
      pose proof (div8_bounds AddrAS.img_hi) as DBI.
      eapply warmGA_disjoint; [exact WA| left; nums; lia| left; nums; lia| | right; nums; lia| right; nums; lia| |].
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + pose proof (FKA _ INF) as FK.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
          nums. lia.
        + nums. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
      - intros LT. destruct (fb_facts LT) as (FBA & FB8 & FBS). rewrite FBS. pose proof (div8_bounds AddrAS.img_hi). split; nums; lia.
    Qed.

    Lemma penvA_m_frame_armA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe.
        repeat split; apply warmA_disjoint_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard];
          apply warmA_disjoint_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout)) in exact v).
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout)) in exact v).
        apply warmA_disjoint_lowsh; unfold SHB; pose proof (div8_bounds AddrAS.img_hi); lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FBz & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply warmA_disjoint_img; lia.
        + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply warmA_disjoint_lowsh; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

    Lemma warmA_outside_shadow0 : loc = false -> forall a, 0 <= a -> a + 1 <= ATOP -> outside W (shadow_of a).
    Proof.
      intros LOC a H1 H2. pose proof WA as WA0. rewrite LOC in WA0.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (div8_bounds a). pose proof (div8_bounds ATOP). pose proof (div8_bounds (ac_sp F)).
      eapply warmA_outside; [exact WA0| left| left| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB, HIGHMEM_LO in *. lia.
      - unfold SHB in *. lia.
      - nums. lia.
      - unfold SHB. lia.
      - unfold SHB. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
    Qed.

    Lemma presF_armA_core : loc = false -> presFA AI F (winVA F) m m'.
    Proof.
      intros LOC. pose proof WA as WA0. rewrite LOC in WA0.
      intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      unfold aclientA, winVA, alib_w, GLOBALS_TOP, A_DSLC_LO, A_DSLC_HI in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - eapply warmA_outside; [exact WA0| right; lia| right| exact H2| | |].
        + rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F)). unfold SHB. nums. lia.
        + lia.
        + lia.
        + intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in SW. lia.
      - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3).
        eapply disjoint_outside; [eapply (warmA_disjoint_blk b a 1)| ]; try lia. apply in_or_app. left. exact Hb.
      - pose proof (FKA _ Hb) as FK. pose proof (div8_bounds ATOP).
        eapply warmA_outside; [exact WA0| left; unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FK; lia| | exact NV| | |].
        + unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FK. unfold SHB, HIGHMEM_LO in *. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK. lia.
        + intros iv Hiv. destruct (sfa_fk _ _ _ _ SF iv b Hiv Hb); lia.
      -
        destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI1.
        pose proof (div8_bounds (ac_lo F + 4096)).
        eapply warmA_outside; [exact WA0| left; nums; lia| left| | | | ]; rewrite ?shadow_of_div in *.
        + unfold SHB. nums. lia.
        +
          destruct VLOC0 as (cfV & INFV & _). pose proof (FKA _ INFV) as FKV. cbn in FKV. nums. lia.
        + intros HH. apply NA. right. left. exact HH.
        + intros HH. apply NA. right. right. left. exact HH.
        + intros iv' Hiv'. pose proof (S_win iv' Hiv') as SW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in SW. nums. lia.
      -
        destruct Ha' as [H1|(b & Hb & Hr)].
        + apply warmA_outside_shadow_hi; lia.
        + pose proof (FKA _ Hb) as FK.
          unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK.
          apply (warmA_outside_shadow0 LOC); lia.
    Qed.

    Lemma presF_armLA_core : presFA AI F (winArmSA F FB) m m'.
    Proof.
      intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      unfold aclientA, winArmSA, winVA, alib_w, GLOBALS_TOP, A_DSLC_LO, A_DSLC_HI in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - eapply warmGA_outside; [exact WA| right; lia| right| intros HH; apply H2; right; exact HH| | | |].
        + rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F)). unfold SHB. nums. lia.
        + lia.
        + lia.
        + intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in SW. lia.
        + intros LT. destruct (fb_facts LT) as (FBA & FB8 & FBS). rewrite FBS. split; [intros HH; apply H2; left; exact HH|].
          pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds ATOP). nums. lia.
      - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3).
        eapply disjoint_outside; [eapply (warmA_disjoint_blk b a 1)| ]; try lia. apply in_or_app. left. exact Hb.
      - pose proof (FKA _ Hb) as FKb. pose proof (div8_bounds ATOP).
        eapply warmGA_outside; [exact WA| left; unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FKb; lia| | intros HH; apply NV; right; exact HH| | | |].
        + unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FKb. unfold SHB, HIGHMEM_LO in *. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb. lia.
        + intros iv Hiv. destruct (sfa_fk _ _ _ _ SF iv b Hiv Hb); lia.
        + intros LT. destruct (fb_facts LT) as (FBA & FB8 & FBS). rewrite FBS. split; [intros HH; apply NV; left; exact HH|]. nums. lia.
      -
        destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI1.
        pose proof (div8_bounds (ac_lo F + 4096)).
        eapply warmGA_outside; [exact WA| left; nums; lia| left| | | | | ]; rewrite ?shadow_of_div in *.
        + unfold SHB. nums. lia.
        +
          destruct VLOC0 as (cfV & INFV & _). pose proof (FKA _ INFV) as FKV. cbn in FKV. nums. lia.
        + intros HH. apply NA. right. left. exact HH.
        + intros HH. apply NA. right. right. left. exact HH.
        + intros iv' Hiv'. pose proof (S_win iv' Hiv') as SW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in SW. nums. lia.
        + intros LT. destruct (fb_facts LT) as (FBA & FB8 & _). split; nums; lia.
      -
        destruct Ha' as [H1|(b & Hb & Hr)].
        + apply warmA_outside_shadow_hi; lia.
        + pose proof (FKA _ Hb) as FKb.
          unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb.
          apply warmA_outside_shadow; [lia| lia| intros LT; lia].
    Qed.
  End Transports.

  Lemma minvc_close_armGA : forall loc F FB RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    (loc = true -> In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F) ->
    munch W m m' -> wmono psegsAS m m' -> warmGA loc F FB W S -> scr_ivsA LA S ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI F RNG d' s' m' c'.
  Proof.
    intros loc F FB RNG d d' s s' m m' W S c c' LA LBL errv MO AOK FBK MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN SYS' SBUF' GZ'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & _ & _ & _ & ASTR).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { rewrite HEQ. fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split. { split; [eapply penvA_m_frame_armA; eassumption| exact PENr]. }
    split; [rewrite ET; exact ERRV|].
    split; [exact SYS'|]. split; [exact SBUF'|]. split; [exact GZ'|].
    eapply astr_okSA_frame_armA; eassumption.
  Qed.

  Lemma minvc_close_armA : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegsAS m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI F RNG d' s' m' c'.
  Proof.
    intros F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK.
    exact (minvc_close_armGA false F 0 RNG d d' s s' m m' W S c c' LA LBL errv MO AOK
             (fun X : false = true => False_ind _ (Bool.diff_false_true X))).
  Qed.

  Lemma minvc_close_armLA : forall F FB RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    In (ds_fkblkA FB) (ac_fk F) -> FB mod 32 = 0 -> FB <> ac_fr F ->
    munch W m m' -> wmono psegsAS m m' -> warmLA F FB W S -> scr_ivsA LA S ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI F RNG d' s' m' c'.
  Proof.
    intros F FB RNG d d' s s' m m' W S c c' LA LBL errv MO AOK FBI FB32 FBN.
    exact (minvc_close_armGA true F FB RNG d d' s s' m m' W S c c' LA LBL errv MO AOK
             (fun _ => conj FBI (conj FB32 FBN))).
  Qed.

   
  Lemma minvo_close_armGA : forall loc F FB RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    (loc = true -> In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F) ->
    munch W m m' -> wmono psegsAS m m' -> warmGA loc F FB W S -> scr_ivsA LA S ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAo F RNG d' s' m' c' LA LBL errv.
  Proof.
    intros loc F FB RNG d d' s s' m m' W S c c' LA LBL errv MO AOK FBK MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN SYS' SBUF' GZ'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & _ & _ & _ & ASTR).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { rewrite HEQ. fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split. { split; [eapply penvA_m_frame_armA; eassumption| exact PENr]. }
    split; [rewrite ET; exact ERRV|].
    split; [exact SYS'|]. split; [exact SBUF'|]. split; [exact GZ'|].
    eapply astr_okSA_frame_armA; eassumption.
  Qed.

  Lemma minvo_close_armA : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegsAS m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAo F RNG d' s' m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK.
    exact (minvo_close_armGA false F 0 RNG d d' s s' m m' W S c c' LA LBL errv MO AOK
             (fun X : false = true => False_ind _ (Bool.diff_false_true X))).
  Qed.

  Lemma penvA_rng_mono : forall RNG RNG', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_rng RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_rng RNG'.
  Proof.
    intros RNG RNG' LE (RB & STRS). split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.rrng in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RB].
    - eapply Forall_impl; [| exact STRS]. intros p H.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE| exact H].
  Qed.

  Lemma presF_armA : forall F RNG s LA LBL m m' W S,
    AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m -> actx_siteA F ->
    munch W m m' -> wmono psegsAS m m' -> warmA F W S -> scr_ivsA LA S ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG s LA LBL m m' W S HP AOK MU WM WA SI. fold (LBa F LA LBL) in HP.
    eapply (presF_armA_core (loc := false)) with (FB := 0); first [eassumption | reflexivity | (intros X; discriminate X)].
  Qed.

  Lemma presF_armLA : forall F FB RNG s LA LBL m m' W S,
    AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m -> actx_siteA F ->
    In (ds_fkblkA FB) (ac_fk F) -> FB mod 32 = 0 -> FB <> ac_fr F ->
    munch W m m' -> wmono psegsAS m m' -> warmLA F FB W S -> scr_ivsA LA S ->
    presFA AI F (winArmSA F FB) m m'.
  Proof.
    intros F FB RNG s LA LBL m m' W S HP AOK FBI FB32 FBN MU WM WA SI. fold (LBa F LA LBL) in HP.
    eapply (presF_armLA_core (loc := true)); first [eassumption | (intros _; exact (conj FBI (conj FB32 FBN)))].
  Qed.

  Lemma vhull_presFA : forall F RNG RNG' m m',
    actx_siteA F -> presFA AI F (fun _ => False) m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' ->
    vhull_okA RNG m (V_A F) -> vhull_okA RNG' m' (V_A F).
  Proof.
    intros F RNG RNG' m m' AOK PF LE (VHW & VHR).
    split; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_1024; unfold SA_V_OFF, SA_V_SIZE in VSZ; lia).
    assert (FR0 : 0 <= ac_fr F).
    { pose proof (FKA _ INF) as FK. clear - FK.
      unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
      lia. }
    pose proof (vhullA_in_frame1 (ac_fr F) _ FR32 FR0 FS) as (HL1 & HL64 & HH64 & HLH & HH1).
    fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
    set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
    unfold shw in *. destruct VHW as (W0 & W1 & WH). split; [exact W0|]. split; [exact W1|].
    intros i Hi.
    destruct (vhull_shadow_byte HL HH (shadow_of HL + i) ltac:(lia) HL64 HH64 HLH ltac:(lia)) as (RA & EX).
    assert (R64 : 0 <= shadow_of HL + i < 2 ^ 64) by lia.
    assert (CL : aclientA AI F (fun _ => False) (shadow_of HL + i)).
    { unfold aclientA. right; right; right; right. exists (HL + 8 * (shadow_of HL + i - shadow_of HL)).
      split.
      - right. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)).
        split; [exact INF|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]. lia.
      - split; [cbv beta; intros []| symmetry; exact EX]. }
    destruct (PF _ R64 CL) as [_ WV]. apply WV. apply WH. exact Hi.
  Qed.
End AMinvA.

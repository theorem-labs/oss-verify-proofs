(*                       the LOCAL pure lemmas of AU arm 0 (RULING      a few lines each over the vocabulary, under the 11-15 /
   UBSan names with an A suffix): the model's 32-bit read over the ASan D-state (         's U_A00_lib u32DO / dsl_u32_runO /
   u32DO_sim, whose ArmD/A26D helpers are fixed at the plain pointer type), the cursor move, and the arm frame of arm 0's model
   steps (sd_pc, then two notes) for ArmSpecA.arm_frame. Image-free. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDA := (MD PStateA aptrA DslZlib.zt DslZlib.zobj).
Module NSA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.

(** (          U_A00_lib.v l.45, restated) *)
Lemma zbyte_at_to_bytesA : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the model's byte / 16-bit / 32-bit reads over the ASan D-state (ArmD/A26D u8D / u16D, U_A00_lib u32DO) *)
(* ===================================================================== *)
Definition u8DA (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
Definition u16DA (d : DS) : Z * DS := let '(a, d1) := u8DA d in let '(b, d2) := u8DA d1 in (a + 256 * b, d2).
Definition u32DA (d : DS) : Z * DS := let '(a, d1) := u16DA d in let '(b, d2) := u16DA d1 in (a + 65536 * b, d2).

Ltac mrunA := unfold bindD, pureD, retD, mbind, mret; cbn [ITree.ebind ITree.bind fst snd].

Lemma dsl_u8_runA : forall (d : DS) (st : PStateA), (DslPrimD.dsl_u8 : MDA Z) d st = mret (u8DA d) st.
Proof. intros. reflexivity. Qed.

Lemma dsl_u16_runA : forall (d : DS) (st : PStateA), (DslPrimD.dsl_u16 : MDA Z) d st = mret (u16DA d) st.
Proof.
  intros. unfold DslPrimD.dsl_u16, u16DA, DslPrimD.dsl_u8.
  change (pureD _) with (pureD (T:=DslZlib.zt) (H:=DslZlib.zobj) (St:=PStateA) u8DA).
  mrunA. destruct (u8DA d) as [a d1]. mrunA. destruct (u8DA d1) as [b d2]. reflexivity.
Qed.

Lemma dsl_u32_runA : forall (d : DS) (st : PStateA), (DslPrimD.dsl_u32 : MDA Z) d st = mret (u32DA d) st.
Proof.
  intros. unfold DslPrimD.dsl_u32, u32DA. unfold bindD, retD, mbind. rewrite dsl_u16_runA. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (u16DA d) as [a d1]. cbn [fst snd]. rewrite dsl_u16_runA. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (u16DA d1) as [b d2]. reflexivity.
Qed.

Lemma sd_pc_sameA : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d; reflexivity. Qed.

Lemma u8DA_eq : forall (d : DS), 0 <= d_pc d -> Forall (fun b => 0 <= b < 256) (d_prog d) ->
  u8DA d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d H0 HB. unfold u8DA, obyte.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia; cbn [fst snd].
  - rewrite sd_pc_sameA. reflexivity.
  - rewrite zbyte_at_to_bytesA by assumption. reflexivity.
Qed.

(** the model's read agrees with the machine's (U_u32.u32_val / u32_pc) under VmRepA.vm_rel (fields 3 / 5: pc, frame end) *)
Lemma u32DA_sim : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u32DA d) = u32_val c (to_bytes (d_prog d)) /\ snd (u32DA d) = sd_pc d (u32_pc c (to_bytes (d_prog d))).
Proof.
  intros hp PAY CFG d c REL WF. pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
  pose proof (vw_prog _ WF) as HB. pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
  unfold u32DA, u16DA, u32_val, u32_pc, u32_fun. rewrite E3, E5.
  set (P := to_bytes (d_prog d)).
  rewrite (u8DA_eq d) by (lia || exact HB). fold P.
  pose proof (obyte_range (d_fe d) P (d_pc d) ltac:(lia)) as [R1 Q1].
  destruct (obyte (d_fe d) P (d_pc d)) as [b0 q1] eqn:O1. cbn [fst snd] in R1, Q1 |- *.
  rewrite (u8DA_eq (sd_pc d q1)) by (cbn; lia || exact HB). cbn [d_fe d_pc d_prog sd_pc]. fold P.
  pose proof (obyte_range (d_fe d) P q1 ltac:(lia)) as [R2 Q2].
  destruct (obyte (d_fe d) P q1) as [b1 q2] eqn:O2. cbn [fst snd] in R2, Q2 |- *.
  rewrite (u8DA_eq (sd_pc (sd_pc d q1) q2)) by (cbn; lia || exact HB). cbn [d_fe d_pc d_prog sd_pc]. fold P.
  pose proof (obyte_range (d_fe d) P q2 ltac:(lia)) as [R3 Q3].
  destruct (obyte (d_fe d) P q2) as [b2 q3] eqn:O3. cbn [fst snd] in R3, Q3 |- *.
  rewrite (u8DA_eq (sd_pc (sd_pc (sd_pc d q1) q2) q3)) by (cbn; lia || exact HB). cbn [d_fe d_pc d_prog sd_pc]. fold P.
  destruct (obyte (d_fe d) P q3) as [b3 q4] eqn:O4. cbn [fst snd].
  split; [lia| reflexivity].
Qed.

(* ===================================================================== *)
(** ** the cursor move: sd_pc on the model, set_pc on the cells           *)
(* ===================================================================== *)
Lemma vm_rel_set_pcA : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c p,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d p) (set_pc c p).
Proof.
  intros hp PAY CFG d c p H. destruct c. unfold vm_rel in *. cbn in *.
  destruct H as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
  repeat split; assumption.
Qed.

Lemma vm_wf_sd_pcA : forall (d : DS) p, vm_wf d -> d_op_off d <= p <= d_fe d -> vm_wf (sd_pc d p).
Proof. intros d p W H. destruct W; constructor; cbn in *; try assumption; lia. Qed.

Lemma dinv_sd_pcA : forall (d : DS) p, dinv d -> d_op_off d <= p <= d_fe d -> dinv (sd_pc d p).
Proof. intros d p [W L A H0 B I] H. constructor; cbn; try assumption. apply vm_wf_sd_pcA; assumption. Qed.

(* ===================================================================== *)
(** ** the notes' model steps (note_siteA_r2.vnote_dA) and arm 0's frame  *)
(* ===================================================================== *)
(** (D17b/DU/Tr2/Sp/PA_model.v vnote_d_dinv, over the ASan D-state and note_siteA_r2.vnote_dA; same proof) *)
Lemma vnote_dA_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d ->
  dinv (NSA.vnote_dA fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (KitFacts.fnv_fold_range l _ DG) as FG.
  unfold NSA.vnote_dA. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

Lemma vnote_dA_pcfe : forall fold l (d : DS),
  d_pc (NSA.vnote_dA fold l d) = d_pc d /\ d_fe (NSA.vnote_dA fold l d) = d_fe d
  /\ d_out_bytes (NSA.vnote_dA fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold NSA.vnote_dA.
  destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; cbn -[Z.add zlength]; auto.
Qed.

(** arm 0's model steps: the cursor to p, then two notes of at most 239 bytes each *)
Lemma arm_frame_info0A : forall (d : DS) p l1 l2,
  d_pc d <= p <= d_fe d -> zlength l1 <= 239 -> zlength l2 <= 239 ->
  arm_frame d (NSA.vnote_dA true l2 (NSA.vnote_dA true l1 (sd_pc d p))).
Proof.
  intros d p l1 l2 HP L1 L2.
  unfold NSA.vnote_dA.
  try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *. try unfold zlength in *.
  destruct d; cbn -[Z.ltb Z.add fnv_fold length] in *.
  destruct d_terse; cbn -[Z.ltb Z.add fnv_fold length];
    repeat match goal with |- context [if (?a <? ?b) then _ else _] => destruct (Z.ltb_spec a b) end;
    cbn -[Z.add fnv_fold length] in *;
    constructor; cbn -[Z.add fnv_fold length]; try reflexivity; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; try lia;
    first [ exists []; reflexivity | exists [l1]; reflexivity | exists [l2]; reflexivity | exists [l2; l1]; reflexivity
          | (exists []; rewrite app_nil_l; reflexivity) | lia
          | (split; [lia| apply Z.max_case_strong; intros; lia]) ].
Qed.

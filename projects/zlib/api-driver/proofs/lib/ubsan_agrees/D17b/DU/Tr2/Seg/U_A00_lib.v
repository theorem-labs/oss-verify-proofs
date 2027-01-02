(*                       the LOCAL pure lemmas of arm 0 (UBSan r2), RULING      each a few lines over the vocabulary with no
   built r2 UBSan twin, proved here under its 11-15 name (source named at each). Switch to       's DU twins when built. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op0_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Export U_A00_zline.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** bytes and lines                                                    *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/P_fr_lib.v:201, restated) *)
Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

(** (11-15 D17b/DU/Sp/U_fr_note.v:99, :104, restated) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.

(** the r2 info line (Op0_r2.info_line_r2; the 11-15 P_infoO.info_lineO without the crctab field) *)
Lemma info_line_r2_len : forall slen, 1 <= zlength (info_line_r2 slen) <= 239.
Proof.
  intros slen. unfold info_line_r2, zlength. rewrite !length_app.
  pose proof (udecZ_length (compressBound_m slen)) as L2.
  generalize dependent (length (udecZ (compressBound_m slen))). intros n L2.
  repeat match goal with |- context [length ?l] => let k := eval vm_compute in (length l) in change (length l) with k end.
  lia.
Qed.

Lemma info_line_r2_bytes : forall slen, Forall (fun ch => 0 <= ch < 256) (info_line_r2 slen).
Proof.
  intros slen. unfold info_line_r2.
  repeat first [apply bytes_ok_app| apply bytes_ok_udecZ].
  all: apply (proj2 (Forall_forall _ _)); intros x Hx; vm_compute in Hx; decompose [or] Hx; subst; try contradiction; lia.
Qed.

(** the r2 format and its rendering: D17b/DU/Tr2/Seg/U_A00_zline (ZF_info_flags_r2, zline_info_r2) *)

(* ===================================================================== *)
(** ** the model's 32-bit read (11-15 P_infoO.v:90-101) and the machine's (U_u32.u32_val / u32_pc) *)
(* ===================================================================== *)
Definition u32DO (d : DS) : Z * DS :=
  let '(a, d1) := A26D.u16D d in let '(b, d2) := A26D.u16D d1 in (a + 65536 * b, d2).

Lemma dsl_u32_runO : forall (d : DS) (st : PState),
  (DslPrimD.dsl_u32 : MD PState bptr DslZlib.zt DslZlib.zobj Z) d st = mret (u32DO d) st.
Proof.
  intros. unfold DslPrimD.dsl_u32, u32DO. unfold bindD, retD, mbind. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d) as [a d1]. cbn [fst snd]. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.

Lemma sd_pc_same : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d; reflexivity. Qed.

Lemma u8D_eq : forall (d : DS), 0 <= d_pc d -> Forall (fun b => 0 <= b < 256) (d_prog d) ->
  A26D.u8D d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d H0 HB. unfold A26D.u8D, obyte.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia; cbn [fst snd].
  - rewrite sd_pc_same. reflexivity.
  - rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma u32DO_sim : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u32DO d) = u32_val c (to_bytes (d_prog d)) /\ snd (u32DO d) = sd_pc d (u32_pc c (to_bytes (d_prog d))).
Proof.
  intros hp PAY CFG d c REL WF. pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
  pose proof (vw_prog _ WF) as HB. pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
  unfold u32DO, A26D.u16D, u32_val, u32_pc, u32_fun. rewrite E3, E5.
  set (P := to_bytes (d_prog d)).
  rewrite (u8D_eq d) by (lia || exact HB). fold P.
  pose proof (obyte_range (d_fe d) P (d_pc d) ltac:(lia)) as [R1 Q1].
  destruct (obyte (d_fe d) P (d_pc d)) as [b0 q1] eqn:O1. cbn [fst snd] in R1, Q1 |- *.
  rewrite (u8D_eq (sd_pc d q1)) by (cbn; lia || exact HB). cbn [d_fe d_pc d_prog sd_pc]. fold P.
  pose proof (obyte_range (d_fe d) P q1 ltac:(lia)) as [R2 Q2].
  destruct (obyte (d_fe d) P q1) as [b1 q2] eqn:O2. cbn [fst snd] in R2, Q2 |- *.
  rewrite (u8D_eq (sd_pc (sd_pc d q1) q2)) by (cbn; lia || exact HB). cbn [d_fe d_pc d_prog sd_pc]. fold P.
  pose proof (obyte_range (d_fe d) P q2 ltac:(lia)) as [R3 Q3].
  destruct (obyte (d_fe d) P q2) as [b2 q3] eqn:O3. cbn [fst snd] in R3, Q3 |- *.
  rewrite (u8D_eq (sd_pc (sd_pc (sd_pc d q1) q2) q3)) by (cbn; lia || exact HB). cbn [d_fe d_pc d_prog sd_pc]. fold P.
  destruct (obyte (d_fe d) P q3) as [b3 q4] eqn:O4. cbn [fst snd].
  split; [lia| reflexivity].
Qed.

(* ===================================================================== *)
(** ** the cursor move: sd_pc on the model, set_pc on the cells           *)
(* ===================================================================== *)
Lemma vm_rel_set_pc : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c p,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d p) (set_pc c p).
Proof.
  intros hp PAY CFG d c p H. destruct c. unfold vm_rel in *. cbn in *.
  destruct H as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
  repeat split; assumption.
Qed.

Lemma vm_wf_sd_pc : forall (d : DS) p, vm_wf d -> d_op_off d <= p <= d_fe d -> vm_wf (sd_pc d p).
Proof. intros d p W H. destruct W; constructor; cbn in *; try assumption; lia. Qed.

Lemma dinv_sd_pc : forall (d : DS) p, dinv d -> d_op_off d <= p <= d_fe d -> dinv (sd_pc d p).
Proof. intros d p [W L A H0 B I] H. constructor; cbn; try assumption. apply vm_wf_sd_pc; assumption. Qed.

Lemma mf_sd_pc : forall (d : DS) p, d_pc d <= p <= d_fe d -> mf 0 d (sd_pc d p).
Proof. intros d p H. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(* ===================================================================== *)
(** ** a note's model step (11-15 PA_model.v vnote_d_dinv / vnote_d_mf, for note_siteG_r2's vnote_d_r2) *)
(* ===================================================================== *)
Lemma vnote_d_r2_facts : forall l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> d_pc d <= d_fe d ->
  dinv (vnote_d_r2 true l d) /\ mf 1 d (vnote_d_r2 true l d)
  /\ d_pc (vnote_d_r2 true l d) = d_pc d /\ d_fe (vnote_d_r2 true l d) = d_fe d
  /\ d_out_bytes (vnote_d_r2 true l d) = d_out_bytes d + zlength l.
Proof.
  intros l d LL OB DI PC. pose proof (zlength_nonneg l) as LN.
  destruct DI as [W L A H0 B I]. pose proof (vw_digest _ W) as DG. pose proof (vw_out_written _ W) as OW.
  pose proof (vw_out_bytes _ W) as OBy.
  pose proof (fnv_fold_range l (d_digest d) DG) as FR.
  unfold vnote_d_r2.
  destruct (d_terse d) eqn:T; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))].
  - split; [constructor; cbn; try assumption; destruct W; constructor; cbn in *; try assumption; lia|].
    split; [constructor; cbn; try reflexivity; try lia; exists []; reflexivity|]. cbn. auto.
  - split; [constructor; cbn; try assumption; destruct W; constructor; cbn in *; try assumption; lia|].
    split; [constructor; cbn; try reflexivity; try lia; exists []; reflexivity|]. cbn. auto.
  - split; [constructor; cbn; try assumption; destruct W; constructor; cbn in *; try assumption; lia|].
    split; [constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity); exists [l]; reflexivity|]. cbn. auto.
Qed.

(* ===================================================================== *)
(** ** frame helpers over the r2 UBSan vocabulary (11-15 P_fr_lib.v:232, :286, :336, :345; PA_hnO.v:67; P_infO_lib.v:111) *)
(* ===================================================================== *)
Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.

Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Section Frame.
  Context {rc : runConstT}.

  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  Lemma presP_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. intros X. apply H2. apply HW. exact X.
  Qed.

  Lemma winVP_winArmP : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.

  (** [presP] for V's window from a footprint below SPF or inside V (11-15 P_fr_lib.v:286 presP_of_munch, the arm's window) *)
  Lemma presP_of_munchV : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF + 648)) W ->
    presP F (winVP F) m m'.
  Proof.
    intros F st L m m' W HP CE LS MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ winVP F x)) -> outside W x).
    { intros x Hx. clear MU. unfold winVP, P_V_OFF in Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
      inversion FW as [|iv W' F1 F2]; subst. cbn in F1. unfold P_V_OFF in F1. split; [lia| apply IH; exact F2]. }
    apply OUT. unfold pclient, PRELRO_LO, GLOBALS_TOP in *.
    destruct HC as [[H1 H2]|[HC|[HC _]]].
    - right. split; assumption.
    - left. destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - left. lia.
  Qed.

  (** a callee that changed no cell (munch []) keeps every client address *)
  Lemma presP_of_munch_nil : forall F W m m', munch [] m m' -> wmono psegs m m' -> presP F W m m'.
  Proof. intros F W m m' MU WM a Ha HC. split; [apply MU; exact I| intros X; apply WM; exact X]. Qed.

  (** cells at or above SPF outside the window ride across a [presP] (11-15 PA_hnO.v:67 rw_cells_presP_keepO) *)
  Lemma rw_cells_presP_keep : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** the arm's scratch bands ride across a [presP F (winVP F)] (none meets V) *)
  Lemma pscratch_presV : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((s1 & S1) & (s2 & S2) & (s3 & S3) & (s4 & S4) & (s5 & S5)) PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
    unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists s1| split; [exists s2| split; [exists s3| split; [exists s4| exists s5]]]];
      (eapply rw_cells_presP_keep; [eassumption| exact PR| lia| cbn; lia|];
       intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia).
  Qed.
End Frame.

(** the model's bind in CPS (11-15 D17b/DU/Sp/A_sites.v:771) and a pure run inside a bind (D17b/DU/Sp/A_lib.v:39) *)
Section Run.
  Context {rc : runConstT}.
  Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
  Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H. eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. destruct (g d). apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). rewrite <- E in H. exact H.
  Qed.
End Run.

(*                      (api r2          UBSAN, pin                     , lps         ): target_run segment U_A26 = ARM 26
   (OP_CHECKSUM) of the r2 UBSan pin. Closing theorem U_A26_proof : U_A26_stmt (D17b/DU/Tr2/Seg/U_A26.v = arm_stmtPxB 26 over
   D17b/DU/Tr2/ArmStmtP), from the arm_stmtP-shaped core cksum_U26 (RULING    ) through the shared lift
                                              with BK26 / BKK26.
   PORT of the 11-15 plain D17b/DP/Sp/P_cksumO.v (Theorem cksum_O;         UBSan section: in r2 UBSan dsl_step is inlined, so the
   UBSan walk has the plain shape), the same steps in the same order, over the r2 UBSan vocabulary (D17b/DU/Tr2: V @504, frame
   1312, pscratch bands CB 48 @SPF, CB 32 @SPF+64, CB 8 @SPF+144, CB 240 @SPF+264, CB 56 @SPF+1152) and the r2 UBSan machine
   walk src/U26W1.v, src/U26W2.v (symbol + offset). r2 UBSan code changes from the 11-15 plain arm (in the walk files):
   the op index is spilled to SPF+144 (band 3); dsl_bounded's two byte reads are OUT-OF-LINE dsl_u8 calls (the built
   U_u8.dsl_u8_spec); the five 11-15 frame words at 56..88(sp) are four words at 64..88(sp); two UBSan pointer-overflow guards
   on sc_in + cut (not taken); the restores and the accounting tail are the shared target_run+0x292c / +0x2944 (row P_H1_ACCT).
   SECTION HYPOTHESES (R1,    , R3,    ,    ), each with its 11-15 source (D17b/DP/Sp/P_cksumO.v):
     LR_FRAME, LR_VM (     arm_machP fields lr_frame / lr_vm; 11-15 :136-142 srep_def_frame, srep_inf_frame, trep_frame,
       trep_fp, used only through LibRepP.lr_frame_ok / lr_vm_ok, :150-151);
     TW : towrite_stmt (:145;    );
     STAGE : stage_siteP_stmt librep hp (:146; site                                       );
     CK : ck_callDP_r2 (:147 CK : forall fx, ck_libDP fx; site                               , the evt form of 11-15 CkCallDU);
     Z26 : zstepD 26 = ZArmsGen.op_checksum ps_so set_so_ps (:148; R4: dsl.c fa6ddf48 l.1512-1542 = the 11-15 model op);
     note_siteG_r2 (11-15 lemma A_noteGO.note_siteG from TW, used at :407, :449, :490; site                                 );
     og_t292c_r2, tail_generic_r2, acct_from_tailK_r2 (11-15 lemmas P_infO_lib.acct_from_tailK :152 and the tail pieces
       P_tails_x.tail_201c :548 / P_tails; site                                 , row P_H1_ACCT);
     BK26, BKK26 (     the budget lift; 11-15 ArmBudP.arm_stmtPxB_of0 applied outside the arm).
   Small pure lemmas proved locally (RULING    ), each with its 11-15 source in its comment. Every proof is closed with Qed; Print Assumptions: primitives only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A26_walk1 U_A26_walk2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import CkCallDP_r2 stage_consts_r2 stage_siteP_stmt_r2 note_siteG_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** local kit (RULING      pure lemmas of a few lines, 11-15 source named) *)
(* ===================================================================== *)
(** 11-15 PA_a26.v l.458-474 (hex8 lengths and bytes) and its line tactics l.476-489 *)
Lemma hexdigits_aux_length : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [Lia.lia|]. destruct (v =? 0); [Lia.lia|]. etransitivity; [apply IH|]. cbn. Lia.lia. Qed.
Lemma hex8_length : forall v, (1 <= length (DslZlib.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length 20 v []) as L. cbn [length Nat.add] in L. Lia.lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall f v acc, KitFacts.bytes_ok acc -> KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma bytes_ok_hex8 : forall v, KitFacts.bytes_ok (DslZlib.hex8 v).
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. Lia.lia.
Qed.
(** 11-15 PA_model.v l.67-79 (decimal lengths) *)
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
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Ltac line_bytes := unfold nl; repeat first [apply bytes_ok_hex8| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                                            | apply bytes_ok_app| apply bytes_ok_cons; [Lia.lia|]].
Ltac line_len :=
  unfold zlength, nl; cbv delta [DslBytes.byte];
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  | |- context [sdecZ ?v] =>
      let X := fresh "L" in pose proof (sdecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (sdecZ v); intros
  | |- context [DslZlib.hex8 ?v] =>
      let X := fresh "L" in pose proof (hex8_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (DslZlib.hex8 v); intros
  end;
  repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; Lia.lia.

(** 11-15 PA_a26.v l.442-453: the staged bytes as numbers; the cks models are the zmodel values *)
Lemma to_bytes_unsigned : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.
Lemma adler26_agree : forall l, Forall (fun b => 0 <= b < 256) l -> adler32_z_model 1 l = adler32_m (adler32_m 0 None) (Some l).
Proof. intros l FB. cbn [adler32_m]. apply adler32_z_agree; [apply adler_ok_1| exact FB]. Qed.
Lemma crc26_agree : forall adr l, Forall (fun b => 0 <= b < 256) l -> crc32_z_model adr 0 l = crc32_m (crc32_m 0 None) (Some l).
Proof. intros adr l FB. cbn [crc32_m]. rewrite (crc32_m_agree adr 0 l FB). reflexivity. Qed.

(** 11-15 P_arm_lib.v l.76 and PA_lib.v l.49: two monad steps *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.

(** 11-15 PA_hnO.v l.42, l.67: presP weakening; cells at / above SPF outside the window ride across presP *)
Lemma presP_weakenO : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros rc F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
Qed.
Lemma rw_cells_presP_keepO : forall {rc : runConstT} F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros rc F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

(** the r2 UBSan V window lies inside the arm's window (11-15 P_infO_lib.W17_arm / winVP_W17 for the plain frame) *)
Lemma winVP_armU26 : forall {rc : runConstT} F a, winVP F a -> winArmP F a.
Proof. intros rc F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right; right; right. lia. Qed.

(** two scratch bands again: the four frame words at 64 .. 88(sp) as one CB 32; the op word as one CB 8 (the shapes of 11-15
    P_cksumO.out_band26 and P_infO_lib.hn_band_of_op on the r2 UBSan bands) *)
Lemma sc2_bandU26 : forall (m : mem) (SP : Z) (w0 w1 w2 w3 : word),
  rw_cells psegs m (SP + 64) [C8 w0; C8 w1; C8 w2; C8 w3] -> exists sc2, rw_cells psegs m (SP + 64) [CB 32 sc2].
Proof.
  intros m SP w0 w1 w2 w3 R.
  pose proof (rw_cells_merge psegs m _ [] _ [] (R : rw_cells psegs m (SP + 64) ([] ++ [C8 w0; C8 w1; C8 w2; C8 w3] ++ []))) as Y.
  cbn [app cells_size csize Nat.add] in Y. eexists. exact Y.
Qed.
Lemma sc3_bandU26 : forall (m : mem) (SP : Z) (w : word),
  rw_cells psegs m (SP + 144) [C8 w] -> exists sc3, rw_cells psegs m (SP + 144) [CB 8 sc3].
Proof.
  intros m SP w R.
  pose proof (rw_cells_merge psegs m _ [] _ [] (R : rw_cells psegs m (SP + 144) ([] ++ [C8 w] ++ []))) as Y.
  cbn [app cells_size csize Nat.add] in Y. eexists. exact Y.
Qed.

(** the bounded read of the model (A26D.boundedD) against two dsl_u8 reads of V: the 11-15 UBSan D17b/DU/Sp/A26_sim.v u8_sim,
    u16_sim, bounded_sim, stated with the next D-state written out (sd_pc) instead of A26_sim's dkeep *)
Lemma vm_rel_set_pcU26 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x (E1 & E2 & E3 & Erest). split; [exact E1|]. split; [exact E2|]. split; [reflexivity| exact Erest]. Qed.
Lemma vm_wf_sd_pcU26 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x WF B. destruct d; destruct WF; constructor; cbn in *; try assumption; lia. Qed.
Lemma u8D_relU26 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u8D d) = u8_val c (to_bytes (d_prog d)) /\ snd (u8D d) = sd_pc d (u8_pc c).
Proof.
  intros hp PAY CFG d c R WF. pose proof R as (E1 & E2 & E3 & E4 & E5 & _). pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
  unfold u8D, u8_val, u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd]. split; [reflexivity| destruct d; reflexivity].
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
    split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]| reflexivity].
Qed.
Lemma u16D_relU26 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u16D d) = u16_val c (to_bytes (d_prog d)) /\ snd (u16D d) = sd_pc d (u16_pc c (to_bytes (d_prog d))).
Proof.
  intros hp PAY CFG d c R WF. unfold u16D. pose proof R as (E1 & E2 & E3 & E4 & E5 & _). pose proof (vw_cur _ WF) as CUR.
  pose proof (u8D_relU26 hp PAY CFG d c R WF) as [A1 D1]. destruct (u8D d) as [a d1]. cbn [fst snd] in A1, D1. subst d1.
  assert (B1 : d_pc d <= u8_pc c <= d_fe d) by (pose proof (u8_pc_mono c ltac:(lia)) as X; lia).
  assert (W1 : vm_wf (sd_pc d (u8_pc c))) by (apply vm_wf_sd_pcU26; [exact WF| lia]).
  pose proof (u8D_relU26 hp PAY CFG (sd_pc d (u8_pc c)) (set_pc c (u8_pc c)) (vm_rel_set_pcU26 hp PAY CFG d c (u8_pc c) R) W1)
    as [A2 D2].
  destruct (u8D (sd_pc d (u8_pc c))) as [b d2]. cbn [fst snd] in A2, D2 |- *. subst d2.
  destruct (u16_two_u8 c (to_bytes (d_prog d))) as [EV EP]. cbn [d_prog sd_pc] in A2. subst a b.
  split; [rewrite EV; reflexivity| rewrite EP; destruct d; reflexivity].
Qed.
Lemma boundedD_relU26 : forall hp PAY CFG (d : DS) c (cap : N), vm_rel hp PAY CFG d c -> vm_wf d -> (cap <= 8192)%N ->
  Z.of_N (fst (boundedD cap d)) = u16_val c (to_bytes (d_prog d)) mod (Z.of_N cap + 1)
  /\ snd (boundedD cap d) = sd_pc d (u16_pc c (to_bytes (d_prog d))).
Proof.
  intros hp PAY CFG d c cap R WF HC. unfold boundedD.
  pose proof (u16D_relU26 hp PAY CFG d c R WF) as [A D1]. destruct (u16D d) as [x d1]. cbn [fst snd] in A, D1 |- *. subst x d1.
  pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
  pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _].
  fold (u16_val c (to_bytes (d_prog d))) in B.
  change (DslState.DSL_BUF_MAX Lz) with 65536%N. replace (65536 <? cap)%N with false by (symmetry; apply N.ltb_ge; lia).
  split; [| reflexivity]. rewrite N2Z.inj_mod, Z2N.id, N2Z.inj_add by lia. reflexivity.
Qed.

(** a bounded read is a 0-graded frame and keeps dinv (11-15 PA_model.v l.145-170 prstep_mf / prstep_dinv on boundedD) *)
Lemma sd_pc_mfU26 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x B. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma sd_pc_dinvU26 : forall (d : DS) x, d_pc d <= x <= d_fe d -> dinv d -> dinv (sd_pc d x).
Proof.
  intros d x B [W L A H00 HB HI]. destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.

(** a note is a 1-graded frame and keeps dinv with headroom (11-15 PA_model.v l.172-195 vnote_d_mf / vnote_d_dinv), for the
    note site's vnote_d_r2 (its body is PA_model's vnote_d word for word) *)
(** one delta step of the note site's D-state function, whether the site names it by a definition or an abbreviation *)
Ltac unfold_vnoteU := lazymatch goal with
  | |- context [vnote_d_r2 ?f ?l ?d] => let X := constr:(vnote_d_r2 f l d) in let Y := eval red in X in change X with Y
  end.
Lemma vnote_d_mfU26 : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold_vnoteU. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_dinvU26 : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold_vnoteU. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.
Lemma mf_pcfeU26 : forall k (d d' : DS), mf k d d' -> d_pc d' <= d_fe d'.
Proof. intros k d d' M. destruct M. lia. Qed.

(** a return address is even and below 2^64: by computation *)
Local Ltac retpcU X := rewrite (ret_pc_even X) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
(** a note's unsigned register argument as args_static_r2 wants it *)
Local Ltac luU H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

(** 11-15 P_infO_lib.v l.111: no frame cells *)
Lemma rw_cells_nilU26 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Section Win26U.
Context {rc : runConstT}.

(** the operand-read precondition from the opened invariant (11-15 PA_lib.v l.73-95 u8_pre_ofA, on the r2 UBSan V @504) *)
Lemma u8_pre_ofU26 : forall hp F (d : DS) st m c LA LBL,
  pactx_ok F ->
  VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
  arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
  blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
  ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
  vmc_wf c /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
Proof.
  intros hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
  assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
  assert (WFC : vmc_wf c).
  { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
    all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
    all: exact (proj1 (VAT_lengths _ _ _ V)). }
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  split; [exact WFC|]. split; [| Lia.lia].
  unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
  split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
Qed.
(** a munch inside [lo, SPF) and the arm's own bands keeps what a [presP F (winArmP F)] protects (11-15 P_cksumO.presP_out26 on the
    r2 UBSan bands) *)
Lemma presP_outU26 : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + 64 <= fst iv /\ snd iv <= ac_sp F + 96)
                            \/ (ac_sp F + 144 <= fst iv /\ snd iv <= ac_sp F + 152) \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 1208)) W ->
  presP F (winArmP F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ winArmP F x)) -> outside W x).
  { intros x H1. clear MU. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in H1.
    induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; [exact H1| exact H2].
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. left. lia.
  - unfold ralloc_static in NU. apply OUT. left. lia.
Qed.
End Win26U.

(** the three constant bands lie outside a footprint (pconsts_transport's side goals) *)
Local Ltac bandsU := unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia.

(** cells at / above SPF outside V ride across a site's [presP F (winVP F)] *)
Local Ltac keepVU F m m' H PR :=
  eapply (rw_cells_presP_keepO F (winVP F) m m');
    [exact H| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia].

Section Arm26U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the librep laws this arm uses, in Tr2/ArmStmtP.arm_machP's field shapes (lr_frame, lr_vm) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  Hypothesis TW : towrite_stmt.
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  Hypothesis CK : ck_callDP_r2.
  Hypothesis Z26 : zstepD 26%N = ZArmsGen.op_checksum (ptr:=bptr) ps_so set_so_ps.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis og_t292c_r2 : og_t292c_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis BK26 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.
  Hypothesis BKK26 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.

  Theorem cksum_U26 : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 26%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)).
    unfold P_S_OFF, P_LOCALS_OFF in SB3, SB4.
    (* ---- the scratch layer: sc_in is there, its pointer cell, its block ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (proj1 (rw_cells_app psegs _ _ [_] _) SCC)) as SC0.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    (* ---- the model: op_checksum ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 26%N d) with (zstepD 26%N d).
    rewrite Z26.
    change (ZArmsGen.op_checksum (ptr:=bptr) ps_so set_so_ps) with (opD_checksum (ptr:=bptr) ps_so set_so_ps).
    unfold opD_checksum. cbv zeta.
    unfold arm_regsP. rewrite <- U26_ENTRY_arm. unfold wz in *.
    (* t <- tget ; sc_in is there: no SKIP *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. rewrite T1. cbn [negb].
    (* the op spill word [SPF + 144, SPF + 152) *)
    pose proof (rw_cells_cb_words m (ac_sp F + 144) [] 1 sc3 [] SB2) as SB2w.
    cbn [zcells zjunks app map firstn skipn] in SB2w. clear SB2.
    set (w144 := zjunk _) in SB2w.
    (* ==== target_run+0x19bc: sc_in ; the op word saved ; stage_bytes' arguments ==== *)
    apply implM_prefix'.
    eapply (u26_s0 _ (ac_sp F) (A1 + 16) 26 (Z_to_bv 64 w144) m FR fc);
      [lia| lia| clear - B1 B4 AH; lia| lia| exact MEMI| exact SB2w| exact SC0|].
    intros m1 MI1 OPC1 SC1 MU1 WM1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| bandsU..]).
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (SB01 : rw_cells psegs m1 (ac_sp F) [CB 48 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; lia]).
    assert (SB11 : rw_cells psegs m1 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact SB1| exact MU1| exact WM1| cbn; lia]).
    assert (SB31 : rw_cells psegs m1 (ac_sp F + 264) [CB 240 hl]) by (eapply rw_cells_transport; [exact SB3| exact MU1| exact WM1| cbn; lia]).
    assert (SB41 : rw_cells psegs m1 (ac_sp F + 1152) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB4| exact MU1| exact WM1| cbn; lia]).
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_outU26 F st LA LBL m m1 _); [exact HP| exact AOK| exact MU1| exact WM1|].
      constructor; [right; right; left; cbn; lia| constructor]. }
    (* ==== inb <- stage SC_IN K_RAW (the stage site, sp = SPF) ==== *)
    eapply implMD_bind.
    { eapply (STAGE F d st m1 c (ac_sp F) (A1 + 16) 0%nat K_RAW FR fc).
      (* THE STAGE SITE's SIDE GOALS, ONE NAMED BULLET EACH, in the order of stage_siteP_stmt's premises *)
      - (* S1  pactx_ok F *) exact AOK.
      - (* S2  MINVC F d st m c *) exact MC1.
      - (* S3  dinv d *) exact DI.
      - (* S4  BUFFER-INDEX: i < 3 *) lia.
      - (* S5  POINTER-CELL: the statics' cell of buffer i holds D *)
        replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia. exact SC1.
      - (* S6  D-RANGE: 0 <= D < 2^64 *) clear - B1 B4 AH. lia.
      - (* S7  KIND: K_RAW or K_ZBUF *) left. reflexivity.
      - (* S8  SP-LOW: ac_lo F + STAGE_DEPTHP <= sp *) unfold STAGE_DEPTHP. clear - ALO. lia.
      - (* S9  SP-HIGH: sp <= ac_sp F *) lia.
      - (* S10 SP-ALIGN: sp mod 8 = 0 *) clear - A16. Z.div_mod_to_equations. lia. }
    cbv beta. intros inb d2 st2 ms2 PO2. unfold stageP_post in PO2. cbv beta iota in PO2.
    destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2 & c2 & -> & -> & MC2 & EH2 & EA2 & K12 & MF12 & DI2
                     & ILEN & IBY & INB2 & MU2 & WM2 & PR12).
    cbv beta.
    retpcU U26_RET_STAGE.
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU2.
    unfold STAGE_DEPTHP in MU2.
    pose proof K12 as (J2P & J2C & J2F & J2H & J2T & J2A & J2B & J2S & J2N & J2OB & J2OW & J2DG & J2TE).
    pose proof (mf_pcfeU26 _ _ _ MF12) as PC2.
    (* the frame cells at m2 *)
    assert (OPC2 : rw_cells psegs m2 (ac_sp F + 144) [C8 (Z_to_bv 64 26)]) by keepVU F m1 m2 OPC1 PR12.
    assert (SB02 : rw_cells psegs m2 (ac_sp F) [CB 48 scr]) by keepVU F m1 m2 SB01 PR12.
    assert (SB12 : rw_cells psegs m2 (ac_sp F + 64) [CB 32 sc2]) by keepVU F m1 m2 SB11 PR12.
    assert (SB32 : rw_cells psegs m2 (ac_sp F + 264) [CB 240 hl]) by keepVU F m1 m2 SB31 PR12.
    assert (SB42 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]) by keepVU F m1 m2 SB41 PR12.
    assert (SC2 : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC1| exact MU2| exact WM2|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
    (* ---- re-open at m2 ---- *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofU26 hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & Erest2).
    (* ---- the model: ct <- dsl_bounded n ---- *)
    assert (ENZ : Z.of_N (lengthN inb) = zlength inb) by (rewrite lengthN_length; unfold zlength; lia).
    assert (HCAP : (lengthN inb <= 8192)%N) by lia.
    eapply (implMD_run_bind (DslPrimD.dsl_bounded Lz (lengthN inb)) (A26D.boundedD (lengthN inb))); [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (boundedD_relU26 hp (ac_pay F) (ac_cfg F) d2 c2 (lengthN inb) REL2 WF2 HCAP) as (BB & D3E).
    destruct (A26D.boundedD (lengthN inb) d2) as [ct d3] eqn:EBD.
    cbn [fst snd] in BB, D3E |- *.
    rewrite J2P in BB, D3E. set (P := to_bytes (d_prog d)) in *.
    rewrite ENZ in BB.
    set (n := zlength inb) in *.
    set (cut := Z.of_N ct) in *.
    rewrite ?ENZ.
    assert (NB : n <= 8192) by exact ILEN.
    assert (N0 : 0 <= n) by (subst n; unfold zlength; lia).
    pose proof (vw_cur _ WF2) as CUR2.
    pose proof (u16_bounds (mv_frame_end c2) P (mv_pc c2) ltac:(rewrite E23, E25; lia)) as [UB1 UB2].
    fold (u16_val c2 P) (u16_pc c2 P) in UB1, UB2.
    assert (CUTR : 0 <= cut <= n).
    { rewrite BB. pose proof (Z.mod_pos_bound (u16_val c2 P) (n + 1) ltac:(lia)) as X. lia. }
    set (c3 := set_pc c2 (u16_pc c2 P)) in *.
    assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by (rewrite D3E; apply vm_rel_set_pcU26; exact REL2).
    assert (B3R : d_pc d2 <= u16_pc c2 P <= d_fe d2) by (rewrite <- E23, <- E25; lia).
    assert (WF3 : vm_wf d3) by (rewrite D3E; apply vm_wf_sd_pcU26; [exact WF2| lia]).
    assert (MF23 : mf 0 d2 d3) by (rewrite D3E; apply sd_pc_mfU26; lia).
    assert (DI3 : dinv d3) by (rewrite D3E; apply sd_pc_dinvU26; [lia| exact DI2]).
    assert (MF03 : mf 0 d d3).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF12| exact MF23| lia| lia]. }
    pose proof (mf_pcfeU26 _ _ _ MF03) as PC3.
    assert (OB3 : d_out_bytes d3 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF03) as Xa; clear - Xa RM3; lia).
    (* the heavy combine values travel as variables *)
    remember (crc32_combine_m _ _ _) as vcc eqn:Ecc.
    remember (crc32_combine_gen_m _) as vgen eqn:Egen.
    remember (crc32_combine_op_m _ _ _) as vcg eqn:Ecg.
    (* ---- the staged bytes ; the machine values are the model values ---- *)
    set (staged := to_bytes inb) in *.
    assert (LENn : Z.of_nat (length staged) = n) by (subst staged n; rewrite to_bytes_length; reflexivity).
    assert (INBM : map bv_unsigned staged = inb) by (subst staged; apply to_bytes_unsigned; exact IBY).
    assert (FB1 : Forall (fun b => 0 <= b < 256) (zfirstn cut inb)) by (unfold zfirstn; apply bytes_ok_firstn; exact IBY).
    assert (FB2 : Forall (fun b => 0 <= b < 256) (zskipn cut inb)) by (unfold zskipn; apply ByteFacts.bytes_ok_skipn; exact IBY).
    assert (EF1 : map bv_unsigned (firstn (Z.to_nat cut) staged) = zfirstn cut inb) by (unfold zfirstn; rewrite <- firstn_map, INBM; reflexivity).
    assert (EF2 : map bv_unsigned (skipn (Z.to_nat cut) staged) = zskipn cut inb) by (unfold zskipn; rewrite <- skipn_map, INBM; reflexivity).
    assert (EQa : adler32_z_model 1 (map bv_unsigned staged) = adler32_m (adler32_m 0 None) (Some inb))
      by (rewrite INBM; apply adler26_agree; exact IBY).
    assert (EQc : crc32_z_model (A1 + 16) 0 (map bv_unsigned staged) = crc32_m (crc32_m 0 None) (Some inb))
      by (rewrite INBM; apply crc26_agree; exact IBY).
    assert (EQa1 : adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged)) = adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)))
      by (rewrite EF1; apply adler26_agree; exact FB1).
    assert (EQa2 : adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged)) = adler32_m (adler32_m 0 None) (Some (zskipn cut inb)))
      by (rewrite EF2; apply adler26_agree; exact FB2).
    assert (EQc1 : crc32_z_model (A1 + 16) 0 (map bv_unsigned (firstn (Z.to_nat cut) staged)) = crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)))
      by (rewrite EF1; apply crc26_agree; exact FB1).
    assert (EQc2 : crc32_z_model (A1 + 16 + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) staged)) = crc32_m (crc32_m 0 None) (Some (zskipn cut inb)))
      by (rewrite EF2; apply crc26_agree; exact FB2).
    assert (EQac : adler32_combine_model (adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged)))
                     (adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged))) (n - cut)
                   = adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) (adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) (n - cut)).
    { rewrite adler32_combine_agree, EQa1, EQa2. reflexivity. }
    set (am := adler32_m (adler32_m 0 None) (Some inb)) in *.
    set (cm := crc32_m (crc32_m 0 None) (Some inb)) in *.
    set (a1m := adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (a2m := adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) in *.
    set (c1m := crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (c2m := crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) in *.
    set (acm := adler32_combine_m a1m a2m (n - cut)) in *.
    assert (Ra : 0 <= am < 2^32) by (rewrite <- EQa; apply adler32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rc : 0 <= cm < 2^32) by (rewrite <- EQc; apply crc32_z_model_range; apply bytes_map_unsignedU26).
    assert (Ra1 : 0 <= a1m < 2^32) by (rewrite <- EQa1; apply adler32_z_model_range; apply bytes_map_unsignedU26).
    assert (Ra2 : 0 <= a2m < 2^32) by (rewrite <- EQa2; apply adler32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rc1 : 0 <= c1m < 2^32) by (rewrite <- EQc1; apply crc32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rc2 : 0 <= c2m < 2^32) by (rewrite <- EQc2; apply crc32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rac : 0 <= acm < 2^32).
    { rewrite <- EQac. apply adler32_combine_model_range;
        (apply adler32_z_model_ok; [exact adler_ok_1| apply bytes_map_unsignedU26]). }
    assert (Rgen : 0 <= vgen < 2^32 /\ vgen mod 2^32 <> 0).
    { rewrite Egen, <- crc32_combine_gen_agree. unfold crc32_combine_gen, crc32_combine_gen64.
      replace (n - cut <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [apply x2nmodp_range_any|]. apply x2nmodp_nz_mod; [lia|]. change (2 ^ (32 - 3)) with 536870912. lia. }
    (* ==== target_run+0x19d8: n ; two dsl_u8 calls ; the cut ==== *)
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (rewrite E21; unfold u8ro; subst P; rewrite <- J2P; exact PAY2).
    rewrite J2P in PRE2. fold P in PRE2.
    apply implM_prefix'.
    eapply (u26_s1 _ (ac_sp F) n c2 P m2 FR fc); [lia| lia| lia| exact V2| exact PB2| exact MEMI2| exact PRE2|].
    intros m3 z1 z10 z11 z12 z13 V3 PB3 MI3 MU3 WM3.
    replace (u16_val c2 P mod (n + 1)) with cut by (rewrite BB; reflexivity).
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
    assert (BAND3 : PCONSTS_any F m3) by (eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| bandsU..]).
    assert (SC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC2| exact MU3| exact WM3|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
    assert (BY3 : bytes_at psegs m3 (A1 + 16) staged).
    { eapply bytes_at_transport; [exact INB2| exact MU3|]. rewrite LENn. cbn [disjoint_from]. clear - NB B4 CE ALO. lia. }
    assert (SB13 : rw_cells psegs m3 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact SB12| exact MU3| exact WM3| cbn; lia]).
    (* ==== target_run+0x1a10: the twenty checksum calls ==== *)
    assert (LO' : AddrU.img_hi <= ac_lo F) by (clear - CE AL AH; lia).
    assert (LOSP' : ac_lo F + 128 <= ac_sp F) by (clear - ALO; lia).
    assert (SPHI' : ac_sp F + 1312 <= 2^47) by (clear - AAB AB47; lia).
    assert (PIN1' : 1 <= A1 + 16) by (clear - B1; lia).
    assert (PINB' : A1 + 16 + 8192 <= ac_lo F) by (clear - B4 CE; lia).
    change (Z_to_bv 64 U26_CALLS) with (Z_to_bv 64 U26_CALLS2).
    eapply (u26_calls FR fc CK (ac_sp F) (ac_lo F) (A1 + 16) n staged cut LENn LO' LOSP' SPHI' PIN1' PINB' NB CUTR _ m3 sc2);
      [exact ST3| exact MI3| exact SB13| exact SC3| exact BY3|].
    intros m4 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 vcc' vgen' vcg' Ecc' Egen' Ecg' ST4 MI4 MU4 WM4 CKW4 SC4 BY4.
    unfold ck_wordsU26 in CKW4.
    (* the combine values are the model's; their ranges from the cks forms *)
    assert (Rcc : 0 <= vcc' < 2^32).
    { rewrite Ecc'. unfold crc32_combine, crc32_combine64, crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Rcg : 0 <= vcg' < 2^32).
    { rewrite Ecg'. unfold crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Evgen : vgen' = vgen) by (rewrite Egen', Egen; apply crc32_combine_gen_agree).
    assert (Evcc : vcc' = vcc) by (rewrite Ecc', Ecc, EQc1, EQc2; apply crc32_combine_agree; rewrite <- EQc1; apply crc32_z_model_range; apply bytes_map_unsignedU26).
    assert (Evcg : vcg' = vcg).
    { rewrite Ecg', Ecg, EQc1, EQc2, Evgen. apply crc32_combine_op_agree; [rewrite <- EQc1; apply crc32_z_model_range; apply bytes_map_unsignedU26| clear - Rgen; lia]. }
    clear Ecc' Egen' Ecg'. subst vcc' vgen' vcg'.
    (* the machine values renamed to the model's *)
    rewrite EQa, EQc, EQa1 in CKW4.
    rewrite ?EQac, ?EQa, ?EQa2, ?EQc, ?EQc1, ?EQc2.
    (* ==== target_run+0x1ba4: the agree word ; the first note's arguments ==== *)
    change (Z_to_bv 64 U26_AGREE2) with (Z_to_bv 64 U26_AGREE).
    eapply (u26_n1 _ (ac_sp F) n cut am cm a1m a2m c1m c2m acm vcc vgen vcg m4 FR fc);
      [lia| lia| exact Ra| exact Rc| exact Rac| clear - Rcc; lia| clear - Rcg; lia| exact CKW4|].
    apply evt_done.
    (* ---- the invariant at m4: V's cursor moved (the bounded read), the stack below SPF and the frame words written ---- *)
    assert (MU24 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_lo F, ac_sp F); (ac_sp F + 64, ac_sp F + 96)] m2 m4).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU3]| eapply munch_weaken; [| exact MU4]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM24 : wmono psegs m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
    assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; cbn; lia]. }
    assert (BAND4 : PCONSTS_any F m4) by (eapply pconsts_transport; [exact BAND3| exact MU4| exact WM4| bandsU..]).
    assert (EAR3 : mv_arena c3 = mv_arena c2) by reflexivity.
    assert (EHV3 : mv_h c3 = mv_h c2) by reflexivity.
    assert (MC4 : MINVC F d3 st m4 c3).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d3 st m2 m4 _ c2 c3 LA2 LBL2 errv2);
        try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                  | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND4| exact MU24| exact WM24| exact MI4| exact ST4| exact V4| exact REL3| exact WF3
                  | exact EAR3| exact EHV3| (rewrite D3E; reflexivity)].
      all: try (eapply arena_chain_blocks_of; exact CH2).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR24 : presP F (winArmP F) m2 m4).
    { eapply (presP_outU26 F st LA2 LBL2 m2 m4 _); [exact HP2| exact AOK| exact MU24| exact WM24|].
      constructor; [right; right; right; cbn; lia| constructor; [left; cbn; lia| constructor; [right; left; cbn; lia| constructor]]]. }
    assert (OPC4 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 26)]) by (eapply rw_cells_transport; [exact OPC2| exact MU24| exact WM24| cbn; lia]).
    assert (SB04 : rw_cells psegs m4 (ac_sp F) [CB 48 scr]) by (eapply rw_cells_transport; [exact SB02| exact MU24| exact WM24| cbn; lia]).
    assert (SB34 : rw_cells psegs m4 (ac_sp F + 264) [CB 240 hl]) by (eapply rw_cells_transport; [exact SB32| exact MU24| exact WM24| cbn; lia]).
    assert (SB44 : rw_cells psegs m4 (ac_sp F + 1152) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB42| exact MU24| exact WM24| cbn; lia]).
    (* ---- the three lines ---- *)
    rewrite !Z.eqb_refl. cbn [andb].
    change (if ((am =? acm) && (cm =? vcc) && (cm =? vcg))%bool then 1 else 0) with (Z.b2z ((am =? acm) && (cm =? vcc) && (cm =? vcg))%bool).
    assert (Ragree : -2^31 <= Z.b2z ((am =? acm) && (cm =? vcc) && (cm =? vcg))%bool < 2^31)
      by (destruct ((am =? acm) && (cm =? vcc) && (cm =? vcg))%bool; cbn; lia).
    assert (Rn64 : 0 <= n < 2^64) by (clear - N0 NB; lia).
    assert (Rcut64 : 0 <= cut < 2^64) by (clear - CUTR NB; lia).
    (* ==== note 1: "checksum n=.. cut=.. adler=.. crc=.. agree=.." ==== *)
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d3 st m4 c3 ZF_checksum_n _
                [PA_lu n; PA_lu cut; PA_lu am; PA_lu cm; PA_i (Z.b2z ((am =? acm) && (cm =? vcc) && (cm =? vcg))%bool)] AddrU.a_target_run_47 [] []).
      (* THE NOTE SITE's SIDE GOALS (first note), ONE NAMED BULLET EACH, in the order of note_siteG_r2_body's premises *)
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC F d st m c *) exact MC4.
      - (* N3  FRAME: the caller's cells from sp to SPF: none *) apply rw_cells_nilU26; lia.
      - (* N4  FRAME-SIZE: sp + |frame| = ac_sp F *) cbn; lia.
      - (* N5  SP-ALIGN: sp mod 16 = 0 *) exact A16.
      - (* N6  SP-LOW: ac_lo F + P_VNOTE_DEPTH_r2 <= sp *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
      - (* N8  FMT: fmt_static_r2 A fmt = true *) vm_compute; reflexivity.
      - (* N9  ARGS: args_static_r2 (the six argument registers ++ stw) args *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [luU Rn64|]. split; [luU Rcut64|]. split; [luU Ra|]. split; [luU Rc|]. split; [| exact I].
        split; [exact Ragree| destruct ((am =? acm) && (cm =? vcc) && (cm =? vcg))%bool; vm_compute; reflexivity].
      - (* N10 RENDERS: renders fmt args line *) apply zline_checksum; assumption.
      - (* N11 FP-CALLS: fp_calls .. = [] *) vm_compute; reflexivity.
      - (* N12 LINE-LEN: 1 <= zlength line <= 239 *) line_len.
      - (* N13 LINE-BYTES *) line_bytes.
      - (* N14 STW-TOP: sp + 8 * zlength stw <= ac_sp F + 504 *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM: d_out_bytes d + 239 < 2^63 *) exact OB3.
      - (* N16 frm0 fc *) exact FRM. }
    cbv beta. intros [] d5' st5 ms5 PO5.
    destruct PO5 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FRM5 & Ed5 & MC5 & FRc5 & PR5 & MU5 & WM5).
    cbn [snd] in Ed5. subst d5'.
    set (l1 := s"checksum n=" ++ _ ++ _) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (clear - l1; subst l1; line_len).
    assert (DI5 : dinv (vnote_d_r2 true l1 d3)) by (apply vnote_d_dinvU26; [clear - LL1; lia| exact OB3| exact DI3]).
    assert (MF05 : mf 1 d (vnote_d_r2 true l1 d3)).
    { replace 1 with (0 + 1) by reflexivity. eapply mf_trans; [exact MF03| apply vnote_d_mfU26; [clear - LL1; lia| exact PC3]| lia| lia]. }
    set (d5 := vnote_d_r2 true l1 d3) in *.
    match type of MC5 with MemInvPc _ _ _ _ _ _ ?cx => set (c5 := cx) in * end.
    retpcU U26_RET_N1.
    assert (OB5 : d_out_bytes d5 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as Xa; clear - Xa RM3; lia).
    pose proof (mf_pcfeU26 _ _ _ MF05) as PC5.
    assert (CKW5 : rw_cells psegs m5 (ac_sp F + 64) [C8 (Z_to_bv 64 a1m); C8 (Z_to_bv 64 cm); C8 (Z_to_bv 64 am); C8 (Z_to_bv 64 am)])
      by keepVU F m4 m5 CKW4 PR5.
    pose proof (proj1 (proj1 (rw_cells_app psegs m5 (ac_sp F + 64) [C8 (Z_to_bv 64 a1m)] [_; _; _]) CKW5)) as A1W5.
    (* ==== target_run+0x1bf4: the second note's arguments ; note 2: "  adler_z=.. a1=.. a2=.. comb=.." ==== *)
    apply implM_prefix'.
    eapply (u26_n2 _ (ac_sp F) a1m m5 FR5 fc5); [lia| lia| exact A1W5|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st5 m5 c5 ZF_adler_z _
                [PA_lu am; PA_lu a1m; PA_lu a2m; PA_lu acm] AddrU.a_target_run_48 [] []).
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC *) exact MC5.
      - (* N3  FRAME: none *) apply rw_cells_nilU26; lia.
      - (* N4  FRAME-SIZE *) cbn; lia.
      - (* N5  SP-ALIGN *) exact A16.
      - (* N6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
      - (* N8  FMT *) vm_compute; reflexivity.
      - (* N9  ARGS *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [luU Ra|]. split; [luU Ra1|]. split; [luU Ra2|]. split; [luU Rac| exact I].
      - (* N10 RENDERS *) apply zline_adler_z; assumption.
      - (* N11 FP-CALLS *) vm_compute; reflexivity.
      - (* N12 LINE-LEN *) line_len.
      - (* N13 LINE-BYTES *) line_bytes.
      - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM *) exact OB5.
      - (* N16 frm0 fc *) exact FRM5. }
    cbv beta. intros [] d6' st6 ms6 PO6.
    destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6'.
    set (l2 := s"  adler_z=" ++ _ ++ _) in *.
    assert (LL2 : 1 <= zlength l2 <= 239) by (clear - l2; subst l2; line_len).
    assert (DI6 : dinv (vnote_d_r2 true l2 d5)) by (apply vnote_d_dinvU26; [clear - LL2; lia| exact OB5| exact DI5]).
    assert (MF06 : mf 2 d (vnote_d_r2 true l2 d5)).
    { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mfU26; [clear - LL2; lia| exact PC5]| lia| lia]. }
    set (d6 := vnote_d_r2 true l2 d5) in *.
    match type of MC6 with MemInvPc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
    retpcU U26_RET_N2.
    assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF06) as Xa; clear - Xa RM3; lia).
    pose proof (mf_pcfeU26 _ _ _ MF06) as PC6.
    (* ==== target_run+0x1c14: the third note's arguments ; note 3: "  crc_z=.. c1=.. c2=.. comb=.. gen=.. op=.." ==== *)
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & _).
    destruct BAND6 as (af6 & rp6 & PC6c).
    apply implM_prefix'.
    eapply (u26_n3 _ (ac_sp F) (ac_k F) af6 rp6 m6 FR6 fc6); [lia| lia| exact PC6c|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c6 ZF_crc_z _
                [PA_lu cm; PA_lu c1m; PA_lu c2m; PA_lu vcc; PA_lu vgen; PA_lu vcg] AddrU.a_target_run_49 [] []).
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC *) exact MC6.
      - (* N3  FRAME: none *) apply rw_cells_nilU26; lia.
      - (* N4  FRAME-SIZE *) cbn; lia.
      - (* N5  SP-ALIGN *) exact A16.
      - (* N6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
      - (* N8  FMT *) vm_compute; reflexivity.
      - (* N9  ARGS *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [luU Rc|]. split; [luU Rc1|]. split; [luU Rc2|]. split; [luU Rcc|]. split; [luU Rgen|]. split; [luU Rcg| exact I].
      - (* N10 RENDERS *) apply zline_crc_z; try assumption; clear - Rcc Rcg Rgen; lia.
      - (* N11 FP-CALLS *) vm_compute; reflexivity.
      - (* N12 LINE-LEN *) line_len.
      - (* N13 LINE-BYTES *) line_bytes.
      - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM *) exact OB6.
      - (* N16 frm0 fc *) exact FRM6. }
    cbv beta. intros [] d7' st7 ms7 PO7.
    destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
    cbn [snd] in Ed7. subst d7'.
    set (l3 := s"  crc_z=" ++ _ ++ _) in *.
    assert (LL3 : 1 <= zlength l3 <= 239) by (clear - l3; subst l3; line_len).
    assert (DI7 : dinv (vnote_d_r2 true l3 d6)) by (apply vnote_d_dinvU26; [clear - LL3; lia| exact OB6| exact DI6]).
    assert (MF07 : mf 3 d (vnote_d_r2 true l3 d6)).
    { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply vnote_d_mfU26; [clear - LL3; lia| exact PC6]| lia| lia]. }
    set (d7 := vnote_d_r2 true l3 d6) in *.
    match type of MC7 with MemInvPc _ _ _ _ _ _ ?cx => set (c7 := cx) in * end.
    retpcU U26_RET_N3.
    (* ---- the window from m to m7: inside winArmP ---- *)
    assert (PR47 : presP F (winVP F) m4 m7) by (eapply presP_trans; [exact PR5| eapply presP_trans; [exact PR6| exact PR7]]).
    assert (PRA07 : presP F (winArmP F) m m7).
    { eapply presP_trans; [exact PR01|]. eapply presP_trans; [eapply presP_weakenO; [exact (winVP_armU26 F)| exact PR12]|].
      eapply presP_trans; [exact PR24| eapply presP_weakenO; [exact (winVP_armU26 F)| exact PR47]]. }
    (* ---- the five scratch bands at m7 ---- *)
    assert (OPC7 : rw_cells psegs m7 (ac_sp F + 144) [C8 (Z_to_bv 64 26)]) by keepVU F m4 m7 OPC4 PR47.
    assert (SB07 : rw_cells psegs m7 (ac_sp F) [CB 48 scr]) by keepVU F m4 m7 SB04 PR47.
    assert (SB37 : rw_cells psegs m7 (ac_sp F + 264) [CB 240 hl]) by keepVU F m4 m7 SB34 PR47.
    assert (SB47 : rw_cells psegs m7 (ac_sp F + 1152) [CB 56 loc]) by keepVU F m4 m7 SB44 PR47.
    assert (CKW7 : rw_cells psegs m7 (ac_sp F + 64) [C8 (Z_to_bv 64 a1m); C8 (Z_to_bv 64 cm); C8 (Z_to_bv 64 am); C8 (Z_to_bv 64 am)])
      by keepVU F m4 m7 CKW4 PR47.
    assert (PSCR7 : pscratch F m7).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF.
      split; [exists scr; exact SB07|]. split; [exact (sc2_bandU26 m7 (ac_sp F) _ _ _ _ CKW7)|].
      split; [exact (sc3_bandU26 m7 (ac_sp F) _ OPC7)|]. split; [exists hl; exact SB37| exists loc; exact SB47]. }
    assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    (* ==== ret DSL_OK ; target_run+0x1c40: rc 0 ; +0x292c the shared reloads ; +0x2944 the accounting tail ==== *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 26%N d d7 m m7 st7 c7 DSL_OK AOK NOK NLE NSK ltac:(unfold DSL_OK; lia) MC7 PSCR7 PRA07 DI7 AF7)
      as (WFC7 & V7' & MEMI7' & SP0 & SPB & PRIME7 & TK).
    pose proof MC7 as (LA7 & LBL7 & errv7 & _ & _ & _ & BAND7 & _).
    destruct BAND7 as (af7 & rp7 & PC7c).
    eapply u26_s7a.
    change (Z_to_bv 64 U26_T292C) with (Z_to_bv 64 P_T292C).
    eapply (og_t292c_r2 _ (ac_sp F) (ac_k F) af7 rp7 26 m7 FR7 fc7); [lia| lia| lia| exact MEMI7'| exact PC7c| exact OPC7|].
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c7 FR7 fc7 WFC7 m7 26 0); [lia| lia| exact V7'| exact PRIME7| exact MEMI7'|].
    eapply TK. exact FRM7.
  Qed.

  (** the fixed statement: the x form, then the budget lift (RULING    ,                             ) *)
  Theorem U_A26_proof : U_A26.U_A26_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A26.U_A26_stmt.
    apply (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 26%N); [| exact BK26| exact BKK26].
    apply arm_stmtPx_of. exact cksum_U26.
  Qed.

End Arm26U.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate RuntimeInsertionProofA to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/FsKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipKillSiteAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA CalleeF6a AsanCalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_hput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS GzBoundS GzCloseM HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU ExitKitSAU ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA A_hputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeInsertionA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAUx.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Section HsiteCPrefix.
  Context {rc : runConstT}.
  Lemma implMDA_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q ms H. unfold implMDA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'. Qed.
End HsiteCPrefix.

Ltac dvcbnH :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t].
Ltac dvcbnH_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t] in H.

Definition choiceDA (n : N) (d : DS) : N * DS :=
  let '(b, d1) := u8DA d in ((if (n =? 0)%N then 0%N else (Z.to_N b mod n)%N), d1).

Lemma dsl_choice_runA : forall n (d : DS) (s : PStateA), (DslPrimD.dsl_choice n : MDA N) d s = mret (choiceDA n d) s.
Proof.
  intros n d s. unfold DslPrimD.dsl_choice, choiceDA, DslPrimD.dsl_u8, u8DA.
  unfold bindD, pureD, retD, mbind, mret. cbn [ITree.ebind ITree.bind fst snd].
  destruct (d_fe d <=? d_pc d); reflexivity.
Qed.

Section RunA.
  Context {rc : runConstT}.

  Lemma implMDA_run_bind : forall {A B} RNG (f : MDA A) (g : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    implMDA RNG (k (fst (g d)) (snd (g d))) s Q ms -> implMDA RNG (bindD f k d) s Q ms.
  Proof.
    intros A B RNG f g k d s Q ms RUN H. unfold bindD.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => p = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - unfold implMDA. rewrite RUN. fold (implMDA RNG (mret (g d)) s (fun p s' RNG' ms' => p = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms) ms).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.

  Lemma implMDA_run : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.

  Lemma implMDA_bindD_cps : forall {A B} RNG (mm : MDA A) (f : A -> MDA B) (d : DS) s Q ms,
    implMDA RNG (mm d) s (fun r s' RNG' ms' => implMDA RNG' (f (fst r) (snd r)) s' Q ms') ms ->
    implMDA RNG (bindD mm f d) s Q ms.
  Proof.
    intros A B RNG mm f d s Q ms H. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|]. intros a s' RNG' ms' H1. exact H1.
  Qed.

  Lemma implMDA_modify_bind : forall {B} RNG (f : DS -> DS) (k : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (k tt (f d)) s Q ms -> implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H. apply (implMDA_run_bind RNG _ (fun d0 => (tt, f d0))); [| exact H].
    intros s0. reflexivity.
  Qed.

  Lemma implMDA_retD' : forall {A} RNG (a : A) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (a, d) s RNG) ms -> implMDA RNG (DslPrimD.ret a d) s Q ms.
  Proof.
    intros A RNG a d s Q ms H. apply (implMDA_run RNG _ (fun d0 => (a, d0))); [intros s0; reflexivity| exact H].
  Qed.
End RunA.

Definition dkeepA (d d' : DS) : Prop :=
  d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_fe d' = d_fe d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_arena d' = d_arena d
  /\ d_blocks d' = d_blocks d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_out_bytes d' = d_out_bytes d
  /\ d_out_written d' = d_out_written d /\ d_digest d' = d_digest d /\ d_terse d' = d_terse d /\ d_live d' = d_live d
  /\ d_blocks d' = d_blocks d.

Lemma zbyte_at_to_bytesA : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

Section SimA.
  Variable hp : option zobj -> Z -> Prop.
  Variables PAY CFG : Z.

  Lemma u8_simA : forall (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    fst (u8DA d) = u8_val c (to_bytes (d_prog d)) /\ vm_rel hp PAY CFG (snd (u8DA d)) (set_pc c (u8_pc c))
    /\ vm_wf (snd (u8DA d)) /\ dkeepA d (snd (u8DA d)).
  Proof.
    intros d c R WF. pose proof R as (E1 & E2 & E3 & E4 & E5 & Erest). pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    unfold u8DA, u8_val, u8_pc. rewrite E3, E5.
    destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      split; [reflexivity|]. split; [| split; [exact WF| repeat split; reflexivity]].
      unfold vm_rel in R |- *. vmcbn. repeat match type of R with _ /\ _ => destruct R as [? R] end.
      repeat split; assumption.
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      split; [symmetry; apply zbyte_at_to_bytesA; [exact FB| lia]|].
      split.
      + unfold vm_rel in R |- *. dvcbnH. vmcbn. repeat match type of R with _ /\ _ => destruct R as [? R] end.
        repeat split; try assumption. all: lia.
      + split; [| repeat split; reflexivity].
        destruct WF; constructor; dvcbnH; try assumption. all: lia.
  Qed.
End SimA.

Lemma Z_nat_NA : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.
Lemma hput_list_set_nthA : forall (hs : list (Z * Z * Z)) i e, (i < length hs)%nat -> hput_list hs i e = set_nth i hs e.
Proof.
  induction hs as [|x hs IH]; intros [|i] e Hi; cbn in Hi |- *; try lia; unfold hput_list; cbn; [reflexivity|].
  f_equal. rewrite <- (IH i e) by lia. unfold hput_list. reflexivity.
Qed.
Lemma hclear_list_set_nthA : forall (hs : list (Z * Z * Z)) i, (i < length hs)%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list hs i = set_nth i hs hzero.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list.
  induction hs as [|e hs IH]; intros [|i] Hi; cbn in Hi |- *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.
Lemma map_set_nthA : forall {A B} (f : A -> B) (l : list A) i v, map f (set_nth i l v) = set_nth i (map f l) (f v).
Proof. induction l as [|x l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_set_nthA : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. induction l as [|x l IH]; intros [|i] a b; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_nth_errorA : forall {A} (l : list A) i a, nth_error l i = Some a -> set_nth i l a = l.
Proof. induction l as [|x l IH]; intros [|i] a H; cbn in H |- *; try discriminate; [inversion H; reflexivity| rewrite (IH i a H); reflexivity]. Qed.
Lemma pws_set_hA : forall c hs, pws (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h c hs) = map (fun x : Z * Z * Z => snd (fst x)) hs.
Proof. intros c hs. reflexivity. Qed.
Lemma pws_hclearA : forall c i, (i < length (mv_h c))%nat ->
  pws (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) i)) = set_nth i (pws c) 0.
Proof. intros c i Hi. rewrite pws_set_hA, hclear_list_set_nthA by exact Hi. rewrite map_set_nthA. reflexivity. Qed.
Lemma pws_hclear_restoreA : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i ->
  set_nthN (Z.to_N i) (pws (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))) p = pws c.
Proof.
  intros c i kd p n E Hi. assert (L : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
  rewrite pws_hclearA by exact L. rewrite set_nthN_set_nth, Z_nat_NA by exact Hi. rewrite set_nth_set_nthA.
  apply set_nth_nth_errorA. unfold pws. rewrite nth_error_map, E. reflexivity.
Qed.
Lemma sd_h_sd_hA : forall (d : DS) h1 h2, sd_h (sd_h d h1) h2 = sd_h d h2.
Proof. intros d h1 h2. destruct d; reflexivity. Qed.
Lemma d_h_sd_hA : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros d h. destruct d; reflexivity. Qed.
Lemma sd_blocks_sameA : forall (d : DS), sd_blocks d (d_blocks d) = d.
Proof. intros d. destruct d; reflexivity. Qed.
Lemma kill_frame_reflA : forall (d : DS), kill_frame d d.
Proof. intros d. constructor; [symmetry; apply sd_blocks_sameA| apply incl_refl]. Qed.
Lemma set_nthN_twiceA : forall {A} (l : list A) i (a b : A), set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros A l i a b. rewrite !set_nthN_set_nth. apply set_nth_set_nthA. Qed.
Lemma nthN_set_nthN_sameA : forall {A} (l : list A) i (a d0 : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l a) d0 = a.
Proof. intros A l i a d0 Hi. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. Qed.
Lemma nthN_set_nthN_otherA : forall {A} (l : list A) i j (a d0 : A), j <> i -> nthN j (set_nthN i l a) d0 = nthN j l d0.
Proof. intros A l i j a d0 NE. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_other. lia. Qed.

Lemma head_in_pay_arenaA : forall (b : ablk3) LA, (5 <= length (b :: LA))%nat -> In b (pay_arenaA (b :: LA)).
Proof.
  intros b LA HL. unfold pay_arenaA. cbn [length] in HL |- *.
  destruct (length LA) as [|[|[|[|k]]]] eqn:E; try lia. replace (S (S (S (S (S k)))) - 4)%nat with (S k) by lia. cbn. left. reflexivity.
Qed.
Lemma head_in_lib_arenaA : forall (b : ablk3) LA, (4 <= length (b :: LA))%nat -> In b (lib_arenaA (b :: LA)).
Proof.
  intros b LA HL. unfold lib_arenaA. cbn [length] in HL |- *.
  destruct (length LA) as [|[|[|k]]] eqn:E; try lia. replace (S (S (S (S k))) - 3)%nat with (S k) by lia. cbn. left. reflexivity.
Qed.
Lemma In_lib_arenaA : forall (b : ablk3) LA, In b (lib_arenaA LA) -> In b LA.
Proof. intros b LA H. unfold lib_arenaA in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

Lemma Forall_set_nthA {A} (P : A -> Prop) : forall (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof. induction l as [|x l IH]; intros [|i] v Hl Hv; cbn; [constructor| constructor| |]; inversion Hl; subst; constructor; auto. Qed.
Lemma vm_wf_set_hA : forall (d : DS) hs, vm_wf d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
Proof. intros d hs W L F. destruct W; constructor; cbn; auto. Qed.
Lemma dinv_set_hA : forall (d : DS) hs, dinv d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall (fun e => h_kind e = 0 -> e = h_empty) hs ->
  Forall hbytes_ok hs -> dinv (sd_h d hs).
Proof. intros d hs [W L A H00 HBY HID] Lh F F0 FB. constructor; cbn; auto. apply vm_wf_set_hA; auto. Qed.
Lemma dinv_clear_slotA : forall (d : DS) slot, dinv d -> dinv (hclr slot d).
Proof.
  intros d slot Hd. unfold hclr. apply dinv_set_hA; [exact Hd| | | |].
  - rewrite length_set_nthN. exact (vw_h_len _ (di_wf _ Hd)).
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (vw_h _ (di_wf _ Hd))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (di_h0 _ Hd)| reflexivity].
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (di_bytes _ Hd)| apply hbytes_ok_empty].
Qed.

Lemma dinv_u8DA : forall (d : DS), dinv d -> dinv (snd (u8DA d)).
Proof.
  intros d [W L A H00 HBY HID]. unfold u8DA. destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT]; cbn [snd].
  - constructor; assumption.
  - pose proof (vw_cur _ W) as CUR. constructor; dvcbnH; try assumption.
    destruct W; constructor; dvcbnH; try assumption. lia.
Qed.

Section HsRelA.
  Variable hp : option zobj -> Z -> Prop.
  Lemma hs_rel_nth_errorA : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.
  Lemma hs_rel_putA : forall hs cs i e c0, hs_rel hp hs cs -> (i < length cs)%nat -> h_rel hp e c0 ->
    hs_rel hp (set_nth i hs e) (set_nth i cs c0).
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e c0 R Hi HR; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [_ R']. split; [exact HR| exact R'].
    - destruct R as [R1 R']. split; [exact R1|]. apply IH; [exact R'| lia| exact HR].
  Qed.
  Lemma hs_rel_clearA : forall hs cs i, hp None 0 -> hs_rel hp hs cs -> (i < length cs)%nat ->
    hs_rel hp (set_nth i hs h_empty) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list cs i).
  Proof.
    intros hs cs i H0 R Hi. rewrite hclear_list_set_nthA by exact Hi. apply hs_rel_putA; [exact R| exact Hi|].
    unfold h_rel, hzero. cbn. repeat split; try lia. exact H0.
  Qed.
End HsRelA.

Lemma bytes_at_zero_patchA : forall (m m' : mem) W A N B K,
  bytes_at psegsAUS m A (repeat (Z_to_bv 8 0) N) -> bytes_at psegsAUS m' B (repeat (Z_to_bv 8 0) K) -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat N -> ~ (B <= x < B + Z.of_nat K) -> outside W x) ->
  bytes_at psegsAUS m' A (repeat (Z_to_bv 8 0) N).
Proof.
  intros m m' W A N B K (A0 & A1 & HA) (B0 & B1 & HB) MU OUT. rewrite repeat_length in A1, B1.
  split; [exact A0|]. split; [rewrite repeat_length; exact A1|]. intros i Hi. rewrite repeat_length in Hi.
  rewrite nth_error_repeat by exact Hi.
  destruct (Z.le_gt_cases B (A + Z.of_nat i)) as [L1|L1];
    [destruct (Z.lt_ge_cases (A + Z.of_nat i) (B + Z.of_nat K)) as [L2|L2]|].
  - pose proof (HB (Z.to_nat (A + Z.of_nat i - B)) ltac:(rewrite repeat_length; lia)) as E.
    rewrite nth_error_repeat in E by lia. rewrite Z2Nat.id in E by lia.
    replace (B + (A + Z.of_nat i - B)) with (A + Z.of_nat i) in E by ring. exact E.
  - assert (Ex : m' (Mem.wa (A + Z.of_nat i)) = m (Mem.wa (A + Z.of_nat i))).
    { apply MU. rewrite Mem.wa_unsigned by lia. apply OUT; lia. }
    pose proof (HA i ltac:(rewrite repeat_length; lia)) as E. rewrite nth_error_repeat in E by lia.
    unfold mrd in *. rewrite Ex. exact E.
  - assert (Ex : m' (Mem.wa (A + Z.of_nat i)) = m (Mem.wa (A + Z.of_nat i))).
    { apply MU. rewrite Mem.wa_unsigned by lia. apply OUT; lia. }
    pose proof (HA i ltac:(rewrite repeat_length; lia)) as E. rewrite nth_error_repeat in E by lia.
    unfold mrd in *. rewrite Ex. exact E.
Qed.

Lemma disjoint_from_subA : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from W A' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros A n A' n' H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [D H]. split; [lia|]. eapply IH; eauto.
Qed.

Lemma scratch_okA_munchA : forall W m m' (d d' : DS) LA,
  scratch_okA m d LA -> d_t d' = d_t d -> munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W AddrAUS.d_sc_in 8 -> disjoint_from W AddrAUS.d_sc_out 8 -> disjoint_from W AddrAUS.d_sc_dict 8 ->
  disjoint_from W AddrAUS.d_sc_win 8 -> (forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)) ->
  scratch_okA m' d' LA.
Proof.
  intros W m m' d d' LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                         & J1 & J2 & J3) ET MU WM D1 D2 D3 D4 DB.
  unfold scratch_okA. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
  exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
  assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  pose proof (DB _ I1) as E1. pose proof (DB _ I2) as E2. pose proof (DB _ I3) as E3. unfold ab3_addr, ab3_size in E1, E2, E3.
  cbn [fst snd] in E1, E2, E3.
  assert (S8 : Z.of_nat (cells_size [CB 8192 j1]) = 8192) by (vm_compute; reflexivity).
  assert (S16 : Z.of_nat (cells_size [CB 16384 j2]) = 16384) by (vm_compute; reflexivity).
  assert (S32 : Z.of_nat (cells_size [CB 32768 j3]) = 32768) by (vm_compute; reflexivity).
  split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM| exact D1]|].
  split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM| exact D2]|].
  split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| exact D3]|].
  split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM| exact D4]|].
  split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM|]; rewrite S8; eapply disjoint_from_subA; [exact E1| lia| lia| lia]|].
  split; [eapply rw_cells_transport; [exact J2| exact MU| exact WM|]; rewrite S16; eapply disjoint_from_subA; [exact E2| lia| lia| lia]|].
  eapply rw_cells_transport; [exact J3| exact MU| exact WM|]; rewrite S32. eapply disjoint_from_subA; [exact E3| lia| lia| lia].
Qed.

Lemma stdout_file_munchA : forall W m m' so, stdout_file m so -> munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W RSTDOUT 232 -> disjoint_from W RSTDOUT_BUF 1024 -> stdout_file m' so.
Proof.
  intros W m m' so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM D1 D2.
  exists flags, mode, tail, bufbytes.
  split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| exact D1]|].
  split; [exact F2|].
  split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| exact D2]|].
  exact (conj F4 (conj F5 F6)).
Qed.

Lemma hput_ws_disjA : forall vA slot sp X n, 0 <= slot < 16 ->
  (X + n <= vA + 16 \/ vA + 648 <= X) -> (X + n <= sp - 4192 \/ sp <= X) ->
  (X + n <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X) ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws vA slot sp) X n.
Proof.
  intros vA slot sp X n SL H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws.
  cbn [disjoint_from fst snd]. repeat split; try exact I; lia.
Qed.

Lemma wview_agreeA : forall (m m' : mem) a, m' a = m a -> wview psegsAUS m' a = wview psegsAUS m a.
Proof. intros m m' a E. unfold wview. rewrite E. reflexivity. Qed.

Lemma rw_cells_agreeA : forall (m m' : mem) A cs, rw_cells psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegsAUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    rewrite (wview_agreeA m m' (Mem.wa (A + i))) by (apply EQ; lia). apply WW. exact Hi.
Qed.

Lemma rw_cells_C8_eqHA : forall m A (x y : word), rw_cells psegsAUS m A [C8 x] -> rw_cells psegsAUS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Lemma arena_chain_uniqHA : forall m head ar (LA1 LA2 : list ablk3),
  arena_chain psegsAUS m head ar LA1 -> arena_chain psegsAUS m head ar LA2 -> LA1 = LA2.
Proof.
  intros m head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b1 A1] s1] LA1] [|[[b2 A2] s2] LA2] H1 H2;
    cbn in H1, H2; try contradiction; try reflexivity.
  destruct H1 as (-> & -> & -> & P1 & T1 & n1 & R1 & C1). destruct H2 as (-> & -> & E3 & P2 & T2 & n2 & R2 & C2). subst A2.
  assert (E : n1 = n2).
  { pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS _ _ [_] _) R1)) as R1'. pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS _ _ [_] _) R2)) as R2'.
    pose proof (rw_cells_C8_eqHA _ _ _ _ R1' R2') as EW. apply (f_equal bv_unsigned) in EW.
    assert (RN : forall n LA, arena_chain psegsAUS m n ar LA -> 0 <= n < 2^64).
    { intros n [|[[b0 A0] s0] LA0] HC; destruct ar as [|[b' t'] ar']; cbn in HC; try contradiction; [lia|].
      destruct HC as (_ & _ & -> & PA & _ & nx & RX & _). pose proof (rw_cells_bound _ _ _ _ RX) as RB. cbn in RB. lia. }
    pose proof (RN _ _ C1) as Q1. pose proof (RN _ _ C2) as Q2. rewrite !unsigned_lit in EW by lia. exact EW. }
  subst n2. f_equal. exact (IH _ _ _ C1 C2).
Qed.

Lemma arena_chain_hdr_keepHA : forall m m' head ar (LA : list ablk3),
  (forall b a, In b LA -> 16 <= ab3_size b -> ab3_addr b <= a < ab3_addr b + 16 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  arena_chain psegsAUS m head ar LA -> arena_chain psegsAUS m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *;
    try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - eapply rw_cells_agreeA; [exact RC|]. intros a Ha. apply (K (b, A, t) a); [left; reflexivity| unfold ab3_size; cbn [snd]; lia|].
    unfold ab3_addr. cbn [fst snd]. cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. lia.
  - apply IH; [| exact CH']. intros b0 a Hb. apply K. right. exact Hb.
Qed.

Lemma rw_cells_restoreA : forall m m' A cs,
  rw_cells psegsAUS m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) ->
  stk psegsAUS m' A (A + Z.of_nat (cells_size cs)) -> rw_cells psegsAUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ ST. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd. rewrite EQ by (rewrite CL in Hi; lia).
    reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct ST as (_ & _ & S3).
    apply (proj1 (S3 (A + i) ltac:(lia))).
Qed.


 
 
 
Lemma nshz_win4096 : forall sp, sp mod 16 = 0 -> 4192 <= sp -> Z.of_nat (nshz (sp - 4192) 4096) = 512.
Proof. intros sp H1 H2. rewrite nshz_val by lia. Z.div_mod_to_equations. lia. Qed.
Lemma nshz_win4128 : forall sp, sp mod 16 = 0 -> 4192 <= sp -> Z.of_nat (nshz (sp - 4192) 4128) = 516.
Proof. intros sp H1 H2. rewrite nshz_val by lia. Z.div_mod_to_equations. lia. Qed.

Lemma hput_ws_outside_shA : forall vA slot sp x, 0 <= slot < 16 ->
  (vA + 648 <= SHB \/ HIGHMEM_LO <= vA) -> HIGHMEM_LO + 4192 <= sp -> sp mod 16 = 0 ->
  SHB <= x < HIGHMEM_LO ->
  ~ (shadow_of (sp - 4192) <= x < shadow_of (sp - 4192) + 516) ->
  outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws vA slot sp) x.
Proof.
  intros vA slot sp x SL HV HS H16 HX HN. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws.
  rewrite (nshz_win4096 sp H16 ltac:(unfold HIGHMEM_LO in HS; lia)). unfold SHB, HIGHMEM_LO in *.
  cbn [outside]. repeat split; try exact I; lia.
Qed.

Lemma stk_shadow_rangeA : forall spT, HIGHMEM_LO + 131072 <= spT -> spT <= 2 ^ 47 ->
  SHB <= shadow_of (spT - 131072)
  /\ shadow_of (spT - 131072) + Z.of_nat (nshz (spT - 131072) 131072) <= HIGHMEM_LO.
Proof.
  intros spT H1 H2. unfold HIGHMEM_LO in *. rewrite shadow_of_div, nshz_val by lia. unfold SHB. Z.div_mod_to_equations. lia.
Qed.

Lemma stk_shadow_bandA : forall spT x, HIGHMEM_LO + 131072 <= spT -> spT <= 2 ^ 47 ->
  shadow_of (spT - 131072) <= x < shadow_of (spT - 131072) + Z.of_nat (nshz (spT - 131072) 131072) ->
  SHB <= x < HIGHMEM_LO.
Proof.
  intros spT x H1 H2 HX. unfold HIGHMEM_LO in *. rewrite shadow_of_div, nshz_val in HX by lia. unfold SHB in *.
  Z.div_mod_to_equations. lia.
Qed.

 
 
 
Lemma zt_set_sameA : forall t : zt, zt_set_errno (zt_set_sys t (zt_sys t)) (zt_errno t) = t.
Proof. intros t. destruct t; reflexivity. Qed.

Lemma kill_frame_gz_blocksA : forall (d : DS) bl, incl bl (d_blocks d) -> kill_frame_gz d (sd_blocks d bl).
Proof.
  intros d bl S. constructor.
  - destruct d; cbn. first [rewrite zt_set_sameA; reflexivity| reflexivity].
  - destruct d; cbn. exact S.
  - destruct d; cbn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S. lia.
Qed.

Lemma kill_frame_gz_ofA : forall (d d' : DS), kill_frame d d' -> kill_frame_gz d d'.
Proof. intros d d' [E S]. rewrite E. apply kill_frame_gz_blocksA. exact S. Qed.

Lemma kill_frame_gz_reflA : forall (d : DS), kill_frame_gz d d.
Proof. intros d. apply kill_frame_gz_ofA. apply kill_frame_reflA. Qed.

 
 
 
Lemma locale_munchA : forall W (m m' : mem), kill_stmtSAU.LOCALE_OK_SAU m -> munch W m m' -> wmono psegsAUS m m' ->
  (forall x, RATP_A - 48 <= x < RATP_A - 40 -> outside W x) -> kill_stmtSAU.LOCALE_OK_SAU m'.
Proof.
  intros W m m' L MU WM OUT. unfold kill_stmtSAU.LOCALE_OK_SAU in *.
  eapply (ExitKitSAU.LOCALE_OK_magreeSAU ExitKitSAU.locale_tlsSAU m m'); [| intros a Ha; exact Ha| exact L].
  intros a Ha Hp. split; [| apply WM].
  apply MU. rewrite Mem.wa_unsigned by lia. apply OUT. exact Hp.
Qed.

Lemma img_below_shbA : AddrAUS.img_hi <= SHB.
Proof. intro X. vm_compute in X. discriminate X. Qed.
Lemma locale_in_imgA : AddrAUS.img_lo <= RATP_A - 48 /\ RATP_A <= AddrAUS.img_hi.
Proof. split; intro X; vm_compute in X; discriminate X. Qed.

Lemma hput_ws_disj_imgA : forall vA slot sp, 0 <= slot < 16 -> AddrAUS.img_hi <= vA -> AddrAUS.img_hi + 4192 <= sp ->
  0 <= sp - 4192 ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws vA slot sp) AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
Proof.
  intros vA slot sp SL HV HS H0. pose proof img_below_shbA as IB.
  assert (L0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
  apply hput_ws_disjA; [exact SL| left; lia| left; lia| left].
  rewrite shadow_of_div. unfold SHB in *. pose proof (Z.div_pos (sp - 4192) 8 H0 ltac:(lia)). lia.
Qed.

Lemma locale_outside_hputA : forall vA slot sp x, 0 <= slot < 16 -> AddrAUS.img_hi <= vA -> AddrAUS.img_hi + 4192 <= sp ->
  0 <= sp - 4192 -> RATP_A - 48 <= x < RATP_A - 40 ->
  outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws vA slot sp) x.
Proof.
  intros vA slot sp x SL HV HS H0 HX. pose proof locale_in_imgA as (LI1 & LI2).
  eapply disjoint_outside; [apply (hput_ws_disj_imgA vA slot sp SL HV HS H0)| lia].
Qed.

 
Lemma kind_rng_hinsA : forall kind o, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.kind_okS kind o -> 1 <= kind <= 6.
Proof.
  intros kind o KO. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.kind_okS in KO.
  destruct o; vm_compute in KO; lia.
Qed.

 
Lemma scdisj_hinsA : forall W, disjoint_from W AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  disjoint_from W AddrAUS.d_sc_in 8 /\ disjoint_from W AddrAUS.d_sc_out 8 /\ disjoint_from W AddrAUS.d_sc_dict 8
  /\ disjoint_from W AddrAUS.d_sc_win 8.
Proof.
  intros W D.
  assert (L1 : AddrAUS.img_lo <= AddrAUS.d_sc_in /\ AddrAUS.d_sc_in + 8 <= AddrAUS.img_hi)
    by (split; intro X; vm_compute in X; discriminate X).
  assert (L2 : AddrAUS.img_lo <= AddrAUS.d_sc_out /\ AddrAUS.d_sc_out + 8 <= AddrAUS.img_hi)
    by (split; intro X; vm_compute in X; discriminate X).
  assert (L3 : AddrAUS.img_lo <= AddrAUS.d_sc_dict /\ AddrAUS.d_sc_dict + 8 <= AddrAUS.img_hi)
    by (split; intro X; vm_compute in X; discriminate X).
  assert (L4 : AddrAUS.img_lo <= AddrAUS.d_sc_win /\ AddrAUS.d_sc_win + 8 <= AddrAUS.img_hi)
    by (split; intro X; vm_compute in X; discriminate X).
  repeat split; eapply disjoint_from_subA; try exact D; lia.
Qed.

 
Lemma sodisj_hinsA : forall W, disjoint_from W AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  disjoint_from W RSTDOUT 232 /\ disjoint_from W RSTDOUT_BUF 1024.
Proof.
  intros W D.
  assert (L1 : AddrAUS.img_lo <= RSTDOUT /\ RSTDOUT + 232 <= AddrAUS.img_hi)
    by (split; intro X; vm_compute in X; discriminate X).
  assert (L2 : AddrAUS.img_lo <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= AddrAUS.img_hi)
    by (split; intro X; vm_compute in X; discriminate X).
  split; eapply disjoint_from_subA; try exact D; lia.
Qed.

Section HinsGzRoomA.
  Context {rc : runConstT}.
  

  Lemma hins_gz_kill_roomA : forall (F : actxA) (sp : Z),
    actx_siteA F -> sp <= ac_sp F - 32 ->
    sp - 64 + 16 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F).
  Proof.
    intros F sp AOK SP. destruct AOK as (_ & _ & _ & _ & _ & _ & _ & TOP & _). lia.
  Qed.
End HinsGzRoomA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverGzipSiteA.
Section HinsPfA.
  Context {rc : runConstT}.
  Variable kit : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable GZCLOSE_STACK_SA : Z.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation KILLDA :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS PStateA aptrA zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation PEND := (RuntimeInsertionA.pend_lawsA kit zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV).

  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma slot_factsPA : forall (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) kind0 o0 pv0 n0
      F (d : DS) c m ps LA LBL i,
    PEND P kind0 o0 pv0 n0 ->
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> P m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = DslZlib.K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = DslZlib.K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = K_GZ <-> exists g, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_gz g))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64
      /\ p = nthN (Z.to_N i) (pws c) 0.
  Proof.
    intros P kind0 o0 pv0 n0 F d c m ps LA LBL i PL REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_errorA hp _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_NA by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof PL as [_ _ _ PKINDS _ _ _ _].
    pose proof (PKINDS m d _ _ LBL _ LR IN) as (KD & KI & K0 & _ & _ & _ & KG & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]).
    unfold pws. rewrite nthN_nth, Z_nat_NA by lia.
    assert (EN : nth_error (map (fun x : Z * Z * Z => snd (fst x)) (mv_h c)) (Z.to_nat i) = Some p)
      by (rewrite nth_error_map, E; reflexivity).
    symmetry. apply nth_error_nth. exact EN.
  Qed.

  Lemma vm_rel_hclrHA : forall F (d : DS) c i, vm_rel hp (ac_pay F) (ac_cfg F) d c -> 0 <= i ->
    (Z.to_nat i < length (mv_h c))%nat ->
    vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N i) d)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))).
  Proof.
    intros F d c i REL I0 IL. unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH.
    repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
    repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
    rewrite set_nthN_set_nth, Z_nat_NA by lia. apply hs_rel_clearA; [apply (proj2 (LR_HP_NONE 0)); reflexivity| assumption| assumption].
  Qed.

   
  Lemma minvK_closePA : forall (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) kind0 o0 pv0 n0
      F RNG (d dK : DS) s m m' W (c c' : vmc) LA LBL errv i pv,
    PEND P kind0 o0 pv0 n0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo P hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegsAUS m m' -> warmA F W [] ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' dK LA ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i dK) c' -> vm_wf dK ->
    mv_arena c' = mv_arena c -> set_nthN i (pws c') pv = pws c ->
    d_h dK = d_h d -> d_t dK = d_t d -> d_blocks dK = d_blocks d -> d_arena dK = d_arena d ->
    d_prog dK = d_prog d -> d_cfg dK = d_cfg d -> d_sched32 dK = d_sched32 d -> d_alloc_n dK = d_alloc_n d ->
    d_steps dK = d_steps d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t dK)) -> sbufs_cellsA m' ->
    MemInvKcA P hp AI F RNG i pv dK s m' c' LA LBL.
  Proof.
    intros P kind0 o0 pv0 n0 F RNG d dK s m m' W c c' LA LBL errv i pv PL MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL'
           WFK EAR PWS EH ET EB EA EP EC ES EN EST SYS' SBUF'.
    pose proof PL as [_ LR_FRAMEP LR_VMP _ _ _ _ _].
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & HXC & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr) & ERRV & SYS & SBUF & GZ).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FBK0 : false = true -> In (ds_fkblkA 0) (ac_fk F) /\ 0 mod 32 = 0 /\ 0 <> ac_fr F) by (intros X; discriminate X).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WFK|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { rewrite PWS. apply (LR_VMP m' d dK (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (HXK : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact HXK. }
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
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split. { split; [eapply penvA_m_frame_armA; eassumption| exact PENr]. }
    split; [rewrite ET; exact ERRV|].
    split; [exact SYS'|]. split; [exact SBUF'|].
    intros i0 g Hi0 Hg. rewrite EST. rewrite EH in Hg. exact (GZ i0 g Hi0 Hg).
  Qed.

  

  Lemma minv_file_closePA : forall (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) kind0 o0 pv0 n0
      F RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    PEND P kind0 o0 pv0 n0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo P hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegsAUS m m' -> warmA F W [] ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    librep m' d' (pws c') LA LBL ->
    mv_arena c' = mv_arena c -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_t d' = d_t d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG d' s m' c' LA LBL errv.
  Proof.
    intros P kind0 o0 pv0 n0 F RNG d d' s m m' W c c' LA LBL errv PL MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' WF' LR'
           EAR EA EP EC ES EN ET SYS' SBUF' GZ'.
    pose proof PL as [_ LR_FRAMEP _ _ _ _ _ _].
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & HXC & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr) & ERRV & SYS & SBUF & GZ).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FBK0 : false = true -> In (ds_fkblkA 0) (ac_fk F) /\ 0 mod 32 = 0 /\ 0 <> ac_fr F) by (intros X; discriminate X).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EA, EAR. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split; [exact LR'|].
    split. { assert (HXK : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact HXK. }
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
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split. { split; [eapply penvA_m_frame_armA; eassumption| exact PENr]. }
    split; [rewrite ET; exact ERRV|].
    split; [exact SYS'|]. split; [exact SBUF'|]. exact GZ'.
  Qed.

   
  Lemma pend_frame_armA : forall (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) kind0 o0 pv0 n0
      F RNG s m m' W LA LBL (d : DS) ps,
    PEND P kind0 o0 pv0 n0 -> actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    munch W m m' -> wmono psegsAUS m m' -> warmA F W [] ->
    P m d ps LA LBL -> arena_blocks_ofA d LA -> P m' d ps LA LBL.
  Proof.
    intros P kind0 o0 pv0 n0 F RNG s m m' W LA LBL d ps PL AOK HP MU WM WA LR AB.
    pose proof PL as [_ LR_FRAMEP _ _ _ _ _ _].
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FBK0 : false = true -> In (ds_fkblkA 0) (ac_fk F) /\ 0 mod 32 = 0 /\ 0 <> ac_fr F) by (intros X; discriminate X).
    eapply librep_frame_armA; try eassumption.
  Qed.

  Lemma presFA_False_winA : forall F m m', presFA AI F (fun _ => False) m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F m m' P a Ha HC. apply P; [exact Ha|]. unfold aclientA in *.
    destruct HC as [[H1 H2]|[H|[(b & Hb & Hr & NW)|[H|(a' & Ha' & NW & E)]]]].
    - left. split; [exact H1| intros []].
    - right; left. exact H.
    - right; right; left. exists b. split; [exact Hb| split; [exact Hr| intros []]].
    - right; right; right; left. exact H.
    - right; right; right; right. exists a'. split; [exact Ha'| split; [intros []| exact E]].
  Qed.

  Lemma blk_hput_disjA : forall F RNG s LA LBL m b slot sp,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> actx_siteA F -> In b (ac_lb F ++ LA ++ LBL) -> 0 <= slot < 16 ->
    ATOP <= sp - 4192 -> sp <= 2 ^ 47 ->
    disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slot sp) (ab3_addr b) (ab3_size b).
  Proof.
    intros F RNG s LA LBL m b slot sp HPa AOK Hb SL S1 S2.
    pose proof (blkA_range AI _ _ _ F LA LBL m b HPa Hb) as (R1 & R2 & R3).
    assert (VB : ab3_addr b + ab3_size b <= V_A F \/ V_A F + SAU_V_SIZE <= ab3_addr b)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.V_apart_blk; eassumption).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in R1.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    apply hput_ws_disjA; [exact SL| unfold SAU_V_SIZE in VB; lia| lia|].
    rewrite shadow_of_div, nshz_val by lia. unfold SHB. destruct R1 as [R1|R1]; [left| right]; Z.div_mod_to_equations; lia.
  Qed.


  Lemma u8DA_stepsA : forall (d : DS), d_steps (snd (u8DA d)) = d_steps d.
  Proof. intros d. unfold u8DA. destruct (d_fe d <=? d_pc d); destruct d; reflexivity. Qed.

   
  Lemma VAT_lengthsA : forall m vA c, VAT psegsAUS m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
  Proof.
    intros m vA c [[W _] _]. unfold vcells in W. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_wf_app in W.
    destruct W as [_ W]. cbn in W. tauto.
  Qed.

  Lemma hs_rel_wfA : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.

  Lemma vm_rel_wfA : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
  Proof.
    intros PAY CFG d c R W PR CR PL CL AR SL.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    destruct W. pose proof (hs_rel_length _ _ _ E27) as HL.
    split; unfold zu64, zu32, zi31; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19,
      ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E28, ?E29; try (unfold zlength in *; lia).
    all: try (destruct (d_terse d); cbn; lia); try (destruct (d_saw_liberr d); cbn; lia); try (destruct (d_failed d); cbn; lia).
    all: try (unfold NHANDLES; rewrite <- HL; exact vw_h_len); try (eapply hs_rel_wfA; [exact E27| exact vw_h]); try exact SL.
    all: unfold Prelim.zlength in *; lia.
  Qed.

  Lemma rd_pre_ofPA : forall (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG (d : DS) s m c LA LBL errv,
    actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo P hp AI F RNG d s m c LA LBL errv -> 0 < zlength (d_prog d) ->
    vmc_wf c /\ u8_pre (V_A F) c (to_bytes (d_prog d)) /\ u8ro psegsAUS m (mv_prog c) (to_bytes (d_prog d))
    /\ shbase_ok psegsAUS m /\ shz0 psegsAUS m (V_A F) VSIZE /\ shz psegsAUS m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrAUS.img_hi <= V_A F
    /\ 0 < mv_prog_len c.
  Proof.
    intros P F RNG d s m c LA LBL errv AOK MIo PLP.
    destruct MIo as (V & REL & WF & CH & SCR & HEAP & LIB & HXC & SO & PAYB & CFGB & B1 & B2 & B3 & ERR
                     & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB).
    pose proof RTC as (SHB0 & _ & _ & _ & _).
    destruct AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR);
      pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (ac_buf F) as [[p A] n] eqn:EB.
    unfold ab3_addr, ab3_size in B1, B3. cbn [fst snd] in B1, B3.
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n)
                     (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity|]. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HEAP INH) as (NB & ABR & _ & _ & ASH & _).
    destruct ABR as (ABK & N0 & ATP & A16).
    pose proof ABK as ABK'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK'.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    unfold Prelim.zlength in *.
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HEAP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap b') A0 sz)
                       (map to_ablock (ac_lb F ++ ((b', A0, sz) :: LA') ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    assert (SL : length (mv_scratch c) = 64%nat) by exact (proj1 (VAT_lengthsA _ _ _ V)).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wfA (ac_pay F) (ac_cfg F) d c REL WF); try (unfold Prelim.zlength in *; lia); try exact AR; exact SL. }
    assert (SEPV : ac_pay F + Z.of_nat (length (d_prog d)) <= V_A F \/ V_A F + 648 <= ac_pay F).
    { destruct VLOC as [(cf & INF & VSZ) | VST].
      - assert (INF' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F))
          by (apply in_or_app; right; exact INF).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HEAP INH INF' ltac:(discriminate)) as [D|D];
          cbn in D; unfold V_A, SAU_V_OFF, SAU_V_SIZE in *; lia.
      - unfold V_A, SAU_V_OFF in *. unfold ARM_STACK_A in ALS. lia. }
    split; [exact WFC|].
    split.
    { unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold to_bytes. rewrite length_map.
      split; [exact WFC|]. split; [unfold V_A, SAU_V_OFF; Z.div_mod_to_equations; lia|].
      unfold amem_rng, SHB, HIGHMEM_LO in RV. unfold SAU_V_SIZE in RV.
      repeat split; lia. }
    split; [rewrite E1; exact PAYB|].
    split; [exact SHB0|].
    split; [exact SHZV|].
    split.
    { rewrite E1, E2. unfold Prelim.zlength.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m A n); [exact ASH| lia| lia| Z.div_mod_to_equations; lia| lia| lia| unfold Prelim.zlength in PLP; lia]. }
    split; [exact RV|].
    split.
    { rewrite E1, E2. unfold Prelim.zlength, amem_rng, SHB, HIGHMEM_LO. lia. }
    split; [exact VIM|].
    rewrite E2. unfold Prelim.zlength in *. lia.
  Qed.

  Lemma blk_rng_subA : forall L RNG st LB m p A n P len,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> P + len <= A + n -> 0 < len ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P len)).
  Proof.
    intros L RNG st LB m p A n P len HPa IN L1 L2 L0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HPa IN)
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R1| lia| lia]|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R2| |].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (A / 8 <= P / 8) by (apply Z.div_le_mono; lia). lia.
    - rewrite nshz_val by lia.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma shadow_of_shadA : forall x, shadow_of x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x.
  Proof.
    intros x. unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, SHB,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. lia.
  Qed.

  Lemma stack_zapartA : forall F lo n, actx_siteA F -> ac_lo F <= lo ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart (ac_L F) lo n.
  Proof.
    intros F lo n (S1 & S2 & _) H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia.
  Qed.

  Lemma V_zapartA : forall F R st LB m,
    actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R st (LB ++ ac_fk F) m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart (ac_L F) (V_A F) SAU_V_SIZE
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart (ac_L F) (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) SAU_V_SIZE)).
  Proof.
    intros F R st LB m AOK HA.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HA) as (_ & FKZ).
    destruct AOK as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & (c & S11 & S11') & _).
    assert (INF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) (ac_fr F)
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)) (LB ++ ac_fk F))
      by (apply in_or_app; right; exact S11).
    destruct (FKZ _ _ _ INF) as (Z1 & Z2 & Z3).
    pose proof (S10 _ S11) as FB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FB.
    assert (FAL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F) mod 8 = 0).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake. apply Z.mod_divide; [lia|].
      exists (512 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_V (ac_L F) 406%nat). ring. }
    unfold V_A, SAU_V_OFF, SAU_V_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
    split.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_ablk.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_sub; [exact FB| lia| lia].
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_fake; rewrite ?shadow_of_shadA.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
      + unfold nshz. rewrite Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                                          Z.div_mod_to_equations; lia).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
  Qed.

  Lemma presFA_transA : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

  Hypothesis kit_keep : forall F W m m', kit m -> presFA AI F W m m' -> glob_shzSAU m' -> kit m'.

  Theorem hins_siteA_gen : RuntimeInsertionA.hins_siteA_stmt kit zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV.
  Proof.
    unfold RuntimeInsertionA.hins_siteA_stmt.
    intros P F RNG d s m c LA LBL errv kind o pv n sp frame
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           PL AOK FP MO DINV PLP FRM FSZ SPT SP16 SPLO KO GZR NR HBY LOC KIT ARV TCK RA2 FRM0.
    pose proof PL as [PPV PFRM PVM PKND PZS PCLR PKILL PFILE].
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & HXC & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN & ERRV & SYS & SBUF & GZ).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (rd_pre_ofPA P F RNG d s m c LA LBL errv AOK MO0 PLP) as (WFC & PRE & PB0 & SHB0 & SZV & SZP & RVV & RP & VIM' & PLC).
    pose proof (Z.le_max_l kill_stmtSAU.KILL_STACK_SAU GZCLOSE_STACK_SA) as MXL.
    pose proof (Z.le_max_r kill_stmtSAU.KILL_STACK_SAU GZCLOSE_STACK_SA) as MXR.
    assert (KS40 : kill_stmtSAU.KILL_STACK_SAU = 40960) by reflexivity.
    unfold ARM_STACK_A in *.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FK.
      unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *. lia. }
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (u8DA_stepsA d) as KST0.
    pose proof (kind_rng_hinsA kind o KO) as KR6.

    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    apply (implMDA_run_bind RNG (DslPrimD.dsl_choice 16) (choiceDA 16)); [intros s0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    pose proof (dinv_u8DA d DINV) as DINV1.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1, DINV1, KST0.
    unfold choiceDA. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE & KL & KB').
    destruct (slot_factsPA P kind o pv n F d c m (pws c) LA LBL slotZ PL REL WF LR SLR)
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & KG & K0 & KDR & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.

    apply implMDA_bindD_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at.
    apply (implMDA_run_bind RNG _ (fun d2 => (nthN (Z.to_N slotZ) (d_h d2) h_empty, d2))); [intros s0; reflexivity|].
    cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.

    assert (HK' : 0 <= kind < 2 ^ 31) by lia.
    assert (Hp' : zu64 pv) by (unfold zu64; lia).
    assert (Hn' : zu64 n) by (unfold zu64; lia).
    assert (LOA' : ATOP <= ac_lo F) by lia.
    assert (LO' : ac_lo F + 4192 <= sp) by lia.
    assert (FS0 : 0 <= Z.of_nat (cells_size frame)) by lia.
    assert (SP47' : sp <= 2 ^ 47) by lia.
    assert (VLOW' : V_A F + VSIZE <= ac_lo F) by lia.
    assert (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; unfold zlength in *; lia).
    assert (SZS' : stk_shz0 psegsAUS m (sp - 64) 4128).
    { unfold stk_shz0 in SZ0 |- *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
        clear - SPLO MXL KS40 SPT ALS LOA' AL AAB AB47; lia. }
    destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STlo SThi].
    assert (NTH' : nth_error (mv_h c) (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hslot c (to_bytes (d_prog d))))
                   = Some (kd, p0, n0)) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hslot; rewrite <- UB; exact NTH).
    assert (FSTK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    destruct (ac_buf F) as [[pbf Abf] nbf] eqn:EBF.
    unfold ab3_addr, ab3_size in IB1, IB2, IB3, BK, BS, BT. cbn [fst snd] in IB1, IB2, IB3, BK, BS, BT.
    assert (INBF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pbf) Abf nbf)
                      (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pbf, Abf, nbf). split; [reflexivity|].
      apply in_or_app. left. exact INB. }
    fold (LBa F LA LBL) in HP.
    destruct (blk_rng_subA _ _ _ _ _ pbf Abf nbf (mv_prog c) (mv_prog_len c) HP INBF ltac:(rewrite E1; unfold zlength in *; lia)
                ltac:(rewrite E1, E2; unfold zlength in *; lia) PLC) as [FP' FPS'].

    pose proof (wf_h_len c WFC) as HL16. unfold NHANDLES in HL16.
    pose proof (vw_h_len _ WF) as DHL.
    assert (SPW : ATOP + 4096 <= sp - 4192) by lia.
    assert (VL6 : V_A F + 648 <= ac_lo F) by (unfold VSIZE in VLOW'; lia).
    assert (HMV : HIGHMEM_LO = ltac:(let v := eval cbv in HIGHMEM_LO in exact v)) by reflexivity.
    assert (SHBV : SHB = ltac:(let v := eval cbv in SHB in exact v)) by reflexivity.
    assert (SHW : SHB <= shadow_of (sp - 4192)
                  /\ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= HIGHMEM_LO).
    { rewrite shadow_of_div, nshz_val by lia. rewrite HMV, SHBV. Z.div_mod_to_equations. lia. }
    assert (DW :forall X n0', (X + n0' <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n0' <= sp - 4192 \/ sp <= X) ->
                 (X + n0' <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X) ->
                 disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slotZ sp) X n0')
      by (intros; apply hput_ws_disjA; auto).
    assert (WA : warmA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slotZ sp) []).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws.
      apply warmA_cons_V; [clear; lia| clear; unfold SAU_V_SIZE; lia|].
      apply warmA_cons_V; [clear - SLR; lia| clear - SLR; unfold SAU_V_SIZE; lia|].
      apply warmA_cons_stk; [clear - SPLO MXL KS40 ALS; lia| clear - SPT; lia|].
      apply warmA_cons_stksh; [| | apply warmA_nil].
      - rewrite !shadow_of_div. apply Z.add_le_mono_r. apply Z.div_le_mono; clear - SPLO MXL KS40 ALS; lia.
      - rewrite !shadow_of_div, nshz_val by (clear - SPW AL; lia). clear - SPT. Z.div_mod_to_equations. lia. }
    assert (DIMG : disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slotZ sp)
                     AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo))
      by (apply hput_ws_disj_imgA; [exact SLR| exact VIM| clear - VIM VT LOA' LO'; unfold VSIZE in VT; lia| clear - SPW AL; lia]).

    apply implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.dsl_hput_segA
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
              RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc sp (V_A F) c (to_bytes (d_prog d))
              kind pv n (ac_lo F) m PRE HK' Hp' Hn' LOA' LO' SP16 SP47' VLOW' SEPP' PLC RTC SZV SZP
              VHU SZS' RVV RP VIM' _ kd p0 n0 V PB0 MI STlo NTH' FSTK' FIMG FV FVS FP' FPS').
    -  
      clear FSTKS FIMG FIMGS FAKR FP' FPS' FSTK' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros NK3 NK4 NK5 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct HM as (V' & MI' & ST' & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hvmc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hv1,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hslot in V', MU.
      rewrite <- UB in V', MU. fold slotZ in V', MU.
      set (c' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hput_list (mv_h c) (Z.to_nat slotZ) (kind, pv, n))) in *.
      assert (PWS' : pws c' = set_nthN (Z.to_N slotZ) (pws c) pv).
      { subst c'. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HL16; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (FRM' : rw_cells psegsAUS m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegsAUS m' (ac_lo F) (ac_sp F))
        by (clear - ST' SThi MU WM DW SPT LO' VL6 SHW HMV AL SPW;
            abstract (apply (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia];
              eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]; apply DW; [right; lia| right; lia| right; lia])).
      assert (SO' : stdout_file m' (psa_so s)).
      { pose proof (sodisj_hinsA _ DIMG) as (SO1 & SO2). eapply stdout_file_munchA; [exact SO| exact MU| exact WM| exact SO1| exact SO2]. }
      assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) 131072)
        by (clear - SZ0 SZS'' MU SP16 SPW AL HMV RVV SLR ALS LOA' AAB AB47;
            abstract (unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *;
              eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|];
              intros x Hx Hn; replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia;
              rewrite (nshz_win4128 sp SP16 ltac:(clear - SPW AL; lia)) in Hn;
              apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR);
              [clear - RVV; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; lia
              |rewrite HMV; clear - SPW AL; lia
              |exact SP16
              |apply (stk_shadow_bandA (ac_sp F) x); [rewrite HMV; clear - ALS LOA' AL; lia| clear - AAB AB47; lia| exact Hx]
              |exact Hn])).
      assert (DB : forall bq, In bq LA ->
                   disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      set (enew := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA kind o n).
      set (d' := sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) enew)).
      assert (DINV' : dinv d')
        by (clear - DINV1 KH DHL WF DINV HBY KR6 NR;
            abstract (subst d'; apply dinv_set_hA; [exact DINV1| | | |]; rewrite ?set_nthN_set_nth;
              [rewrite length_set_nth, KH; exact DHL
              |apply Forall_set_nthA; [rewrite KH; exact (vw_h _ WF)|]; subst enew; cbn; lia
              |apply Forall_set_nthA; [rewrite KH; exact (di_h0 _ DINV)|]; subst enew; cbn; intros; lia
              |apply Forall_set_nthA; [rewrite KH; exact (di_bytes _ DINV)|]; subst enew; exact HBY])).
      assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c')
        by (clear - REL1 SLR HL16 KH KR6 NR PPV LR_HP_SOME;
            abstract (subst d' c'; pose proof REL1 as RR; unfold vm_rel in RR |- *; dvcbnH_in RR; dvcbnH; vmcbn_in RR; vmcbn;
              repeat match type of RR with _ /\ _ => destruct RR as [? RR] end;
              repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]);
              rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA, KH by (rewrite ?HL16; clear - SLR HL16; lia);
              apply hs_rel_putA; [rewrite <- KH; assumption| rewrite HL16; clear - SLR; lia|]; subst enew;
              unfold h_rel, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA; cbn;
              repeat split; try (clear - KR6 NR PPV; lia); apply LR_HP_SOME; clear - PPV; lia)).
      assert (WF' : vm_wf d') by exact (di_wf _ DINV').
      assert (LR1 : P m d1 (pws c) LA LBL) by (apply (PVM m d d1 (pws c) LA LBL LR KH KT KB KA)).
      assert (ABL : arena_blocks_ofA d LA) by (eapply arena_chain_blocks_ofA; exact CH).
      assert (CLR : exists (dc : DS) (psc : list Z), P m dc psc LA LBL /\ nthN (Z.to_N slotZ) (d_h dc) h_empty = h_empty
                      /\ d_arena dc = d_arena d /\ d' = sd_h dc (set_nthN (Z.to_N slotZ) (d_h dc) enew)
                      /\ pws c' = set_nthN (Z.to_N slotZ) psc pv).
      { destruct (Z.eq_dec kd 0) as [KZ|KNZ].
        - exists d1, (pws c). split; [exact LR1|]. split.
          { rewrite KH. fold e0. pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0) as X. apply X; [| rewrite <- EKD; exact KZ].
            subst e0. rewrite nthN_nth. apply nth_In. rewrite DHL. lia. }
          split; [exact KA|]. split; [reflexivity| exact PWS'].
        - assert (NLP : lib_payload (h_p (nthN (Z.to_N slotZ) (d_h d1) h_empty)) = false).
          { rewrite KH. fold e0. destruct (h_p e0) as [[bs'|bs'|z ds|z st0|g|f]|] eqn:EPe; try reflexivity; exfalso.
            - apply NK3. apply (proj2 KD). first [exists z, ds; reflexivity| exists z, ds; exact EPe].
            - apply NK4. apply (proj2 KI). first [exists z, st0; reflexivity| exists z, st0; exact EPe].
            - apply NK5. apply (proj2 KG). first [exists g; reflexivity| exists g; exact EPe]. }
          exists (hclr (Z.to_N slotZ) d1), (set_nthN (Z.to_N slotZ) (pws c) 0).
          split; [exact (PCLR m d1 (pws c) LA LBL (Z.to_N slotZ) LR1 NLP)|].
          split; [unfold hclr; rewrite d_h_sd_hA; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia|].
          split; [unfold hclr; destruct d1; exact KA|].
          split; [subst d'; unfold hclr; rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA; reflexivity|].
          rewrite PWS', set_nthN_twiceA. reflexivity. }
      destruct CLR as (dc & psc & LRC & EMP & DCA & ED' & EPW).
      assert (LRCm : P m' dc psc LA LBL).
      { eapply (pend_frame_armA P kind o pv n F RNG s m m' _ LA LBL dc psc PL AOK HP MU WM WA LRC).
        unfold arena_blocks_ofA in *. rewrite DCA. exact ABL. }
      assert (LRF : librep m' d' (pws c') LA LBL).
      { rewrite ED', EPW. exact (PFILE m' dc psc LA LBL (Z.to_N slotZ) LRCm ltac:(lia) EMP). }
      assert (SCR' : scratch_okA m' d' LA).
      { pose proof (scdisj_hinsA _ DIMG) as (SD1 & SD2 & SD3 & SD4).
        eapply scratch_okA_munchA; [exact SCR| subst d'; dvcbnH; exact KT| exact MU| exact WM| exact SD1| exact SD2| exact SD3
          | exact SD4| exact DB]. }
      assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d'))).
      { subst d'. dvcbnH. rewrite KT. eapply ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU| exact DIMG]. }
      assert (SBUF' : sbufs_cellsA m') by (eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU| exact DIMG]).
      assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g)
        by (clear - KST0 KH DHL GZR GZ SLR;
            abstract (intros i g Hi Hg; subst d'; dvcbnH; dvcbnH_in Hg; rewrite KST0;
              destruct (N.eq_dec i (Z.to_N slotZ)) as [->|NEi];
              [rewrite nthN_set_nthN_sameA in Hg by (rewrite Z_nat_NA, KH, DHL by lia; lia); subst enew;
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA in Hg; cbn in Hg; injection Hg as Eo; exact (GZR g Eo)
              |rewrite nthN_set_nthN_otherA in Hg by exact NEi; rewrite KH in Hg; exact (GZ i g Hi Hg)])).
      assert (MC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG d' s m' c' LA LBL errv)
        by (abstract (eapply (minv_file_closePA P kind o pv n F RNG d d' s m m' _ c c' LA LBL errv PL MO0 AOK MU WM WA MI' STF SO' SZ0'
                  SCR' V' REL' WF' LRF); subst d' c'; vmcbn; dvcbnH; try reflexivity; try assumption)).
      assert (TAIL : forall dm : DS, dm = d1 \/ dm = hclr (Z.to_N slotZ) d1 ->
        implMDA RNG (bindD (DslPrimD.modify (fun d2 : DS => sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2)
                                {| h_kind := kind; h_p := Some o; h_n := n |})))
                           (fun _ => DslPrimD.ret (Z.to_N slotZ)) dm) s
          (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
             /\ RuntimeInsertionA.hinsA_postA librep hp AI F d m LA sp frame kind o pv n x1 x8 x9 x18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
          (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23
                   x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m' (seg_rom psegsAUS))).
      { intros dm Hdm. apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
        unfold RuntimeInsertionA.hinsA_postA.
        exists x1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m', (hclr (Z.to_N slotZ) d1), c'.
        assert (ED : sd_h dm (set_nthN (Z.to_N slotZ) (d_h dm) {| h_kind := kind; h_p := Some o; h_n := n |}) = d').
        { subst d' enew. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA. destruct Hdm as [-> | ->]; [reflexivity|]. unfold hclr.
          rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA. reflexivity. }
        rewrite ED.
        split; [reflexivity|]. split; [exact FRM0|].
        split; [apply MemInvAc_iff; exists LA, LBL, errv; exact MC'|]. split; [exact FRM'|].
        split; [eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []]|].
        split; [rewrite EU; reflexivity|].
        split; [rewrite EU; cbn [snd]; apply kill_frame_gz_reflA|].
        split; [apply dinv_clear_slotA; exact DINV1|].
        split; [subst d' enew; unfold hclr; rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA; reflexivity|].
        split; [exact DINV'|].
        split; [intros a _ _ Wa; apply WM; exact Wa|].
        split; [lia|].
        rewrite PWS'. apply nthN_set_nthN_sameA. unfold pws. rewrite length_map, HL16, Z_nat_NA by lia. lia. }
      destruct (Z.eq_dec kd 0) as [KZ|KNZ].
      + rewrite (proj2 (Z.eqb_eq _ _) KZ). apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        cbn [fst snd]. apply TAIL. left. reflexivity.
      + rewrite (proj2 (Z.eqb_neq _ _) KNZ). apply implMDA_modify_bind.
        assert (KRET : forall s0, (KILLDA kd (h_p e0) (h_n e0) : MDA unit) (hclr (Z.to_N slotZ) d1) s0
                                  = mret (tt, hclr (Z.to_N slotZ) d1) s0).
        { intros s0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
          destruct (h_p e0) as [[bs'|bs'|z ds|z st1|g|f]|] eqn:EPe; try reflexivity; exfalso.
          - apply NK3. apply (proj2 KD). first [exists z, ds; reflexivity| exists z, ds; exact EPe].
          - apply NK4. apply (proj2 KI). first [exists z, st1; reflexivity| exists z, st1; exact EPe].
          - apply NK5. apply (proj2 KG). first [exists g; reflexivity| exists g; exact EPe]. }
        unfold hclr in KRET |- *.
        apply (implMDA_run RNG _ (fun dd => (tt, dd))); [intros s0; apply KRET|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbn [fst snd]. apply TAIL. right. reflexivity.
    -  
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(rewrite EK; discriminate)). apply implMDA_modify_bind.
      destruct (proj1 KD EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS. rewrite EP.
      assert (FRM' : rw_cells psegsAUS m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegsAUS m' (ac_lo F) (ac_sp F))
        by (clear - ST' FRh SThi MU WM DW SPT LO' VL6 SHW HMV AL SPW;
            abstract (pose proof (stk_release psegsAUS m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(lia)) as X;
              cbn [cells_size csize Nat.add] in X; replace (sp + -64 + Z.of_nat 64) with sp in X by lia;
              apply (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F)); [exact X| | lia];
              eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]; apply DW; [right; lia| right; lia| right; lia])).
      assert (SO' : stdout_file m' (psa_so s)).
      { pose proof (sodisj_hinsA _ DIMG) as (SO1 & SO2). eapply stdout_file_munchA; [exact SO| exact MU| exact WM| exact SO1| exact SO2]. }
      assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) 131072)
        by (clear - SZ0 SZS'' MU SP16 SPW AL HMV RVV SLR ALS LOA' AAB AB47;
            abstract (unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *;
              eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|];
              intros x Hx Hn; replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia;
              rewrite (nshz_win4128 sp SP16 ltac:(clear - SPW AL; lia)) in Hn;
              apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR);
              [clear - RVV; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; lia
              |rewrite HMV; clear - SPW AL; lia
              |exact SP16
              |apply (stk_shadow_bandA (ac_sp F) x); [rewrite HMV; clear - ALS LOA' AL; lia| clear - AAB AB47; lia| exact Hx]
              |exact Hn])).
      assert (DB : forall bq, In bq LA ->
                   disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 LA).
      { pose proof (scdisj_hinsA _ DIMG) as (SD1 & SD2 & SD3 & SD4).
        eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| exact SD1| exact SD2| exact SD3| exact SD4| exact DB]. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(lia)). vmcbn. rewrite HL16. lia. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). lia. }
      assert (SYSK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d1))).
      { rewrite KT. eapply ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU| exact DIMG]. }
      assert (SBUFK : sbufs_cellsA m') by (eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU| exact DIMG]).
      assert (MKc : MemInvKcA P hp AI F RNG (Z.to_N slotZ) p0 d1 s m' cK LA LBL)
        by (abstract (eapply (minvK_closePA P kind o pv n F RNG d d1 s m m' _ c cK LA LBL errv (Z.to_N slotZ) p0 PL MO0 AOK MU WM WA MI'
                  STF SO' SZ0' SCRK V' RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| exact SYSK| exact SBUFK| assumption])).
      assert (LOCK : kill_stmtSAU.LOCALE_OK_SAU m').
      { eapply locale_munchA; [exact LOC| exact MU| exact WM|]. intros x Hx.
        apply (locale_outside_hputA (V_A F) slotZ sp x SLR VIM); [lia| lia| exact Hx]. }
      assert (TCKK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d1
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31) by (rewrite KN; exact TCK).
      pose proof (PKILL F d1 (Z.to_N slotZ) p0) as KSt. unfold RuntimeInsertionA.kill_at in KSt.
      rewrite KH in KSt. fold e0 in KSt. rewrite EP in KSt. cbv beta iota in KSt. unfold kill_stmtSAU.kill_stmtPSAU in KSt.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact AOK| exact FP| exact MKc| exact DINV1| | | | reflexivity| reflexivity| | reflexivity| exact FRM0
                             | exact LOCK| exact TCKK].
        - rewrite unsigned_lit by lia. unfold ARM_STACK_A. lia.
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. clear - SP16. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by lia. reflexivity. }
      cbv beta. intros [[] dk] s2 RNG2 ms2 [FPLE PO]. unfold kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite unsigned_lit in STK2 by lia.
      replace (ret_pc (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET))
        with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET)
        by (symmetry; apply ret_pc_even; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET; [lia| reflexivity]).
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                         & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2 & ERRV2 & SYS2 & SBUF2 & GZ2).
      fold (LBa F LA2 LBL2) in HP2.
      destruct (stk_split psegsAUS m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegsAUS m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
        by (clear - FRh STK2 ST2hi SP47' SPT;
            abstract (eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; lia|];
              cbn [cells_size csize Nat.add];
              destruct (stk_split psegsAUS m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(lia)) as [X _]; exact X)).
      assert (FRM2' : rw_cells psegsAUS m2 sp frame)
        by (clear - FRM' STK2 FSZ ST2hi SP47' SPT AAB AB47;
            abstract (eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ];
              destruct (stk_split psegsAUS m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X]; exact X)).
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKF : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty /\ d_prog dk = d_prog d1 /\ d_steps dk = d_steps d1)
        by (rewrite EDK; unfold hclr; destruct d1; cbn; repeat split; reflexivity).
      destruct DKF as (DKH & DKP & DKST).
      assert (PLPK : 0 < zlength (d_prog dk)) by (rewrite DKP, KP; exact PLP).
      pose proof (rd_pre_ofPA P F RNG2 dk s2 m2 cK LA2 LBL2 errv2 AOK MO2 PLPK) as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).

      apply implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind pv
                  n (ac_lo F) m2 FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| lia
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FSTK'|].
          apply stack_zapartA; [exact AOK| lia].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FV|].
          exact (proj1 (V_zapartA F _ _ _ _ AOK HP2)).
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FVS|].
          exact (proj2 (V_zapartA F _ _ _ _ AOK HP2)). }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
      set (c3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, pv, n))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := n |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list_length; [exact HL16| lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (D3 : forall X n0', (X + n0' <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n0' <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n0').
      { intros X n0' H1 H2. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [lia| unfold SAU_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
      assert (DIMG3 : disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)]
                        AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
      { assert (L0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
        apply D3; left; lia. }
      assert (FRM3 : rw_cells psegsAUS m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (STF3 : stk psegsAUS m3 (ac_lo F) (ac_sp F))
        by (clear - ST3 ST2hi MU3 WM3 D3 SPT LO' VL6;
            abstract (apply (stk_merge psegsAUS m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | lia];
              destruct (stk_split psegsAUS m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X];
              eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]; apply D3; [right; lia| right; lia])).
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { pose proof (sodisj_hinsA _ DIMG3) as (SO1 & SO3'). eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| exact SO1| exact SO3']. }
      assert (SZ03 : stk_shz0 psegsAUS m3 (ac_sp F) 131072)
        by (clear - HMV ALS LOA' AL AAB AB47 SZ02 MU3 D3 RVV SPW;
            abstract (pose proof (stk_shadow_rangeA (ac_sp F) ltac:(rewrite HMV; clear - ALS LOA' AL; lia) ltac:(clear - AAB AB47; lia))
                as (SR1 & SR2);
              unfold stk_shz0, shz0, u8ro in SZ02 |- *; eapply bytes_at_transport; [exact SZ02| exact MU3|]; rewrite repeat_length;
              apply D3; [clear - RVV SR1 SR2; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; lia
                        | left; clear - SR2 SPW AL HMV; rewrite HMV in SR2; lia])).
      assert (DB3 : forall bq, In bq LA2 ->
                disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. assert (INq : In bq (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ LBL2 m2 bq HP2 INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + SAU_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold SAU_V_SIZE in VB; lia| left; lia]. }
      assert (SCR3 : scratch_okA m3 d3 LA2).
      { pose proof (scdisj_hinsA _ DIMG3) as (SD1 & SD2 & SD3 & SD4).
        eapply scratch_okA_munchA; [exact SCR2| subst d3; dvcbnH; reflexivity| exact MU3| exact WM3| exact SD1| exact SD2
          | exact SD3| exact SD4| exact DB3]. }
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3)
        by (clear - DINV2 DHLK HBY KR6 NR;
            abstract (subst d3; apply dinv_set_hA; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth;
              [rewrite length_set_nth; exact DHLK
              |apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]; cbn; lia
              |apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]; cbn; intros; lia
              |apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]; exact HBY])).
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
        by (clear - REL2 SLR HLK KR6 NR PPV LR_HP_SOME;
            abstract (subst d3 c3; pose proof REL2 as RR; unfold vm_rel in RR |- *; dvcbnH_in RR; dvcbnH; vmcbn_in RR; vmcbn;
              repeat match type of RR with _ /\ _ => destruct RR as [? RR] end;
              repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]);
              rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; clear - SLR HLK; lia);
              apply hs_rel_putA; [assumption| rewrite HLK; clear - SLR; lia|]; unfold h_rel; cbn;
              repeat split; try (clear - KR6 NR PPV; lia); apply LR_HP_SOME; clear - PPV; lia)).
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (ABL2 : arena_blocks_ofA dk LA2) by (eapply arena_chain_blocks_ofA; exact CH2).
      assert (LRK3 : P m3 dk (pws cK) LA2 LBL2)
        by (exact (pend_frame_armA P kind o pv n F RNG2 s2 m2 m3 _ LA2 LBL2 dk (pws cK) PL AOK HP2 MU3 WM3 WA3 LR2 ABL2)).
      assert (LRF3 : librep m3 d3 (pws c3) LA2 LBL2)
        by (clear - PWS3 PFILE LRK3 DKH KH DHL SLR;
            abstract (rewrite PWS3; subst d3;
              exact (PFILE m3 dk (pws cK) LA2 LBL2 (Z.to_N slotZ) LRK3 ltac:(lia)
                       ltac:(rewrite DKH; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia)))).
      assert (SYS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m3 (zt_sys (d_t d3))).
      { subst d3. dvcbnH. eapply ASpPresSAU.sys_cells_imgSAU; [exact SYS2| exact MU3| exact DIMG3]. }
      assert (SBUF3 : sbufs_cellsA m3) by (eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF2| exact MU3| exact DIMG3]).
      assert (GZ3 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d3) g)
        by (clear - DHLK DKST KST0 GZR GZ2 SLR;
            abstract (intros i0 g0 Hi Hg; subst d3; dvcbnH; dvcbnH_in Hg;
              destruct (N.eq_dec i0 (Z.to_N slotZ)) as [->|NEi];
              [rewrite nthN_set_nthN_sameA in Hg by (rewrite Z_nat_NA, DHLK by lia; lia); cbn in Hg; injection Hg as Eo;
               rewrite DKST, KST0; exact (GZR g0 Eo)
              |rewrite nthN_set_nthN_otherA in Hg by exact NEi; exact (GZ2 i0 g0 Hi Hg)])).
      assert (MC3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG2 d3 s2 m3 c3 LA2 LBL2 errv2)
        by (abstract (eapply (minv_file_closePA P kind o pv n F RNG2 dk d3 s2 m2 m3 _ cK c3 LA2 LBL2 errv2 PL MO2 AOK MU3 WM3 WA3 MI3
                  STF3 SO3 SZ03 SCR3 V3 REL3 WF3 LRF3); subst d3 c3; vmcbn; dvcbnH; try reflexivity; try assumption)).
      unfold RuntimeInsertionA.hinsA_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|].
      split; [apply MemInvAc_iff; exists LA2, LBL2, errv2; exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. exact PR2.
        - eapply presF_armA; [exact HP2| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact (kill_frame_gz_ofA _ _ KF2)|].
      split; [exact DINV2|].
      split; [reflexivity|].
      split; [exact DINV3|].
      split; [intros a Ra IB Wa; apply WM3; apply (WMk a Ra IB); apply WM; exact Wa|].
      split; [lia|].
      rewrite PWS3. apply nthN_set_nthN_sameA. unfold pws. rewrite length_map, HLK, Z_nat_NA by lia. lia.
    -  
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(rewrite EK; discriminate)). apply implMDA_modify_bind.
      destruct (proj1 KI EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS. rewrite EP.
      assert (FRM' : rw_cells psegsAUS m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegsAUS m' (ac_lo F) (ac_sp F))
        by (clear - ST' FRh SThi MU WM DW SPT LO' VL6 SHW HMV AL SPW;
            abstract (pose proof (stk_release psegsAUS m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(lia)) as X;
              cbn [cells_size csize Nat.add] in X; replace (sp + -64 + Z.of_nat 64) with sp in X by lia;
              apply (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F)); [exact X| | lia];
              eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]; apply DW; [right; lia| right; lia| right; lia])).
      assert (SO' : stdout_file m' (psa_so s)).
      { pose proof (sodisj_hinsA _ DIMG) as (SO1 & SO2). eapply stdout_file_munchA; [exact SO| exact MU| exact WM| exact SO1| exact SO2]. }
      assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) 131072)
        by (clear - SZ0 SZS'' MU SP16 SPW AL HMV RVV SLR ALS LOA' AAB AB47;
            abstract (unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *;
              eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|];
              intros x Hx Hn; replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia;
              rewrite (nshz_win4128 sp SP16 ltac:(clear - SPW AL; lia)) in Hn;
              apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR);
              [clear - RVV; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; lia
              |rewrite HMV; clear - SPW AL; lia
              |exact SP16
              |apply (stk_shadow_bandA (ac_sp F) x); [rewrite HMV; clear - ALS LOA' AL; lia| clear - AAB AB47; lia| exact Hx]
              |exact Hn])).
      assert (DB : forall bq, In bq LA ->
                   disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 LA).
      { pose proof (scdisj_hinsA _ DIMG) as (SD1 & SD2 & SD3 & SD4).
        eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| exact SD1| exact SD2| exact SD3| exact SD4| exact DB]. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(lia)). vmcbn. rewrite HL16. lia. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). lia. }
      assert (SYSK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d1))).
      { rewrite KT. eapply ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU| exact DIMG]. }
      assert (SBUFK : sbufs_cellsA m') by (eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU| exact DIMG]).
      assert (MKc : MemInvKcA P hp AI F RNG (Z.to_N slotZ) p0 d1 s m' cK LA LBL)
        by (abstract (eapply (minvK_closePA P kind o pv n F RNG d d1 s m m' _ c cK LA LBL errv (Z.to_N slotZ) p0 PL MO0 AOK MU WM WA MI'
                  STF SO' SZ0' SCRK V' RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| exact SYSK| exact SBUFK| assumption])).
      assert (LOCK : kill_stmtSAU.LOCALE_OK_SAU m').
      { eapply locale_munchA; [exact LOC| exact MU| exact WM|]. intros x Hx.
        apply (locale_outside_hputA (V_A F) slotZ sp x SLR VIM); [lia| lia| exact Hx]. }
      assert (TCKK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d1
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31) by (rewrite KN; exact TCK).
      pose proof (PKILL F d1 (Z.to_N slotZ) p0) as KSt. unfold RuntimeInsertionA.kill_at in KSt.
      rewrite KH in KSt. fold e0 in KSt. rewrite EP in KSt. cbv beta iota in KSt. unfold kill_stmtSAU.kill_stmtPSAU in KSt.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact AOK| exact FP| exact MKc| exact DINV1| | | | reflexivity| reflexivity| | reflexivity| exact FRM0
                             | exact LOCK| exact TCKK].
        - rewrite unsigned_lit by lia. unfold ARM_STACK_A. lia.
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. clear - SP16. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by lia. reflexivity. }
      cbv beta. intros [[] dk] s2 RNG2 ms2 [FPLE PO]. unfold kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite unsigned_lit in STK2 by lia.
      replace (ret_pc (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET))
        with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET)
        by (symmetry; apply ret_pc_even; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET; [lia| reflexivity]).
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                         & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2 & ERRV2 & SYS2 & SBUF2 & GZ2).
      fold (LBa F LA2 LBL2) in HP2.
      destruct (stk_split psegsAUS m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegsAUS m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
        by (clear - FRh STK2 ST2hi SP47' SPT;
            abstract (eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; lia|];
              cbn [cells_size csize Nat.add];
              destruct (stk_split psegsAUS m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(lia)) as [X _]; exact X)).
      assert (FRM2' : rw_cells psegsAUS m2 sp frame)
        by (clear - FRM' STK2 FSZ ST2hi SP47' SPT AAB AB47;
            abstract (eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ];
              destruct (stk_split psegsAUS m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X]; exact X)).
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKF : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty /\ d_prog dk = d_prog d1 /\ d_steps dk = d_steps d1)
        by (rewrite EDK; unfold hclr; destruct d1; cbn; repeat split; reflexivity).
      destruct DKF as (DKH & DKP & DKST).
      assert (PLPK : 0 < zlength (d_prog dk)) by (rewrite DKP, KP; exact PLP).
      pose proof (rd_pre_ofPA P F RNG2 dk s2 m2 cK LA2 LBL2 errv2 AOK MO2 PLPK) as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).

      apply implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind pv
                  n (ac_lo F) m2 FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| lia
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FSTK'|].
          apply stack_zapartA; [exact AOK| lia].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FV|].
          exact (proj1 (V_zapartA F _ _ _ _ AOK HP2)).
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FVS|].
          exact (proj2 (V_zapartA F _ _ _ _ AOK HP2)). }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
      set (c3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, pv, n))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := n |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list_length; [exact HL16| lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (D3 : forall X n0', (X + n0' <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n0' <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n0').
      { intros X n0' H1 H2. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [lia| unfold SAU_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
      assert (DIMG3 : disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)]
                        AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
      { assert (L0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
        apply D3; left; lia. }
      assert (FRM3 : rw_cells psegsAUS m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (STF3 : stk psegsAUS m3 (ac_lo F) (ac_sp F))
        by (clear - ST3 ST2hi MU3 WM3 D3 SPT LO' VL6;
            abstract (apply (stk_merge psegsAUS m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | lia];
              destruct (stk_split psegsAUS m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X];
              eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]; apply D3; [right; lia| right; lia])).
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { pose proof (sodisj_hinsA _ DIMG3) as (SO1 & SO3'). eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| exact SO1| exact SO3']. }
      assert (SZ03 : stk_shz0 psegsAUS m3 (ac_sp F) 131072)
        by (clear - HMV ALS LOA' AL AAB AB47 SZ02 MU3 D3 RVV SPW;
            abstract (pose proof (stk_shadow_rangeA (ac_sp F) ltac:(rewrite HMV; clear - ALS LOA' AL; lia) ltac:(clear - AAB AB47; lia))
                as (SR1 & SR2);
              unfold stk_shz0, shz0, u8ro in SZ02 |- *; eapply bytes_at_transport; [exact SZ02| exact MU3|]; rewrite repeat_length;
              apply D3; [clear - RVV SR1 SR2; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; lia
                        | left; clear - SR2 SPW AL HMV; rewrite HMV in SR2; lia])).
      assert (DB3 : forall bq, In bq LA2 ->
                disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. assert (INq : In bq (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ LBL2 m2 bq HP2 INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + SAU_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold SAU_V_SIZE in VB; lia| left; lia]. }
      assert (SCR3 : scratch_okA m3 d3 LA2).
      { pose proof (scdisj_hinsA _ DIMG3) as (SD1 & SD2 & SD3 & SD4).
        eapply scratch_okA_munchA; [exact SCR2| subst d3; dvcbnH; reflexivity| exact MU3| exact WM3| exact SD1| exact SD2
          | exact SD3| exact SD4| exact DB3]. }
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3)
        by (clear - DINV2 DHLK HBY KR6 NR;
            abstract (subst d3; apply dinv_set_hA; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth;
              [rewrite length_set_nth; exact DHLK
              |apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]; cbn; lia
              |apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]; cbn; intros; lia
              |apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]; exact HBY])).
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
        by (clear - REL2 SLR HLK KR6 NR PPV LR_HP_SOME;
            abstract (subst d3 c3; pose proof REL2 as RR; unfold vm_rel in RR |- *; dvcbnH_in RR; dvcbnH; vmcbn_in RR; vmcbn;
              repeat match type of RR with _ /\ _ => destruct RR as [? RR] end;
              repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]);
              rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; clear - SLR HLK; lia);
              apply hs_rel_putA; [assumption| rewrite HLK; clear - SLR; lia|]; unfold h_rel; cbn;
              repeat split; try (clear - KR6 NR PPV; lia); apply LR_HP_SOME; clear - PPV; lia)).
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (ABL2 : arena_blocks_ofA dk LA2) by (eapply arena_chain_blocks_ofA; exact CH2).
      assert (LRK3 : P m3 dk (pws cK) LA2 LBL2)
        by (exact (pend_frame_armA P kind o pv n F RNG2 s2 m2 m3 _ LA2 LBL2 dk (pws cK) PL AOK HP2 MU3 WM3 WA3 LR2 ABL2)).
      assert (LRF3 : librep m3 d3 (pws c3) LA2 LBL2)
        by (clear - PWS3 PFILE LRK3 DKH KH DHL SLR;
            abstract (rewrite PWS3; subst d3;
              exact (PFILE m3 dk (pws cK) LA2 LBL2 (Z.to_N slotZ) LRK3 ltac:(lia)
                       ltac:(rewrite DKH; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia)))).
      assert (SYS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m3 (zt_sys (d_t d3))).
      { subst d3. dvcbnH. eapply ASpPresSAU.sys_cells_imgSAU; [exact SYS2| exact MU3| exact DIMG3]. }
      assert (SBUF3 : sbufs_cellsA m3) by (eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF2| exact MU3| exact DIMG3]).
      assert (GZ3 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d3) g)
        by (clear - DHLK DKST KST0 GZR GZ2 SLR;
            abstract (intros i0 g0 Hi Hg; subst d3; dvcbnH; dvcbnH_in Hg;
              destruct (N.eq_dec i0 (Z.to_N slotZ)) as [->|NEi];
              [rewrite nthN_set_nthN_sameA in Hg by (rewrite Z_nat_NA, DHLK by lia; lia); cbn in Hg; injection Hg as Eo;
               rewrite DKST, KST0; exact (GZR g0 Eo)
              |rewrite nthN_set_nthN_otherA in Hg by exact NEi; exact (GZ2 i0 g0 Hi Hg)])).
      assert (MC3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG2 d3 s2 m3 c3 LA2 LBL2 errv2)
        by (abstract (eapply (minv_file_closePA P kind o pv n F RNG2 dk d3 s2 m2 m3 _ cK c3 LA2 LBL2 errv2 PL MO2 AOK MU3 WM3 WA3 MI3
                  STF3 SO3 SZ03 SCR3 V3 REL3 WF3 LRF3); subst d3 c3; vmcbn; dvcbnH; try reflexivity; try assumption)).
      unfold RuntimeInsertionA.hinsA_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|].
      split; [apply MemInvAc_iff; exists LA2, LBL2, errv2; exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. exact PR2.
        - eapply presF_armA; [exact HP2| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact (kill_frame_gz_ofA _ _ KF2)|].
      split; [exact DINV2|].
      split; [reflexivity|].
      split; [exact DINV3|].
      split; [intros a Ra IB Wa; apply WM3; apply (WMk a Ra IB); apply WM; exact Wa|].
      split; [lia|].
      rewrite PWS3. apply nthN_set_nthN_sameA. unfold pws. rewrite length_map, HLK, Z_nat_NA by lia. lia.
    -  
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(rewrite EK; discriminate)). apply implMDA_modify_bind.
      destruct (proj1 KG EK) as (g & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS. rewrite EP.
      assert (FRM' : rw_cells psegsAUS m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegsAUS m' (ac_lo F) (ac_sp F))
        by (clear - ST' FRh SThi MU WM DW SPT LO' VL6 SHW HMV AL SPW;
            abstract (pose proof (stk_release psegsAUS m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(lia)) as X;
              cbn [cells_size csize Nat.add] in X; replace (sp + -64 + Z.of_nat 64) with sp in X by lia;
              apply (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F)); [exact X| | lia];
              eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]; apply DW; [right; lia| right; lia| right; lia])).
      assert (SO' : stdout_file m' (psa_so s)).
      { pose proof (sodisj_hinsA _ DIMG) as (SO1 & SO2). eapply stdout_file_munchA; [exact SO| exact MU| exact WM| exact SO1| exact SO2]. }
      assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) 131072)
        by (clear - SZ0 SZS'' MU SP16 SPW AL HMV RVV SLR ALS LOA' AAB AB47;
            abstract (unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *;
              eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|];
              intros x Hx Hn; replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia;
              rewrite (nshz_win4128 sp SP16 ltac:(clear - SPW AL; lia)) in Hn;
              apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR);
              [clear - RVV; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; lia
              |rewrite HMV; clear - SPW AL; lia
              |exact SP16
              |apply (stk_shadow_bandA (ac_sp F) x); [rewrite HMV; clear - ALS LOA' AL; lia| clear - AAB AB47; lia| exact Hx]
              |exact Hn])).
      assert (DB : forall bq, In bq LA ->
                   disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 LA).
      { pose proof (scdisj_hinsA _ DIMG) as (SD1 & SD2 & SD3 & SD4).
        eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| exact SD1| exact SD2| exact SD3| exact SD4| exact DB]. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(lia)). vmcbn. rewrite HL16. lia. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). lia. }
      assert (SYSK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d1))).
      { rewrite KT. eapply ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU| exact DIMG]. }
      assert (SBUFK : sbufs_cellsA m') by (eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU| exact DIMG]).
      assert (MKc : MemInvKcA P hp AI F RNG (Z.to_N slotZ) p0 d1 s m' cK LA LBL)
        by (abstract (eapply (minvK_closePA P kind o pv n F RNG d d1 s m m' _ c cK LA LBL errv (Z.to_N slotZ) p0 PL MO0 AOK MU WM WA MI'
                  STF SO' SZ0' SCRK V' RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| exact SYSK| exact SBUFK| assumption])).
      assert (LOCK : kill_stmtSAU.LOCALE_OK_SAU m').
      { eapply locale_munchA; [exact LOC| exact MU| exact WM|]. intros x Hx.
        apply (locale_outside_hputA (V_A F) slotZ sp x SLR VIM); [lia| lia| exact Hx]. }
      assert (TCKK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d1
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31) by (rewrite KN; exact TCK).
      pose proof (PKILL F d1 (Z.to_N slotZ) p0) as KSt. unfold RuntimeInsertionA.kill_at in KSt.
      rewrite KH in KSt. fold e0 in KSt. rewrite EP in KSt. cbv beta iota in KSt. specialize (KSt ARV). unfold DriverGzipSiteA.kill in KSt.
      assert (KIT' : kit m').
      { eapply (kit_keep F (winVA F) m m' KIT).
        - eapply presF_armA; [exact HP|exact AOK|exact MU|exact WM|exact WA|intros iv []].
        - destruct MKc as (errK & facts). repeat lazymatch type of facts with
          | glob_shzSAU _ /\ _ => exact (proj1 facts)
          | _ /\ _ => destruct facts as [_ facts]
          end. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact AOK| exact FP| exact MKc| exact DINV1| |
                             | rewrite unsigned_lit by lia; exact (hins_gz_kill_roomA F sp AOK SPT)
                             | | reflexivity| reflexivity| | reflexivity| exact FRM0
                             | exact LOCK| exact KIT'| exact TCKK].
        - rewrite unsigned_lit by lia. unfold ARM_STACK_A. lia.
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. clear - SP16. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by lia. reflexivity. }
      cbv beta. intros [[] dk] s2 RNG2 ms2 [FPLE PO]. unfold kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite unsigned_lit in STK2 by lia.
      replace (ret_pc (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET))
        with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET)
        by (symmetry; apply ret_pc_even; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.A_HPUT_RET; [lia| reflexivity]).
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                         & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2 & ERRV2 & SYS2 & SBUF2 & GZ2).
      fold (LBa F LA2 LBL2) in HP2.
      destruct (stk_split psegsAUS m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegsAUS m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
        by (clear - FRh STK2 ST2hi SP47' SPT;
            abstract (eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; lia|];
              cbn [cells_size csize Nat.add];
              destruct (stk_split psegsAUS m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(lia)) as [X _]; exact X)).
      assert (FRM2' : rw_cells psegsAUS m2 sp frame)
        by (clear - FRM' STK2 FSZ ST2hi SP47' SPT AAB AB47;
            abstract (eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ];
              destruct (stk_split psegsAUS m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X]; exact X)).
      pose proof (kg_eq _ _ KF2) as EDK.
      assert (DKF : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty /\ d_prog dk = d_prog d1 /\ d_steps dk = d_steps d1)
        by (rewrite EDK; unfold hclr; destruct d1; cbn; repeat split; reflexivity).
      destruct DKF as (DKH & DKP & DKST).
      assert (PLPK : 0 < zlength (d_prog dk)) by (rewrite DKP, KP; exact PLP).
      pose proof (rd_pre_ofPA P F RNG2 dk s2 m2 cK LA2 LBL2 errv2 AOK MO2 PLPK) as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).

      apply implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind pv
                  n (ac_lo F) m2 FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| lia
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FSTK'|].
          apply stack_zapartA; [exact AOK| lia].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FV|].
          exact (proj1 (V_zapartA F _ _ _ _ AOK HP2)).
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FVS|].
          exact (proj2 (V_zapartA F _ _ _ _ AOK HP2)). }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
      set (c3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, pv, n))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := n |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list_length; [exact HL16| lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (D3 : forall X n0', (X + n0' <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n0' <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n0').
      { intros X n0' H1 H2. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [lia| unfold SAU_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
      assert (DIMG3 : disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)]
                        AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
      { assert (L0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
        apply D3; left; lia. }
      assert (FRM3 : rw_cells psegsAUS m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (STF3 : stk psegsAUS m3 (ac_lo F) (ac_sp F))
        by (clear - ST3 ST2hi MU3 WM3 D3 SPT LO' VL6;
            abstract (apply (stk_merge psegsAUS m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | lia];
              destruct (stk_split psegsAUS m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X];
              eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]; apply D3; [right; lia| right; lia])).
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { pose proof (sodisj_hinsA _ DIMG3) as (SO1 & SO3'). eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| exact SO1| exact SO3']. }
      assert (SZ03 : stk_shz0 psegsAUS m3 (ac_sp F) 131072)
        by (clear - HMV ALS LOA' AL AAB AB47 SZ02 MU3 D3 RVV SPW;
            abstract (pose proof (stk_shadow_rangeA (ac_sp F) ltac:(rewrite HMV; clear - ALS LOA' AL; lia) ltac:(clear - AAB AB47; lia))
                as (SR1 & SR2);
              unfold stk_shz0, shz0, u8ro in SZ02 |- *; eapply bytes_at_transport; [exact SZ02| exact MU3|]; rewrite repeat_length;
              apply D3; [clear - RVV SR1 SR2; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; lia
                        | left; clear - SR2 SPW AL HMV; rewrite HMV in SR2; lia])).
      assert (DB3 : forall bq, In bq LA2 ->
                disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. assert (INq : In bq (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ LBL2 m2 bq HP2 INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + SAU_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold SAU_V_SIZE in VB; lia| left; lia]. }
      assert (SCR3 : scratch_okA m3 d3 LA2).
      { pose proof (scdisj_hinsA _ DIMG3) as (SD1 & SD2 & SD3 & SD4).
        eapply scratch_okA_munchA; [exact SCR2| subst d3; dvcbnH; reflexivity| exact MU3| exact WM3| exact SD1| exact SD2
          | exact SD3| exact SD4| exact DB3]. }
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3)
        by (clear - DINV2 DHLK HBY KR6 NR;
            abstract (subst d3; apply dinv_set_hA; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth;
              [rewrite length_set_nth; exact DHLK
              |apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]; cbn; lia
              |apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]; cbn; intros; lia
              |apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]; exact HBY])).
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
        by (clear - REL2 SLR HLK KR6 NR PPV LR_HP_SOME;
            abstract (subst d3 c3; pose proof REL2 as RR; unfold vm_rel in RR |- *; dvcbnH_in RR; dvcbnH; vmcbn_in RR; vmcbn;
              repeat match type of RR with _ /\ _ => destruct RR as [? RR] end;
              repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]);
              rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; clear - SLR HLK; lia);
              apply hs_rel_putA; [assumption| rewrite HLK; clear - SLR; lia|]; unfold h_rel; cbn;
              repeat split; try (clear - KR6 NR PPV; lia); apply LR_HP_SOME; clear - PPV; lia)).
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (ABL2 : arena_blocks_ofA dk LA2) by (eapply arena_chain_blocks_ofA; exact CH2).
      assert (LRK3 : P m3 dk (pws cK) LA2 LBL2)
        by (exact (pend_frame_armA P kind o pv n F RNG2 s2 m2 m3 _ LA2 LBL2 dk (pws cK) PL AOK HP2 MU3 WM3 WA3 LR2 ABL2)).
      assert (LRF3 : librep m3 d3 (pws c3) LA2 LBL2)
        by (clear - PWS3 PFILE LRK3 DKH KH DHL SLR;
            abstract (rewrite PWS3; subst d3;
              exact (PFILE m3 dk (pws cK) LA2 LBL2 (Z.to_N slotZ) LRK3 ltac:(lia)
                       ltac:(rewrite DKH; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia)))).
      assert (SYS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m3 (zt_sys (d_t d3))).
      { subst d3. dvcbnH. eapply ASpPresSAU.sys_cells_imgSAU; [exact SYS2| exact MU3| exact DIMG3]. }
      assert (SBUF3 : sbufs_cellsA m3) by (eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF2| exact MU3| exact DIMG3]).
      assert (GZ3 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d3) g)
        by (clear - DHLK DKST KST0 GZR GZ2 SLR;
            abstract (intros i0 g0 Hi Hg; subst d3; dvcbnH; dvcbnH_in Hg;
              destruct (N.eq_dec i0 (Z.to_N slotZ)) as [->|NEi];
              [rewrite nthN_set_nthN_sameA in Hg by (rewrite Z_nat_NA, DHLK by lia; lia); cbn in Hg; injection Hg as Eo;
               rewrite DKST, KST0; exact (GZR g0 Eo)
              |rewrite nthN_set_nthN_otherA in Hg by exact NEi; exact (GZ2 i0 g0 Hi Hg)])).
      assert (MC3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG2 d3 s2 m3 c3 LA2 LBL2 errv2)
        by (abstract (eapply (minv_file_closePA P kind o pv n F RNG2 dk d3 s2 m2 m3 _ cK c3 LA2 LBL2 errv2 PL MO2 AOK MU3 WM3 WA3 MI3
                  STF3 SO3 SZ03 SCR3 V3 REL3 WF3 LRF3); subst d3 c3; vmcbn; dvcbnH; try reflexivity; try assumption)).
      unfold RuntimeInsertionA.hinsA_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|].
      split; [apply MemInvAc_iff; exists LA2, LBL2, errv2; exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. exact PR2.
        - eapply presF_armA; [exact HP2| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity|].
      split; [exact DINV3|].
      split; [intros a Ra IB Wa; apply WM3; apply (WMk a Ra IB); apply WM; exact Wa|].
      split; [lia|].
      rewrite PWS3. apply nthN_set_nthN_sameA. unfold pws. rewrite length_map, HLK, Z_nat_NA by lia. lia.
  Qed.
End HinsPfA.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate A_hsiteC to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/FsKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require Import H_hput.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hclearA A_hputA ArmReadA AFpZoneA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.



Section HsiteCPrefix.
  Context {rc : runConstT}.
  Lemma implMDA_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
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
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => p = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - unfold implMDA. rewrite RUN. fold (implMDA RNG (mret (g d)) s (fun p s' RNG' ms' => p = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms) ms).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.

  Lemma implMDA_run : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.

  Lemma implMDA_bindD_cps : forall {A B} RNG (mm : MDA A) (f : A -> MDA B) (d : DS) s Q ms,
    implMDA RNG (mm d) s (fun r s' RNG' ms' => implMDA RNG' (f (fst r) (snd r)) s' Q ms') ms ->
    implMDA RNG (bindD mm f d) s Q ms.
  Proof.
    intros A B RNG mm f d s Q ms H. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|]. intros a s' RNG' ms' H1. exact H1.
  Qed.

  Lemma implMDA_modify_bind : forall {B} RNG (f : DS -> DS) (k : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (k tt (f d)) s Q ms -> implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H. apply (implMDA_run_bind RNG _ (fun d0 => (tt, f d0))); [| exact H].
    intros s0. reflexivity.
  Qed.

  Lemma implMDA_retD' : forall {A} RNG (a : A) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG (Q (a, d) s RNG) ms -> implMDA RNG (DslPrimD.ret a d) s Q ms.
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
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list hs i = set_nth i hs hzero.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list.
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
  pws (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list (mv_h c) i)) = set_nth i (pws c) 0.
Proof. intros c i Hi. rewrite pws_set_hA, hclear_list_set_nthA by exact Hi. rewrite map_set_nthA. reflexivity. Qed.
Lemma pws_hclear_restoreA : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i ->
  set_nthN (Z.to_N i) (pws (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))) p = pws c.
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
    hs_rel hp (set_nth i hs h_empty) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list cs i).
  Proof.
    intros hs cs i H0 R Hi. rewrite hclear_list_set_nthA by exact Hi. apply hs_rel_putA; [exact R| exact Hi|].
    unfold h_rel, hzero. cbn. repeat split; try lia. exact H0.
  Qed.
End HsRelA.

 
Lemma bytes_at_zero_patchA : forall (m m' : mem) W A N B K,
  bytes_at psegs m A (repeat (Z_to_bv 8 0) N) -> bytes_at psegs m' B (repeat (Z_to_bv 8 0) K) -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat N -> ~ (B <= x < B + Z.of_nat K) -> outside W x) ->
  bytes_at psegs m' A (repeat (Z_to_bv 8 0) N).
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
  scratch_okA m d LA -> d_t d' = d_t d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W AddrA.d_sc_in 8 -> disjoint_from W AddrA.d_sc_out 8 -> disjoint_from W AddrA.d_sc_dict 8 ->
  disjoint_from W AddrA.d_sc_win 8 -> (forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)) ->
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

 
Lemma stdout_file_munchA : forall W m m' so, stdout_file m so -> munch W m m' -> wmono psegs m m' ->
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
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws vA slot sp) X n.
Proof.
  intros vA slot sp X n SL H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws.
  cbn [disjoint_from fst snd]. repeat split; try exact I; lia.
Qed.

 
Lemma wview_agreeA : forall (m m' : mem) a, m' a = m a -> wview psegs m' a = wview psegs m a.
Proof. intros m m' a E. unfold wview. rewrite E. reflexivity. Qed.

 
Lemma rw_cells_agreeA : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    rewrite (wview_agreeA m m' (Mem.wa (A + i))) by (apply EQ; lia). apply WW. exact Hi.
Qed.

 
Lemma rw_cells_C8_eqHA : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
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
  arena_chain psegs m head ar LA1 -> arena_chain psegs m head ar LA2 -> LA1 = LA2.
Proof.
  intros m head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b1 A1] s1] LA1] [|[[b2 A2] s2] LA2] H1 H2;
    cbn in H1, H2; try contradiction; try reflexivity.
  destruct H1 as (-> & -> & -> & P1 & T1 & n1 & R1 & C1). destruct H2 as (-> & -> & E3 & P2 & T2 & n2 & R2 & C2). subst A2.
  assert (E : n1 = n2).
  { pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegs _ _ [_] _) R1)) as R1'. pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegs _ _ [_] _) R2)) as R2'.
    pose proof (rw_cells_C8_eqHA _ _ _ _ R1' R2') as EW. apply (f_equal bv_unsigned) in EW.
    assert (RN : forall n LA, arena_chain psegs m n ar LA -> 0 <= n < 2^64).
    { intros n [|[[b0 A0] s0] LA0] HC; destruct ar as [|[b' t'] ar']; cbn in HC; try contradiction; [lia|].
      destruct HC as (_ & _ & -> & PA & _ & nx & RX & _). pose proof (rw_cells_bound _ _ _ _ RX) as RB. cbn in RB. lia. }
    pose proof (RN _ _ C1) as Q1. pose proof (RN _ _ C2) as Q2. rewrite !unsigned_lit in EW by lia. exact EW. }
  subst n2. f_equal. exact (IH _ _ _ C1 C2).
Qed.

 
Lemma arena_chain_hdr_keepHA : forall m m' head ar (LA : list ablk3),
  (forall b a, In b LA -> 16 <= ab3_size b -> ab3_addr b <= a < ab3_addr b + 16 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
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
  rw_cells psegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) ->
  stk psegs m' A (A + Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ ST. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd. rewrite EQ by (rewrite CL in Hi; lia).
    reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct ST as (_ & _ & S3).
    apply (proj1 (S3 (A + i) ltac:(lia))).
Qed.

 
Definition kind_okA (kind : Z) (o : zobj) (bs : list Z) : Prop :=
  (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs).

 
Lemma nshz_win4096 : forall sp, sp mod 16 = 0 -> 4192 <= sp -> Z.of_nat (nshz (sp - 4192) 4096) = 512.
Proof. intros sp H1 H2. rewrite nshz_val by lia. Z.div_mod_to_equations. lia. Qed.
Lemma nshz_win4128 : forall sp, sp mod 16 = 0 -> 4192 <= sp -> Z.of_nat (nshz (sp - 4192) 4128) = 516.
Proof. intros sp H1 H2. rewrite nshz_val by lia. Z.div_mod_to_equations. lia. Qed.

 
Lemma hput_ws_outside_shA : forall vA slot sp x, 0 <= slot < 16 ->
  (vA + 648 <= 0x7fff8000 \/ 0x10007fff8000 <= vA) -> 0x10007fff8000 + 4192 <= sp -> sp mod 16 = 0 ->
  0x7fff8000 <= x < 0x10007fff8000 ->
  ~ (shadow_of (sp - 4192) <= x < shadow_of (sp - 4192) + 516) ->
  outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws vA slot sp) x.
Proof.
  intros vA slot sp x SL HV HS H16 HX HN. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws.
  rewrite (nshz_win4096 sp H16 ltac:(lia)). cbn [outside]. repeat split; try exact I; lia.
Qed.

 
Lemma stk_shadow_rangeA : forall spT, 0x10007fff8000 + 131072 <= spT -> spT <= 2 ^ 47 ->
  0x7fff8000 <= shadow_of (spT - 131072)
  /\ shadow_of (spT - 131072) + Z.of_nat (nshz (spT - 131072) 131072) <= 0x10007fff8000.
Proof.
  intros spT H1 H2. rewrite shadow_of_div, nshz_val by lia. unfold SHB. Z.div_mod_to_equations. lia.
Qed.

 
Lemma stk_shadow_bandA : forall spT x, 0x10007fff8000 + 131072 <= spT -> spT <= 2 ^ 47 ->
  shadow_of (spT - 131072) <= x < shadow_of (spT - 131072) + Z.of_nat (nshz (spT - 131072) 131072) ->
  0x7fff8000 <= x < 0x10007fff8000.
Proof.
  intros spT x H1 H2 HX. rewrite shadow_of_div, nshz_val in HX by lia. unfold SHB in HX. Z.div_mod_to_equations. lia.
Qed.

 
 
 
Section HsiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation KILLDA := (@z_killD PStateA aptrA zkill_def zkill_inf).
   
  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
   
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
    /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
    /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
   
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  

  Hypothesis LR_FILE : forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N ->
    nthN i (d_h d) h_empty = h_empty ->
    (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegs m pv (to_bytes bs) ->
    (exists p A t, In (p, A, t) (pay_arenaA LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
    forall (m0 : mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0 ->
    (forall a, pv <= a < pv + zlength bs -> ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA0) a) ->
    librep m (sd_h d (set_nthN i (d_h d) (hput_eA kind o (zlength bs)))) (set_nthN i ps pv) LA LBL.
   
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.A_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.A_INFLATE_END (zkill_inf z st) pv F i d.

   
  Definition hputC_postA (F : actxA) (d : DS) (m : mem) (c : vmc) (LA : list ablk3) (sp : Z) (frame : list cell) (kind : Z)
      (o : zobj) (n : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : N * DS -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
         
        /\ frm0 fc' /\ (exists (LBL' : list ablk3) (errv' : word), MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LA LBL' errv')
        /\ rw_cells psegs m' sp frame
        /\ presFA AI F (winVA F) m m'
        /\ slot = Z.to_N (fst (u8DA d) mod 16)
        /\ kill_frame (hclr slot (snd (u8DA d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (hput_eA kind o n)) /\ dinv d'
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None)
         
        /\ pws c' = set_nthN slot (pws c) (mv_arena c + 16).

   
  Definition hput_siteC_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (o : zobj) (bs : list Z) (pb : aptrA) (tsz : Z)
           (ar : list (aptrA * Z)) (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list ablk3) (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) ->
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A + 64 <= sp ->
      ((kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
      d_arena d = (pb, tsz) :: ar -> 16 + zlength bs <= tsz ->
      bytes_at psegs m (mv_arena c + 16) (to_bytes bs) ->
      (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
          ~ (mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz)) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> mv_arena c + 16) ->
      librep m0 d0 ps0 (tl LA) LBL0 -> d_t d0 = d_t d ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (DslPrimD.dsl_hput DslZlib.Lz KILLDA kind (Some o) (zlength bs) d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ hputC_postA F d m c LA sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz (mv_arena c + 16))
                 (wz (zlength bs)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_DSL_HPUT) fc None m (seg_rom psegs)).

  

  Definition hput_siteC_stmtS (selk : Z -> Prop) : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (o : zobj) (bs : list Z) (pb : aptrA) (tsz : Z)
           (ar : list (aptrA * Z)) (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list ablk3) (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) ->
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A + 64 <= sp ->
      ((kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
      d_arena d = (pb, tsz) :: ar -> 16 + zlength bs <= tsz ->
      bytes_at psegs m (mv_arena c + 16) (to_bytes bs) ->
      (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
          ~ (mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz)) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> mv_arena c + 16) ->
      librep m0 d0 ps0 (tl LA) LBL0 -> d_t d0 = d_t d ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      selk (h_kind (nthN (Z.to_N (fst (u8DA d) mod 16)) (d_h d) h_empty)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (DslPrimD.dsl_hput DslZlib.Lz KILLDA kind (Some o) (zlength bs) d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ hputC_postA F d m c LA sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz (mv_arena c + 16))
                 (wz (zlength bs)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_DSL_HPUT) fc None m (seg_rom psegs)).

   
   
   
  Lemma slot_factsHA : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64
      /\ p = nthN (Z.to_N i) (pws c) 0.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_errorA hp _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_NA by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (LR_KINDS m d _ _ LBL _ LR IN) as (KD & KI & K0 & _).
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
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))).
  Proof.
    intros F d c i REL I0 IL. unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH.
    repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
    repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
    rewrite set_nthN_set_nth, Z_nat_NA by lia. apply hs_rel_clearA; [apply (proj2 (LR_HP_NONE 0)); reflexivity| assumption| assumption].
  Qed.

   
   
   
   
  Lemma minvK_closeHA : forall F RNG (d dK : DS) s m m' W (c c' : vmc) LA LBL errv i pv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W [] ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' dK LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i dK) c' -> vm_wf dK ->
    mv_arena c' = mv_arena c -> set_nthN i (pws c') pv = pws c ->
    d_h dK = d_h d -> d_t dK = d_t d -> d_blocks dK = d_blocks d -> d_arena dK = d_arena d ->
    d_prog dK = d_prog d -> d_cfg dK = d_cfg d -> d_sched32 dK = d_sched32 d -> d_alloc_n dK = d_alloc_n d ->
    MemInvKcA librep hp AI glob_shzA F RNG i pv dK s m' c' LA LBL.
  Proof.
    intros F RNG d dK s m m' W c c' LA LBL errv i pv MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' WFK EAR PWS
           EH ET EB EA EP EC ES EN.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 &UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WFK|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { rewrite PWS. apply (LR_VM m' d dK (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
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
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  

  Lemma minv_file_closeHA : forall F RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W [] ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    librep m d' (pws c') LA LBL ->
    mv_arena c' = mv_arena c -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo librep hp AI glob_shzA F RNG d' s m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s m m' W c c' LA LBL errv MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' WF' LR' EAR EA EP EC ES EN.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 &UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EA, EAR. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { eapply librep_frame_armA; try eassumption. unfold arena_blocks_ofA. rewrite EA.
             eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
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
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

   
  Lemma presFA_transA : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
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
    disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slot sp) (ab3_addr b) (ab3_size b).
  Proof.
    intros F RNG s LA LBL m b slot sp HPa AOK Hb SL S1 S2.
    pose proof (blkA_range AI _ _ _ F LA LBL m b HPa Hb) as (R1 & R2 & R3).
    assert (VB : ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_minvA.V_apart_blk; eassumption).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    apply hput_ws_disjA; [exact SL| unfold A_V_SIZE in VB; lia| lia|].
    rewrite shadow_of_div, nshz_val by lia. unfold SHB. destruct R1 as [R1|R1]; [left| right]; Z.div_mod_to_equations; lia.
  Qed.

   
  Lemma blk_rng_subA : forall L RNG st LB m p A n P len,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> P + len <= A + n -> 0 < len ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P len)).
  Proof.
    intros L RNG st LB m p A n P len HPa IN L1 L2 L0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HPa IN)
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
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

   
   
   
  Lemma hput_siteC_inf : hput_siteC_stmtS (fun k => k = 4).
  Proof.
    unfold hput_siteC_stmtS.
    intros F RNG d s m c LA LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DINV PLP FRM FSZ SPT SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 SEL. cbv beta in SEL.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK &UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d s m c) by (apply MemInvAc_iff; exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC PLP)
      as (WFC & PRE & PB0 & SHB0 & SZV & SZP & RVV & RP & VIM' & PLC).
    unfold ARM_STACK_A, KILL_STACK_A in *.
     
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
     
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
     
    pose proof CH as CH0. rewrite DAR in CH0. destruct LA as [|[[pb' A] tsz'] LA']; [cbn in CH0; contradiction|].
    cbn [arena_chain] in CH0. destruct CH0 as (Epb & Etsz & EA & AP & TR & next & HC & CH'). subst pb' tsz'.
     
    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    apply (implMDA_run_bind RNG (DslPrimD.dsl_choice 16) (choiceDA 16)); [intros s0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    pose proof (dinv_u8DA d DINV) as DINV1.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1, DINV1.
    unfold choiceDA. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    try rewrite EU in SEL. cbn [fst] in SEL. fold slotZ in SEL.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE & KL & KB').
    destruct (slot_factsHA F d c m (pws c) ((pb, A, tsz) :: LA') LBL slotZ REL WF LR SLR)
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    rewrite <- EKD in SEL.
     
    apply implMDA_bindD_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at.
    apply (implMDA_run_bind RNG _ (fun d2 => (nthN (Z.to_N slotZ) (d_h d2) h_empty, d2))); [intros s0; reflexivity|].
    cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
     
    assert (INHB : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) A tsz)
                      (LBa F ((pb, A, tsz) :: LA') LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, A, tsz). split; [reflexivity|].
      apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    fold (LBa F ((pb, A, tsz) :: LA') LBL) in HP.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INHB) as (HB0 & HB1 & HB2).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in HB0, HB1, HB2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    assert (HK' : 0 <= kind < 2 ^ 31) by (destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia).
    change (kind_okA kind o bs) in KO.
    assert (Hp' : zu64 (mv_arena c + 16)) by (unfold zu64; lia).
    assert (Hn' : zu64 (zlength bs)) by (unfold zu64; lia).
    assert (LOA' : ATOP <= ac_lo F) by lia.
    assert (LO' : ac_lo F + 4192 <= sp) by lia.
    assert (FS0 : 0 <= Z.of_nat (cells_size frame)) by lia.
    assert (SP47' : sp <= 2 ^ 47) by lia.
    assert (VLOW' : V_A F + VSIZE <= ac_lo F) by lia.
    assert (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; lia).
    assert (SZS' : stk_shz0 psegs m (sp - 64) 4128).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STlo SThi].
    assert (NTH' : nth_error (mv_h c) (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hslot c (to_bytes (d_prog d))))
                   = Some (kd, p0, n0)) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hslot; rewrite <- UB; exact NTH).
    assert (FSTK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    destruct (ac_buf F) as [[pbf Abf] nbf] eqn:EBF.
    unfold ab3_addr, ab3_size in IB1, IB2, IB3, BK, BS, BT. cbn [fst snd] in IB1, IB2, IB3, BK, BS, BT.
    assert (INBF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap pbf) Abf nbf)
                      (LBa F ((pb, A, tsz) :: LA') LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pbf, Abf, nbf). split; [reflexivity|].
      apply in_or_app. left. exact INB. }
    destruct (blk_rng_subA _ _ _ _ _ pbf Abf nbf (mv_prog c) (mv_prog_len c) HP INBF ltac:(rewrite E1; unfold zlength in *; lia)
                ltac:(rewrite E1, E2; unfold zlength in *; lia) PLC) as [FP' FPS'].
     
    pose proof (wf_h_len c WFC) as HL16. unfold NHANDLES in HL16.
    pose proof (vw_h_len _ WF) as DHL.
    assert (SPW : ATOP + 4096 <= sp - 4192) by lia.
    assert (VL6 : V_A F + 648 <= ac_lo F) by (unfold VSIZE in VLOW'; lia).
    assert (SHW : 0x7fff8000 <= shadow_of (sp - 4192)
                  /\ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= 0x10007fff8000).
    { rewrite shadow_of_div, nshz_val by lia. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (DW : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 4192 \/ sp <= X) ->
                 (X + n <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X) ->
                 disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) X n)
      by (intros; apply hput_ws_disjA; auto).
    assert (WA : warmA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) []).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws.
      apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|].
      apply warmA_cons_stksh; [| | apply warmA_nil].
      - rewrite !shadow_of_div. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
      - rewrite !shadow_of_div, nshz_val by lia. Z.div_mod_to_equations. lia. }
    assert (LEN5 : (5 <= length ((pb, A, tsz) :: LA'))%nat).
    { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite CHL, DAR. cbn [length]. lia. }
    assert (INHD : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
     
    assert (FRESH : forall a, A + 16 <= a < A + 16 + zlength bs ->
              ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a).
    { intros a Ha. split; [unfold A_DSLC_LO, A_DSLC_HI; lia|]. intros (bq & Hbq & Rbq).
      assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply In_lib_arenaA; exact Hbq).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (NEq : to_ablock (pb, A, tsz) <> to_ablock bq).
      { assert (EQL : LBa F ((pb, A, tsz) :: LA') LBL
                      = map to_ablock (ac_lb F) ++ to_ablock (pb, A, tsz) :: (map to_ablock (LA' ++ LBL) ++ ac_fk F)).
        { unfold LBa. rewrite map_app. cbn [app map]. rewrite <- app_assoc. reflexivity. }
        rewrite EQL in ND. apply NoDup_remove_2 in ND.
        intros Eq. apply ND. apply in_or_app. right. rewrite Eq. apply in_or_app. left. apply in_map.
        apply in_or_app. left. apply In_lib_arenaA. exact Hbq. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ INHD) (In_LBa_l _ _ _ _ INq) NEq) as DJ.
      destruct bq as [[pq Aq] nq]. unfold ab3_addr, ab3_size in Rbq. cbn in Rbq, DJ. unfold zlength in *. lia. }
    apply implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.dsl_hput_segA MSETF RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc sp (V_A F) c (to_bytes (d_prog d))
              kind (mv_arena c + 16) (zlength bs) (ac_lo F) m PRE HK' Hp' Hn' LOA' LO' SP16 SP47' VLOW' SEPP' PLC RTC SZV SZP
              VHU SZS' RVV RP VIM' _ kd p0 n0 V PB0 MI STlo NTH' FSTK' FIMG FV FVS FP' FPS').
    -  
      intros NK3 NK4. exfalso. apply NK4. rewrite SEL. first [reflexivity | unfold K_INF; reflexivity].
    -  
      intros EK. exfalso. rewrite SEL in EK. first [discriminate EK | (unfold K_DEF in EK; discriminate EK) | (unfold K_DEF in EK; lia)].
    -  
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
       
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_INF in EK; lia)). apply implMDA_modify_bind.
      destruct (proj1 KI EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
       
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
        apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact X| | lia].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW; lia. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia.
        rewrite (nshz_win4128 sp SP16 ltac:(lia)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| lia| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. lia.
        - apply (stk_shadow_bandA (ac_sp F) x); [lia| lia| exact Hx]. }
      assert (DB : forall bq, In bq ((pb, A, tsz) :: LA') ->
                   disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | | exact DB]; apply DW; lia. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(lia)). vmcbn. rewrite HL16. lia. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N slotZ) p0 d1 s m' cK ((pb, A, tsz) :: LA') LBL).
      { eapply (minvK_closeHA F RNG d d1 s m m' _ c cK _ LBL errv (Z.to_N slotZ) p0 MO0 AOK MU WM WA MI' STF SO' SZ0' SCRK V'
                  RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| assumption]. }
       
      pose proof (AM_KILL_INF F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtA in KSt.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact AOK| exact FP| exact MKc| exact DINV1| | | reflexivity| reflexivity| | reflexivity| exact FRM0].
        - unfold ARM_STACK_A, KILL_STACK_A. rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. clear - SP16. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by lia. reflexivity. }
      cbv beta. intros [[] dk] s2 RNG2 ms2 [FPLE PO]. unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite unsigned_lit in STK2 by lia.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
      rewrite (ret_pc_even (AddrA.f_dsl_hput + 0xc4)) by lia.
      fold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
       
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                         & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2).
      fold (LBa F LA2 LBL2) in HP2.
      destruct (stk_split psegs m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; lia|].
        cbn [cells_size csize Nat.add]. destruct (stk_split psegs m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(lia))
          as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X]. exact X. }
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; unfold hclr; destruct d1; reflexivity).
      assert (DKA : d_arena dk = d_arena d1 /\ d_t dk = d_t d1 /\ d_prog dk = d_prog d1 /\ d_cfg dk = d_cfg d1
                    /\ d_sched32 dk = d_sched32 d1 /\ d_alloc_n dk = d_alloc_n d1).
      { rewrite EDK. unfold hclr. destruct d1; cbn; repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (PLPK : 0 < zlength (d_prog dk)) by (rewrite DKP, KP; exact PLP).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG2 dk s2 m2 cK AOK MC2 PLPK)
        as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).
      

      destruct (LR_ZSTRM m d (pws c) _ LBL (Z.to_N slotZ) _ LR ltac:(lia) EP eq_refl) as (pvz & Avz & tvz & Hvz & Vz1 & Vz2).
      rewrite <- EP0 in Vz1, Vz2.
      assert (INvz : In (pvz, Avz, tvz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hvz).
      assert (HDR : forall bq a, In bq ((pb, A, tsz) :: LA') -> 16 <= ab3_size bq -> ab3_addr bq <= a < ab3_addr bq + 16 ->
                    m2 (Mem.wa a) = m (Mem.wa a)).
      { intros bq a Hbq Hsz Ra.
        assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        transitivity (m' (Mem.wa a)).
        - apply PA2; [exists bq; split; [exact Hbq| lia]|]. intros Rv.
          destruct (ablk3_eq_dec bq (pvz, Avz, tvz)) as [->|NEb]; [unfold ab3_addr in Ra; cbn in Ra; lia|].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
          assert (NEab : to_ablock bq <> to_ablock (pvz, Avz, tvz)).
          { intros Eq. apply NEb. destruct bq as [[pq Aq] nq]. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                        (In_LBa_l _ _ _ _ INq) (In_LBa_l _ _ _ _ INvz) NEab) as DJ.
          destruct bq as [[pq Aq] nq]. unfold ab3_addr, ab3_size in *. cbn in DJ, Ra, Hsz. lia.
        - apply MU. rewrite Mem.wa_unsigned by (pose proof (blkA_range AI _ _ _ F _ LBL m bq HP INq) as (R1 & R2 & R3);
                                                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk,
                                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1; lia).
          eapply disjoint_outside; [eapply (blk_hput_disjA F RNG s _ LBL m bq slotZ sp HP AOK INq SLR); lia|]. lia. }
      assert (ELAK : LA2 = (pb, A, tsz) :: LA').
      { symmetry. apply (arena_chain_uniqHA m2 (mv_arena cK) (d_arena dk)); [| exact CH2].
        rewrite DKA, KA. subst cK. vmcbn. apply (arena_chain_hdr_keepHA m m2); [exact HDR| exact CH]. }
      subst LA2.
       
      assert (PBS2 : bytes_at psegs m2 (mv_arena c + 16) (to_bytes bs)).
      { assert (PBS1 : bytes_at psegs m' (mv_arena c + 16) (to_bytes bs)).
        { eapply bytes_at_transport; [exact PBS| exact MU|]. unfold to_bytes; rewrite length_map.
          eapply disjoint_from_subA; [apply (blk_hput_disjA F RNG s _ LBL m (pb, A, tsz) slotZ sp HP AOK INHD SLR); lia| | |];
            unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia. }
        destruct PBS1 as (Q0 & Q1' & QB). split; [exact Q0|]. split; [exact Q1'|]. intros i Hi. rewrite <- (QB i Hi). unfold mrd.
        unfold to_bytes in Hi; rewrite length_map in Hi.
        assert (EQa : m2 (Mem.wa (mv_arena c + 16 + Z.of_nat i)) = m' (Mem.wa (mv_arena c + 16 + Z.of_nat i))).
        { apply PA2.
          - exists (pb, A, tsz). split; [left; reflexivity| unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia].
          - pose proof (HV (Z.to_N slotZ) (ZO_inf z ds) ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as NIN. rewrite <- EP0 in NIN.
            intros Rv. destruct (ablk3_eq_dec (pvz, Avz, tvz) (pb, A, tsz)) as [Ehd|NEb].
            + injection Ehd as E1' E2' E3'. subst pvz Avz tvz. apply NIN. lia.
            + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
              assert (NEab : to_ablock (pvz, Avz, tvz) <> to_ablock (pb, A, tsz)).
              { intros Eq. apply NEb. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                            (In_LBa_l _ _ _ _ INvz) (In_LBa_l _ _ _ _ INHD) NEab) as DJ.
              cbn in DJ. unfold zlength in *. lia. }
        rewrite EQa. reflexivity. }
       
      apply implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind (mv_arena c + 16)
                  (zlength bs) (ac_lo F) m2 FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| lia
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        -  
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FSTK'|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.AFpZoneA.stack_zapart; [exact AOK| lia].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FV|].
          exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2)).
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FVS|].
          exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2))). }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
       
      set (c3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, mv_arena c + 16, zlength bs))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list_length; [exact HL16| lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) (mv_arena c + 16)).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (D3 : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n).
      { intros X n H1 H2. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
      assert (FRM3 : rw_cells psegs m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | lia].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X].
        eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| |]; apply D3; lia. }
      assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) 131072).
      { pose proof (stk_shadow_rangeA (ac_sp F) ltac:(lia) ltac:(lia)) as (SR1 & SR2).
        unfold stk_shz0, shz0, u8ro in SZ02 |- *. eapply bytes_at_transport; [exact SZ02| exact MU3|]. rewrite repeat_length.
        apply D3; [unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV; lia| left; lia]. }
      assert (SCR3 : scratch_okA m3 d3 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR2| subst d3; dvcbnH; reflexivity| exact MU3| exact WM3| | | | |].
        1-4: apply D3; lia.
        intros bq Hbq. assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL2))
          by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ LBL2 m2 bq HP2 INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold A_V_SIZE in VB; lia| left; lia]. }
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_hA; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst d3 c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; lia).
        apply hs_rel_putA; [assumption| rewrite HLK; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (PAYHD : exists p A' t, In (p, A', t) (pay_arenaA ((pb, A, tsz) :: LA')) /\ mv_arena c + 16 = A' + 16
                                     /\ 16 + zlength bs <= t).
      { exists pb, A, tsz. split; [exact (head_in_pay_arenaA (pb, A, tsz) LA' LEN5)|]. split; [lia| exact TSZ]. }
      assert (FRESH' : forall a, mv_arena c + 16 <= a < mv_arena c + 16 + zlength bs ->
                       ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a) by (rewrite EA; exact FRESH).
      assert (LRF3 : librep m2 d3 (pws c3) ((pb, A, tsz) :: LA') LBL2).
      { rewrite PWS3. subst d3.
        refine (LR_FILE m2 dk (pws cK) _ LBL2 (Z.to_N slotZ) kind o bs (mv_arena c + 16) LR2 ltac:(lia)
                 ltac:(rewrite DKH; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia) KO ltac:(lia) PBS2 PAYHD _
                 m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym (eq_trans DKT KT))) eq_refl FRESH').
        intros j Hj NEj Hn E. rewrite DKH, nthN_set_nthN_otherA in Hn by exact NEj.
        apply (HW j Hj); [rewrite <- KH; exact Hn|]. rewrite <- PWSK, nthN_set_nthN_otherA by exact NEj. exact E. }
      assert (MC3 : MemInvAo librep hp AI glob_shzA F RNG2 d3 s2 m3 c3 ((pb, A, tsz) :: LA') LBL2 errv2).
      { eapply (minv_file_closeHA F RNG2 dk d3 s2 m2 m3 _ cK c3 ((pb, A, tsz) :: LA') LBL2 errv2 MO2 AOK MU3 WM3 WA3 MI3 STF3 SO3
                  SZ03 SCR3 V3 REL3 WF3 LRF3); subst d3 c3; vmcbn; dvcbnH; reflexivity. }
      unfold hputC_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exists LBL2, errv2; exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. exact PR2.
        - eapply presF_armA; [exact HP2| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity| split; [exact DINV3| split; [intros a Ra IB Wa; apply WM3; apply (WMk a Ra IB); apply WM; exact Wa| rewrite PWS3, <- PWSK, set_nthN_twiceA; reflexivity]]].
  Qed.

  Lemma hput_siteC_rest : hput_siteC_stmtS (fun k => k <> 4).
  Proof.
    unfold hput_siteC_stmtS.
    intros F RNG d s m c LA LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DINV PLP FRM FSZ SPT SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 SEL. cbv beta in SEL.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK &UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d s m c) by (apply MemInvAc_iff; exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC PLP)
      as (WFC & PRE & PB0 & SHB0 & SZV & SZP & RVV & RP & VIM' & PLC).
    unfold ARM_STACK_A, KILL_STACK_A in *.
     
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
     
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
     
    pose proof CH as CH0. rewrite DAR in CH0. destruct LA as [|[[pb' A] tsz'] LA']; [cbn in CH0; contradiction|].
    cbn [arena_chain] in CH0. destruct CH0 as (Epb & Etsz & EA & AP & TR & next & HC & CH'). subst pb' tsz'.
     
    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    apply (implMDA_run_bind RNG (DslPrimD.dsl_choice 16) (choiceDA 16)); [intros s0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    pose proof (dinv_u8DA d DINV) as DINV1.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1, DINV1.
    unfold choiceDA. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    try rewrite EU in SEL. cbn [fst] in SEL. fold slotZ in SEL.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE & KL & KB').
    destruct (slot_factsHA F d c m (pws c) ((pb, A, tsz) :: LA') LBL slotZ REL WF LR SLR)
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    rewrite <- EKD in SEL. assert (KSEL : forall _ : unit, kd <> 4) by (intros _; exact SEL). clear SEL.
     
    apply implMDA_bindD_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at.
    apply (implMDA_run_bind RNG _ (fun d2 => (nthN (Z.to_N slotZ) (d_h d2) h_empty, d2))); [intros s0; reflexivity|].
    cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
     
    assert (INHB : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) A tsz)
                      (LBa F ((pb, A, tsz) :: LA') LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, A, tsz). split; [reflexivity|].
      apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    fold (LBa F ((pb, A, tsz) :: LA') LBL) in HP.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INHB) as (HB0 & HB1 & HB2).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in HB0, HB1, HB2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    assert (HK' : 0 <= kind < 2 ^ 31) by (destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia).
    change (kind_okA kind o bs) in KO.
    assert (Hp' : zu64 (mv_arena c + 16)) by (unfold zu64; lia).
    assert (Hn' : zu64 (zlength bs)) by (unfold zu64; lia).
    assert (LOA' : ATOP <= ac_lo F) by lia.
    assert (LO' : ac_lo F + 4192 <= sp) by lia.
    assert (FS0 : 0 <= Z.of_nat (cells_size frame)) by lia.
    assert (SP47' : sp <= 2 ^ 47) by lia.
    assert (VLOW' : V_A F + VSIZE <= ac_lo F) by lia.
    assert (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; lia).
    assert (SZS' : stk_shz0 psegs m (sp - 64) 4128).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STlo SThi].
    assert (NTH' : nth_error (mv_h c) (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hslot c (to_bytes (d_prog d))))
                   = Some (kd, p0, n0)) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hslot; rewrite <- UB; exact NTH).
    assert (FSTK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    destruct (ac_buf F) as [[pbf Abf] nbf] eqn:EBF.
    unfold ab3_addr, ab3_size in IB1, IB2, IB3, BK, BS, BT. cbn [fst snd] in IB1, IB2, IB3, BK, BS, BT.
    assert (INBF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap pbf) Abf nbf)
                      (LBa F ((pb, A, tsz) :: LA') LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pbf, Abf, nbf). split; [reflexivity|].
      apply in_or_app. left. exact INB. }
    destruct (blk_rng_subA _ _ _ _ _ pbf Abf nbf (mv_prog c) (mv_prog_len c) HP INBF ltac:(rewrite E1; unfold zlength in *; lia)
                ltac:(rewrite E1, E2; unfold zlength in *; lia) PLC) as [FP' FPS'].
     
    pose proof (wf_h_len c WFC) as HL16. unfold NHANDLES in HL16.
    pose proof (vw_h_len _ WF) as DHL.
    assert (SPW : ATOP + 4096 <= sp - 4192) by lia.
    assert (VL6 : V_A F + 648 <= ac_lo F) by (unfold VSIZE in VLOW'; lia).
    assert (SHW : 0x7fff8000 <= shadow_of (sp - 4192)
                  /\ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= 0x10007fff8000).
    { rewrite shadow_of_div, nshz_val by lia. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (DW : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 4192 \/ sp <= X) ->
                 (X + n <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X) ->
                 disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) X n)
      by (intros; apply hput_ws_disjA; auto).
    assert (WA : warmA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) []).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws.
      apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|].
      apply warmA_cons_stksh; [| | apply warmA_nil].
      - rewrite !shadow_of_div. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
      - rewrite !shadow_of_div, nshz_val by lia. Z.div_mod_to_equations. lia. }
    assert (LEN5 : (5 <= length ((pb, A, tsz) :: LA'))%nat).
    { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite CHL, DAR. cbn [length]. lia. }
    assert (INHD : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
     
    assert (FRESH : forall a, A + 16 <= a < A + 16 + zlength bs ->
              ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a).
    { intros a Ha. split; [unfold A_DSLC_LO, A_DSLC_HI; lia|]. intros (bq & Hbq & Rbq).
      assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply In_lib_arenaA; exact Hbq).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (NEq : to_ablock (pb, A, tsz) <> to_ablock bq).
      { assert (EQL : LBa F ((pb, A, tsz) :: LA') LBL
                      = map to_ablock (ac_lb F) ++ to_ablock (pb, A, tsz) :: (map to_ablock (LA' ++ LBL) ++ ac_fk F)).
        { unfold LBa. rewrite map_app. cbn [app map]. rewrite <- app_assoc. reflexivity. }
        rewrite EQL in ND. apply NoDup_remove_2 in ND.
        intros Eq. apply ND. apply in_or_app. right. rewrite Eq. apply in_or_app. left. apply in_map.
        apply in_or_app. left. apply In_lib_arenaA. exact Hbq. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ INHD) (In_LBa_l _ _ _ _ INq) NEq) as DJ.
      destruct bq as [[pq Aq] nq]. unfold ab3_addr, ab3_size in Rbq. cbn in Rbq, DJ. unfold zlength in *. lia. }
    apply implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.dsl_hput_segA MSETF RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc sp (V_A F) c (to_bytes (d_prog d))
              kind (mv_arena c + 16) (zlength bs) (ac_lo F) m PRE HK' Hp' Hn' LOA' LO' SP16 SP47' VLOW' SEPP' PLC RTC SZV SZP
              VHU SZS' RVV RP VIM' _ kd p0 n0 V PB0 MI STlo NTH' FSTK' FIMG FV FVS FP' FPS').
    -  
       
      clear FSTK FSTKS FIMG FIMGS FAKR FV FVS FP' FPS' FSTK' NTH NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros NK3 NK4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct HM as (V' & MI' & ST' & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hvmc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hv1,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hslot in V', MU.
      rewrite <- UB in V', MU. fold slotZ in V', MU.
      set (c' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hput_list (mv_h c) (Z.to_nat slotZ) (kind, mv_arena c + 16, zlength bs))) in *.
      assert (PWS' : pws c' = set_nthN (Z.to_N slotZ) (pws c) (mv_arena c + 16)).
      { subst c'. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HL16; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
       
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW; lia. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia.
        rewrite (nshz_win4128 sp SP16 ltac:(lia)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| lia| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. lia.
        - apply (stk_shadow_bandA (ac_sp F) x); [lia| lia| exact Hx]. }
      assert (DB : forall bq, In bq ((pb, A, tsz) :: LA') ->
                   disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
       
      set (enew := hput_eA kind o (zlength bs)).
      set (d' := sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) enew)).
      assert (DINV' : dinv d').
      { subst d'. apply dinv_set_hA; [exact DINV1| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth, KH. exact DHL.
        - apply Forall_set_nthA; [rewrite KH; exact (vw_h _ WF)|]. subst enew. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nthA; [rewrite KH; exact (di_h0 _ DINV)|]. subst enew. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nthA; [rewrite KH; exact (di_bytes _ DINV)|]. subst enew. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
      { subst d' c'. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA, KH by (rewrite ?HL16; lia).
        apply hs_rel_putA; [rewrite <- KH; assumption| rewrite HL16; lia|]. subst enew. unfold h_rel, hput_eA. cbn.
        repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF' : vm_wf d') by exact (di_wf _ DINV').
      assert (LR1 : librep m d1 (pws c) ((pb, A, tsz) :: LA') LBL) by (apply (LR_VM m d d1 (pws c) _ LBL LR KH KT KB KA)).
      assert (PAYHD : exists p A' t, In (p, A', t) (pay_arenaA ((pb, A, tsz) :: LA')) /\ mv_arena c + 16 = A' + 16
                                     /\ 16 + zlength bs <= t).
      { exists pb, A, tsz. split; [exact (head_in_pay_arenaA (pb, A, tsz) LA' LEN5)|]. split; [lia| exact TSZ]. }
      assert (FRESH' : forall a, mv_arena c + 16 <= a < mv_arena c + 16 + zlength bs ->
                       ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a) by (rewrite EA; exact FRESH).
      assert (LRF : librep m d' (pws c') ((pb, A, tsz) :: LA') LBL).
      { rewrite PWS'. subst d' enew.
        destruct (Z.eq_dec kd 0) as [KZ|KNZ].
        -  
          assert (E0 : nthN (Z.to_N slotZ) (d_h d1) h_empty = h_empty).
          { rewrite KH. fold e0. pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0) as X. apply X; [| rewrite <- EKD; exact KZ].
            subst e0. rewrite nthN_nth. apply nth_In. rewrite DHL. lia. }
          refine (LR_FILE m d1 (pws c) _ LBL (Z.to_N slotZ) kind o bs (mv_arena c + 16) LR1 ltac:(lia) E0 KO ltac:(lia) PBS PAYHD _
                    m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym KT)) eq_refl FRESH').
          intros j Hj _ Hn. apply (HW j Hj). rewrite <- KH. exact Hn.
        -  
          assert (NLP : lib_payload (h_p (nthN (Z.to_N slotZ) (d_h d1) h_empty)) = false).
          { rewrite KH. fold e0. destruct (h_p e0) as [[bs'|bs'|z ds|z st0]|] eqn:EPe; try reflexivity; exfalso.
            - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
            - apply NK4. apply (proj2 KI). exists z, st0. reflexivity. }
          pose proof (LR_CLEAR m d1 (pws c) _ LBL (Z.to_N slotZ) LR1 NLP) as LR2.
          pose proof (LR_FILE m (hclr (Z.to_N slotZ) d1) (set_nthN (Z.to_N slotZ) (pws c) 0) _ LBL (Z.to_N slotZ) kind o bs
                        (mv_arena c + 16) LR2 ltac:(lia)
                        ltac:(unfold hclr; rewrite d_h_sd_hA; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia)
                        KO ltac:(lia) PBS PAYHD
                        ltac:(intros j Hj NEj Hn; unfold hclr in Hn; rewrite d_h_sd_hA, nthN_set_nthN_otherA in Hn by exact NEj;
                              rewrite nthN_set_nthN_otherA by exact NEj; apply (HW j Hj); rewrite <- KH; exact Hn)
                        m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym KT)) eq_refl FRESH') as LR3.
          unfold hclr in LR3. rewrite d_h_sd_hA, sd_h_sd_hA, !set_nthN_twiceA in LR3. exact LR3. }
      assert (SCR' : scratch_okA m' d' ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR| subst d'; dvcbnH; exact KT| exact MU| exact WM| | | | | exact DB];
          apply DW; lia. }
      assert (MC' : MemInvAo librep hp AI glob_shzA F RNG d' s m' c' ((pb, A, tsz) :: LA') LBL errv).
      { eapply (minv_file_closeHA F RNG d d' s m m' _ c c' ((pb, A, tsz) :: LA') LBL errv MO0 AOK MU WM WA MI' STF SO' SZ0' SCR' V'
                  REL' WF' LRF); subst d' c'; vmcbn; dvcbnH; try reflexivity; assumption. }
       
      assert (TAIL : forall dm : DS, dm = d1 \/ dm = hclr (Z.to_N slotZ) d1 ->
        implMDA RNG (bindD (DslPrimD.modify (fun d2 : DS => sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2)
                                {| h_kind := kind; h_p := Some o; h_n := zlength bs |})))
                           (fun _ => DslPrimD.ret (Z.to_N slotZ)) dm) s
          (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
             /\ hputC_postA F d m c ((pb, A, tsz) :: LA') sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
          (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23
                   x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m' (seg_rom psegs))).
      { intros dm Hdm. apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].    
        unfold hputC_postA.
        exists x1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m', (hclr (Z.to_N slotZ) d1), c'.
        assert (ED : sd_h dm (set_nthN (Z.to_N slotZ) (d_h dm) {| h_kind := kind; h_p := Some o; h_n := zlength bs |}) = d').
        { subst d' enew. unfold hput_eA. destruct Hdm as [-> | ->]; [reflexivity|]. unfold hclr.
          rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA. reflexivity. }
        rewrite ED.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exists LBL, errv; exact MC'|]. split; [exact FRM'|].
        split; [eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []]|].
        split; [rewrite EU; reflexivity|].
        split; [rewrite EU; cbn [snd]; apply kill_frame_reflA|].
        split; [apply dinv_clear_slotA; exact DINV1|].
        split; [| split; [exact DINV'| split; [intros a _ _ Wa; apply WM; exact Wa| exact PWS']]].
        subst d' enew. unfold hclr, hput_eA. rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA. reflexivity. }
      destruct (Z.eq_dec kd 0) as [KZ|KNZ].
      + rewrite (proj2 (Z.eqb_eq _ _) KZ). apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        cbn [fst snd]. apply TAIL. left. reflexivity.
      + rewrite (proj2 (Z.eqb_neq _ _) KNZ). apply implMDA_modify_bind.
        assert (KRET : forall s0, (KILLDA kd (h_p e0) (h_n e0) : MDA unit) (hclr (Z.to_N slotZ) d1) s0
                                  = mret (tt, hclr (Z.to_N slotZ) d1) s0).
        { intros s0. unfold z_killD. destruct (h_p e0) as [[bs'|bs'|z ds|z st1]|] eqn:EPe; try reflexivity; exfalso.
          - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
          - apply NK4. apply (proj2 KI). exists z, st1. reflexivity. }
        unfold hclr in KRET |- *.
        apply (implMDA_run RNG _ (fun dd => (tt, dd))); [intros s0; apply KRET|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbn [fst snd]. apply TAIL. right. reflexivity.
    -  
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
       
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_DEF in EK; lia)). apply implMDA_modify_bind.
      destruct (proj1 KD EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
       
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
        apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact X| | lia].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW; lia. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia.
        rewrite (nshz_win4128 sp SP16 ltac:(lia)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| lia| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. lia.
        - apply (stk_shadow_bandA (ac_sp F) x); [lia| lia| exact Hx]. }
      assert (DB : forall bq, In bq ((pb, A, tsz) :: LA') ->
                   disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | | exact DB]; apply DW; lia. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(lia)). vmcbn. rewrite HL16. lia. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N slotZ) p0 d1 s m' cK ((pb, A, tsz) :: LA') LBL).
      { eapply (minvK_closeHA F RNG d d1 s m m' _ c cK _ LBL errv (Z.to_N slotZ) p0 MO0 AOK MU WM WA MI' STF SO' SZ0' SCRK V'
                  RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| assumption]. }
       
      pose proof (AM_KILL_DEF F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtA in KSt.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact AOK| exact FP| exact MKc| exact DINV1| | | reflexivity| reflexivity| | reflexivity| exact FRM0].
        - unfold ARM_STACK_A, KILL_STACK_A. rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. clear - SP16. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by lia. reflexivity. }
      cbv beta. intros [[] dk] s2 RNG2 ms2 [FPLE PO]. unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite unsigned_lit in STK2 by lia.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
      rewrite (ret_pc_even (AddrA.f_dsl_hput + 0xc4)) by lia.
      fold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
       
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                         & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2).
      fold (LBa F LA2 LBL2) in HP2.
      destruct (stk_split psegs m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; lia|].
        cbn [cells_size csize Nat.add]. destruct (stk_split psegs m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(lia))
          as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X]. exact X. }
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; unfold hclr; destruct d1; reflexivity).
      assert (DKA : d_arena dk = d_arena d1 /\ d_t dk = d_t d1 /\ d_prog dk = d_prog d1 /\ d_cfg dk = d_cfg d1
                    /\ d_sched32 dk = d_sched32 d1 /\ d_alloc_n dk = d_alloc_n d1).
      { rewrite EDK. unfold hclr. destruct d1; cbn; repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (PLPK : 0 < zlength (d_prog dk)) by (rewrite DKP, KP; exact PLP).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG2 dk s2 m2 cK AOK MC2 PLPK)
        as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).
      

      destruct (LR_ZSTRM m d (pws c) _ LBL (Z.to_N slotZ) _ LR ltac:(lia) EP eq_refl) as (pvz & Avz & tvz & Hvz & Vz1 & Vz2).
      rewrite <- EP0 in Vz1, Vz2.
      assert (INvz : In (pvz, Avz, tvz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hvz).
      assert (HDR : forall bq a, In bq ((pb, A, tsz) :: LA') -> 16 <= ab3_size bq -> ab3_addr bq <= a < ab3_addr bq + 16 ->
                    m2 (Mem.wa a) = m (Mem.wa a)).
      { intros bq a Hbq Hsz Ra.
        assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        transitivity (m' (Mem.wa a)).
        - apply PA2; [exists bq; split; [exact Hbq| lia]|]. intros Rv.
          destruct (ablk3_eq_dec bq (pvz, Avz, tvz)) as [->|NEb]; [unfold ab3_addr in Ra; cbn in Ra; lia|].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
          assert (NEab : to_ablock bq <> to_ablock (pvz, Avz, tvz)).
          { intros Eq. apply NEb. destruct bq as [[pq Aq] nq]. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                        (In_LBa_l _ _ _ _ INq) (In_LBa_l _ _ _ _ INvz) NEab) as DJ.
          destruct bq as [[pq Aq] nq]. unfold ab3_addr, ab3_size in *. cbn in DJ, Ra, Hsz. lia.
        - apply MU. rewrite Mem.wa_unsigned by (pose proof (blkA_range AI _ _ _ F _ LBL m bq HP INq) as (R1 & R2 & R3);
                                                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk,
                                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1; lia).
          eapply disjoint_outside; [eapply (blk_hput_disjA F RNG s _ LBL m bq slotZ sp HP AOK INq SLR); lia|]. lia. }
      assert (ELAK : LA2 = (pb, A, tsz) :: LA').
      { symmetry. apply (arena_chain_uniqHA m2 (mv_arena cK) (d_arena dk)); [| exact CH2].
        rewrite DKA, KA. subst cK. vmcbn. apply (arena_chain_hdr_keepHA m m2); [exact HDR| exact CH]. }
      subst LA2.
       
      assert (PBS2 : bytes_at psegs m2 (mv_arena c + 16) (to_bytes bs)).
      { assert (PBS1 : bytes_at psegs m' (mv_arena c + 16) (to_bytes bs)).
        { eapply bytes_at_transport; [exact PBS| exact MU|]. unfold to_bytes; rewrite length_map.
          eapply disjoint_from_subA; [apply (blk_hput_disjA F RNG s _ LBL m (pb, A, tsz) slotZ sp HP AOK INHD SLR); lia| | |];
            unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia. }
        destruct PBS1 as (Q0 & Q1' & QB). split; [exact Q0|]. split; [exact Q1'|]. intros i Hi. rewrite <- (QB i Hi). unfold mrd.
        unfold to_bytes in Hi; rewrite length_map in Hi.
        assert (EQa : m2 (Mem.wa (mv_arena c + 16 + Z.of_nat i)) = m' (Mem.wa (mv_arena c + 16 + Z.of_nat i))).
        { apply PA2.
          - exists (pb, A, tsz). split; [left; reflexivity| unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia].
          - pose proof (HV (Z.to_N slotZ) (ZO_def z ds) ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as NIN. rewrite <- EP0 in NIN.
            intros Rv. destruct (ablk3_eq_dec (pvz, Avz, tvz) (pb, A, tsz)) as [Ehd|NEb].
            + injection Ehd as E1' E2' E3'. subst pvz Avz tvz. apply NIN. lia.
            + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
              assert (NEab : to_ablock (pvz, Avz, tvz) <> to_ablock (pb, A, tsz)).
              { intros Eq. apply NEb. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                            (In_LBa_l _ _ _ _ INvz) (In_LBa_l _ _ _ _ INHD) NEab) as DJ.
              cbn in DJ. unfold zlength in *. lia. }
        rewrite EQa. reflexivity. }
       
      apply implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind (mv_arena c + 16)
                  (zlength bs) (ac_lo F) m2 FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| lia
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        -  
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FSTK'|].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.AFpZoneA.stack_zapart; [exact AOK| lia].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FV|].
          exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2)).
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FVS|].
          exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2))). }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
       
      set (c3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, mv_arena c + 16, zlength bs))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list_length; [exact HL16| lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) (mv_arena c + 16)).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (D3 : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n).
      { intros X n H1 H2. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
      assert (FRM3 : rw_cells psegs m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | lia].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X].
        eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| |]; apply D3; lia. }
      assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) 131072).
      { pose proof (stk_shadow_rangeA (ac_sp F) ltac:(lia) ltac:(lia)) as (SR1 & SR2).
        unfold stk_shz0, shz0, u8ro in SZ02 |- *. eapply bytes_at_transport; [exact SZ02| exact MU3|]. rewrite repeat_length.
        apply D3; [unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV; lia| left; lia]. }
      assert (SCR3 : scratch_okA m3 d3 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR2| subst d3; dvcbnH; reflexivity| exact MU3| exact WM3| | | | |].
        1-4: apply D3; lia.
        intros bq Hbq. assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL2))
          by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ LBL2 m2 bq HP2 INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold A_V_SIZE in VB; lia| left; lia]. }
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_hA; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst d3 c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; lia).
        apply hs_rel_putA; [assumption| rewrite HLK; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (PAYHD : exists p A' t, In (p, A', t) (pay_arenaA ((pb, A, tsz) :: LA')) /\ mv_arena c + 16 = A' + 16
                                     /\ 16 + zlength bs <= t).
      { exists pb, A, tsz. split; [exact (head_in_pay_arenaA (pb, A, tsz) LA' LEN5)|]. split; [lia| exact TSZ]. }
      assert (FRESH' : forall a, mv_arena c + 16 <= a < mv_arena c + 16 + zlength bs ->
                       ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a) by (rewrite EA; exact FRESH).
      assert (LRF3 : librep m2 d3 (pws c3) ((pb, A, tsz) :: LA') LBL2).
      { rewrite PWS3. subst d3.
        refine (LR_FILE m2 dk (pws cK) _ LBL2 (Z.to_N slotZ) kind o bs (mv_arena c + 16) LR2 ltac:(lia)
                 ltac:(rewrite DKH; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia) KO ltac:(lia) PBS2 PAYHD _
                 m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym (eq_trans DKT KT))) eq_refl FRESH').
        intros j Hj NEj Hn E. rewrite DKH, nthN_set_nthN_otherA in Hn by exact NEj.
        apply (HW j Hj); [rewrite <- KH; exact Hn|]. rewrite <- PWSK, nthN_set_nthN_otherA by exact NEj. exact E. }
      assert (MC3 : MemInvAo librep hp AI glob_shzA F RNG2 d3 s2 m3 c3 ((pb, A, tsz) :: LA') LBL2 errv2).
      { eapply (minv_file_closeHA F RNG2 dk d3 s2 m2 m3 _ cK c3 ((pb, A, tsz) :: LA') LBL2 errv2 MO2 AOK MU3 WM3 WA3 MI3 STF3 SO3
                  SZ03 SCR3 V3 REL3 WF3 LRF3); subst d3 c3; vmcbn; dvcbnH; reflexivity. }
      unfold hputC_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exists LBL2, errv2; exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. exact PR2.
        - eapply presF_armA; [exact HP2| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity| split; [exact DINV3| split; [intros a Ra IB Wa; apply WM3; apply (WMk a Ra IB); apply WM; exact Wa| rewrite PWS3, <- PWSK, set_nthN_twiceA; reflexivity]]].
    -  
      intros EK. exfalso. apply (KSEL tt). rewrite EK. first [reflexivity | unfold K_INF; reflexivity].
  Qed.

  Lemma hput_siteC : hput_siteC_stmt.
  Proof.
    unfold hput_siteC_stmt.
    intros F RNG d s m c LA LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MO DINV PLP FRM FSZ SPT SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0.
    destruct (Z.eq_dec (h_kind (nthN (Z.to_N (fst (u8DA d) mod 16)) (d_h d) h_empty)) 4) as [SEL|SEL].
    - exact (hput_siteC_inf F RNG d s m c LA LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MO DINV PLP FRM FSZ SPT SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 SEL).
    - exact (hput_siteC_rest F RNG d s m c LA LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MO DINV PLP FRM FSZ SPT SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 SEL).
  Qed.
End HsiteA.

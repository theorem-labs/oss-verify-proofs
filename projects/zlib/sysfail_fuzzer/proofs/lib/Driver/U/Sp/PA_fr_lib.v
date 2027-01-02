(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate PA_fr_lib to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/EquivShared.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
Lemma SU_V_OFF_val : SU_V_OFF = 432. Proof. reflexivity. Qed.    

Definition wbelow (W : list (Z * Z)) (lo hi : Z) : Prop := Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W.

Lemma wbelow_disjoint : forall W lo hi A n, wbelow W lo hi -> (A + n <= lo \/ hi <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wbelow_outside : forall W lo hi x, wbelow W lo hi -> (x < lo \/ hi <= x) -> outside W x.
Proof.
  intros W lo hi x HW Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wbelow_app : forall W1 W2 lo hi, wbelow W1 lo hi -> wbelow W2 lo hi -> wbelow (W1 ++ W2) lo hi.
Proof. intros. apply Forall_app. split; assumption. Qed.

Lemma wbelow_weaken : forall W lo hi lo' hi', wbelow W lo hi -> lo' <= lo -> hi <= hi' -> wbelow W lo' hi'.
Proof. intros W lo hi lo' hi' HW H1 H2. eapply Forall_impl; [| exact HW]. intros [l h] [F1 F2]; cbn in *; lia. Qed.

 
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.

 
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

 
Lemma VAT_lengths : forall m vA c, VAT psegsUS m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

 
Section MDHelpers.
  #[local] Abbreviation DS0 := (dstate bptr DslZlibS.zt DslZlibS.zobj).
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
    evt psegsUS (fun ms' => implM psegsUS c st Q ms') ms -> implM psegsUS c st Q ms.
  Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  Lemma implMD_modify_bind : forall {B} (f : DS0 -> DS0) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS0) st Q ms,
    implM psegsUS (k tt (f d)) st Q ms -> implM psegsUS (bindD (DslPrimD.modify f) k d) st Q ms.
  Proof.
    intros B f k d st Q ms H0. unfold DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.

  Lemma implMD_put_bind : forall {B} (d' d : DS0) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) st Q ms,
    implM psegsUS (k tt d') st Q ms -> implM psegsUS (bindD (putD d') k d) st Q ms.
  Proof.
    intros B d' d k st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d') /\ s' = st /\ ms' = ms).
    - unfold putD. apply implM_ret. apply evt_done. auto.
    - intros [] d0 s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.

  Lemma implMD_pure_bind : forall {A B} (f : DS0 -> A * DS0) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS0) st Q ms,
    implM psegsUS (k (fst (f d)) (snd (f d))) st Q ms -> implM psegsUS (bindD (pureD f) k d) st Q ms.
  Proof.
    intros A B f k d st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = f d /\ s' = st /\ ms' = ms).
    - apply implMD_pure. destruct (f d). apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (f d) as [a0 d0]. inversion E; subst. exact H0.
  Qed.

  Lemma implMD_getD : forall {A} (f : DS0 -> MD PState bptr DslZlibS.zt DslZlibS.zobj A) (d : DS0) st Q ms,
    implM psegsUS (f d d) st Q ms -> implM psegsUS (bindD getD f d) st Q ms.
  Proof.
    intros A f d st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (d, d) /\ s' = st /\ ms' = ms).
    - apply implMD_get. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
End MDHelpers.

 
Lemma cells_size_CB1 : forall n l, cells_size [CB n l] = n.
Proof. intros n l. cbn [cells_size csize]. apply Nat.add_0_r. Qed.
Lemma Z_of_nat_8192 : Z.of_nat 8192 = 8192. Proof. vm_compute. reflexivity. Qed.
Lemma Z_of_nat_16384 : Z.of_nat 16384 = 16384. Proof. vm_compute. reflexivity. Qed.
Lemma Z_of_nat_32768 : Z.of_nat 32768 = 32768. Proof. vm_compute. reflexivity. Qed.

 
Section ScratchFrame.
  Context {rc : runConstT}.
  Lemma In_lib_arena : forall b LA, In b (lib_arena LA) -> In b LA.
  Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

   

   
  Lemma scratch_ok_frame : forall st L m m' W (d d' : DS) LA,
    scratch_ok m d LA -> d_t d' = d_t d -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => ATOP <= fst iv \/ (fst iv = AddrUS.d___stdout_FILE /\ snd iv = AddrUS.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrUS.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024)) W ->
    scratch_ok m' d' LA.
   
  Proof.
    intros st L m m' W d d' LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3) ET HP SUB MU WM FW.
    unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    pose proof ATOP_lo as AL.
    assert (DJ : forall A n, (A + n <= ATOP /\ (A + n <= AddrUS.img_lo \/ AddrUS.img_hi <= A)) \/ (A + n <= AddrUS.img_hi /\ (A + n <= AddrUS.d___stdout_FILE \/ AddrUS.d___stdout_FILE + 232 <= A) /\ (A + n <= (addr! (AddrUS.d_stdout__buf + 0x8)) \/ (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= A)) ->
                 disjoint_from W A n).
    { intros A n HA. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    assert (BR : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrUS.img_lo \/ AddrUS.img_hi <= A)).
    { intros p A sz HIN. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ HIN)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia. }
    assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (BR _ _ _ I1) as B1. pose proof (BR _ _ _ I2) as B2. pose proof (BR _ _ _ I3) as B3. clear BR.
    split. { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SC| exact MU| exact WM|].
             apply DJ. clear - AL. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. right. lia. }
    split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
             apply DJ. clear -B1. rewrite cells_size_CB1, Z_of_nat_8192. left. lia. }
    split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
             apply DJ. clear -B2. rewrite cells_size_CB1, Z_of_nat_16384. left. lia. }
    eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
    apply DJ. clear -B3. rewrite cells_size_CB1, Z_of_nat_32768. left. lia.
  Qed.    

  Lemma wbelow_scratchW : forall W lo hi, wbelow W lo hi -> ATOP <= lo ->
    Forall (fun iv : Z * Z => ATOP <= fst iv \/ (fst iv = AddrUS.d___stdout_FILE /\ snd iv = AddrUS.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrUS.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024)) W.
  Proof. intros W lo hi HW CE. eapply Forall_impl; [| exact HW]. intros [l h] [F1 F2]. left. cbn in *. lia. Qed.

End ScratchFrame.

Section FrLib.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation MINV := (MemInvSU librep hp).

   
  Lemma arena_head_range : forall st L m head ar LA,
    arena_chain psegsUS m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) -> 0 <= head < 2^64.
   
  Proof.
    intros st L m head [|[b t] ar] [|[[b' A] sz] LA] CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (_ & Esz & -> & A0 & TR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & _). cbn in R4.
    pose proof ATOP_hi. lia.
  Qed.    

  Lemma hs_rel_wf : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.

  Lemma vm_rel_wf : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
   
  Proof.
    intros PAY CFG d c R W PR CR PL CL AR SL.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    destruct W. pose proof (hs_rel_length _ _ _ E27) as HL.
     
     
    unfold zlength in *.
    split.
    all: unfold zu64, zu32, zi31.
    all: rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19,
      ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E28, ?E29.
    all: clear E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E28 E29.
    all: try assumption.
    all: try lia.
    all: try (destruct (d_terse d); cbn; lia).
    all: try (destruct (d_saw_liberr d); cbn; lia).
    all: try (destruct (d_failed d); cbn; lia).
    all: try (unfold NHANDLES; rewrite <- HL; exact vw_h_len); try (eapply hs_rel_wf; [exact E27| exact vw_h]); try exact SL.
  Qed.    

  Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
  Proof.
    intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
    destruct (Z.ltb_spec i 0); [lia|].
    destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
    - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
      apply unsigned_lit8. exact R.
    - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
  Qed.

  Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
  Proof. intros. unfold to_bytes. apply length_map. Qed.

   
  Lemma arena_chain_frame : forall st L m m' W lo hi head ar LA,
    arena_chain psegsUS m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W lo hi -> ATOP <= lo ->
    arena_chain psegsUS m' head ar LA.
   
  Proof.
    intros st L m m' W lo hi head ar LA CH HP SUB MU WM WB CE. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & _). cbn in R4.
      eapply wbelow_disjoint; [exact WB|]. cbn. lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegsUS m head (d_arena d) LA -> arena_blocks_of d LA.
   
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  Lemma aef_cells_frame : forall m m' W lo hi (d : DS),
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
   
  Proof.
    intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
       
      change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
      eapply wbelow_disjoint; [exact WB| cbn; lia].
  Qed.

  Lemma stdout_file_frame : forall m m' W lo hi so,
    stdout_file m so -> munch W m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> stdout_file m' so.
   
  Proof.
    intros m m' W lo hi so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM WB GT.
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma stdout_ptr_cells_frame : forall m m' W lo hi,
    stdout_ptr_cells m -> munch W m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> stdout_ptr_cells m'.
   
  Proof.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma prelro_cells0_frame : forall m m' W lo hi,
    prelro_cells0 m -> munch W m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> prelro_cells0 m'.
   
  Proof.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. eapply wbelow_outside; [exact WB| lia].
  Qed.

  

  Lemma sys_cells_frame : forall m m' W lo hi (z : SysState.sysS),
    TrampSysStmtSU.sys_cells m z -> munch W m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo ->
    TrampSysStmtSU.sys_cells m' z.
   
  Proof.
    intros m m' W lo hi z SC MU WM WB GT.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
    - eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. lia.
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). lia.
    - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. lia.
    - exact WF.
  Qed.

   
  Lemma sbufs_cellsSU_frame : forall m m' W lo hi,
    sbufs_cellsSU m -> munch W m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> sbufs_cellsSU m'.
   
  Proof.
    intros m m' W lo hi ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)) MU WM WB GT.
    unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
    split; [| split; [| split]].
    - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). lia.
    - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). lia.
    - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). lia.
    - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB|].
      replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). lia.
  Qed.

  Lemma bytes_at_block_frame : forall st L m m' W lo hi b A bs,
    bytes_at psegsUS m A bs -> RHEAP st L m -> blk_addr b <= A -> In b L -> A + zlength bs <= blk_addr b + blk_size b ->
    munch W m m' -> wbelow W lo hi -> ATOP <= lo ->
    bytes_at psegsUS m' A bs.
   
  Proof.
    intros st L m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & _).
    eapply bytes_at_transport; [exact BA| exact MU|]. eapply wbelow_disjoint; [exact WB|]. unfold zlength in END. lia.
  Qed.

  Lemma presSU_refl : forall F W m, presSU F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.

  Lemma presSU_trans : forall F W m1 m2 m3, presSU F W m1 m2 -> presSU F W m2 m3 -> presSU F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

   
  

   
   
  Lemma minvc_reframe_up : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                              (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc) LA LBL,
     
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    rauxv_ok m (ac_ab F) ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
     
    suactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
     
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d <= d_steps d' ->    
    MemInvSUc librep hp F d' st m' c'.
   
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    exists LA, LBL.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].    
    split. { unfold pws. rewrite EHV. apply (AMU_vm m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (AMU_frame m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split. { rewrite ET. eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]. }
    split; [eapply sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    destruct G23 as [G23 ASTRK].
    split. { rewrite EH. intros i g Hi Hg.    
             exact (GzBoundS_proof.gz_runU_mono (d_steps d) (d_steps d') g EST (G23 i g Hi Hg)). }
    destruct ASTRK as (saK & CK & AOKK). exists saK. split; [| exact AOKK].
    eapply rw_cells_transport; [exact CK| exact MU| exact WM| eapply wbelow_disjoint; [exact WB|]].
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). unfold SU_SC_ASTR. cbn. lia.
  Qed.

   
  Lemma minvc_reframe : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                              (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc) LA LBL,
     
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    rauxv_ok m (ac_ab F) ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
     
    suactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
     
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->    
    MemInvSUc librep hp F d' st m' c'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    exact (minvc_reframe_up AMU_frame AMU_vm F d d' st m m' W c c' LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
                            AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN (Z.eq_le_incl _ _ (eq_sym EST))).
  Qed.

  Lemma minv_reframe : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                              (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc) LA LBL,
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    rauxv_ok m (ac_ab F) ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
    suactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->    
    MINV F d' st m'.
   
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    exists c'. exact (minvc_reframe AMU_frame AMU_vm F d d' st m m' W c c' LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
                       AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST).
  Qed.

   
  Lemma minvc_step : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                            (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d <= d_steps d' ->    
    MemInvSUc librep hp F d' st m' c'.
   
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' AOK MC MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    eapply (minvc_reframe_up AMU_frame AMU_vm F d d' st m m' W c c' LA LBL);
      try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact CB| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                | exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact ST'| exact V'| exact REL'| exact WF'
                | exact EAR| exact EHV| exact EA| exact EH| exact ET| exact EB| exact EP| exact EC| exact ES| exact EN| exact G23| exact EST].
    - unfold zlength in *. lia.
    - eapply arena_chain_blocks_of. exact CH.
  Qed.
End FrLib.

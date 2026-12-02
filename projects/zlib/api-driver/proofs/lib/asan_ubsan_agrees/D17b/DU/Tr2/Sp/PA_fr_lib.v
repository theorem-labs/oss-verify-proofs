(*                             for        (          , claim                 ): D17b/DU/Tr2/Sp/PA_fr_lib.v =       's D17b/DP/Tr2/Sp/PA_fr_lib.v (md5             ) carried to the r2 UBSAN vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}, D17b/DU/Sp/USpPres and the UBSan image modules (AddrU, DUImg, DU RMalloc_ifaceP / RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_iface) by                                 Changed statements: P_V_OFF_val (504), P_LOCALS_OFF_val (1152); the stdout FILE / buffer through AddrU names. Proof-only change (    size gate):                's A4 transport computes the 4096-byte cell's size once by conversion (was cbn, 1.9 s); scratch_ok_frame's three scratch-block sizes by the new local lemmas cells_size_CB1 and Z_of_nat_8192 / _16384 / _32768 (vm_compute) instead of change (was 1.7 s, its Qed 1.9 s); vm_rel_wf's one sentence [split; unfold; rewrite; try lia] cut into five sentences with the rewritten field equations cleared before lia (was 1.4 .. 2.4 s). Same module base name and lemma names (   ). *)
(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/PA_fr_lib.v = the 11-15 D17b/DP/Sp/PA_fr_lib.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(*                    (G2 ORIG_S, the PA_ helper library, INLINED-FRAME EDITION, DRAFT r0, NOT COMPILED): made from the lead
   tree's DP/Sp text of the same name by                       and the rules file orig/drafts/rules/<stem>            (every
   rule's count checked). The helpers were frame-light on P: V's offset (496 -> 536) and V's end (1144 -> 1184) for the
   Orig/ PSpFrame; the closing lemmas take the Orig/ MemInvPc's PCONSTS_any as a premise (          's ainv_reframeL form),
   the callers transport the band with pconsts_transport (PA_minv). Proposed in                                          ;
              decides who keeps these texts. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of U_fr_lib.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144), blocks dropped: spriv_frame, spriv_presU, presU_winV_winF, presU_none_winF, presU_of_munch, presU_of_munch2, presU_of_rpres. *)
(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** footprints inside [lo, hi): every transport below keys on this *)
(** Orig/ (       ): the frame names' values, for lia after a proof-start unfold *)
Lemma P_V_OFF_val : P_V_OFF = 504. Proof. reflexivity. Qed.   (*            r2 UBSan V @504 (r2 plain: 520) *)
Lemma P_LOCALS_OFF_val : P_LOCALS_OFF = 1152. Proof. reflexivity. Qed.   (*            r2 UBSan locals @1152 (r2 plain: 1168) *)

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

(** ** Reduction whitelists for the D-state (DState's mkD setters/projections) and the cell record (VmCells) *)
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

(** [vm_rel] for an updated pair (d', c') from [REL : vm_rel .. d c]: field by field *)
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

(** ** V's shape facts out of [VAT] *)
Lemma VAT_lengths : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

(** ** Monadic composition helpers over [MD] at the musl instance *)
Section MDHelpers.
  #[local] Abbreviation DS0 := (dstate bptr DslZlib.zt DslZlib.zobj).
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
    evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
  Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  Lemma implMD_modify_bind : forall {B} (f : DS0 -> DS0) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS0) st Q ms,
    implM psegs (k tt (f d)) st Q ms -> implM psegs (bindD (DslPrimD.modify f) k d) st Q ms.
  Proof.
    intros B f k d st Q ms H0. unfold DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.

  Lemma implMD_put_bind : forall {B} (d' d : DS0) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) st Q ms,
    implM psegs (k tt d') st Q ms -> implM psegs (bindD (putD d') k d) st Q ms.
  Proof.
    intros B d' d k st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d') /\ s' = st /\ ms' = ms).
    - unfold putD. apply implM_ret. apply evt_done. auto.
    - intros [] d0 s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.

  Lemma implMD_pure_bind : forall {A B} (f : DS0 -> A * DS0) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS0) st Q ms,
    implM psegs (k (fst (f d)) (snd (f d))) st Q ms -> implM psegs (bindD (pureD f) k d) st Q ms.
  Proof.
    intros A B f k d st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = f d /\ s' = st /\ ms' = ms).
    - apply implMD_pure. destruct (f d). apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (f d) as [a0 d0]. inversion E; subst. exact H0.
  Qed.

  Lemma implMD_getD : forall {A} (f : DS0 -> MD PState bptr DslZlib.zt DslZlib.zobj A) (d : DS0) st Q ms,
    implM psegs (f d d) st Q ms -> implM psegs (bindD getD f d) st Q ms.
  Proof.
    intros A f d st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (d, d) /\ s' = st /\ ms' = ms).
    - apply implMD_get. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
End MDHelpers.

(**           (    size gate): the scratch blocks' cell sizes without converting a unary nat literal in the goal (the
    11-15 [change] cost 1.7 s for 32768 and its Qed 1.9 s): one generic size law and the three closed values by vm_compute *)
Lemma cells_size_CB1 : forall n l, cells_size [CB n l] = n.
Proof. intros n l. cbn [cells_size csize]. apply Nat.add_0_r. Qed.
Lemma Z_of_nat_8192 : Z.of_nat 8192 = 8192. Proof. vm_compute. reflexivity. Qed.
Lemma Z_of_nat_16384 : Z.of_nat 16384 = 16384. Proof. vm_compute. reflexivity. Qed.
Lemma Z_of_nat_32768 : Z.of_nat 32768 = 32768. Proof. vm_compute. reflexivity. Qed.

(** ** The scratch layer (gs's [scratch_ok]) across a spine footprint *)
Section ScratchFrame.
  Context {rc : runConstT}.
  Lemma In_lib_arena : forall b LA, In b (lib_arena LA) -> In b LA.
  Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

  (** the scratch layer's cells survive a footprint in the stack window (or the stdout FILE): statics + three arena payloads *)
  Lemma scratch_ok_frame : forall st L m m' W (d d' : DS) LA,
    scratch_ok m d LA -> d_t d' = d_t d -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => ATOP <= fst iv \/ (fst iv = AddrU.d___stdout_FILE /\ snd iv = AddrU.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrU.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)) W ->
    scratch_ok m' d' LA.
  Proof.
    intros st L m m' W d d' LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3) ET HP SUB MU WM FW.
    unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    pose proof ATOP_lo as AL.
    assert (DJ : forall A n, (A + n <= ATOP /\ (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A)) \/ (A + n <= AddrU.img_hi /\ (A + n <= AddrU.d___stdout_FILE \/ AddrU.d___stdout_FILE + 232 <= A) /\ (A + n <= (addr! (AddrU.d_stdout__buf + 0x8)) \/ (addr! (AddrU.d_stdout__buf + 0x8)) + 1024 <= A)) ->
                 disjoint_from W A n).
    { intros A n HA. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    assert (BR : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrU.img_lo \/ AddrU.img_hi <= A)).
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
    Forall (fun iv : Z * Z => ATOP <= fst iv \/ (fst iv = AddrU.d___stdout_FILE /\ snd iv = AddrU.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrU.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)) W.
  Proof. intros W lo hi HW CE. eapply Forall_impl; [| exact HW]. intros [l h] [F1 F2]. left. cbn in *. lia. Qed.

End ScratchFrame.

Section FrLib.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** the arena head is a heap address or NULL *)
  Lemma arena_head_range : forall st L m head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) -> 0 <= head < 2^64.
  Proof.
    intros st L m head [|[b t] ar] [|[[b' A] sz] LA] CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (_ & Esz & -> & A0 & TR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & _). cbn in R4.
    pose proof ATOP_hi. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** vm_rel + vm_wf give the cell record's well-formedness and the field values *)
  (* ------------------------------------------------------------------ *)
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
    (*           (    size gate): the 11-15 sentence [split; unfold; rewrite; try lia] (1.4 .. 2.4 s) cut into sentences,
       and the rewritten field equations cleared before the 32 lia calls *)
    (*        (    batch 2, proof text only): the DP edition's shape (        ): zlength unfolded once, an assumption pass
       before lia, one bool destruct per sentence (this block was 2.1 s at       's load) *)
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

  (* ------------------------------------------------------------------ *)
  (** ** the payload in the two vocabularies: [to_bytes prog] read by [zbyte_at] is [znth prog] *)
  (* ------------------------------------------------------------------ *)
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

  (* ------------------------------------------------------------------ *)
  (** ** transports of the invariant's conjuncts across a footprint above the heap / the image data *)
  (* ------------------------------------------------------------------ *)
  Lemma arena_chain_frame : forall st L m m' W lo hi head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> ATOP <= lo ->
    arena_chain psegs m' head ar LA.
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

  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  Lemma aef_cells_frame : forall m m' W lo hi (d : DS),
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrU.img_hi <= lo ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - exists rest. split; [exact LR|].
      (*           (   ): the 4096-byte cell's size by conversion once, not by cbn *)
      match type of A4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
      eapply rw_cells_transport; [exact A4| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| rewrite SZ4; lia]].
  Qed.

  Lemma stdout_file_frame : forall m m' W lo hi so,
    stdout_file m so -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrU.img_hi <= lo -> stdout_file m' so.
  Proof.
    intros m m' W lo hi so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM WB GT.
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma stdout_ptr_cells_frame : forall m m' W lo hi,
    stdout_ptr_cells m -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrU.img_hi <= lo -> stdout_ptr_cells m'.
  Proof.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma prelro_cells0_frame : forall m m' W lo hi,
    prelro_cells0 m -> munch W m m' -> wbelow W lo hi -> AddrU.img_hi <= lo -> prelro_cells0 m'.
  Proof.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. eapply wbelow_outside; [exact WB| lia].
  Qed.

  Lemma bytes_at_block_frame : forall st L m m' W lo hi b A bs,
    bytes_at psegs m A bs -> RHEAP st L m -> blk_addr b <= A -> In b L -> A + zlength bs <= blk_addr b + blk_size b ->
    munch W m m' -> wbelow W lo hi -> ATOP <= lo ->
    bytes_at psegs m' A bs.
  Proof.
    intros st L m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & _).
    eapply bytes_at_transport; [exact BA| exact MU|]. eapply wbelow_disjoint; [exact WB|]. unfold zlength in END. lia.
  Qed.

  (** [presP] for the spine's window from a footprint inside [lo, SPF + 1248) *)


  (** the same with intervals either in [lo, SPF + 1248) or inside                  's statics (library-writable image data) *)


  (** [presP] out of an [rpres] whose exclusion set lies in the frame window or the library-writable statics *)


  Lemma presP_refl : forall F W m, presP F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.

  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  (** the arms' / destructors' narrower windows imply the spine's *)



  (** the spine-private cells ride across a footprint that avoids them *)


  (** ... and across any [presP] with a window inside V u below sp (the arms', the destructors', the serializers' + S) *)


  (* ------------------------------------------------------------------ *)
  (** ** closing [MemInvP] after a fragment whose footprint lies in [lo, SPF + 1144) and that kept the arena, the library
      and the process globals (the spine's V / slot / scratch writes) *)
  (* ------------------------------------------------------------------ *)
  Lemma minvc_reframe : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                              (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    (* the opened invariant at m *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    (* the context *)
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    PCONSTS_any F m' ->   (* Orig/: the band, from the caller (PA_minv.pconsts_transport) *)
    (* the fragment *)
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
           AOK PEND CEND ABO BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_LOCALS_OFF in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].   (* Orig/ *)
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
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
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  Lemma minv_reframe : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                              (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    (* the opened invariant at m *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    (* the context *)
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    PCONSTS_any F m' ->   (* Orig/: the band, from the caller (PA_minv.pconsts_transport) *)
    (* the fragment *)
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F d' st m'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
           AOK PEND CEND ABO BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    exists c'. exact (minvc_reframe AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
                       AOK PEND CEND ABO BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN).
  Qed.

  (** the same from the packaged [MemInvPc] (the common case of the VM-frame arms: V's scalar cells and the stack below SPF+1144 touched) *)
  Lemma minvc_step : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                            (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MemInvPc librep hp F d st m c -> PCONSTS_any F m' ->   (* Orig/ *)
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' AOK MC BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    eapply (minvc_reframe AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv);
      try first [exact BAND'| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact ST'| exact V'| exact REL'| exact WF'
                | exact EAR| exact EHV| exact EA| exact EH| exact ET| exact EB| exact EP| exact EC| exact ES| exact EN].
    - unfold zlength in *. lia.
    - eapply arena_chain_blocks_of. exact CH.
  Qed.
End FrLib.

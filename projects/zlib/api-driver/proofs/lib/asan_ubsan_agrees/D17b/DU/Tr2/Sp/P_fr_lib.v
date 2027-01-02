(*                        for        (           ,    ,    ; piece                ): D17b/DU/Tr2/Sp/P_fr_lib.v = the UBSan (DU)
   twin of the ONE r2 plain copy,           's w2                           (md5         ), itself the 11-15                      
   over the r2 vocabulary. Same lemma names, same Section variables, same proofs except where the UBSan frame differs.
   Vocabulary: D17b/DU/Tr2/{PSpFrame 8dcce352, ArmStmtP 57331415, PSpInv f2b27880} (r2 UBSan frame 1312: scratch [SPF, +48),
   [SPF+64, +96), [SPF+144, +152); PCONSTS = band C @48 (16 B), band A @96 (48 B), band B @152 (112 B); line @264 (240); V @504;
   locals @1152 (56); saves @1208 (104); no op spill word), the D17b/DU image modules (AddrU, DUImg, RMallocRep, RMallocTree,
   RMalloc_iface, StdioFiles, RDriver_iface, RMalloc_ifaceP) and D17b/DU/Sp/USpPres in place of the DP ones.
   Every frame literal is a DU Tr2/PSpFrame name. Changed statements (all others are the DP r2 text word for word):
   - presP_of_munch: wbelow W (ac_lo F) (ac_sp F + P_TR_FRAME)            (DP r2: ac_sp F + 1328)
   - presP_of_munch2: snd iv <= ac_sp F + P_TR_FRAME                       (DP r2: 1328)
   - spriv_frame: disjoint_from W (ac_sp F) P_V_OFF -> disjoint_from W (ac_sp F + P_LOCALS_OFF) (P_TR_FRAME - P_LOCALS_OFF)
                                                                           (DP r2: 520; 1168, 160)
   - spriv_presP, spriv_presP_none: ac_sp F + P_TR_FRAME <= 2^64           (DP r2: 1328)
   - minv_reframe: wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF)             (DP r2: 1168); it proves the DU site
                                        (           , md5         ) by exact (Chk_DU_P_fr_lib.v).
   -                , stdout_file_frame, stdout_ptr_cells_frame, prelro_cells0_frame: AddrU.img_hi <= lo (DP: AddrP.img_hi).
   Proofs rewritten for the UBSan spriv / pscratch (7 / 5 pieces): spriv_band, spriv_frame, spriv_presP, spriv_presP_none,
   spriv_pscratch. hn_line_recast is kept (a pure cell lemma; the UBSan frame has no hn word).
   RULING     size gate (no sentence over 2 s), proof text only: vm_rel_wf's one sentence is cut into sentences and the
   rewritten field equations are cleared before lia;                's last [cbn; lia] names the 4096-byte size by change.
              C1 (DP pactx_ok gains a 7th conjunct; the DP copy is now         , its l.486 pattern only) does not apply here:
   the DU pactx_ok keeps 6 conjuncts (C1 is plain only). C2 (DU PTARGET_RUN_STACK) touches no name used here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** footprints inside [lo, hi): every transport below keys on this *)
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

(** a sub-range of a disjoint range is disjoint *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** some bytes sit at every writable stack range: a [stk]-like fact turned into a junk chunk *)
Lemma rw_cells_rejunk : forall m m' A n (bs : list byte),
  rw_cells psegs m A [CB n bs] -> (forall i, 0 <= i < Z.of_nat n -> exists b, m' (wa (A + i)) = Some b) ->
  (forall i, 0 <= i < Z.of_nat n -> wview psegs m' (wa (A + i)) <> None) ->
  exists bs', rw_cells psegs m' A [CB n bs'].
Proof.
  intros m m' A n bs [[Hwf (B0 & B1 & B2)] (W0 & W1 & W2)] SOME WV. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in B1, B2. rewrite app_nil_r in B1, B2. cbn [cells_size csize Nat.add] in W1, W2. rewrite Nat.add_0_r in W1, W2.
  assert (G : forall k, (k <= n)%nat -> exists bs', length bs' = k /\ forall i, (i < k)%nat -> mrd psegs m' (wa (A + Z.of_nat i)) = nth_error bs' i).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. intros i Hi; lia.
    - destruct (IH ltac:(lia)) as (bs' & Hlen & Hbs).
      destruct (SOME (Z.of_nat k) ltac:(lia)) as [b Hb].
      exists (bs' ++ [b]). split. { rewrite length_app; cbn; lia. }
      intros i Hi. destruct (Nat.eqb_spec i k).
      + subst i. rewrite nth_error_app2 by lia. rewrite Hlen, Nat.sub_diag. cbn. unfold mrd. rewrite Hb. reflexivity.
      + rewrite nth_error_app1 by lia. apply Hbs. lia. }
  destruct (G n ltac:(lia)) as (bs' & Hlen & Hbs). exists bs'.
  split; [split; [cbn; split; [exact Hlen| exact I]|]|].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. split; [exact B0|]. split; [rewrite Hlen; rewrite L in B1; exact B1|].
    intros i Hi. rewrite Hlen in Hi. apply Hbs. exact Hi.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WV. exact Hi.
Qed.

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

(** gs 1589b7746: the scratch layer's blocks are arena blocks (heap), its pointer cells statics: both outside a fragment's footprint *)
Lemma in_lib_arena : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

Lemma scratch_ok_frame {rc : runConstT} : forall st L m m' W lo hi (d d' : DS) LA,
  scratch_ok m d LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
  munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> ATOP <= lo -> d_t d' = d_t d ->
  scratch_ok m' d' LA.
Proof.
  intros st L m m' W lo hi d d' LA (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & PC & J1 & J2 & J3) HP SUB MU WM WB CE ET.
  pose proof ATOP_lo as AL.
  assert (R : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP).
  { intros p A sz Hin. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ Hin)) as (R1 & _ & _ & R4 & _). cbn in R1, R4. lia. }
  assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  pose proof (R _ _ _ I1) as R1. pose proof (R _ _ _ I2) as R2. pose proof (R _ _ _ I3) as R3.
  unfold scratch_ok. rewrite ET. split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
  exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
  unfold PDSL_STATICS in *.
  split; [eapply rw_cells_transport; [exact PC| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32; eapply wbelow_disjoint; [exact WB| lia]]|].
  split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 8192; eapply wbelow_disjoint; [exact WB| lia]]|].
  split; [eapply rw_cells_transport; [exact J2| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 16384; eapply wbelow_disjoint; [exact WB| lia]]|].
  eapply rw_cells_transport; [exact J3| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32768; eapply wbelow_disjoint; [exact WB| lia]].
Qed.


(** the scratch layer only reads [d_t] off the D-state *)
Lemma scratch_ok_dt : forall m (d d' : DS) LA, scratch_ok m d LA -> d_t d' = d_t d -> scratch_ok m d' LA.
Proof. intros m d d' LA SC ET. unfold scratch_ok in *. rewrite ET. exact SC. Qed.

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
    (*     size gate: the plain text's one sentence [split; unfold; rewrite; try lia] (2.4 s) cut into sentences, same tactics *)
    unfold zlength in *.
    split.
    all: unfold zu64, zu32, zi31.
    all: rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19,
      ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E28, ?E29.
    (* the rewritten field equations are dead weight for lia (E27 = hs_rel stays for hs_rel_wf) *)
    all: clear E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E28 E29.
    all: try assumption.
    all: try lia.
    all: try (destruct (d_terse d); cbn; lia); try (destruct (d_saw_liberr d); cbn; lia); try (destruct (d_failed d); cbn; lia).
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
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM| eapply wbelow_disjoint; [exact WB|]].
      (*     size gate: the plain text's [cbn; lia] here computes Z.of_nat 4096 in unary (2 s); name the size instead *)
      change (Z.of_nat (cells_size _)) with 4096. lia.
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

  (** [presP] for the spine's window from a footprint inside [lo, SPF + P_TR_FRAME) *)
  Lemma presP_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    wbelow W (ac_lo F) (ac_sp F + P_TR_FRAME) ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winF, P_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (** the same with intervals either in [lo, SPF + P_TR_FRAME) or inside                  's statics (library-writable image data) *)
  Lemma presP_of_munch2 : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_TR_FRAME) \/ (PLIB_W_LO <= fst iv /\ snd iv <= PLIB_W_HI)) W ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE LS MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. unfold P_TR_FRAME in FW.
    assert (OUT : forall x, (x < ac_lo F \/ ac_sp F + 1312 <= x) -> ~ (PLIB_W_LO <= x < PLIB_W_HI) -> outside W x).
    { intros x Hx Nx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, PLIB_W_LO, PLIB_W_HI, GLOBALS_TOP in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; clear -H1 H2 AL CE LS; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      apply OUT; clear -Hr R1 R4 R5 AL CE LS; lia.
    - apply OUT; clear -HC NU AL CE LS; lia.
  Qed.

  (** [presP] out of an [rpres] whose exclusion set lies in the frame window or the library-writable statics *)
  Lemma presP_of_rpres : forall F st L (X : Z -> Prop) m m',
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F) (ac_sp F) X m m' -> ATOP <= ac_sp F ->
    (forall a, X a -> winF F a \/ plib_w a) -> presP F (winF F) m m'.
  Proof.
    intros F st L X m m' HP PR CE HX a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right; exact HC| right; left].
      unfold plib_w, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. pose proof (HX a Xa) as WU. unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, ralloc_static, GLOBALS_TOP, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 WU AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        clear -Hr R1 R4 R5 WU AL CE. lia.
      + clear -HC NU WU AL CE. lia.
  Qed.

  Lemma presP_refl : forall F W m, presP F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.

  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  (** the band inside [spriv] is MemInvP's [PCONSTS_any] (UBSan spriv: the bands are its 4th piece) *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

  Lemma presP_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. intros X. apply H2. apply HW. exact X.
  Qed.

  (** the arms' / destructors' narrower windows imply the spine's *)
  Lemma presP_winVP_winF : forall F m m', presP F (winVP F) m m' -> presP F (winF F) m m'.
  Proof.
    intros F m m' H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. unfold winVP, winF, P_TR_FRAME, P_V_OFF in *. lia.
  Qed.
  Lemma presP_none_winF : forall F m m', presP F (fun _ => False) m m' -> presP F (winF F) m m'.
  Proof.
    intros F m m' H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC]. split; [exact H1| intros X; exact X].
  Qed.

  (** the spine-private cells ride across a footprint that avoids them (UBSan r2: scratch [0,48), [64,96), [144,152); bands
      C [48,64), A [96,144), B [152,264); line [264,504) all below V; locals [1152,1208), saves [1208,1312) above it) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) P_V_OFF -> disjoint_from W (ac_sp F + P_LOCALS_OFF) (P_TR_FRAME - P_LOCALS_OFF) ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5) MU WM D1 D2.
    unfold PCONSTS in S2. destruct S2 as (S2c & S2a & S2b). unfold P_V_OFF, P_TR_FRAME, P_LOCALS_OFF in D1, D2.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S1b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc3. eapply rw_cells_transport; [exact S1c| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - unfold PCONSTS. split; [| split].
      + eapply rw_cells_transport; [exact S2c| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BANDC_OFF; cbn; lia| unfold P_BANDC_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2a| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BAND_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2b| exact MU| exact WM|]. rewrite const_cellsB_size.
        eapply disjoint_from_sub; [exact D1| unfold P_BANDB_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S3b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_S_OFF; cbn; lia| unfold P_S_OFF; cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_LOCALS_OFF; cbn; lia| unfold P_LOCALS_OFF; cbn; lia].
    - eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; lia].
  Qed.

  (** hn + line[240] out of one 248-byte junk chunk (kept from the plain text: a pure cell lemma) *)
  Lemma hn_line_recast : forall m A hl, rw_cells psegs m A [CB 248 hl] ->
    exists (hn : Z) (line : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 hn); CB 240 line].
  Proof.
    intros m A hl R.
    assert (L : length hl = 248%nat) by (destruct R as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    exists (zjunk (firstn 8 hl)), (skipn 8 hl).
    eapply rw_cells_recast; [exact R| cbn; rewrite length_skipn, L; split; [exact I| split; [reflexivity| exact I]]| | reflexivity].
    cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    pose proof (junk8_C8 (firstn 8 hl) ltac:(rewrite length_firstn, L; reflexivity)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
    rewrite E1. apply firstn_skipn.
  Qed.

  (** ... and across any [presP] with a window inside [winArmP] u below sp (the arms', the destructors', the serializers' + S), given the
      junk bands afterwards ([pscratch], the arm's post) *)
  Lemma spriv_presP : forall F (Wn : Z -> Prop) s sv m m',
    spriv F s sv m -> presP F Wn m m' -> pscratch F m' ->
    (forall a, Wn a -> winArmP F a \/ a < ac_sp F) ->
    0 <= ac_sp F -> ac_sp F + P_TR_FRAME <= 2^64 ->
    spriv F s sv m'.
  Proof.
    intros F Wn s sv m m' ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5) PR
           ((scr' & P1) & (sc2' & P1b) & (sc3' & P1c) & (hl & P2b) & (loc' & P3)) HW SP0 SPB.
    unfold P_TR_FRAME in SPB.
    assert (T : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1312 ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold PCONSTS in S2. destruct S2 as (S2c & S2a & S2b).
    split; [exists scr'; exact P1|]. split; [exists sc2'; exact P1b|]. split; [exists sc3'; exact P1c|].
    split; [| split; [exists hl; exact P2b| split; [exists loc'; exact P3|]]].
    - unfold PCONSTS. split; [| split].
      + apply (T _ _ S2c); [unfold P_BANDC_OFF; lia| unfold P_BANDC_OFF; cbn; lia| unfold P_BANDC_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
      + apply (T _ _ S2a); [unfold P_BAND_OFF; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BAND_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
      + apply (T _ _ S2b); [unfold P_BANDB_OFF; lia| rewrite const_cellsB_size; unfold P_BANDB_OFF; cbn; lia|
                            rewrite const_cellsB_size; unfold P_BANDB_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
    - apply (T _ _ S5); [unfold P_SAVES_OFF; lia| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; intros a Ha Wa].
      destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
  Qed.

  (** ... and across a [presP] with the EMPTY window (the destructors: everything at/above sp is untouched) *)
  Lemma spriv_presP_none : forall F s sv m m',
    spriv F s sv m -> presP F (fun _ => False) m m' -> 0 <= ac_sp F -> ac_sp F + P_TR_FRAME <= 2^64 -> spriv F s sv m'.
  Proof.
    intros F s sv m m' ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5) PR SP0 SPB.
    unfold P_TR_FRAME in SPB.
    assert (T : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1312 -> rw_cells psegs m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold PCONSTS in *. destruct S2 as (S2c & S2a & S2b).
    split; [exists scr; apply (T _ _ S1); cbn; lia|].
    split; [exists sc2; apply (T _ _ S1b); cbn; lia|].
    split; [exists sc3; apply (T _ _ S1c); cbn; lia|].
    split; [split; [apply (T _ _ S2c); unfold P_BANDC_OFF; cbn; lia| split; [apply (T _ _ S2a); unfold P_BAND_OFF; cbn; lia|
                                      apply (T _ _ S2b); rewrite ?const_cellsB_size; unfold P_BANDB_OFF; cbn; lia]]|].
    split; [exists line; apply (T _ _ S3b); unfold P_S_OFF; cbn; lia|].
    split; [exists loc; apply (T _ _ S4); unfold P_LOCALS_OFF; cbn; lia| apply (T _ _ S5); unfold P_SAVES_OFF; cbn; lia].
  Qed.

  (** the spine's private cells give the arm its scratch bands (UBSan: the five junk pieces are spriv's own) *)
  Lemma spriv_pscratch : forall F s sv m, spriv F s sv m -> pscratch F m.
  Proof.
    intros F s sv m ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5). unfold pscratch.
    split; [exists scr; exact S1|]. split; [exists sc2; exact S1b|]. split; [exists sc3; exact S1c|].
    split; [exists line; exact S3b| exists loc; exact S4].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** closing [MemInvP] after a fragment whose footprint lies in [lo, SPF + P_LOCALS_OFF) and that kept the arena, the library
      and the process globals (the spine's V / scratch / S writes); the const band at [m'] is handed in ([PCONSTS_any]: its flag words may
      have changed) *)
  (* ------------------------------------------------------------------ *)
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
    PCONSTS_any F m' ->
    (* the context *)
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    (* the fragment *)
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F d' st m'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    exists c', LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (AMU_vm m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (AMU_frame m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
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
End FrLib.

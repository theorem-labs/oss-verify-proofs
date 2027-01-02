(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (zlib 1.4,           ; NEW): small facts deflateCopy's layer C needs at 1.4 and did not at 1.3.1. No walk.
   1.4 copies each buffer only as far as the source uses it, and writes dest's z_stream only at the end, so layer C
   - reads dest's `state` word out of 112 arbitrary bytes ([dst_stateC], for dest->state := NULL on a failure);
   - asks the checks' facts of runs that are neither 8-aligned nor whole buffers: a sub-range of a range with
     __asan_memcpy's window facts has them ([asan_win_subC], [win_shad_subC]);
   - takes a run inside a writable buffer as bytes ([subrun_ofC]) and carries it across the call by the invariant's
     keep ([run_keepC], A_dcMidC.srcC_keep's step for one cell list);
   - narrows the walk's apartness premises from a whole buffer to a run in it ([adc_ap_subC], [adcA_far_subC]). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.

(** zlib 1.4: the return addresses of deflateCopy's five zfree calls on its failure path (pending_buf, head, prev,
    window, the state), which the unwinder records under free's pc: [AFREE_PC; r] for r in this list *)
Definition dc_frasC : list Z :=
  [A_dcStmt.A_DC_RA_FB; A_dcStmt.A_DC_RA_FH; A_dcStmt.A_DC_RA_FP; A_dcStmt.A_DC_RA_FW; A_dcStmt.A_DC_RA_FS].

(* ===================================================================== *)
(** ** dest's `state` word *)

(** eight bytes as one word (DUA/Zi/A_i2wKitA.cb8_cellA, restated: that text's cone is inflate's) *)
Lemma cb8_cellC : forall (m : mem) A (bs : list byte), rw_cells psegs m A [CB 8 bs] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H. pose proof H as [[[W _] _] _].
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv.
  rewrite <- W at 1. apply ZiInitCellA.le_roundtrip.
Qed.

(** dest's 112 bytes hold some word at + 56 *)
Lemma dst_stateC : forall (m : mem) pd pdj, rw_cells psegs m pd [CB 112 pdj] -> AddrAU.img_hi <= pd ->
  exists dst0, rw_cells psegs m (pd + 56) [C8 (Z_to_bv 64 dst0)].
Proof.
  intros m pd pdj H IM. pose proof (proj2 H) as W. cbn [cells_size csize] in W.
  change (Z.of_nat (112 + 0)) with 112 in W.
  destruct (cb_of_wrA m pd 112 (pd + 56) 8 W ltac:(lia) ltac:(lia) (or_intror IM)) as (bs & B).
  exists (bytes_le_to_Z bs). exact (cb8_cellC m _ bs B).
Qed.

(* ===================================================================== *)
(** ** a run inside a buffer *)

(** D6A/DGzA_B.asan_win_subD, restated *)
Lemma asan_win_subC : forall (m : mem) P n P' n', asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) L1 L2 L3.
  clear - AR NB A1 A2 A3 A4 SW L1 L2 L3.
  split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia | exact SW].
Qed.

Lemma win_shad_subC : forall RNG P n P' n', win_shad_rng RNG P n -> P <= P' -> P' + n' <= P + n ->
  0 <= P -> win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H L1 L2 P0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H| |];
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - L1 L2 P0; Z.div_mod_to_equations; lia.
Qed.

(** a run of a writable buffer above the image, as bytes *)
Lemma subrun_ofC : forall (m : mem) A N a n, wr_at psegs m A N -> A <= a -> 0 <= n -> a + n <= A + N ->
  AddrAU.img_hi <= A -> exists bs, rw_cells psegs m a [CB (Z.to_nat n) bs].
Proof.
  intros m A N a n W L1 N0 L2 IM.
  eapply cb_of_wrA; [exact W | exact L1 | rewrite Z2Nat.id by lia; lia | right; exact IM].
Qed.

(* ===================================================================== *)
(** ** the walk's apartness premises, from a whole buffer to a run in it *)

Lemma adc_ap_subC : forall a0 N a n b k, A_dcStmt.adc_ap a0 N b k -> a0 <= a -> a + n <= a0 + N ->
  A_dcStmt.adc_ap a n b k.
Proof. unfold A_dcStmt.adc_ap. intros. lia. Qed.

Lemma adcA_far_subC : forall a0 N a n pd NS W P HH B c, A_dcStmt.adcA_far a0 N pd NS W P HH B c -> a0 <= a ->
  a + n <= a0 + N -> A_dcStmt.adcA_far a n pd NS W P HH B c.
Proof.
  intros a0 N a n pd NS W P HH B c (F1 & F2 & F3 & F4 & F5 & F6) L1 L2. unfold A_dcStmt.adcA_far.
  split; [exact (adc_ap_subC _ _ _ _ _ _ F1 L1 L2)|]. split; [exact (adc_ap_subC _ _ _ _ _ _ F2 L1 L2)|].
  split; [exact (adc_ap_subC _ _ _ _ _ _ F3 L1 L2)|]. split; [exact (adc_ap_subC _ _ _ _ _ _ F4 L1 L2)|].
  split; [exact (adc_ap_subC _ _ _ _ _ _ F5 L1 L2)|]. exact (adc_ap_subC _ _ _ _ _ _ F6 L1 L2).
Qed.

(** the walk's premises of one copied run [a, a + n) -> [b, b + n): the run lies in a source buffer [a0, a0 + N) and
    its target in one of the copy's buffers [b0, b0 + Nb), both heap ranges with the whole-buffer facts
    (A_dcMidC.blk_rangeC), below the stack *)
Lemma run_ofC : forall RNG sp lo a0 N b0 Nb a b n,
  rng RNG a0 N -> win_shad_rng RNG a0 N -> amem_rng a0 N -> AddrAU.img_hi <= a0 -> a0 + N <= lo ->
  rng RNG b0 Nb -> win_shad_rng RNG b0 Nb -> 0 <= b0 ->
  a0 <= a -> a + n <= a0 + N -> b0 <= b -> b + n <= b0 + Nb -> 0 <= n ->
  A_dcStmt.adcA_run RNG sp lo a b n.
Proof.
  intros RNG sp lo a0 N b0 Nb a b n RA WA MA IA TA RB WB B0 L1 L2 L3 L4 N0.
  unfold A_dcStmt.adcA_run, A_dcStmt.adc_off.
  split; [lia|]. split; [unfold amem_rng in *; lia|]. split; [left; lia|].
  split; [eapply rng_sub; [exact RA| lia| lia]|]. split; [eapply rng_sub; [exact RB| lia| lia]|].
  intros _. split; [eapply win_shad_subC; [exact WA| lia| lia| lia]| eapply win_shad_subC; [exact WB| lia| lia| lia]].
Qed.

Lemma runM_ofC : forall (m : mem) a0 N b0 Nb a b n,
  shz0 psegs m a0 N -> asan_win m a0 N -> shz0 psegs m b0 Nb -> asan_win m b0 Nb ->
  0 <= a0 -> 0 <= b0 -> a0 + N <= 2^60 -> b0 + Nb <= 2^60 ->
  a0 <= a -> a + n <= a0 + N -> b0 <= b -> b + n <= b0 + Nb ->
  A_dcStmt.adcA_runM m a b n.
Proof.
  intros m a0 N b0 Nb a b n ZA AA ZB AB A0 B0 AH BH L1 L2 L3 L4 N0.
  split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m a0 N a n A0 L1 N0 L2 AH ZA)|].
  split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m b0 Nb b n B0 L3 N0 L4 BH ZB)|].
  split; [eapply asan_win_subC; [exact AA| lia| lia| lia]| eapply asan_win_subC; [exact AB| lia| lia| lia]].
Qed.

(** one of the copy's buffers, whole *)
Lemma buf_ofC : forall sp lo X n, amem_rng X n -> AddrAU.img_hi <= X -> X + n <= lo -> A_dcStmt.adcA_buf sp lo X n.
Proof.
  intros sp lo X n M I T. unfold A_dcStmt.adcA_buf, A_dcStmt.adc_off.
  split; [lia|]. split; [exact M|]. split; [left; exact T| exact I].
Qed.

(** a range pair apart, read the other way round (the heap's block disjointness names the new block first) *)
Lemma ap_flipC : forall P k Q j, P + k <= Q \/ Q + j <= P -> A_dcStmt.adc_ap Q j P k.
Proof. unfold A_dcStmt.adc_ap. intros. lia. Qed.
Lemma ap_sameC : forall P k Q j, P + k <= Q \/ Q + j <= P -> A_dcStmt.adc_ap P k Q j.
Proof. unfold A_dcStmt.adc_ap. intros. lia. Qed.

(* ===================================================================== *)
(** ** one cell list of the source across the call *)

Section Keep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  (** cells in a block of the caller's list, apart from dest's 112 bytes and above the image, at a memory that keeps
      the caller's client addresses off dest *)
  Lemma run_keepC : forall LH0 (LBi : list ablk3) SPk pd (m mk : mem) A cs (k : ablk3),
    (forall a, 0 <= a < 2^64 -> aclient LH0 SPk a -> ~ A_copyCS.copyX pd a ->
       mk (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs mk (wa a) <> None)) ->
    (forall b, In b LBi -> In (to_ablock b) LH0) -> In k LBi ->
    rw_cells psegs m A cs -> ab3_addr k <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr k + ab3_size k ->
    (pd + 112 <= A \/ A + Z.of_nat (cells_size cs) <= pd) -> AddrAU.img_hi <= A ->
    rw_cells psegs mk A cs.
  Proof.
    intros LH0 LBi SPk pd m mk A cs k KEEP INL IK RW K1 K2 AP IH0.
    eapply (A_dcMidC.keep_rwC AI); [exact KEEP| exact RW|]. intros x Hx.
    split.
    - right; right; left. exists (to_ablock k). split; [exact (INL k IK)|].
      destruct k as [[pk Ak] nk]. unfold ab3_addr, ab3_size in K1, K2. cbn in K1, K2 |- *. lia.
    - unfold A_copyCS.copyX, LibRepA.fp_strmA, A_hookStmt.hook_XA. unfold PAEF_BLOCK. lia.
  Qed.

  (** the same for a byte run [a, a + n) inside a source buffer [a0, a0 + N) *)
  Lemma cbrun_keepC : forall LH0 (LBi : list ablk3) SPk pd (m mk : mem) a n bs (k : ablk3) a0 N,
    (forall x, 0 <= x < 2^64 -> aclient LH0 SPk x -> ~ A_copyCS.copyX pd x ->
       mk (wa x) = m (wa x) /\ (wview psegs m (wa x) <> None -> wview psegs mk (wa x) <> None)) ->
    (forall b, In b LBi -> In (to_ablock b) LH0) -> In k LBi ->
    rw_cells psegs m a [CB (Z.to_nat n) bs] -> 0 <= n ->
    ab3_addr k <= a0 -> a0 + N <= ab3_addr k + ab3_size k -> a0 <= a -> a + n <= a0 + N ->
    (pd + 112 <= a0 \/ a0 + N <= pd) -> AddrAU.img_hi <= a0 ->
    rw_cells psegs mk a [CB (Z.to_nat n) bs].
  Proof.
    intros LH0 LBi SPk pd m mk a n bs k a0 N KEEP INL IK RW N0 K1 K2 L1 L2 AP IH0.
    eapply (run_keepC LH0 LBi SPk pd m mk a _ k KEEP INL IK RW);
      cbn [cells_size csize]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia; lia.
  Qed.
End Keep.

(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files):        's recipe (                 with             , md5         ) run on the P fa file ZdInitLibP, its
   ranges located by content and its names converted by        's zdp_conv substitutions (                ).
          's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at a hook kind;          ): ZdInitLibU's hook-dependent helpers for the assembly, generic
   in the hook kind: the hook's write set X (fa: HookP.hook_X; zc: ZcHookU.zc_X; any set inside the image) and its
   header hdr (fa: HOOK_HDR; zc: 0), and the z_stream's za / zf / j0 / j1 (ZdInitRawHzP). pv_heap / pv_place,
   zs_msg0_msg, oval / obody and their transports, oval_cases, zs_fail_parts, with ZdInitLibU's bodies
   (                ); the hook-free helpers (isnone, oblkI, keep_lib, rpres_fresh, the ro_C8 lemmas, sub_C8 / sub_C4,
   apart_head, all_apart_blocks, dgo) are ZdInitLibU's own. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiCopyWalkPLem ZiEndWalkP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitModelP ZdInitRawP ZdInitRepP ZdFrameP ZdEndWalkP ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitLibP ZdInitRawHzP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Hz.
Context {rc : runConstT}.
Variables (za zf hdr : Z) (j0 j1 : list byte) (XW : Z -> Prop).
Hypothesis HDR0 : 0 <= hdr.
Hypothesis XIMG : forall a, XW a -> AddrP.img_lo <= a < AddrP.img_hi.

  Lemma pv_heap_hz : forall st LB (m : mem) A n,
    RHEAP st LB m -> (exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) -> 0 <= n ->
    (forall a, A <= a < A + n -> ~ XW a) /\ A + n <= ATOP /\ (A + n <= AddrP.img_lo \/ AddrP.img_hi <= A).
  Proof.
    intros st LB m A n HP (b & Hb & B1 & B2) N0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    split; [|split; lia].
    intros a Ha HX. apply XIMG in HX. lia.
  Qed.

  (** r9 (ZdStmtDP r9,             's ZC placement ruling): a range in a heap block OR in the caller's frame
      [SP, ab) with ATOP <= SP: apart from hook_X, below ATOP or at SP and above, and outside the image *)
  Lemma pv_place_hz : forall st LB (m : mem) A n SP ab,
    RHEAP st LB m -> ATOP <= SP -> SP <= ab -> 0 <= n ->
    ((exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) \/ (SP <= A /\ A + n <= ab)) ->
    (forall a, A <= a < A + n -> ~ XW a) /\ (A + n <= ATOP \/ SP <= A)
    /\ (A + n <= AddrP.img_lo \/ AddrP.img_hi <= A) /\ A + n <= ab.
  Proof.
    intros st LB m A n SP ab HP AS SB N0 [H|(F1 & F2)].
    - destruct (pv_heap_hz st LB m A n HP H N0) as (X & Y & Z). split; [exact X|]. split; [left; exact Y|].
      split; [exact Z| lia].
    - pose proof (@ATOP_lo rc) as AL. split; [|split; [right; exact F1| split; [right; lia| exact F2]]].
      intros a Ha HX. apply XIMG in HX. lia.
  Qed.

Lemma zs_msg0_msg_hz : forall (m : mem) pv, rw_cells psegs m pv (zs_msg0_hz za zf j0 j1) -> 0 <= pv ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H P0. apply ZdInitRepP.cell_rw8.
  - eapply ZdInitRepP.st_C8; [exact H | reflexivity | lia | reflexivity].
  - pose proof H as (_ & W). change (Z.of_nat (cells_size (zs_msg0_hz za zf j0 j1))) with 112 in W.
    eapply ZdFrameP.wr_at_sub; [exact W | lia | lia | lia].
Qed.

Definition oval_hz (o : option (bptr * Z * list byte)) : Z := match o with None => 0 | Some (_, A, _) => A + hdr end.

Definition obody_hz (m : mem) (o : option (bptr * Z * list byte)) (k : nat) : Prop :=
  match o with None => True | Some (_, A, b) => rw_cells psegs m (A + hdr) [CB k b] /\ length b = k end.
(** an outcome's bytes across a write set that misses them *)
Lemma obody_tr_hz : forall (m m' : mem) o k W, obody_hz m o k -> munch W m m' -> wmono psegs m m' ->
  (forall q A b, o = Some (q, A, b) -> disjoint_from W (A + hdr) (Z.of_nat k)) -> obody_hz m' o k.
Proof.
  intros m m' [[[q A] b]|] k W H MU WM D; cbn [obody_hz] in *; [|exact I].
  destruct H as [H L]. split; [|exact L].
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
  exact (D q A b eq_refl).
Qed.

  Lemma obody_rp_hz : forall st LB (m m' : mem) SP o k req, RHEAP st LB m -> rpres LB SP XW m m' -> obody_hz m o k ->
    (forall q A b, o = Some (q, A, b) -> In (q, A, req) LB /\ hdr + Z.of_nat k <= req) -> obody_hz m' o k.
  Proof.
    intros st LB m m' SP [[[q A] b]|] k req HP RP H HB; cbn [obody_hz] in *; [|exact I].
    destruct H as [H L]. split; [|exact L]. destruct (HB q A b eq_refl) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP IN) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *. idtac.
    eapply rpres_rw_cells; [exact RP| exact H| |].
    - right; right. exists (q, A, req). cbn [blk_addr blk_size fst snd cells_size csize]. rewrite Nat.add_0_r.
      split; [exact IN| lia].
    - cbn [cells_size csize]. rewrite Nat.add_0_r. intros a Ha HX. apply XIMG in HX. lia.
  Qed.

  Lemma obody_tr_pre_hz : forall st P b rest (m m' : mem) o k req W,
    RHEAP st (P ++ b :: rest) m -> obody_hz m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ hdr + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody_hz m' o k.
  Proof.
    intros st P b rest m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr_hz; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdInitLibP.nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. left. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; left; reflexivity) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D;
      (eapply MallocTree.Forall_disjoint_from; [exact FW|]); intros lo hi (H1 & H2); cbn [fst snd] in H1, H2;
      idtac; lia.
  Qed.

  (** an outcome's bytes across writes each inside some block of the list's other part *)
  Lemma obody_tr_split_hz : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody_hz m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ hdr + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody_hz m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr_hz; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi (b & Hb & H1 & H2). cbn [fst snd] in H1, H2.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdInitLibP.nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; idtac; lia.
  Qed.

  (** r9: the same when a write may also lie at or above ATOP (the z_stream in the caller's frame) *)
  Lemma obody_tr_split'_hz : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody_hz m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ hdr + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => (exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)
                              \/ ATOP <= fst iv) W ->
    obody_hz m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr_hz; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP ltac:(apply in_or_app; left; exact IN))
      as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi [(b & Hb & H1 & H2)|HA]; cbn [fst snd] in *; [|idtac; lia].
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdInitLibP.nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; idtac; lia.
  Qed.

  Lemma oval_cases_hz : forall st L (m : mem) o req, RHEAP st L m -> (forall q A b, o = Some (q, A, b) -> In (q, A, req) L) ->
    (isnone o = true /\ oval_hz o = 0) \/ (isnone o = false /\ hdr < oval_hz o /\ oval_hz o - hdr + req <= ATOP).
  Proof.
    intros st L m [[[q A] b]|] req HP HI; [right| left; split; reflexivity].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HI q A b eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd isnone oval_hz] in *. split; [reflexivity| lia].
  Qed.

Lemma zs_fail_parts_hz : forall (m : mem) pv S, rw_cells psegs m pv (zs_fail_hz za zf j0 j1 S) ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)]
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkP.zs4_cells S za zf 0).
Proof.
  intros m pv S H. unfold zs_fail_hz in H. rewrite !ZiCopyWalkPLem.rw_cells_cons2 in H.
  cbn [csize] in H. change (Z.of_nat 48) with 48 in H. change (Z.of_nat 8) with 8 in H.
  destruct H as (_ & H48 & H56 & H64 & H72 & H80 & _).
  replace (pv + 48 + 8 + 8) with (pv + 64) in H64 by lia. replace (pv + 48 + 8 + 8 + 8) with (pv + 72) in H72 by lia.
  replace (pv + 48 + 8 + 8 + 8 + 8) with (pv + 80) in H80 by lia.
  replace (pv + 48 + 8) with (pv + 56) in H56 by lia.
  split; [exact H48|]. unfold ZiEndWalkP.zs4_cells. rewrite !ZiCopyWalkPLem.rw_cells_cons2.
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
  replace (pv + 72 + 8) with (pv + 80) by lia.
  split; [exact H56|]. split; [exact H64|]. split; [exact H72| exact H80].
Qed.

End Hz.

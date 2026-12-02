(*                       r2 PLAIN ARM 8, THE RELATION PINNED AT THE LISTS OF BEFORE THE ARM's GRANTS,                 11-15 text
   D17b/DP/Sp/P_dhdrO_pin.v (      ) to the FREE librep (R7) over sites/LibRepPin_r2:
     11-15  rpin LA0 HA0 pre := fun m d ps LA LBL => LA = pre ++ LA0 /\ librepPx .. m d ps LA0 LBL HA0
     r2     rpinE librep LA0 b pre := fun m d ps LA LBL => LA = pre ++ LA0 /\ LibRepPin_r2.librepPin librep LA0 b m d ps LA LBL
   (the free librep holds at the pre-grant D-state b; [pre] named as 11-15 names it; [librepPin] is what the GENERIC sites run
   at, by the     's word        (2)). Every transport lemma of 11-15's Section Edit is representation-independent and is
   carried word for word with r2's stack bound SPF + P_SAVES_OFF (1224; 11-15: 1240); [we_rpin] becomes [we_pin] (from
   librep's frame law at LA0 and LibRepPin_r2.pin_vm). SECTION HYPOTHESIS: LR_FRAME (arm_machP.lr_frame shape,    ; 11-15
   P_dhdrO_pin.v l.126-133 srep_def_frame .. trep_fp, LibRepP.lrx_frame's four). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_minv PA_zsite.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 LibRepPin_r2 zinl_mallocO_r2 zinl_grantO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** lists (11-15 l.60-95, word for word)                              *)
(* ===================================================================== *)
Lemma tail_in_suffixO : forall (X pre LA0 l4 : list block), pre ++ LA0 = X ++ l4 -> (length l4 <= length LA0)%nat ->
  forall x, In x l4 -> In x LA0.
Proof.
  induction X as [|a X IH]; intros pre LA0 l4 E HL x Hx.
  - cbn [app] in E.
    assert (EP : pre = []).
    { destruct pre as [|p pre]; [reflexivity|]. apply (f_equal (@length _)) in E. rewrite length_app in E. cbn [length] in E. lia. }
    rewrite EP in E. cbn [app] in E. rewrite E. exact Hx.
  - destruct pre as [|p pre].
    + cbn [app] in E. rewrite E. right. apply in_or_app. right. exact Hx.
    + cbn [app] in E. injection E as _ E. exact (IH pre LA0 l4 E HL x Hx).
Qed.

Lemma arena_chain_keep_hdrO : forall (m m' : mem) head ar LA,
  (forall b A next, In b LA -> blk_addr b = A -> 16 <= blk_size b ->
     rw_cells psegs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 (blk_size b))] ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 (blk_size b))]) ->
  arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t) A next); [left; reflexivity| reflexivity| cbn; lia| exact RC].
  - apply IH; [| exact CH']. intros b0 A0 n0 Hb. apply K. right. exact Hb.
Qed.

(* ===================================================================== *)
(** ** the footprint class: the arm's stack window, payloads of [pre] (11-15 l.99-118; r2 bound P_SAVES_OFF) *)
(* ===================================================================== *)
Definition wedit (F : actxP) (pre : list block) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_SAVES_OFF)
                            \/ (exists b, In b pre /\ blk_addr b + 16 <= fst iv /\ snd iv <= blk_addr b + blk_size b)) W.

Lemma wedit_disjoint : forall F pre W B k, wedit F pre W ->
  (B + k <= ac_lo F \/ ac_sp F + P_SAVES_OFF <= B) ->
  (forall b, In b pre -> B + k <= blk_addr b + 16 \/ blk_addr b + blk_size b <= B) -> disjoint_from W B k.
Proof.
  intros F pre W B k WE H1 H2. induction W as [|[l h] W IH]; cbn; [exact I|].
  apply Forall_cons_iff in WE. destruct WE as [F1 F2]. cbn [fst snd] in F1.
  split; [| apply IH; exact F2]. destruct F1 as [F1|(b & Hb & F1)]; [lia| specialize (H2 b Hb); lia].
Qed.
Lemma wedit_outside : forall F pre W x, wedit F pre W ->
  (x < ac_lo F \/ ac_sp F + P_SAVES_OFF <= x) ->
  (forall b, In b pre -> x < blk_addr b + 16 \/ blk_addr b + blk_size b <= x) -> outside W x.
Proof.
  intros F pre W x WE H1 H2. induction W as [|[l h] W IH]; cbn; [exact I|].
  apply Forall_cons_iff in WE. destruct WE as [F1 F2]. cbn [fst snd] in F1.
  split; [| apply IH; exact F2]. destruct F1 as [F1|(b & Hb & F1)]; [lia| specialize (H2 b Hb); lia].
Qed.

(** the pinned relation with the arm's grants [pre] named (11-15 rpin's shape) *)
Definition rpinE (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (LA0 : list block) (b : DS) (pre : list block)
    : mem -> DS -> list Z -> list block -> list block -> Prop :=
  fun m d ps LA LBL => LA = pre ++ LA0 /\ (4 <= length LA0)%nat /\ librepPin librep LA0 b m d ps LA LBL.
(* the length fact: dsl_begin's four scratch blocks are the OLDEST arena blocks, so they lie in LA0 (11-15 took it from
   librepPx; over the free librep it is carried here, established at [minvp_open] from scratch_ok) *)

(** a pinned relation over a KNOWN list names its own grants *)
Lemma pin_inv : forall librep LA0 b pre m d ps LBL, librepPin librep LA0 b m d ps (pre ++ LA0) LBL ->
  d_arena d = pin_names pre ++ d_arena b /\ d_h d = d_h b /\ d_t d = d_t b /\ d_blocks d = d_blocks b /\ librep m b ps LA0 LBL.
Proof.
  intros librep LA0 b pre m d ps LBL (pre' & E & EA & EH & ET & EB & LR). apply app_inv_tail in E. subst pre'.
  repeat (split; [assumption|]). exact LR.
Qed.

Section Pin.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.

  (** the pinned relation's coarse frame law at its own lists (11-15 rpin_frame l.142) *)
  Lemma rpinE_frame : forall LA0 b pre m m' d ps LA LBL, rpinE librep LA0 b pre m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> rpinE librep LA0 b pre m' d ps LA LBL.
  Proof using LR_FRAME.
    intros LA0 b pre m m' d ps LA LBL [E [L4 LP]] AG AB. split; [exact E|]. split; [exact L4|].
    exact (pin_frame librep LA0 b LR_FRAME m m' d ps LA LBL LP AG AB).
  Qed.
  Lemma rpinE_vm : forall LA0 b pre m d d' ps LA LBL, rpinE librep LA0 b pre m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> rpinE librep LA0 b pre m d' ps LA LBL.
  Proof using Type.
    intros LA0 b pre m d d' ps LA LBL [E [L4 LP]] Eh Et Eb Ea. split; [exact E|]. split; [exact L4|].
    exact (pin_vm librep LA0 b m d d' ps LA LBL LP Eh Et Eb Ea).
  Qed.
  Lemma rpinE_pin : forall LA0 b pre m d ps LA LBL, rpinE librep LA0 b pre m d ps LA LBL -> librepPin librep LA0 b m d ps LA LBL.
  Proof using Type. intros LA0 b pre m d ps LA LBL [_ [_ LP]]. exact LP. Qed.

  (** the relation packaged at librep, as the relation pinned at its own lists with no fresh block yet (11-15 minvp_open l.161) *)
  Lemma minvp_open : forall F (d : DS) st m c, MemInvPc librep hp F d st m c ->
    exists (LA0 : list block), MemInvPc (rpinE librep LA0 d []) hp F d st m c.
  Proof using Type.
    intros F d st m c (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & REST).
    exists LA. exists LA, LBL, errv.
    split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|]. split; [exact CH|]. split; [exact SCR|].
    split; [exact HP|]. split; [split; [reflexivity| split; [| apply pin_open; exact LR]]|]; [| exact REST].
    destruct SCR as (_ & _ & _ & _ & LAs & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ELAs & _).
    rewrite ELAs, length_app. cbn [length]. lia.
  Qed.

  (** a packaged pinned relation as the plain packaged librepPin (to call a generic site) *)
  Lemma minvp_pin : forall LA0 b pre F (d : DS) st m c, MemInvPc (rpinE librep LA0 b pre) hp F d st m c ->
    MemInvPc (librepPin librep LA0 b) hp F d st m c.
  Proof using Type.
    intros LA0 b pre F d st m c (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [_ [_ LP]] & REST).
    exists LA, LBL, errv. repeat (split; [assumption|]). exact REST.
  Qed.

  (** two different blocks of the heap's list lie apart (11-15 l.171) *)
  Lemma heap_apartO : forall st (L : list block) m b b', RHEAP st L m -> In b L -> In b' L -> b <> b' ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof using Type.
    intros st L m b b' HP Hb Hb' NE.
    apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb Hb').
    intros E. apply NE. exact (nodup_map_inj blk_id L b b' (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb Hb' E).
  Qed.
  (** a block of [pre] lies apart from every block of the lists the representation and the caller read (11-15 l.179) *)
  Lemma pre_apart_allO : forall st (LB pre LA0 LBL : list block) m b b', RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In b pre ->
    In b' (LB ++ LA0 ++ LBL) ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof using Type.
    intros st LB pre LA0 LBL m b b' HP Hb Hb'.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (INb : In b (LB ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
    apply in_app_or in Hb'. destruct Hb' as [Hb'|Hb'].
    - assert (INb' : In b' (LB ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; left; exact Hb').
      apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INb INb').
      intros E. symmetry in E.
      exact (nodup_map_split blk_id LB ((pre ++ LA0) ++ LBL) b' b ND Hb' ltac:(apply in_or_app; left; apply in_or_app; left; exact Hb) E).
    - assert (INb' : In b' (LB ++ (pre ++ LA0) ++ LBL)).
      { apply in_or_app; right. apply in_app_or in Hb'.
        destruct Hb' as [H|H]; [apply in_or_app; left; apply in_or_app; right; exact H| apply in_or_app; right; exact H]. }
      apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INb INb').
      assert (EL : LB ++ (pre ++ LA0) ++ LBL = (LB ++ pre) ++ (LA0 ++ LBL)) by (rewrite <- !app_assoc; reflexivity).
      rewrite EL in ND.
      exact (nodup_map_split blk_id (LB ++ pre) (LA0 ++ LBL) b b' ND ltac:(apply in_or_app; right; exact Hb) Hb').
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** transports across a footprint of the class [wedit] (11-15 Section Edit l.203-369) *)
  (* ------------------------------------------------------------------- *)
  Section Edit.
    Variables (F : actxP) (pre LA0 LBL : list block) (st : PState) (m m' : mem) (W : list (Z * Z)).
    Hypothesis AOK : pactx_ok F.
    Hypothesis HP : RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m.
    Hypothesis WE : wedit F pre W.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegs m m'.

    Lemma we_in_pre : forall b, In b pre -> In b (ac_lb F ++ (pre ++ LA0) ++ LBL).
    Proof using Type. intros b Hb. apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb. Qed.
    Lemma we_in_old : forall b, In b (ac_lb F ++ LA0 ++ LBL) -> In b (ac_lb F ++ (pre ++ LA0) ++ LBL).
    Proof using Type.
      intros b Hb. apply in_app_or in Hb. destruct Hb as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right.
      apply in_app_or in H. destruct H as [H|H]; [apply in_or_app; left; apply in_or_app; right; exact H| apply in_or_app; right; exact H].
    Qed.

    Lemma we_disjoint_img : forall A n, AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> 0 <= n -> disjoint_from W A n.
    Proof using AOK HP WE.
      intros A n H1 H2 H3. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
      eapply wedit_disjoint; [exact WE| left; lia|].
      intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (we_in_pre b Hb)) as (R1 & R2 & R3 & R4 & R5). lia.
    Qed.
    Lemma we_outside_img : forall x, AddrP.img_lo <= x < AddrP.img_hi -> outside W x.
    Proof using AOK HP WE.
      intros x H1. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
      eapply wedit_outside; [exact WE| left; lia|].
      intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (we_in_pre b Hb)) as (R1 & R2 & R3 & R4 & R5). lia.
    Qed.
    Lemma we_disjoint_blk : forall b' A n, In b' (ac_lb F ++ LA0 ++ LBL) -> blk_addr b' <= A -> A + n <= blk_addr b' + blk_size b' -> 0 <= n ->
      disjoint_from W A n.
    Proof using AOK HP WE.
      intros b' A n Hb' H1 H2 H3. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
      unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (we_in_old b' Hb')) as (R1 & R2 & R3 & R4 & R5).
      eapply wedit_disjoint; [exact WE| left; lia|].
      intros b Hb. pose proof (pre_apart_allO st (ac_lb F) pre LA0 LBL m b b' HP Hb Hb') as D. lia.
    Qed.
    Lemma we_outside_blk : forall b' x, In b' (ac_lb F ++ LA0 ++ LBL) -> blk_addr b' <= x < blk_addr b' + blk_size b' -> outside W x.
    Proof using AOK HP WE.
      intros b' x Hb' H1. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
      unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (we_in_old b' Hb')) as (R1 & R2 & R3 & R4 & R5).
      eapply wedit_outside; [exact WE| left; lia|].
      intros b Hb. pose proof (pre_apart_allO st (ac_lb F) pre LA0 LBL m b b' HP Hb Hb') as D. lia.
    Qed.
    Lemma we_disjoint_hdr : forall b', In b' (pre ++ LA0) -> 16 <= blk_size b' -> disjoint_from W (blk_addr b') 16.
    Proof using AOK HP WE.
      intros b' Hb' SZ. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
      unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
      assert (HbL : In b' (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb').
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
      eapply wedit_disjoint; [exact WE| left; lia|].
      intros b Hb.
      destruct (Z.eq_dec (blk_addr b') (blk_addr b)) as [E|NE]; [left; lia|].
      assert (NEB : b <> b') by (intros X; apply NE; rewrite X; reflexivity).
      pose proof (heap_apartO st _ m b b' HP (we_in_pre b Hb) HbL NEB) as D. lia.
    Qed.

    Lemma we_chain : forall head ar, arena_chain psegs m head ar (pre ++ LA0) -> arena_chain psegs m' head ar (pre ++ LA0).
    Proof using AOK HP WE MU WM.
      intros head ar CH. eapply arena_chain_keep_hdrO; [| exact CH].
      intros b A next Hb EA SZ RC. rewrite <- EA.
      eapply rw_cells_transport; [rewrite EA; exact RC| exact MU| exact WM|].
      cbn [cells_size csize Nat.add]. change (Z.of_nat 16) with 16. apply we_disjoint_hdr; assumption.
    Qed.

    Lemma we_scratch : forall (d d' : DS), (4 <= length LA0)%nat -> d_t d' = d_t d ->
      scratch_ok m d (pre ++ LA0) -> scratch_ok m' d' (pre ++ LA0).
    Proof using AOK HP WE MU WM.
      intros d d' L4 ET SCR.
      destruct SCR as (T1 & T2 & T3 & T4 & LAs & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
      assert (INS : forall x, In x [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In x (ac_lb F ++ LA0 ++ LBL)).
      { intros x Hx. apply in_or_app. right. apply in_or_app. left.
        exact (tail_in_suffixO LAs pre LA0 _ ELA ltac:(cbn [length]; lia) x Hx). }
      unfold scratch_ok. rewrite ET.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LAs, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split. { eapply rw_cells_transport; [exact SCC| exact MU| exact WM|]. unfold PDSL_STATICS. apply we_disjoint_img; cbn; lia. }
      split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
               apply (we_disjoint_blk (p1, A1, 8208)); [apply INS; cbn; tauto| cbn; lia| cbn; lia| lia]. }
      split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
               apply (we_disjoint_blk (p2, A2, 16400)); [apply INS; cbn; tauto| cbn; lia| cbn; lia| lia]. }
      eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
      apply (we_disjoint_blk (p3, A3, 32784)); [apply INS; cbn; tauto| cbn; lia| cbn; lia| lia].
    Qed.

    Lemma we_heap : RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m'.
    Proof using AOK HP WE MU WM.
      pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
      unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WE]. intros [l h] X. cbn [fst snd] in X. unfold rclient_write_ok. cbn [fst snd].
      destruct X as [X|(b & Hb & X)]; [left; lia|].
      right; right. exists b. split; [exact (we_in_pre b Hb)| lia].
    Qed.

    (** (11-15 we_rpin l.298) the pinned relation: librep's frame at LA0 (the blocks of [pre] are not read), then pin_vm *)
    Lemma we_pin : forall b (d d' : DS) ps, rpinE librep LA0 b pre m d ps (pre ++ LA0) LBL ->
      d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> arena_blocks_of d (pre ++ LA0) ->
      rpinE librep LA0 b pre m' d' ps (pre ++ LA0) LBL.
    Proof using AOK HP WE MU LR_FRAME.
      intros b d d' ps [_ [L4 LP]] EH ET EB EA AB. split; [reflexivity|]. split; [exact L4|].
      pose proof (pin_inv librep LA0 b pre m d ps LBL LP) as (EAR & EHb & ETb & EBb & LR).
      pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      exists pre. split; [reflexivity|]. rewrite EA, EH, ET, EB. repeat (split; [assumption|]).
      eapply LR_FRAME; [exact LR| | eapply arena_blocks_pin; eassumption].
      intros a Ha. apply MU.
      destruct Ha as [(x & Hx & Hr)|[(x & Hx & Hr)|Ha]].
      - assert (HxO : In x (ac_lb F ++ LA0 ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hx).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (we_in_old x HxO)) as (R1 & _ & _ & R4 & _).
        rewrite wa_unsigned by lia. eapply we_outside_blk; [exact HxO| exact Hr].
      - apply In_lib_arena in Hx.
        assert (HxO : In x (ac_lb F ++ LA0 ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hx).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (we_in_old x HxO)) as (R1 & _ & _ & R4 & _).
        rewrite wa_unsigned by lia. eapply we_outside_blk; [exact HxO| exact Hr].
      - unfold PLIB_W_LO, PLIB_W_HI in Ha. rewrite wa_unsigned by lia. apply we_outside_img. lia.
    Qed.

    Lemma we_aef : forall (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof using AOK HP WE MU WM.
      intros d (A1 & A2 & A3 & rest & LR & A4). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply we_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply we_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply we_disjoint_img; cbn; lia].
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        (*     speed: the extent cell's size first (an unrestricted cbn unfolds the schedule: 5.4 s) *)
        match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end.
        apply we_disjoint_img; cbn; lia.
    Qed.

    Lemma we_stdout : forall so, stdout_file m so -> stdout_file m' so.
    Proof using AOK HP WE MU WM.
      intros so SO. eapply RDriver_ctx.stdout_file_munch; [exact MU| exact WM| | exact SO].
      intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. apply we_outside_img. lia.
    Qed.

    Lemma we_bytes_buf : forall A bs, bytes_at psegs m A bs -> blk_addr (ac_buf F) <= A ->
      A + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> bytes_at psegs m' A bs.
    Proof using AOK HP WE MU.
      intros A bs BA H1 H2. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
      eapply bytes_at_transport; [exact BA| exact MU|].
      eapply (we_disjoint_blk (ac_buf F)); [apply in_or_app; left; exact INB| exact H1| exact H2| lia].
    Qed.

    Lemma we_errno : forall errv, rw_cells psegs m RERRNO [C4 errv] -> rw_cells psegs m' RERRNO [C4 errv].
    Proof using AOK HP WE MU WM.
      intros errv ERR. unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply we_disjoint_img; cbn; lia].
    Qed.

    Lemma we_stdout_ptr : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof using AOK HP WE MU WM.
      intros [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply we_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply we_disjoint_img; cbn; lia].
    Qed.

    Lemma we_prelro : prelro_cells0 m -> prelro_cells0 m'.
    Proof using AOK HP WE MU.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU.
      unfold wz. rewrite unsigned_lit by lia. apply we_outside_img; lia.
    Qed.

    Lemma we_auxv : rauxv_ok m (ac_ab F) -> rauxv_ok m' (ac_ab F).
    Proof using AOK HP WE MU WM.
      intros AUX. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
      assert (AA : ATOP <= ac_ab F) by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WE]. intros [l h] X. cbn [fst snd] in X |- *. unfold RAUXV_CELL. unfold P_SAVES_OFF in X.
      destruct X as [X|(b & Hb & X)]; [lia|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (we_in_pre b Hb)) as (R1 & R2 & R3 & R4 & R5). lia.
    Qed.
  End Edit.

  (** THE EDIT: the packaged pinned relation across a footprint of the class (11-15 minvp_edit l.372) *)
  Lemma minvp_edit : forall LA0 b pre F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MemInvPc (rpinE librep LA0 b pre) hp F d st m c -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> wedit F pre W ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc (rpinE librep LA0 b pre) hp F d' st m' c'.
  Proof using LR_FRAME.
    intros LA0 b pre F d d' st m m' W c c' AOK MI BAND' MU WM WE MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    destruct MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof LR as [ELA [HL4 LP]]. rewrite ELA in CH, SCR, HP, LR, LP.
    exists (pre ++ LA0), LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. exact (we_chain F pre LA0 LBL st m m' W AOK HP WE MU WM _ _ CH). }
    split. { exact (we_scratch F pre LA0 LBL st m m' W AOK HP WE MU WM d d' HL4 ET SCR). }
    split. { exact (we_heap F pre LA0 LBL st m m' W AOK HP WE MU WM). }
    split. { assert (PWS : pws c' = pws c) by (unfold pws; rewrite EHV; reflexivity). rewrite PWS.
             exact (we_pin F pre LA0 LBL st m m' W AOK HP WE MU b d d' (pws c) LR EH ET EB EA (arena_chain_blocks_of _ _ _ _ CH)). }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (we_aef F pre LA0 LBL st m m' W AOK HP WE MU WM d AEF).
             unfold aef_cells in AEF' |- *. rewrite EC, ES, EN. exact AEF'. }
    split. { exact (we_stdout F pre LA0 LBL st m m' W AOK HP WE MU WM _ SO). }
    split. { rewrite EP. apply (we_bytes_buf F pre LA0 LBL st m m' W AOK HP WE MU _ _ PAY);
               [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { rewrite EC. apply (we_bytes_buf F pre LA0 LBL st m m' W AOK HP WE MU _ _ CFG);
               [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { exact (we_errno F pre LA0 LBL st m m' W AOK HP WE MU WM _ ERR). }
    split. { exact (we_stdout_ptr F pre LA0 LBL st m m' W AOK HP WE MU WM UP). }
    split. { exact (we_prelro F pre LA0 LBL st m m' W AOK HP WE MU UR). }
    split; [exact MI'|]. split; [exact ST'|].
    exact (we_auxv F pre LA0 LBL st m m' W AOK HP WE MU WM AUX).
  Qed.

  (** THE CLOSE: a granted allocation's pending post, packaged at the next list (11-15 pend_close l.410) *)
  Lemma pend_close : forall LA0 b pre F (d : DS) st' m' c LBL errv' (p : bptr) (A t : Z),
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d -> stdout_file m' (ps_so st') ->
    bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d)) ->
    stdout_ptr_cells m' -> prelro_cells0 m' -> PCONSTS_any F m' ->
    VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c c A t) -> vm_rel hp (ac_pay F) (ac_cfg F) (zgrant d p t) (zgrow_c c A t) ->
    vm_wf (zgrant d p t) ->
    arena_chain psegs m' A (d_arena (zgrant d p t)) ((p, A, t) :: pre ++ LA0) ->
    scratch_ok m' (zgrant d p t) ((p, A, t) :: pre ++ LA0) ->
    RHEAP st' (ac_lb F ++ ((p, A, t) :: pre ++ LA0) ++ LBL) m' ->
    librepPin librep LA0 b m' d (pws c) (pre ++ LA0) LBL -> (4 <= length LA0)%nat ->
    MemInvPc (rpinE librep LA0 b ((p, A, t) :: pre)) hp F (zgrant d p t) st' m' (zgrow_c c A t).
  Proof using Type.
    intros LA0 b pre F d st' m' c LBL errv' p A t IB1 IB2 IB3 MI' ST' ERR' AUX' AEF' SO' PAY' CFG' UP' UR' BAND' V' REL' WF' CH' SCR' HP' LP L4.
    pose proof (zgrant_fields d p t) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
    assert (PWS : pws (zgrow_c c A t) = pws c) by (unfold pws, zgrow_c; vmcbn; reflexivity).
    assert (EAR : mv_arena (zgrow_c c A t) = A) by (unfold zgrow_c; vmcbn; reflexivity).
    exists ((p, A, t) :: pre ++ LA0), LBL, errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split; [rewrite EAR; exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
    split. { split; [reflexivity|]. split; [exact L4|]. rewrite PWS. eapply (pin_arena librep LA0 b m' (zgrant d p t) (pws c) (pre ++ LA0) LBL d p A t);
               [exact G_ar| exact G_h| exact G_t| exact G_bl| exact LP]. }
    split; [unfold aef_cells in *; rewrite G_cf, G_sc, G_an; exact AEF'|]. split; [exact SO'|].
    split; [rewrite G_pg; exact PAY'|]. split; [rewrite G_cf; exact CFG'|].
    split; [exact IB1|]. split; [rewrite G_cf; exact IB2|]. split; [rewrite G_pg; exact IB3|].
    split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|]. split; [exact MI'|]. split; [exact ST'| exact AUX'].
  Qed.
End Pin.

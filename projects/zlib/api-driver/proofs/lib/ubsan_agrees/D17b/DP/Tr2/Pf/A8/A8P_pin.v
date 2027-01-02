(*                       r2 PLAIN ARM 8, THE RELATION PINNED AT THE LISTS OF BEFORE THE ARM's GRANTS,                 11-15 text
   D17b/DP/Sp/P_dhdrO_pin.v (      ) to the FREE librep (R7) over sites/LibRepPin_r2:
     11-15  rpin LA0 HA0 pre := fun m d ps LA LBL => LA = pre ++ LA0 /\ librepPx .. m d ps LA0 LBL HA0
     r2     rpinE librep LA0 b pre := fun m d ps LA LBL => LA = pre ++ LA0 /\ LibRepPin_r2.librepPin librep LA0 b m d ps LA LBL
   (the free librep holds at the pre-grant D-state b; [pre] named as 11-15 names it; [librepPin] is what the GENERIC sites run
   at, by the     's word        (2)). Every transport lemma of 11-15's Section Edit is representation-independent and is
   carried word for word with r2's stack bound SPF + P_SAVES_OFF (1224; 11-15: 1240); [we_rpin] becomes [we_pin] (from
   librep's frame law at LA0 and LibRepPin_r2.pin_vm). SECTION HYPOTHESIS: LR_FRAME (arm_machP.lr_frame shape,    ; 11-15
   P_dhdrO_pin.v l.126-133 srep_def_frame .. trep_fp, LibRepP.lrx_frame's four). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_minv PA_zsite.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 LibRepPin_r2 zinl_mallocO_r2 zinl_grantO_r2.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_A8P_pin () := KReplay.lz_vm "##Y5I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00I47Corelib4Init5Peano2le00K!s@19Datatypes3nat02!sEA1C!sE;6length!vc^<!s,%Blocks5block!u<3Logic2eq!wsY!xg23d_tC;!smU4D17b2DP3Tr28ArmStmtP:scratch_ok!vA<3app!uH83and!wy4!s^,4bool00C!y+^8zt_in_okK!t3A1!t3_9zt_out_ok!sl_:zt_dic!smc9zt_w!ui$!y[:x!w8?list!sF/7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv!|z/!sg4N!|y/!sD38positive!sKI3K!u?A2!u_=prod!~r>!sF%1!u>>Z!tqI1!tqB1!~/W3Lib4Step8rw_cellsC:!~-]5DPImg5psegsC56Stdlib6ZArith6BinInt1Z3add!t3e<PDSL_STATICSI!upZ5Cells4cell00K!skf1C!{8@7Z_to_bv!t9g5!#5{13Nat;of_num_uint!yD26!yn%4uint!ya47Decimal!sD%:!sD@3!sD@;!sD@4!sD@!tdA8!sD@5!sD@6!sD@9C4!zi&5Lists4List2In!s=79in_or_app!#;>k5ac_lb!tp2!#6a%or!#?53!s@,1C=!tQa2Pf2A87A8P_pin?tail_in_suffixO!uu+9micromega;ZifyClasses;rew_iff_rev!~J<2le!sB<6of_nat!t5B5mkrel!#6|;3nat00!t234Znat5Nat2Z6inj_le!vc9eq01!tNB7!u]&!t1>9is_nonneg!#83?1I!t85:ZM!tC,!s~$!x5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#;_<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#I`<!ur%!#=H<6option02!v{<8B!uI&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4findC!|E78eq_ind_r!|c83and!up4!#D`+!#@4[5FrameB!#@5&_transportC?!#5\n3Pin4Edit?we_disjoint_imgC!#=J_:!u'%size!~9@!z~F3!v`a=!uK+from!v[~!v[+bl!#J_9or!#Sl4!s@$5Fals!#VN`!#Ri/8blk_addr!swpsize".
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
      ltac2:(KReplay.run1z (kr_t_A8P_pin ()) [] "#%jYp%1p%2p%3p%4p'2g0000g001<S10g002ES11g003FS12O3S13Q13g004IS14g004cS15Q!s%'g005BO1!s$%S16g005aS17g006AS18p,3LA0O2S19O2S1:g007OS1;Q!t2$7iS1<Q10Q11Q12f1O4Q!s6/2O4O3g0090S1=p,1mf3g00:DS1>Q!t%$pre!t/&3S1?!sR$:aS1@Q1;g00;<S1Ag00;\S1B!t#04O4S1CO1g00<aS1DO3Q!s[$Q!sV$=AS1EQ1CO1Q!sA3>GS1F!sA9?NS1G!sA,g00@TS1Hg00@nS1IQ18O1Q!s-+H!t[$0!s/Ag00ANS1JQ1J!s=$!s/>Ig00Alg00BOS1Kg00BmS1LQ!s%$g00CRS1M!wi%NO1S1O!ww'PQ1P!sg$!s/2!uN%!t|'?Q!w8$f;g00D7S1Qg00DWS1RQ1R!ty$JO2S1S!s-&Tg00E7S1UQ!s9$Q1U!sJ%f7f3O4g00EWS1VQ!tm'!tp%F5S1W!s:/!s%-OO1S1XO1S1YO1S1Z!u1%[O1S1\O1S1]!z?'!s?%^O4S1_Q1QQ1TQ!tT58f4O4Q!sL%`!sL<9f5O4Q!tu1Q1WQ1\!t;1aO4S1b!sm<:f6!sm9[!sm1c!v7$FZS1dQ1TO1S1eO3!s$%S1f!s,%gQ1@g00G:S1hg00H@S1ip,1mg00IHS1jg00Ie!t:$!vO$kO2S1lQ!ws$K4S!sN$L9S1ng00M>S1oQ1KQ1ZO1S1pQ1jf6!sa$!w,$qO2S1rO2O1S1s!uR$mQ1nQ1oQ!sQ%5Q!sI%t!sI%u!sI64!sI&v!sI%w!sI63!sI$O2O1Q1dQ1mO1O3S1xO3S1yO3S1zO3S1{O4!zL$hQ!uc%Q1r!sq%g00MdS1|g00NiS1}g00OHS1~g00OeS20g00PCS21g00Pag00Q?S22g00Q]S23!wC024f2O2!tR-25!tC4t!u6'|Q1}Q1~Q!t#$R;S26g00RYS27Q!tB$S7Q!t,1O1S28f1!t/19O4!t+/v!t+47Q!t{$SUQ26Q20!sz6:f0!sz1;O4S2<O2S2=O2O2S2>O2i202j3pB0120O2i212j2!s4$1O2i222j1!s4$2O2i232A4!s4$3O2i242A!s^%4O2i252A!s^%5O2i262A!s^%6O2i272p!s^%7O2i282p!s^%8O2i292p!s^%9O2i2:2p!s^%:O2S2?i2;3LA0!s8$;S2@O2S2A!y#$2Q1=p,2m'f4Q1?O3f0!#6e$Q!#7n16O4!#702Q1E!sI07O4S2B!sL5FQ!s<7G!s<-!tZ,!t%:8O4S2C!t%8C!t%8C!t%1!u[+8!u[2!t51:!u[7F!sI0!xi$D!tB8D!tB3!si:<O4S2E!si8E!si/!u'+<!u'2!su1>!u'7G!sI0?!sI,!t#%!sN:@!sN/!tM+@!tM2!sZ1B!sZ1H!#:i'2@!sh+D!sh+!sB'?!#=-IQ!#=%G!#<IP<Q!#85$Q2>O2!}g'!}a'!}['!}U'!}O'!}I'!}C'!}='!}7'!}1'!}'%!up+H!up+!u_~!u_;>!u_~2!uE~!uE:?!#>9&!#?W'!#?:'!#>T<;!#>T$cO4Q!#=~+!v3z!xd+L!xdD!v<uA!v<W=!v<~!v<,!uz~!uz1B!uz=!#D]55O4Q1aO4!sI<>!v<~!v<'!yJ+P!yJ;!vEuD!vEN<!vEE@!vE~!yS3!v'uE!v'4!#Kg5!#L5&!|W>!vEDA!vE~!y\+T!y\2!vNuG!vNE;!vNE?!vNEC!vNx!v4zH!u=<8f3!v'C<!vNE@!vNED!vNv!yn+X!yn+!vWrJ!uF<:!vWE>!vWEB!vWEFf6O4S2F!vZl!v@qK!|v>!v@D?!v@EC!v@EG!#OB$G!v@81!#Tl/l!sk$!#V|07!#WG$2HO2O1S2IQ1zO!u0$!s`/2HQ25O4Q!#SY$!w;S!zg+\!zgD!wDQM!v3<=!wDEA!wDEEf5O4S2J!wGAIf9O4S2K!wGZ9!wG&L!wG%M!wG9L!wGY!w,hN!~B>!w,DB!w,<2F!vvAJf:O4S2N!vvZ:!vv&O!vv%P!sI'sQ1y!sk$!w%3OQ!#^/5rQ29O4Q2<!w>%!w@K!{Y+`!{Y;!wIQP!vD<@!wIED!#fh+2Q!sL<H!#Zg$R!w[AL!#Xp$S!w[Z<!w[&T!w[%U!sI68!sI&V!sI%W!wu;T!wu62V!wuS!w[_!vj=A!w[<2J!s=9K!w=AMf=O4S2X!w=Z=!vr&Y!vr%Z!sI&2M!sR'uQ1x!sv&!vq3Y!w-7LQ!#f:2tQ2;O4!w=I!|++d!|+2!wFQS!vM<C!wF=G!{o&[!sc<K!#a~$\!wXAOf?O4S2]!wXZ?!wX&^!wX%_!sI6;!sI&`!sI%a!w{'I!wr=^!wr7`!wr32H!wrH!wXVT!vM&!#3m42R!wU9S!w+APf@O4S2b!w+Z@!va&c!va%d!va'!#3~&2W!s['w!#mY+!vz:c!vz7T!vz4V!vzF!{f+h!{f+!w'NV!vc4F!vz9N!{Q&e!v}<Nf>O4S2f!wKARfBO4S2g!wKZB!wK&h!wK%i!sI6>!sI&j!sI%k!we'!#=K-!weBh!we7j!we4O!we@!wKMW!{P'!#3N32\!wT9]!w'ASfCO4S2l!w'ZC!v`&m!v`%n!v`'!#3_&!#3E/!viBm!t-'|Q24f3!#v]-O!#3x5!w$2`!w$>!{_+l!{_8!w19Y!vi4K!w$9X!{V&o!w'<QfAO4S2p!wQAUfEO4S2q!wQZE!wQ&!#~w$2!#~w6A!sI&!#~w$2!#~w&!#=//!wkBr!wk05!wk@t!wk4Y!wk8!wQD!tn%TQ!#3Y42f!wZ9g!w1AVfFO4!w-ZF!vc&v!$%q$!vW%!#3d&!#3J/!viBv!vi06!vi@h!sR-8!$%f0!w$1j!w$6!{e+p!{e/!w19\!vi4S!w$9b!#Is@TfDO!#V@AXfH!wK\H!wK&w!{0%x!sI6D!sI&y!sI%z!w_'!#<|-!whBw!wh08!wh@y!wh04!wh=c!wh0!wN;]!vU&!#3\42p!wW9q!w4AYfI!w4\I!vi&{!vi%|!v`'!#3j&!#3P/!vrB{!vr09!vr@!#3s-8!#3s4!#3p-!sO,:!$1d0!w1'!{k+t!$$I-!w=3!#i732]!w49l!{eAWfG!{eC[fK!wW\L!wW&}!#42-!{k'!{Q0!wTB}!wT0<!wT@!{t/8!{t5!{q9:!{q3!{]-!uZAM!uZ&~!uZ/!z98!uZB~!uZ0=!uZ@!z\/8!z\5!zY9:!zY3!z-0x!z-+!ufAO!uf$!|p$30!sF6K!sF+!sC6G!sC32n!v6C1jfP!w%%31!v@0@!v@@!yH/8!yH5!yE9:!yE3!xr6jfQ!t]&2!t]0A!t]@!xK/8!xK5!xH9:!xH3!wu-|!wu6jfS!ti&3!ti0C!ti?!vt08!vt5!vq9:!vq3!vF3!v<08!v<5!v99:!v95!uf%p+01A!ui5!u_08!u_5!u\9:!u\5Tg00T3S34Q1Tf!{=%!#5c6^fNO!#ab%35!sL<bfR!sL+6!sL<ffVO4S37Q1aO4S38!sO<jfZO4S39Q1cO4S3:!#7-,S3;O3S3<g00TJS3=Q18g00ThS3>p,1FO1!#8~$!$Qu$p,3LBLO3S3?f1g00V7S3@Q34Q18f1Q!sX'O3!s9,?O3Q!s{$!sg/!sb%QS3A!sO'!$R|&!s6/BLO3g00Vkfo!$SI-!u[<_fOO!#f#AcfS!sICgfWO!#:nAkf[O4S3B!#:q2S3Cf?g00XIQ1:g00Y4S3DQ1VQ1NO1S3Eg00YPS3FQ19O1S3GO2S3Hg00Z0g00ZU!t2$4Q3FQ3Dg00[4Q16Q!s\$[VS3IQ1JQ3EO2Q19Q3GQ!s7&GO2O<S3Jg00\0S3KQ1:Q3HQ3Jp+01EO4Q!t0$\W!tB&L!t&%]<S3M!sc$S3N!tF$dg00]ZS3OO1Q1IQ3OO1g00^FQ1Jf1O2S3Pg00^dS3QQ1J!sB$_Bg00_fS3R!s8'`QS3Sg00a0S3TQ3Tg00aPS3Ug00b0S3VQ!sQ&Q3SQ!sG$Q!sB%TS3WQ1Jg00c?S3X!u_'g00cbS3Yg00d!uc$1MO2S3ZO4g00dlS3[O7S3\g00eLQ3TO1Q3\O8g00en!t8,UO2S3]g00fPf0f2!vU$AQ1DO2Q1;!$X_$gBf0!#K/$DO3dg00gn!tQ$Mf!~8$S3^i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!$Ja$?!sr$DQ3Ef0O2!s0&1O2pB1000pB112?f0Q3Gf2O2i2@7__arith!sq$@i2A4cstr!s4$Ai2B2L0!s2$BO4Q14Q17Q18Q3C!y,$O2ef1f0O8O3O5O3O5i2C2Hx!tU$Ci2D1!s1%DQ1TQ3<!|y$Tf!~>&!}s+!}i$O3!tm-Dg00hMQ11!$F8-p+01FO4S3_!s6$!#IQ$AQ1Bf0O!$LX4!s;7F!s;7G!s;-!$G3+!s-+!$Ft~!$Ft+g!#9~,2m'Q1lQ!$U51!s<$r!#^O2!s<$!#Ua0!s9$vQ2;O4S3`O2S3aO2O2S3bO!#l1A!s-&!$GcS!s-&;S3cO2S3d!#N=&i2E1z!sA$Eg00hkS3e!wz+Q3_!w{6!s<,S3f!x#/!s?/g!x'/!s?/hQ3dO2S3iO2S3jO2f~Q3eQ3fQ3jfz!s1$gQ3ifv!s1$hQ3dfrg00iFS3k!x^+3cfnQ3k!xc~!xc,!#M95y!$Ix&!wt}fj!uVC!uMux!#:w&!$FjNt!$5v;!v;uff!v3:!v&uw!v&=!uy4o!$2IDs!vD~!vD'fb!v<1!v3uv!v34!#E#5!$1RCn!vMEr!vM~f^!vE$!v<uu!uE<e!$+XDi!vVEm!vVEq!vVvfZ!vNC!vEQt!u4<d!vEEh!vEEl!vEEpf`O!#\fB!#=v&!#Vf3`!#Rf%l!#Vi$!$8A22m'Q3l!#>@$!#=j$!w?SfV!w7:!w-Qs!uu<c!w-Eg!w-<3B!vzAof_!vz]_!vz&m!#[&9[!sF&n!#[j$o!$3h6!wG$m!#Ba63n!#Ba$3`O2!w_OfR!wW1!wNQr!vI<b!wN<37!s=99!wBAnf^!wB]^!vz&p!wB:Z!sF&q!wB%r!sI6V!sI&s!sI%t!$/U8!wQ$p!wg8q!#GJ33s!$4LMfN!wo$!wfQq!vm<afQO!|6BefU!sICifYO!#4>Amf]!w~]]!w;&u!w~:Y!sF&v!sF:U!sF&w!sF73!#e#%!#dv=!wl$u!x=8v!x=5w!x=FfJ!x57!x+9p!vs<`fP!waCdfT!sIChfX!x+Clf\!x+]\!wD&x!wd:X!sF&y!sF:T!sF&z!x+81!x+I!#y2'|Q24fL!#fQ;!sS$y!xC5z!xC>fF!x;-!x29oQ3C!vN?3o!uo6W!uo&{!uo83!s<-30!uxEn!ux0K!uxA!#p00G!#g?8!sP$3!v76fBQ!#Sh%!u~3nQ3;!u~@!#6r&3t!v/6R!v/&|!y@:N!sF$!y#7S3}O4S3~!#744!v3/J!u^/S40O4S41!sY3s!v90F!sY12O4S43!sV0|!sV-:fB!sV14O4S45O2S46O2S47O2f>Q3eQ3~Q47g00i`S48!sr$1Wp,1m!vM+3}f:p,2MUp,2WMg00k1Q1j!%433!%49'!s+%W!s8-!s;+N!%-40!s$7S49Q1kO2S4:Q3Fg00lXQ3}!s@%;Q1dQ!#dj1maS4<!#bd%!#dc$Q!#d18Q3WQ1JQ!#d#$!u39!%8G%S4=O1S4>O1S4?!s7%@O2Q3Yg00n?S4A!sn,49O2!sy'kO2O3S4BO4Q3[O7Q3]Q3^!#cR$!#cF$!#c=$Q3DQ4@Q4:O2S4Cf!#bF$@Q4Ce!uT3Q!uOP!te%4B!uX-YO1S4DO2S4EO3Q3Y!us@!s%5!x:2WQ!%>2$!s$ES4FO2!u}F1jQ4:Q4DO2Q4FO2!v&+!sA,;!sA&!v:b!#id%MO2S4GQ3YQ4E!tmF3M!tj$!te/3M!tb$eO5g00nbp,1WQ1lQ4;O3eO:Q3eQ41Q46Q!|X63qQ40f6!|X0onS4HQ3:!~|$VQ!z6%If0!s9$!#8,$TQ35Q3:O3g011US4J!s<'6!s<$S4KQ!s:,8!s:&L!s:-:!s:&Mg011oS4NO2S4OO2S4PO2Q3@Q4KQ4P!s/$LQ4OQ3AQ4MQ4NQ3I!sf%O2!#<q'34!sy'!ug$2Q!#op1DO4S4Q!s6$LQ!#oY&!w~13P!wyJZ!wn$A!s2'!zx%q!|r%R!x+BpB012?S4!#I^$Df0Q1jf0!#7y$4TO2!#l~$S4Uf0f]O1!xN%!s+$A!s+$BQ3Dg012LS4VQ3:O1S4WQ3qO2eQ!uUj!}d&R!#3N&IO2S4X!}\%!uk3c!wH$!uhG!ue%!|K$T!sz$!un&c!#;w$!#ok$!uh<Q1j!zd$!s^%Q4Wg013]S4Y!uy$O2!}=d!}2&X!}2JI!}2,O7!|l&3Q45!|l8sQ42f2!|l,Q4H!{v$s!|g$>O1S4Zf0!s9$!|g/8O3Q!|b08O3S4[!|b1!s:$\!|b1!s_$!|Z$]O2S4^!|Z&[Q4^!|Q$\Q4]!|Q'8!|Q'!|O'8!|O+!ye/4SQ!zP$Y!wf;4VQ38O1S4_Q3s!zK~ZO2S4`!zK9a!zKZZ!zK+a!zK0Y!zK?s!s^'Q4_Q4Y!ut$!zFm`!zFJZ!zF2!z=7|Q44f1!z=26Q3|!z=$?O1S4af0!s9$!z=/6!z=36O3S4b!z=1!sK1:!s7&NO2O2S4cO2!z-$bQ4c!z-'6!z-%!z+'6!z+@U!z+?6O1S4dQ3|!z+~aO2S4e!z+9^!z+Za!z++^!z+0U!z+?|!s^'Q4d!z+$6!z+oe!z+Ja!z+1O4!s$I!#~t2EO4p+01CO6!$6X-EQ1?O3ei2F3INS!t4$Fi2G2J!%M{$Gi2H2J!#Mq$Hf1f0O2n20010!s#$12!s/&i2I1H!sK$Ii2J2J!$&a$J!sW+1!sW3!sR'K3SCC!s3$K!sS'1!sS<L3ELA!s3$L!sSC!#Or%!tN612D!sL11!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLCi2M3LAs!s3$M!sSEN2T!%U[$N!ykEO2T!z|%O!sREP2T!{D%P!sREQ2T!{?%Q!sR=i2R3SCR!sM$Ri2S2ET!s2$Si2T2L!u9%Ti2U2d'!s2$Ui2V1d!s1$Vo").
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

    Lemma we_allocinj : forall (d : DS), allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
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
    destruct MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof LR as [ELA [HL4 LP]]. rewrite ELA in CH, SCR, HP, LR, LP.
    exists (pre ++ LA0), LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. exact (we_chain F pre LA0 LBL st m m' W AOK HP WE MU WM _ _ CH). }
    split. { exact (we_scratch F pre LA0 LBL st m m' W AOK HP WE MU WM d d' HL4 ET SCR). }
    split. { exact (we_heap F pre LA0 LBL st m m' W AOK HP WE MU WM). }
    split. { assert (PWS : pws c' = pws c) by (unfold pws; rewrite EHV; reflexivity). rewrite PWS.
             exact (we_pin F pre LA0 LBL st m m' W AOK HP WE MU b d d' (pws c) LR EH ET EB EA (arena_chain_blocks_of _ _ _ _ CH)). }
    split. { assert (ALLOCINJ' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (we_allocinj F pre LA0 LBL st m m' W AOK HP WE MU WM d ALLOCINJ).
             unfold allocinj_cells in ALLOCINJ' |- *. rewrite EC, ES, EN. exact ALLOCINJ'. }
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
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d -> stdout_file m' (ps_so st') ->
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
    intros LA0 b pre F d st' m' c LBL errv' p A t IB1 IB2 IB3 MI' ST' ERR' AUX' ALLOCINJ' SO' PAY' CFG' UP' UR' BAND' V' REL' WF' CH' SCR' HP' LP L4.
    pose proof (zgrant_fields d p t) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
    assert (PWS : pws (zgrow_c c A t) = pws c) by (unfold pws, zgrow_c; vmcbn; reflexivity).
    assert (EAR : mv_arena (zgrow_c c A t) = A) by (unfold zgrow_c; vmcbn; reflexivity).
    exists ((p, A, t) :: pre ++ LA0), LBL, errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split; [rewrite EAR; exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
    split. { split; [reflexivity|]. split; [exact L4|]. rewrite PWS. eapply (pin_arena librep LA0 b m' (zgrant d p t) (pws c) (pre ++ LA0) LBL d p A t);
               [exact G_ar| exact G_h| exact G_t| exact G_bl| exact LP]. }
    split; [unfold allocinj_cells in *; rewrite G_cf, G_sc, G_an; exact ALLOCINJ'|]. split; [exact SO'|].
    split; [rewrite G_pg; exact PAY'|]. split; [rewrite G_cf; exact CFG'|].
    split; [exact IB1|]. split; [rewrite G_cf; exact IB2|]. split; [rewrite G_pg; exact IB3|].
    split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|]. split; [exact MI'|]. split; [exact ST'| exact AUX'].
  Qed.
End Pin.

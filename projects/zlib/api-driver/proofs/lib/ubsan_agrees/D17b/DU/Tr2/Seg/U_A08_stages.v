(*                       the STAGE STATEMENTS of r2 UBSan arm 8's grant .. note phase (    's word         a8K stated ONCE,
   here, the only copy). Each stage is a premise in the shape of U_A08_reset.a8_grant_stmt; a8_grant_stmt is assembled from
   them. Stages (symbol + offset; machine segments of SegUA08.U_A08_seg):
     G grant   target_run+0x16b8 -> +0x16d8   (du/zalloc_siteA_r2, the NULL exit; us4, us5)
     R readers +0x16d8 -> +0x1720            (dsl_flag x2, dsl_u32, dsl_u8 x2, the five struct stores; us6 .. us10)
     E extra   +0x1720 -> +0x177c            (du/dsl_take_spec_r2, the cap test, dsl_zalloc, memcpy; us11 .. us14)
     N name    +0x177c -> +0x1794            (dsl_flag, dsl_cstr; us15 .. us17)
     C comment +0x1794 -> +0x17b8            (dsl_flag, dsl_cstr; us18 .. us20)
     T tail    +0x17b8 -> the exit           (du/dsethdr_siteO_r2, du/note_siteG_r2; us21 .. us23, U_A08_core.u8_exit)
   a8K = 11-15 D17b/DP/Sp/P_dhdrO_site.v:374 (what every stage of the phase carries), carried to r2 over the FREE librep: the
   11-15 [MemInvPc (RPIN LA0 HA0 pre) hpP] is written out as du/dsethdr_siteO_r2's premise list (the relation PINNED at the
   pre-grant list LA0 and D-state b, the arm's grants [pre] in front: du/LibRepPin_r2's librepPin with [pre] named), the 11-15
   [WB_OF hnv = WB_OF hn] dropped (r2: the hn cell keeps the model's hn), [-2^31 <= rw < 2^31] as [rw = 0 \/ rw = 1].
   a8_tail_stmt = 11-15 D17b/DP/Sp/P_dhdrO_tail.v:207 dhdr_tail, carried: the struct as du/HdNew_r2.hdr_cellsO (dsethdr's form),
   the r2 UBSan registers (s0 = the struct, s4 = rewound, s7 = the stream; s3 / s6 / s11 re-set by us19), entry U8_SETH. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_core.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section U8Stages.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the arm's post after the accounting, from a stage's model result (as U_A08_reset's QACC) *)
  Definition a8_qacc (F : actxP) (d : DS) (m : mem) : Z * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
                       (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'.

  (** WHAT EVERY STAGE OF THE PHASE CARRIES (11-15 P_dhdrO_site.v:374 a8K): the relation pinned at [LA0] / [b] with the arm's
      grants [pre] (du/dsethdr_siteO_r2's premise list), the slot, the struct's block [hb] among the grants, the frame bands,
      the frame kept since the arm's entry *)
  Definition a8K (F : actxP) (d : DS) (m : mem) (slot : N) (hnv hn1 rw pv : Z) (z1 : zstrm) (ds1 : deflate_state)
      (LA0 : list block) (b : DS) (hb : block) (pre : list block) (dC : DS) (st : PState) (mC : mem) (cC : vmc) : Prop :=
    (exists (LBL : list block) (errv : word),
       VAT psegs mC (ac_sp F + P_V_OFF) cC /\ vm_rel hp (ac_pay F) (ac_cfg F) dC cC /\ vm_wf dC /\ PCONSTS_any F mC
       /\ arena_chain psegs mC (mv_arena cC) (d_arena dC) (pre ++ LA0) /\ scratch_ok mC dC (pre ++ LA0)
       /\ RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) mC
       /\ d_arena dC = pin_names pre ++ d_arena b /\ d_h dC = d_h b /\ d_t dC = d_t b /\ d_blocks dC = d_blocks b
       /\ librep mC b (pws cC) LA0 LBL
       /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT mC dC /\ stdout_file mC (ps_so st)
       /\ bytes_at psegs mC (ac_pay F) (to_bytes (d_prog dC)) /\ bytes_at psegs mC (ac_cfg F) (to_bytes (d_cfg dC))
       /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg dC) <= ac_pay F
       /\ ac_pay F + zlength (d_prog dC) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
       /\ rw_cells psegs mC RERRNO [C4 errv] /\ stdout_ptr_cells mC /\ prelro_cells0 mC /\ mem_inv psegs mC
       /\ stk psegs mC (ac_lo F) (ac_sp F) /\ rauxv_ok mC (ac_ab F))
    /\ dinv dC /\ ArmKitP.mf 6 d dC
    /\ (slot < 16)%N /\ nthN slot (d_h dC) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}
    /\ nthN slot (pws cC) 0 = pv /\ (Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15) /\ (rw = 0 \/ rw = 1)
    /\ In hb pre /\ blk_size hb = 96
    /\ a8_bands F mC hnv /\ presP F (winArmP F) m mC.

  (** 11-15 P_dhdrO_site.v:76 a8_struct (same name, carried): the gz_header struct in the block at [A] (the struct is A + 16):
      text / time / xflags / os; the middle (U_A08_seg.midT: the three buffer pointers and extra_len); hcrc; done *)
  Definition a8_struct (m : mem) (A tx tm xfl osv xl hc pe pn pc : Z) : Prop :=
    rw_cells psegs m (A + 16) [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]
    /\ rw_cells psegs m (A + 40) (midT pe xl pn pc)
    /\ rw_cells psegs m (A + 84) [C4 (Z_to_bv 64 hc)]
    /\ rw_cells psegs m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)].
  (** 11-15 P_dhdrO_c.v:129 xlenO (same name, carried) *)
  Definition xlenO (ex : option (list Z)) : Z := match ex with Some l => zlength l | None => 0 end.

  (** the machine state at a cut of the phase: s0 = the struct, s4 = rewound, s7 = the stream, s5 = 8, s6 / s8 / s9 / s11 the
      loop's; s3 free before +0x17a4 (the extra's copy pointer may sit there) *)
  Definition a8_ms (F : actxP) (hb : block) (rw pv : Z) (FR : bvmap 5 word) (fc : bv 32) (pc : Z) (mC : mem)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word) : machine_state :=
    MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (blk_addr hb + 16)) x9
            x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
            (Z_to_bv 64 rw) (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 PDSL_STATICS)
            (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
       FR (Z_to_bv 64 pc) fc None mC (seg_rom psegs).

  (** STAGE R (from the text flag's call, jal dsl_flag at +0x16d4, ra +0x16d8): the five operands and their stores
      (11-15 P_dhdrO_f.v:216 dhdr_fields, carried; the struct still all zero after the grant) *)
  Definition a8_fields_stmt : Prop :=
    forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    a8_struct mC (blk_addr hb) 0 0 0 0 0 0 0 0 0 -> frm0 fc ->
    implM psegs (a8_fieldsMO slot hnv ds1 z1 hn1 rw dC) st (a8_qacc F d m)
      (a8_ms F hb rw pv FR fc AddrU.f_dsl_flag mC (Z_to_bv 64 U8_RET_F1) x5 x6 x7 x9 (Z_to_bv 64 (ac_sp F + 504)) x11 x12 x13 x14
             x15 x16 x17 x18 x19 x26 x28 x29 x30 x31).

  (** STAGE E (from the extra's flag call, jal dsl_flag at +0x171c, ra +0x1720): take, the inlined dup (cap test, dsl_zalloc,
      memcpy), the two stores (11-15 P_dhdrO_e.v:254 dhdr_extra, carried) *)
  Definition a8_extra_stmt : Prop :=
    forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    implM psegs (a8_eMO slot hnv ds1 z1 hn1 rw text time os xf hcrc dC) st (a8_qacc F d m)
      (a8_ms F hb rw pv FR fc AddrU.f_dsl_flag mC (Z_to_bv 64 U8_RET_F3) x5 x6 x7 x9 (Z_to_bv 64 (ac_sp F + 504)) x11 x12 x13 x14
             x15 x16 x17 x18 x19 x26 x28 x29 x30 x31).

  (** STAGE N (+0x177c): the name's flag, dsl_cstr, the store (11-15 P_dhdrO_n.v:159 dhdr_name, carried; the UBSan dsl_flag is
      a call: no reservoir premise) *)
  Definition a8_name_stmt : Prop :=
    forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex : option (list Z))
      (hb eb : block) (pe : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> (ex <> None -> eb <> hb) -> frm0 fc ->
    implM psegs (a8_nMO slot hnv ds1 z1 hn1 rw text time os xf hcrc ex dC) st (a8_qacc F d m)
      (a8_ms F hb rw pv FR fc U8_NMF mC y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31).

  (** STAGE C (+0x1794): the comment's flag, s3 / s6 / s11 re-set, dsl_cstr, the store (11-15 P_dhdrO_c.v:273 dhdr_comm) *)
  Definition a8_comm_stmt : Prop :=
    forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm : option (list Z))
      (hb eb nb : block) (pe pn : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> hbufO mC pre nm nb pn ->
    (ex <> None -> eb <> hb) -> (nm <> None -> nb <> hb /\ (ex <> None -> nb <> eb)) ->
    (forall l, nm = Some l -> In 0 l) -> frm0 fc ->
    implM psegs (a8_cMO slot hnv ds1 z1 hn1 rw text time os xf hcrc ex nm dC) st (a8_qacc F d m)
      (a8_ms F hb rw pv FR fc U8_CMF mC y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31).

  (* ------------------------------------------------------------------- *)
  (** THE a8K TRANSPORTS (    's word         here, the only copy)        *)
  (* ------------------------------------------------------------------- *)
  (** a call's footprint: the stack below SPF and V *)
  Definition a8_callW (F : actxP) (W : list (Z * Z)) : Prop :=
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF + 648)) W.

  Lemma a8_callW_disjoint : forall F W A n, a8_callW F W -> ac_sp F <= A ->
    (A + n <= ac_sp F + P_V_OFF \/ ac_sp F + P_V_OFF + 648 <= A) -> disjoint_from W A n.
  Proof.
    intros F W A n H. induction H as [|[l h] W' H1 H2 IH]; intros HA HB; cbn; [exact I|].
    split; [cbn in H1; unfold P_V_OFF in *; lia| exact (IH HA HB)].
  Qed.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.

  (** TRANSPORT 1: a8K across a call that writes only the stack below SPF and V (dsl_flag, dsl_u8, dsl_u32, dsl_take), the
      D-state moved only in V's cursor / reservoir / rng (the table, the arena, the library untouched) *)
  Lemma a8K_callV : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC dC' : DS) st (mC mC' : mem) (cC cC' : vmc) W,
    pactx_ok F -> a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch W mC mC' -> wmono psegs mC mC' -> a8_callW F W -> mem_inv psegs mC' -> stk psegs mC' (ac_lo F) (ac_sp F) ->
    VAT psegs mC' (ac_sp F + P_V_OFF) cC' -> vm_rel hp (ac_pay F) (ac_cfg F) dC' cC' -> vm_wf dC' ->
    mv_arena cC' = mv_arena cC -> pws cC' = pws cC ->
    d_arena dC' = d_arena dC -> d_h dC' = d_h dC -> d_t dC' = d_t dC -> d_blocks dC' = d_blocks dC ->
    d_prog dC' = d_prog dC -> d_cfg dC' = d_cfg dC -> d_sched32 dC' = d_sched32 dC -> d_alloc_n dC' = d_alloc_n dC ->
    dinv dC' -> ArmKitP.mf 0 dC dC' ->
    a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC' st mC' cC'.
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dC' st mC mC' cC cC' W AOK K MU WM CW MI' ST' V' REL' WF'
           EAR EPW EA EH ET EB EP EC ES EN DI' MF0.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF)).
    { unfold wbelow. eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. lia. }
    assert (ABO : arena_blocks_of b LA0).
    { pose proof (arena_chain_blocks_of _ _ _ _ CH) as X. unfold arena_blocks_of in *. rewrite PA in X.
      rewrite !map_app in X. unfold pin_names in X. rewrite map_map in X. cbn in X. eapply app_inv_head. exact X. }
    split.
    { exists LBL, errv.
      split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
      split. { destruct BAND as (af & rp & B1 & B2 & B3). exists af, rp.
               split; [eapply rw_cells_transport; [exact B1| exact MU| exact WM| eapply a8_callW_disjoint; [exact CW| unfold P_BANDC_OFF; lia| left; unfold P_BANDC_OFF; cbn; lia]]|].
               split; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| eapply a8_callW_disjoint; [exact CW| unfold P_BAND_OFF; lia| left; unfold P_BAND_OFF; cbn; lia]]|].
               eapply rw_cells_transport; [exact B3| exact MU| exact WM| eapply a8_callW_disjoint; [exact CW| unfold P_BANDB_OFF; lia| left; unfold P_BANDB_OFF; cbn; lia]]. }
      split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply (scratch_ok_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
      split; [rewrite EA, PA; reflexivity|]. split; [rewrite EH, PH; reflexivity|]. split; [rewrite ET, PT; reflexivity|].
      split; [rewrite EB, PB; reflexivity|].
      split. { rewrite EPW. apply (LR_FRAME mC mC' b (pws cC) LA0 LBL LR); [| exact ABO].
               intros a Ha. apply MU.
               assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
               { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
                 - destruct Ha as (b0 & Hb & Hr).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
                 - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb.
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
               unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
      split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
      split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
      split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      rewrite EP, EC.
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
      split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
      split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
      split; [exact MI'|]. split; [exact ST'|].
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    split; [exact DI'|].
    split; [eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF| exact MF0| lia| lia]| lia]|].
    split; [exact SLT|]. split; [rewrite EH; exact NTH|]. split; [rewrite EPW; exact PWSL|]. split; [exact USED|]. split; [exact RWR|].
    split; [exact INhb|]. split; [exact HBS|].
    split.
    { destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SL)).
      Local Ltac trW X MU WM CW := eapply rw_cells_transport; [exact X| exact MU| exact WM| eapply a8_callW_disjoint; [exact CW| lia| unfold P_V_OFF; cbn; lia]].
      split; [exists scr; trW S0 MU WM CW|]. split; [exists sc2; trW S1 MU WM CW|]. split; [exists sc3; trW S2 MU WM CW|].
      split; [trW HNb MU WM CW|]. split; [exists h2; trW SH MU WM CW|]. exists loc. trW SL MU WM CW. }
    eapply presP_trans; [exact PRA|].
    eapply (presP_armA F st (pre ++ LA0) LBL mC mC' W []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
    eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. unfold P_V_OFF in H. lia.
  Qed.

  (** distinct blocks of the heap list are apart (RMalloc_ifaceP: ids distinct, ranges disjoint) *)
  Lemma blk_apart8 : forall st L m b0 b1, RHEAP st L m -> In b0 L -> In b1 L -> b0 <> b1 ->
    blk_addr b0 + blk_size b0 <= blk_addr b1 \/ blk_addr b1 + blk_size b1 <= blk_addr b0.
  Proof.
    intros st L m b0 b1 HP I0 I1 NE. apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st L m b0 b1 HP I0 I1).
    intros E. apply NE. eapply nodup_map_inj; [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact I0| exact I1| exact E].
  Qed.

  (** the arena chain's 16-byte headers survive a store that misses every header *)
  Lemma arena_chain_store8 : forall m m' lo hi head ar LA, arena_chain psegs m head ar LA -> munch [(lo, hi)] m m' -> wmono psegs m m' ->
    (forall b0, In b0 LA -> hi <= blk_addr b0 \/ blk_addr b0 + 16 <= lo) -> arena_chain psegs m' head ar LA.
  Proof.
    intros m m' lo hi head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A] sz] LA] CH MU WM HD;
      cbn in CH |- *; try contradiction; [exact CH|].
    destruct CH as (E1 & E2 & E3 & E4 & E5 & next & C & CH').
    refine (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 _))))). exists next. split.
    - eapply rw_cells_transport; [exact C| exact MU| exact WM|]. pose proof (HD (b', A, sz) (or_introl eq_refl)) as X. cbn in X |- *.
      split; [lia| exact I].
    - eapply IH; [exact CH'| exact MU| exact WM|]. intros b1 Hb. apply HD. right. exact Hb.
  Qed.

  Local Ltac keepA H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; split; [| exact I]].
  Local Ltac img_unf := unfold PGOT_STDOUT, PSTDOUT_CONST, PAEF_BLOCK, PAEF_EXT, RERRNO, PDSL_STATICS,
                          PRELRO_LO, PRELRO_HI, RAUXV_CELL, PLIB_W_LO, PLIB_W_HI in *.

  (** TRANSPORT 2: a8K across a store inside the struct's block [hb] (above its 16-byte header), as the arm's [sw/sd ..(s0)] *)
  Lemma a8K_storeH : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC mC' : mem) (cC : vmc) lo hi,
    pactx_ok F -> a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch [(lo, hi)] mC mC' -> wmono psegs mC mC' -> mem_inv psegs mC' ->
    blk_addr hb + 16 <= lo -> lo <= hi -> hi <= blk_addr hb + blk_size hb ->
    a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC' cC.
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC mC' cC lo hi AOK K MU WM MI' LO LH HI.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. pose proof P_V_OFF_val as EVO.
    set (L := ac_lb F ++ (pre ++ LA0) ++ LBL) in HP.
    assert (HbL : In hb L) by (unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
    assert (IMG : hi <= AddrU.img_lo \/ AddrU.img_hi <= lo) by lia.
    (* a block of L other than hb is apart from [lo, hi) *)
    assert (APART : forall b0, In b0 L -> b0 <> hb -> forall a, blk_addr b0 <= a < blk_addr b0 + blk_size b0 -> a < lo \/ hi <= a).
    { intros b0 Hb0 NE a Ha. destruct (blk_apart8 st L mC b0 hb HP Hb0 HbL NE); lia. }
    assert (NOTHB : forall b0, In b0 (LA0 ++ LBL) -> b0 <> hb).
    { intros b0 Hb0 E. subst b0. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. unfold L in ND.
      replace (ac_lb F ++ (pre ++ LA0) ++ LBL) with ((ac_lb F ++ pre) ++ (LA0 ++ LBL)) in ND by (rewrite <- !app_assoc; reflexivity).
      exact (nodup_map_split _ _ _ hb hb ND ltac:(apply in_or_app; right; exact INhb) Hb0 eq_refl). }
    assert (ABO : arena_blocks_of b LA0).
    { pose proof (arena_chain_blocks_of _ _ _ _ CH) as X. unfold arena_blocks_of in *. rewrite PA in X.
      rewrite !map_app in X. unfold pin_names in X. rewrite map_map in X. cbn in X. eapply app_inv_head. exact X. }
    Local Ltac stk_disj := cbn; split; [| exact I]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF, VSIZE in *; lia.
    split.
    { exists LBL, errv.
      split; [eapply rw_cells_transport; [exact V| exact MU| exact WM| unfold VAT, VSIZE; rewrite vcells_size; stk_disj]|].
      split; [exact REL|]. split; [exact WF|].
      split. { destruct BAND as (af & rp & B1 & B2 & B3). exists af, rp.
               split; [eapply rw_cells_transport; [exact B1| exact MU| exact WM| stk_disj]|].
               split; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| stk_disj]|].
               eapply rw_cells_transport; [exact B3| exact MU| exact WM| stk_disj]. }
      split. { eapply arena_chain_store8; [exact CH| exact MU| exact WM|]. intros b0 Hb0.
               assert (Hb0L : In b0 L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb0).
               destruct (bptr_eq_dec (blk_id b0) (blk_id hb)) as [EI|NI].
               - assert (E : b0 = hb) by (eapply nodup_map_inj; [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb0L| exact HbL| exact EI]).
                 subst b0. right. lia.
               - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (Q1 & _ & Q3 & _ & _).
                 destruct (blk_apart8 st L mC b0 hb HP Hb0L HbL ltac:(intros E; apply NI; rewrite E; reflexivity)) as [X|X];
                   [right; lia| left; lia]. }
      split. { destruct SCR as (F1 & F2 & F3 & F4 & LA0' & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & EQ & S8 & J1 & J2 & J3).
               split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
               exists LA0', p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact EQ|].
               assert (INs : forall bs, In bs [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In bs L).
               { intros bs Hbs. unfold L. apply in_or_app. right. apply in_or_app. left. rewrite EQ. apply in_or_app. right. exact Hbs. }
               Local Ltac scr_keep J MU WM APART INs bs HBS :=
                 eapply rw_cells_transport; [exact J| exact MU| exact WM|]; cbn; split; [| exact I];
                 let X := fresh in pose proof (APART bs (INs bs ltac:(cbn; tauto)) ltac:(intros E; rewrite E in HBS; cbn in HBS; discriminate HBS)) as X;
                 cbn in X; first [ specialize (X (blk_addr bs + 16)) | idtac ]; lia.
               split. { keepA S8 MU WM. img_unf. first [lia | (match goal with |- ?G => idtac "S8GOAL" G end; fail)]. }
               split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
                        assert (SZ : Z.of_nat (cells_size [CB 8192 j1]) = 8192) by reflexivity.
                        cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                        assert (D1 : (p1, A1, 8208) <> hb) by (intros E; rewrite <- E in HBS; discriminate HBS).
                        pose proof (blk_apart8 st L mC (p1, A1, 8208) hb HP (INs (p1, A1, 8208) ltac:(cbn; tauto)) HbL D1) as X1.
                        cbn in X1. clear - X1 LO LH HI HBS. lia. }
               split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
                        assert (SZ : Z.of_nat (cells_size [CB 16384 j2]) = 16384) by reflexivity.
                        cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                        assert (D2 : (p2, A2, 16400) <> hb) by (intros E; rewrite <- E in HBS; discriminate HBS).
                        pose proof (blk_apart8 st L mC (p2, A2, 16400) hb HP (INs (p2, A2, 16400) ltac:(cbn; tauto)) HbL D2) as X2.
                        cbn in X2. clear - X2 LO LH HI HBS. lia. }
               eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
               assert (SZ : Z.of_nat (cells_size [CB 32768 j3]) = 32768) by reflexivity.
               cbn [disjoint_from]. rewrite SZ. split; [| exact I].
               assert (D3 : (p3, A3, 32784) <> hb) by (intros E; rewrite <- E in HBS; discriminate HBS).
               pose proof (blk_apart8 st L mC (p3, A3, 32784) hb HP (INs (p3, A3, 32784) ltac:(cbn; tauto)) HbL D3) as X3.
               cbn in X3. clear - X3 LO LH HI HBS. lia. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               constructor; [| constructor]. right. right. exists hb. split; [exact HbL| cbn; lia]. }
      split; [exact PA|]. split; [exact PH|]. split; [exact PT|]. split; [exact PB|].
      split. { apply (LR_FRAME mC mC' b (pws cC) LA0 LBL LR); [| exact ABO].
               intros a Ha. apply MU. rewrite wa_unsigned by (destruct Ha as [Ha|[Ha|Ha]];
                 [ destruct Ha as (b0 & Hb & Hr); pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _); lia
                 | destruct Ha as (b0 & Hb & Hr); apply In_lib_arena in Hb;
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _); lia
                 | img_unf; lia ]).
               cbn. split; [| exact I].
               destruct Ha as [Ha|[Ha|Ha]].
               - destruct Ha as (b0 & Hb & Hr).
                 pose proof (APART b0 ltac:(unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb)
                                 (NOTHB b0 ltac:(apply in_or_app; right; exact Hb)) a Hr) as X. lia.
               - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (APART b0 ltac:(unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb)
                                 (NOTHB b0 ltac:(apply in_or_app; left; exact Hb)) a Hr) as X. lia.
               - img_unf. lia. }
      split. { destruct ALLOCINJ as (A1 & A2 & A3 & rest & LRs & A4). split; [keepA A1 MU WM; img_unf; lia|].
               split; [keepA A2 MU WM; img_unf; lia|]. split; [keepA A3 MU WM; img_unf; lia|].
               exists rest. split; [exact LRs|].
               match type of A4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
               eapply rw_cells_transport; [exact A4| exact MU| exact WM|]. cbn [disjoint_from]. rewrite SZ4. split; [| exact I]. img_unf. lia. }
      split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
               exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
               - keepA F1 MU WM. img_unf. lia.
               - keepA F3 MU WM. img_unf. lia. }
      split. { eapply bytes_at_transport; [exact PAY| exact MU|]. cbn. split; [| exact I].
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(unfold L; apply in_or_app; left; exact INB)) as (Q1 & _ & _ & Q4 & _).
               destruct (blk_apart8 st L mC (ac_buf F) hb HP ltac:(unfold L; apply in_or_app; left; exact INB) HbL
                           ltac:(intros E; pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND; unfold L in ND;
                                 rewrite <- E in INhb;
                                 exact (nodup_map_split _ _ _ (ac_buf F) (ac_buf F) ND INB
                                          ltac:(apply in_or_app; left; apply in_or_app; left; exact INhb) eq_refl)));
                 unfold zlength in *; rewrite to_bytes_length; lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MU|]. cbn. split; [| exact I].
               destruct (blk_apart8 st L mC (ac_buf F) hb HP ltac:(unfold L; apply in_or_app; left; exact INB) HbL
                           ltac:(intros E; pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND; unfold L in ND;
                                 rewrite <- E in INhb;
                                 exact (nodup_map_split _ _ _ (ac_buf F) (ac_buf F) ND INB
                                          ltac:(apply in_or_app; left; apply in_or_app; left; exact INhb) eq_refl)));
                 unfold zlength in *; rewrite to_bytes_length; lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [keepA ERR MU WM; img_unf; lia|].
      split. { unfold stdout_ptr_cells in *. destruct UP as [U1 U2]. split; [keepA U1 MU WM; img_unf; lia| keepA U2 MU WM; img_unf; lia]. }
      split. { intros a Ha. rewrite <- (UR a Ha). apply MU. unfold wz. rewrite unsigned_lit by (img_unf; lia). cbn. split; [| exact I]. img_unf. lia. }
      split; [exact MI'|].
      split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; split; [| exact I]; lia]. }
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [| constructor]. cbn. img_unf. lia. }
    split; [exact DI|]. split; [exact MF|].
    split; [exact SLT|]. split; [exact NTH|]. split; [exact PWSL|]. split; [exact USED|]. split; [exact RWR|].
    split; [exact INhb|]. split; [exact HBS|].
    split.
    { destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SL)).
      split; [exists scr; eapply rw_cells_transport; [exact S0| exact MU| exact WM| stk_disj]|].
      split; [exists sc2; eapply rw_cells_transport; [exact S1| exact MU| exact WM| stk_disj]|].
      split; [exists sc3; eapply rw_cells_transport; [exact S2| exact MU| exact WM| stk_disj]|].
      split; [eapply rw_cells_transport; [exact HNb| exact MU| exact WM| stk_disj]|].
      split; [exists h2; eapply rw_cells_transport; [exact SH| exact MU| exact WM| stk_disj]|].
      exists loc. eapply rw_cells_transport; [exact SL| exact MU| exact WM| stk_disj]. }
    eapply presP_trans; [exact PRA|]. intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    unfold pclient in HC. destruct HC as [[H1 _]|[HC|[HC _]]].
    - lia.
    - destruct HC as (b0 & Hb & Hr).
      pose proof (APART b0 ltac:(unfold L; apply in_or_app; left; exact Hb)
                      ltac:(intros E; subst b0; pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND; unfold L in ND;
                            exact (nodup_map_split _ _ _ hb hb ND Hb
                                     ltac:(apply in_or_app; left; apply in_or_app; left; exact INhb) eq_refl)) a Hr) as X. lia.
    - unfold GLOBALS_TOP, PRELRO_LO in HC. lia.
  Qed.

  (** STAGE T (+0x17b8): deflateSetHeader (du/dsethdr_siteO_r2: hd_new, the call, the slot's re-file), the note
      (du/note_siteG_r2), s10 := (rc != 0), the exit (11-15 P_dhdrO_tail.v:207 dhdr_tail) *)
  Definition a8_tail_stmt : Prop :=
    forall (F : actxP) (d dT : DS) (m mT : mem) (st : PState) (cT : vmc) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (g : gz_header) (hb eb nb cb : block) (pe pn pcm : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    a8K F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st mT cT ->
    (* the struct (du/HdNew_r2's form, dsethdr's pre) *)
    hdr_cellsO mT (blk_addr hb + 16) g pe pn pcm -> hdr_fitsO g ->
    gzh_extra_max g = 0 -> gzh_name_max g = 0 -> gzh_comm_max g = 0 -> gzh_done g = 0 ->
    0 <= gzh_extra_len g < 2^31 -> 0 <= gzh_hcrc g < 2^31 ->
    ZtInvU.hdr_nul g -> ZtInvU.hdr_xlen g ->
    (* the three optional buffers, in blocks of the arm's own grants *)
    hbufO mT pre (gzh_extra g) eb pe -> hbufO mT pre (gzh_name g) nb pn -> hbufO mT pre (gzh_comment g) cb pcm ->
    (gzh_extra g <> None -> eb <> hb) ->
    (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
    (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
    frm0 fc ->
    implM psegs (a8_tailMO slot hnv ds1 z1 hn1 rw g dT) st (a8_qacc F d m)
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (blk_addr hb + 16)) x9
               x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS)
               (Z_to_bv 64 rw) (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
          FR (Z_to_bv 64 U8_SETH) fc None mT (seg_rom psegs)).
End U8Stages.

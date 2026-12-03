(*                         PROOF of the r2 UBSan segment U_S05_J (D17b/DU/Tr2/Seg/U_S05_J.frag_J_stmtP; api r2          UBSAN,
   pin            , lps         ). Route (        UBSan section: dsl_step is inlined in the r2 UBSan target_run, so the walk has
   the PLAIN shape): the 11-15 plain frag_J_proof (graded package         D17b/DP/Sp/P_fr_loop.v l.87; its plain-tactic text in
   w2 D17b/DP/Sp/P_fr_loop.v l.94) and its walk tr_JN (D17b/DP/Sp/P_tr_L.v l.41), carried to the r2 UBSan frame and code:
     target_run+0x29a4  ld   a0, V.prog_len   (SPF+512)
     target_run+0x29a8  ld   a1, V.frame_end  (SPF+536)
     target_run+0x29ac  sd   a1, V.pc         (SPF+520)
     target_run+0x29b0  bgeu a1, a0 -> target_run+0x2afc  (the teardown head: r2 UBSan has no dsl_unreached entry on this side)
     target_run+0x29b4  j    target_run+0x274             (the loop head)
   Section hypotheses (        R1,    , R3): AMP (11-15 P_fr_loop.v l.48, the arm_machP record over the free librep / hp; this
   proof uses its fields lr_frame and lr_vm only) and minv_reframe_r2 (DU site                                    = the 11-15
   P_fr_lib.v l.292 minv_reframe over the r2 UBSan vocabulary; no built DU twin of P_fr_lib yet). The small P_fr_lib lemmas this
   proof uses are proved here under their 11-15 names (RULING    ): wbelow (l.37), wbelow_outside (l.43), disjoint_from_sub
   (l.56), arena_chain_blocks_of (l.171), presP_of_munch (l.204), spriv_band (l.235), spriv_frame (l.253). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import minv_reframe_r2.   (* the DU site (   ,    ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S05_J.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ------------------------------------------------------------------ *)
(** ** The walk: tr_JN on the r2 UBSan frame (11-15 P_tr_L.v l.41) *)
(* ------------------------------------------------------------------ *)
(** from the JOIN target_run+0x29a4 (s10 = 16 already: the arms' exit target_run+0x29a0 and FL end here): pc := frame_end,
    then the loop test frame_end < prog_len; a0 = prog_len and a1 = frame_end on both exits *)
Lemma tr_JN : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v ->
  0 <= mv_frame_end v < 2^64 -> 0 <= mv_prog_len v < 2^64 -> mem_inv psegs m ->
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegs m' (SPF + 504) (set_pc v (mv_frame_end v)) -> munch [(SPF + 520, SPF + 528)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_LOOP_HEAD) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegs m' (SPF + 504) (set_pc v (mv_frame_end v)) -> munch [(SPF + 520, SPF + 528)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_TD_HEAD) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V R2 R1 MI K1 K2.
  unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_JOIN, P_LOOP_HEAD, P_TD_HEAD in *.
  pose proof (munch_refl [(SPF + 520, SPF + 528)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* ld a0, prog_len ; ld a1, frame_end ; sd a1, pc *)
  zstep. zstep. zstep.
  destruct (Z.leb_spec (mv_prog_len v) (mv_frame_end v)) as [GE|LT].
  - (* bgeu a1,a0 taken -> the teardown head *)
    zstep. br_t Br. clear Br.
    eapply K2; [exact GE| vat_close; exact V| exact MU| exact WM| exact MI].
  - (* bgeu not taken ; j loop head *)
    zstep. br_f Br. clear Br. zstep.
    eapply K1; [exact LT| vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------ *)
(** ** Small P_fr_lib lemmas over the r2 UBSan vocabulary (RULING    ; 11-15 D17b/DP/Sp/P_fr_lib.v, line of each below) *)
(* ------------------------------------------------------------------ *)
(** 11-15 P_fr_lib.v l.37 *)
Definition wbelow (W : list (Z * Z)) (lo hi : Z) : Prop := Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W.

(** 11-15 P_fr_lib.v l.43 *)
Lemma wbelow_outside : forall W lo hi x, wbelow W lo hi -> (x < lo \/ hi <= x) -> outside W x.
Proof.
  intros W lo hi x HW Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** 11-15 P_fr_lib.v l.56 *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** the D-state / cell-record reduction whitelist and [vm_rel_from] (11-15 P_fr_lib.v l.69, l.93: tactics) *)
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

Section FrLibU.
  Context {rc : runConstT}.

  (** 11-15 P_fr_lib.v l.171 *)
  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  (** 11-15 P_fr_lib.v l.204: [presP] for the spine's window from a footprint inside [lo, SPF + 1312) (r2 UBSan frame) *)
  Lemma presP_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    wbelow W (ac_lo F) (ac_sp F + 1312) ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winF, P_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (** 11-15 P_fr_lib.v l.235: the band inside [spriv] is MemInvP's [PCONSTS_any] *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

  (** 11-15 P_fr_lib.v l.253: the spine-private cells ride across a footprint that avoids them (r2 UBSan: scratch [0,48),
      [64,96), [144,152), bands C [48,64) / A [96,144) / B [152,264), line [264,504), locals [1152,1208), saves [1208,1312)) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) 504 -> disjoint_from W (ac_sp F + 1152) 160 ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3) & (loc & S4) & S5) MU WM D1 D2.
    unfold PCONSTS in S2. destruct S2 as (S2a & S2b & S2c).
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S1b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc3. eapply rw_cells_transport; [exact S1c| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - unfold PCONSTS. split; [| split].
      + eapply rw_cells_transport; [exact S2a| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BANDC_OFF; cbn; lia| unfold P_BANDC_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BAND_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2c| exact MU| exact WM|]. rewrite const_cellsB_size.
        eapply disjoint_from_sub; [exact D1| unfold P_BANDB_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_S_OFF; cbn; lia| unfold P_S_OFF; cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_LOCALS_OFF; cbn; lia| unfold P_LOCALS_OFF; cbn; lia].
    - eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; lia].
  Qed.
End FrLibU.

(* ------------------------------------------------------------------ *)
(** ** frag_J (11-15 P_fr_loop.v l.87) *)
(* ------------------------------------------------------------------ *)
Section FrLoop.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** 11-15 P_fr_loop.v l.48, carried to r2 (D17b/DU/Tr2/ArmStmtP.arm_machP;         R1,    ) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

  (** DU SITE minv_reframe_r2 (        R3,    ,    ):                                                     , module
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minv_reframe_r2: the 11-15 P_fr_lib.v l.292 minv_reframe over the
      r2 UBSan vocabulary (footprint bound SPF + 1152) *)
  Hypothesis minv_reframe_r2 : minv_reframe_r2_stmt librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  Ltac open_minv MI :=
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).

  Lemma frag_J_proof : frag_J_stmtP librep hp.
  Proof.
    unfold frag_J_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc SP MI SPR DC.
    open_minv MI.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB).
    pose proof ATOP_lo as AL. unfold ARM_STACK_P, P_TR_FRAME in *.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (vw_prog_len _ WF) as PLB. pose proof (vw_cur _ WF) as CUR.
    assert (PL0 : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    (* the post, for both exits: the one store V.pc := frame_end at [SPF+520, SPF+528) *)
    assert (KK : forall (m' : word -> option byte) (pcx : Z),
      VAT psegs m' (ac_sp F + 504) (set_pc c (mv_frame_end c)) -> munch [(ac_sp F + 520, ac_sp F + 528)] m m' -> wmono psegs m m' ->
      mem_inv psegs m' ->
      pcx = (if d_fe d <? zlength (d_prog d) then P_LOOP_HEAD else P_TD_HEAD) ->
      evt psegs (fun ms' => exists m'0 : word -> option byte,
          ms' = MS (lregsP F x1 x5 x6 x7 x8 x9 (wz (zlength (d_prog d))) (wz (d_fe d)) x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31)
                   FR (wz (if d_fe d <? zlength (d_prog d) then P_LOOP_HEAD else P_TD_HEAD)) fc None m'0 (seg_rom psegs)
          /\ MINV F (sd_pc d (d_fe d)) st m'0 /\ spriv F s sv m'0 /\ presP F (winF F) m m'0)
        (MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                    (Z_to_bv 64 (mv_prog_len c)) (Z_to_bv 64 (mv_frame_end c)) x12 x13 x14 x15 x16 x17 x18 x21 (wz 16) x28 x29 x30 x31)
            FR (Z_to_bv 64 pcx) fc None m' (seg_rom psegs))).
    { intros m' pcx V' MU WM MI' ->. apply evt_done. exists m'.
      assert (SPR' : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]).
      split; [rewrite E2, E5; reflexivity|]. split; [| split; [exact SPR'|]].
      - eapply (minv_reframe_r2 (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d (sd_pc d (d_fe d)) st m m' _ c (set_pc c (mv_frame_end c)) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| reflexivity].
        + eapply spriv_band. exact SPR'.
        + unfold zlength in *. lia.
        + eapply arena_chain_blocks_of. exact CH.
        + repeat constructor; cbn; lia.
        + eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia].
        + vm_rel_from REL.
        + destruct WF; constructor; dvcbn; try assumption. dvcbn_in vw_cur. lia.
      - eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]. }
    unfold lregsP.
    eapply (tr_JN _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c m FR fc);
      [lia| lia| exact V| rewrite E5; unfold zlength in *; lia| rewrite E2; unfold zlength in *; lia| exact MEMI| |].
    - intros m' LT V' MU WM MI'. rewrite E2, E5 in LT.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'|]. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
    - intros m' GE V' MU WM MI'. rewrite E2, E5 in GE.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'|]. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity.
  Qed.
End FrLoop.

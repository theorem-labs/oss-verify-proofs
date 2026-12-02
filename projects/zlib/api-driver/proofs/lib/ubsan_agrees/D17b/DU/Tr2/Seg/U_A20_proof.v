(*                       target_run segment U_A20 = ARM 20 (OP_INF_PUSH) on the r2 UBSan pin (api r2         ,            ,
   lps         ): the proof of D17b/DU/Tr2/Seg/U_A20.U_A20_stmt (= arm_stmtPxB .. 20). PORT of the 11-15 arm-20 proof
   D17b/DP/Sp/P_infpushO.v (Theorem infpush_O, l.1756; w2 plain-tactic source;         UBSan section: the r2 UBSan walk has
   the plain shape) over the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP} and the machine walk D17b/DU/Tr2/Seg/U_A20_head
   (target_run+0xeb0 .. +0x111c), with the shared facts as Section hypotheses (        R1,    , R3, R5,    ,    ,    ):
   every Hypothesis below names its 11-15 source. The proof is cut into phase lemmas from the end (the accounting exit)
   backwards, each a machine piece of U_A20_head + one site. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader InflateHead.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP SpinePure BudDef DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require BudLift BlkLift ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv P_fr_core P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepCurDef_r2 LibRepCurInf_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_msg_siteO_r2 LibRepMsg_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import keep_siteO_stmt_r2 keep_cur_infO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import report_siteGP_r2 LibRepRih_r2 note_counters_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require inflate_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 stage_consts_r2 stage_siteP_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_rihL A_ipushL.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_mut2.   (* hexw_length *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A20.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A20_head.   (* LAST; tree path D17b/DU/Tr2/Seg/U_A20_head.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MEM := (word -> option byte).

(** two members of a duplicate-free list's halves are distinct (helper; 11-15 P_infpushO.v l.1054 la_lbl_apartO's step) *)
Lemma nodup_map_app_apart : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1. induction l1 as [|a l1 IH]; intros l2 x y ND Hx Hy; [destruct Hx|]. cbn in ND.
  inversion ND as [|? ? NI ND']; subst. destruct Hx as [<-|Hx].
  - intros E. apply NI. rewrite map_app. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

(** a write confined to one arena block keeps every [presP]: the block lies in the heap below ATOP (so below the stack floor
    and off the image globals) and apart from the caller's blocks (the role of 11-15 P_infpushO.v's heap-window transports
    across the cursor stores and clears, l.2005-2090 and l.2780-2840) *)
Lemma presP_lib_block {rc : runConstT} : forall F st (LA LBL : list block) mh m m' (W : list (Z * Z)) (W0 : Z -> Prop) b,
  RHEAP st (ac_lb F ++ LA ++ LBL) mh -> pactx_ok F -> In b LA ->
  munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
  presP F W0 m m'.
Proof.
  intros F st LA LBL mh m m' W W0 b HP AOK INB MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF). unfold P_TR_FRAME, ARM_STACK_P in *.
  assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INB).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < blk_addr b \/ blk_addr b + blk_size b <= x) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [lia| apply IH; exact F2]. }
  apply OUT. unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO in HC.
  destruct HC as [[H1 _]|[HC|[HC _]]].
  - lia.
  - destruct HC as (b0 & Hb0 & Hr0).
    assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb0).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE : blk_id b0 <> blk_id b).
    { apply (nodup_map_app_apart blk_id (ac_lb F) (LA ++ LBL) b0 b ND Hb0). apply in_or_app. left. exact INB. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb0L HbL NE) as DJ. lia.
  - lia.
Qed.

Section ArmU20.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : MEM -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.

  (**      the two arm_machP fields the proof uses (11-15 P_infpushO.v l.1041-1042: LR_FRAME := lr_frame_ok .., LR_VM :=
      lr_vm_ok .., over the concrete librepP), as the fields lr_frame / lr_vm of D17b/DU/Tr2/ArmStmtP.arm_machP *)
  Hypothesis LR_FRAME : lr_frame_law librep.
  Hypothesis LR_VM : lr_vm_law librep.
  (** 11-15 P_infpushO.v l.1043 (ACCT := P_infO_lib.acct_from_tailK) with P_tails.tail_generic (l.1876): the DU site
                                      (      ) *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.

  #[local] Abbreviation ARMPOST F d m0 := (arm_postP librep hp F 20 d m0 (wz (ac_gp F)) (wz RATP)).

  (** the accounting exit target_run+0x2944, reached with s5 = 20 and s10 = rcv in the loop register file: the model's
      accountD then the arm's post (11-15 P_infpushO.v l.1873-1877) *)
  Lemma ip_exit : forall F (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
      (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    acct_pre librep hp F 20 d d4 m0 m4 st c rcv fc ->
    evt psegs (fun ms' => implM psegs (accountD (Z.of_N 20) rcv d4) st (ARMPOST F d m0) ms')
      (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 20) (wz rcv) t3 t4 t5 t6)
          FR (wz P_ACCT) fc None m4 (seg_rom psegs)).
  Proof.
    intros. apply evt_done. rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    exact (acct_post_generic_r2 LR_FRAME LR_VM F 20%N d d4 m0 m4 st c rcv ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
             t3 t4 t5 t6 FR fc H).
  Qed.

  (**      the arm_machP field lr_zstrm (a library stream's z_stream lies in a non-scratch arena block; 11-15: from the
      concrete librepP's slot_rep, P_infpushO.v l.1349 inf_slot_low20) *)
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (** 11-15 P_infpushO.v l.994 SREP_INF_CUR and l.995-997 SREP_INF_CUR_FRAME: the DU theme file                                    *)
  Hypothesis LibRepCur_inf4_cells_r2 : LibRepCur_inf4_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_inf4_frame_r2 : LibRepCur_inf4_frame_r2_stmt librep hp.
  (** 11-15 P_infpushO.v l.998 SREP_INF_MSG_P (with the slot word's 8-alignment): the DU theme file                                 *)
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.

  (** the slot's stream: its four cursor cells, its arena block, its alignment *)
  Lemma ip_strm_facts : forall F (d : DS) st m c (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state),
    pactx_ok F -> MemInvPc librep hp F d st m c -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
    let pv := nthN slot (pws c) 0 in
    0 < pv /\ pv + 112 <= ATOP /\ pv mod 8 = 0
    /\ (exists ni ai no ao : word, rw_cells psegs m pv [C8 ni] /\ rw_cells psegs m (pv + 8) [C4 ai]
                                 /\ rw_cells psegs m (pv + 24) [C8 no] /\ rw_cells psegs m (pv + 32) [C4 ao])
    /\ exists LA LBL errv b, MemInvPc librep hp F d st m c /\ RHEAP st (ac_lb F ++ LA ++ LBL) m /\ In b LA
         /\ blk_addr b + 16 <= pv /\ pv + 112 <= blk_addr b + blk_size b
         /\ rw_cells psegs m RERRNO [C4 errv].
  Proof.
    intros F d st m c slot hnv z ist AOK MC SLT NTH pv.
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
    destruct (LibRepCur_inf4_cells_r2 F d st m c slot z ist AOK MC SLT HPS) as (PV0 & PVT & ni & ai & no & ao & C0 & C8 & C24 & C32).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX).
    destruct (LR_ZSTRM _ _ _ _ _ _ _ LR SLT HPS eq_refl) as (p & A & t & INA & L1 & L2).
    assert (INB : In (p, A, t) LA) by (apply in_lib_arena; exact INA).
    assert (HbL : In (p, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). cbn in Q1, Q2, Q3, Q4, Q5.
    fold pv in L1, L2.
    destruct (LR_INF_MSG _ _ _ _ _ _ _ _ _ st (ac_lb F) LR HP SLT NTH) as (ma & _ & _ & AL8).
    split; [exact PV0|]. split; [exact PVT|]. split; [exact AL8|].
    split.
    - exists ni, ai, no, ao. unfold pv. rewrite Z.add_0_r in C0.
      split; [exact C0|]. split; [exact C8|]. split; [exact C24| exact C32].
    - exists LA, LBL, errv, (p, A, t). cbn [blk_addr blk_size fst snd].
      split; [exact MC|]. split; [exact HP|]. split; [exact INB|]. split; [exact L1|]. split; [exact L2| exact ERR].
  Qed.

  (** the cursor window of the stream at [pv] as LibRepCurDef_r2 names it *)
  Lemma cur_ivlsR_eq : forall pv, cur_ivlsR pv = [(pv, pv + 12); (pv + 24, pv + 36)].
  Proof.
    intros pv. unfold cur_ivlsR. replace (pv + 0) with pv by lia. replace (pv + 8 + 4) with (pv + 12) by lia.
    replace (pv + 32 + 4) with (pv + 36) by lia. reflexivity.
  Qed.

  (** a [presP] keeps the cells it protects: those at / above SPF off its window (P_fr_core.rw_cells_presP_none for a window;
      11-15 P_infpushO.v l.1820 rw_cells_presP_keepO's role) *)
  Lemma rw_cells_presP_offW : forall F (W : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F W m m' -> ac_sp F <= A ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegs m' A cs.
  Proof.
    intros F W m m' A cs [[Hwf HB] HW0] PR LoA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. pose proof Hi as Hi'. rewrite cells_bytes_length in Hi', B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** the arm's scratch bands survive a write confined to V (they lie off [winVP]) *)
  Lemma pscratch_presP_VP : forall F m m', pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (hl & S4) & (loc & S5)) PR. unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_offW; [eassumption| exact PR| lia|]);
      intros a Ha X; unfold winVP, P_V_OFF in X; cbn [cells_size csize Nat.add] in Ha; lia.
  Qed.

  (** a [presP] over a smaller window is one over a larger window *)
  Lemma presP_weakenU : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|]. unfold pclient in *.
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; exact HC].
  Qed.
  Lemma winVP_arm : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right; right; right. lia. Qed.

  (** the four-window cursor footprint of keep_cur_infO_stmt_r2 covers the two windows of oip_s9 *)
  Lemma munch_cur4 : forall pv m m', munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' ->
    munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m m'.
  Proof. intros pv m m' MU. eapply munch_weaken; [| exact MU]. intros x. cbn. lia. Qed.

  (** two C8 cells at one address hold one word (11-15 P_infpushO.v l.557 rw_cells_C8_eq20,    ) *)
  Lemma rw_cells_C8_eqU : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
  Proof.
    intros m A x y R1 R2.
    pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
    cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
    assert (E : le8 x = le8 y).
    { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
      destruct (Nat.lt_ge_cases i 8) as [LT|GE].
      - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
      - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
    rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
  Qed.

  (** the two band words the r2 UBSan arm 20 reloads: statics at SPF+136 (band A word 5; target_run+0xf5c) and the FNV basis at
      SPF+224 (band B word 9; target_run+0x1038) *)
  Lemma pconsts_statics : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 136) [C8 (Z_to_bv 64 PDSL_STATICS)].
  Proof.
    intros F m (af & rp & _ & PA & _). unfold const_cells, P_BAND_OFF in PA.
    pose proof (proj1 (rw_cells_app psegs m _ [_; _; _; _; _] _) PA) as [_ X].
    cbn [cells_size csize Nat.add] in X. replace (ac_sp F + 96 + Z.of_nat 40) with (ac_sp F + 136) in X by lia. exact X.
  Qed.
  Lemma pconsts_basis : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
  Proof.
    intros F m (af & rp & _ & _ & PB). unfold const_cellsB, P_BANDB_OFF in PB.
    pose proof (proj1 (rw_cells_app psegs m _ [_; _; _; _; _; _; _; _; _] _) PB) as [_ X].
    cbn [cells_size csize Nat.add] in X. replace (ac_sp F + 152 + Z.of_nat 72) with (ac_sp F + 224) in X by lia.
    exact (proj1 (proj1 (rw_cells_app psegs m _ [_] _) X)).
  Qed.

  (* ==================================================================== *)
  (** ** report_ihdr, inlined (11-15 P_infpushO.v l.653-960 and l.1380-1695, Section RihSiteP and rih_siteO_IP)  *)
  (* ==================================================================== *)
  (** what it prints (l.685-697, restated under the same names: their 11-15 file is not built for r2) *)
  Definition rih_note_line (g : gz_header) : list Z :=
    s"  " ++ s"hdr" ++ s" done=" ++ sdecZ (gzh_done g) ++ s" text=" ++ sdecZ (gzh_text g)
    ++ s" time=" ++ udecZ (gzh_time g) ++ s" xf=" ++ sdecZ (gzh_xflags g) ++ s" os=" ++ sdecZ (gzh_os g)
    ++ s" xlen=" ++ udecZ (gzh_extra_len g) ++ s" hcrc=" ++ sdecZ (gzh_hcrc g) ++ nl.
  Definition rih_opt (what : list Z) (o : option (list Z)) : list (list Z) :=
    match o with Some bs => [firstn 239 (report_line what 0 bs)] | None => [] end.
  Definition rih_lines (t : DslZlib.zt) : list (list Z) :=
    if zt_ihdr t =? 0 then []
    else let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
         [rih_note_line (hd_lookup (zt_heads t) (zt_ihdr t))] ++ rih_opt (s"  hdr_extra") (ib_extra b)
         ++ rih_opt (s"  hdr_name") (ib_name b) ++ rih_opt (s"  hdr_comm") (ib_comm b).
  Definition vnotes_d (ls : list (list Z)) (d : DS) : DS := fold_left (fun d l => vnote_d_r2 true l d) ls d.
  Definition vnotes_vmc (ls : list (list Z)) (c : vmc) : vmc :=
    fold_left (fun c l => vnote_vmc_f_r2 true l c (zlength l) (vnote_emitted_r2 c (zlength l))) ls c.

  Lemma vnotes_d_snoc : forall ls l d, vnotes_d (ls ++ [l]) d = vnote_d_r2 true l (vnotes_d ls d).
  Proof. intros. unfold vnotes_d. rewrite fold_left_app. reflexivity. Qed.
  Lemma vnotes_vmc_snoc : forall ls l c,
    vnotes_vmc (ls ++ [l]) c = vnote_vmc_f_r2 true l (vnotes_vmc ls c) (zlength l) (vnote_emitted_r2 (vnotes_vmc ls c) (zlength l)).
  Proof. intros. unfold vnotes_vmc. rewrite fold_left_app. reflexivity. Qed.
  Lemma vnote_d_out_bytes : forall l (d : DS), d_out_bytes (vnote_d_r2 true l d) = d_out_bytes d + zlength l.
  Proof. intros l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; reflexivity. Qed.
  Lemma vnote_d_t : forall l (d : DS), d_t (vnote_d_r2 true l d) = d_t d.
  Proof. intros l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; reflexivity. Qed.
  Lemma vnotes_out_bytes : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
    d_out_bytes (vnotes_d ls d) <= d_out_bytes d + 239 * Z.of_nat (length ls).
  Proof.
    induction ls as [|l ls IH]; intros d HF; [cbn; lia|]. inversion HF as [|? ? H1 H2]; subst.
    unfold vnotes_d in *. cbn [fold_left length]. pose proof (IH (vnote_d_r2 true l d) H2) as X. rewrite vnote_d_out_bytes in X. lia.
  Qed.
  Lemma vnotes_d_t : forall ls (d : DS), d_t (vnotes_d ls d) = d_t d.
  Proof. induction ls as [|l ls IH]; intros d; [reflexivity|]. unfold vnotes_d in *. cbn [fold_left]. rewrite IH. apply vnote_d_t. Qed.

  Lemma rih_mod64_mod32 : forall x, bv_unsigned (Z_to_bv 64 x) mod 2^32 = x mod 2^32.
  Proof.
    intros x. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
    rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
  Qed.
  Lemma rih_sx32_mod32 : forall x, bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 x)) mod 2^32 = x mod 2^32.
  Proof.
    intros x. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.sx32. rewrite rih_mod64_mod32. rewrite Z_to_bv_unsigned.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
    change (2 ^ Z.of_N 64) with 18446744073709551616. change (2^32) with 4294967296.
    Z.div_mod_to_equations. lia.
  Qed.

  (** a write window off the site's cells: above ATOP (the stack), or in the image off the ihdr record (l.758, AddrU) *)
  Definition rih_wok (W : list (Z * Z)) : Prop :=
    Forall (fun iv => ATOP <= fst iv \/ (AddrU.img_lo <= fst iv /\ snd iv <= AddrU.img_hi
                                         /\ (snd iv <= PDSL_STATICS + 40 \/ PDSL_STATICS + 88 <= fst iv))) W.
  Lemma rih_disjoint : forall (W : list (Z * Z)) A n, Forall (fun iv => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
  Proof. induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF; subst. split; [assumption| apply IH; assumption]. Qed.
  Lemma rih_disj_heap : forall W A n, rih_wok W -> 0 <= n -> A + n <= ATOP -> (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A) ->
    disjoint_from W A n.
  Proof.
    intros W A n WOK N0 HA HI. apply rih_disjoint. eapply Forall_impl; [| exact WOK]. intros [lo hi] X. cbn [fst snd] in *. lia.
  Qed.
  Lemma rih_disj_statics : forall W k n, rih_wok W -> 40 <= k -> k + n <= 88 -> 0 <= n -> disjoint_from W (PDSL_STATICS + k) n.
  Proof.
    intros W k n WOK K1 K2 N0. pose proof ATOP_lo as AL. apply rih_disjoint. eapply Forall_impl; [| exact WOK].
    intros [lo hi] X. cbn [fst snd] in *. unfold PDSL_STATICS in *. lia.
  Qed.
  Lemma rih_buf_transport : forall m m' W o p cap, rih_buf_r2 m o p cap -> munch W m m' -> rih_wok W -> rih_buf_r2 m' o p cap.
  Proof.
    intros m m' W [l|] p cap B MU WOK; [| exact B].
    destruct B as (P0 & PB & FB & CP & LL & HA & HI). refine (conj P0 (conj _ (conj FB (conj CP (conj LL (conj HA HI)))))).
    pose proof (zlength_nonneg' l) as ZL.
    eapply bytes_at_transport; [exact PB| exact MU|]. rewrite to_bytes_length. fold (zlength l).
    apply rih_disj_heap; [exact WOK| unfold zlength in *; lia| exact HA| exact HI].
  Qed.
  Lemma rih_cells_transport : forall m m' W t, rih_cells_r2 m t -> munch W m m' -> wmono psegs m m' -> rih_wok W -> rih_cells_r2 m' t.
  Proof.
    intros m m' W t RC MU WM WOK.
    destruct RC as (h & e & n & c & emax & nmax & cmax & pad & IH & RCASE).
    exists h, e, n, c, emax, nmax, cmax, pad. split.
    { eapply rw_cells_transport; [exact IH| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. apply rih_disj_statics; [exact WOK| lia| lia| lia]. }
    destruct (zt_ihdr t =? 0); [exact RCASE|].
    destruct RCASE as (H0 & H8 & HA & HI & CT & CTI & CX & CO & CXL & CH & CD & RT & RTI & RX & RO & RXL & RH & RD & BE & BN & BC).
    assert (TR : forall k cs, 0 <= k -> k + Z.of_nat (cells_size cs) <= 80 -> rw_cells psegs m (h + k) cs -> rw_cells psegs m' (h + k) cs).
    { intros k cs K0 K1 Hc. eapply rw_cells_transport; [exact Hc| exact MU| exact WM|]. apply rih_disj_heap; [exact WOK| lia| lia| lia]. }
    refine (conj H0 (conj H8 (conj HA (conj HI (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj RT (conj RTI (conj RX (conj RO (conj RXL (conj RH (conj RD (conj _ (conj _ _)))))))))))))))))))).
    - rewrite <- (Z.add_0_r h). apply TR; [lia| cbn; lia| rewrite Z.add_0_r; exact CT].
    - apply TR; [lia| cbn; lia| exact CTI].
    - apply TR; [lia| cbn; lia| exact CX].
    - apply TR; [lia| cbn; lia| exact CO].
    - apply TR; [lia| cbn; lia| exact CXL].
    - apply TR; [lia| cbn; lia| exact CH].
    - apply TR; [lia| cbn; lia| exact CD].
    - eapply rih_buf_transport; [exact BE| exact MU| exact WOK].
    - eapply rih_buf_transport; [exact BN| exact MU| exact WOK].
    - eapply rih_buf_transport; [exact BC| exact MU| exact WOK].
  Qed.
  Lemma rih_wok_noteW_G : forall F sp, pactx_ok F -> sp <= ac_sp F -> rih_wok (noteW_G_r2 F sp).
  Proof.
    intros F sp AOK SP. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold rih_wok, PDSL_STATICS. cbv delta [noteW_G_r2] beta. unfold P_V_OFF.
    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; lia.
  Qed.
  Lemma rih_ihdr_split : forall m A wh we wn wc wem wnm wcm pad,
    rw_cells psegs m A [C8 wh; C8 we; C8 wn; C8 wc; C4 wem; C4 wnm; C4 wcm; CB 4 pad] ->
    rw_cells psegs m A [C8 wh] /\ rw_cells psegs m (A + 8) [C8 we] /\ rw_cells psegs m (A + 16) [C8 wn]
    /\ rw_cells psegs m (A + 24) [C8 wc] /\ rw_cells psegs m (A + 32) [C4 wem] /\ rw_cells psegs m (A + 36) [C4 wnm]
    /\ rw_cells psegs m (A + 40) [C4 wcm].
  Proof.
    intros m A wh we wn wc wem wnm wcm pad H.
    destruct (proj1 (rw_cells_app psegs m A [_] _) H) as [H1 H']. change (Z.of_nat (cells_size [C8 wh])) with 8 in H'.
    destruct (proj1 (rw_cells_app psegs _ _ [_] _) H') as [H2 H'']. change (Z.of_nat (cells_size [C8 we])) with 8 in H''. clear H'.
    destruct (proj1 (rw_cells_app psegs _ _ [_] _) H'') as [H3 H']. change (Z.of_nat (cells_size [C8 wn])) with 8 in H'. clear H''.
    destruct (proj1 (rw_cells_app psegs _ _ [_] _) H') as [H4 H'']. change (Z.of_nat (cells_size [C8 wc])) with 8 in H''. clear H'.
    destruct (proj1 (rw_cells_app psegs _ _ [_] _) H'') as [H5 H']. change (Z.of_nat (cells_size [C4 wem])) with 4 in H'. clear H''.
    destruct (proj1 (rw_cells_app psegs _ _ [_] _) H') as [H6 H'']. change (Z.of_nat (cells_size [C4 wnm])) with 4 in H''. clear H'.
    destruct (proj1 (rw_cells_app psegs _ _ [_] _) H'') as [H7 _].
    replace (A + 8 + 8) with (A + 16) in H3 by lia. replace (A + 8 + 8 + 8) with (A + 24) in H4 by lia.
    replace (A + 8 + 8 + 8 + 8) with (A + 32) in H5 by lia. replace (A + 8 + 8 + 8 + 8 + 4) with (A + 36) in H6 by lia.
    replace (A + 8 + 8 + 8 + 8 + 4 + 4) with (A + 40) in H7 by lia.
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 H7)))))).
  Qed.
  Lemma rih_opt_ok : forall w o, Forall (fun l => zlength l <= 239) (rih_opt w o) /\ (length (rih_opt w o) <= 1)%nat.
  Proof.
    intros w [bs|]; cbn [rih_opt length].
    - split; [| lia]. constructor; [| constructor]. unfold zlength. rewrite length_firstn. lia.
    - split; [constructor| lia].
  Qed.

  (** 11-15 P_infO_lib.v l.111 rw_cells_nil17 (   ) *)
  Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split; [split|].
    - exact I.
    - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
    - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  Qed.

  (** 11-15 P_infpushO.v l.989 TW; l.1518 / l.1570 the note and report sites (A_noteGO.note_siteG, A_reportGO.report_siteGP):
      the DU sites                                  and du/report_siteGP_r2.v (      ); l.1442 rih_cells over the concrete
      librepP (l.900-959 rih_cells_of_trep): the DU theme file                                 (      ) *)
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis LR_RIH : LR_RIH_stmt librep.

  (** the site's write window: V and the two stack words [SPF, SPF + 16) (l.1380) *)
  Definition WRI (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F <= a < ac_sp F + 16).
  Lemma WRI_arm : forall F a, WRI F a -> winArmP F a.
  Proof. intros F a [H|H]; [apply winVP_arm; exact H|]. unfold winArmP, P_BANDC_OFF. left. lia. Qed.

  (** between the site's calls: sp = SPF, the arm's callee-saved registers (r2 UBSan: s3 = basis, s6 = SPF+696, s7 = 255
      re-set at target_run+0x102c; s8 = statics), [ls] printed so far (l.1404) *)
  Definition rihOM (F : actxP) (d0 : DS) (c0 : vmc) (m0 : MEM) (t : DslZlib.zt) (pc : Z)
      (x8 x9 x18 x20 x21 x25 x26 x27 : word) (ls : list (list Z)) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : MEM),
      ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 (wz P_FNV_BASIS) x20 x21 (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) x25 x26 x27 t3 t4 t5 t6)
               FR' (wz pc) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ snd r = vnotes_d ls d0 /\ MemInvPc librep hp F (snd r) st' m' (vnotes_vmc ls c0)
      /\ rih_cells_r2 m' t /\ (exists scr' : list byte, rw_cells psegs m' (ac_sp F) [CB 48 scr'])
      /\ presP F (WRI F) m0 m' /\ munch (noteW_G_r2 F (ac_sp F + 16)) m0 m' /\ wmono psegs m0 m'.

  (** a note / report of the site lands in [rihOM] (l.1414) *)
  Lemma rihOM_step : forall F (d0 : DS) c0 m0 t (pc : Z) (x8 x9 x18 x20 x21 x25 x26 x27 : word) ls ls' l
      (d1 : DS) c1 m1 r st2 ms2,
    pactx_ok F -> ls' = ls ++ [l] -> d1 = vnotes_d ls d0 -> c1 = vnotes_vmc ls c0 -> ret_pc (wz pc) = wz pc ->
    rih_cells_r2 m1 t -> (exists scr' : list byte, rw_cells psegs m1 (ac_sp F) [CB 48 scr']) -> presP F (WRI F) m0 m1 ->
    munch (noteW_G_r2 F (ac_sp F + 16)) m0 m1 -> wmono psegs m0 m1 ->
    noteG_post_r2 librep hp F (ac_sp F) d1 c1 l m1 [] (wz pc) x8 x9 x18 (wz P_FNV_BASIS) x20 x21 (wz (ac_sp F + P_VH_OFF)) (wz 255)
      (wz PDSL_STATICS) x25 x26 x27 r st2 ms2 ->
    rihOM F d0 c0 m0 t pc x8 x9 x18 x20 x21 x25 x26 x27 ls' r st2 ms2.
  Proof.
    intros until ms2. intros AOK -> -> -> RPC RC1 SC1 PR1 MU1 WM1 PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & D2 & MC2 & FR2 & PR2 & MU2 & WM2).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    exists (wz pc), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [rewrite RPC; reflexivity|]. split; [exact FRM'|].
    rewrite vnotes_d_snoc, vnotes_vmc_snoc. split; [exact D2|]. split; [exact MC2|].
    split; [eapply rih_cells_transport; [exact RC1| exact MU2| exact WM2| apply rih_wok_noteW_G; [exact AOK| lia]]|].
    split; [destruct SC1 as [scr1 SC1]; exists scr1; eapply rw_cells_transport; [exact SC1| exact MU2| exact WM2|];
            unfold noteW_G_r2, P_V_OFF; cbn; lia|].
    split; [eapply presP_trans; [exact PR1| eapply presP_weakenU; [| exact PR2]; intros a X; left; exact X]|].
    split; [| eapply wmono_trans; [exact WM1| exact WM2]].
    eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp, noteW_G_r2; cbn [outside]; intros; lia.
  Qed.

  (** 11-15 P_infpushO.v l.1383 presP_WRI (a munch inside [SPF, SPF + 16) keeps what [presP F (WRI F)] protects) *)
  Lemma presP_WRI : forall F st LA LBL m m' W,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ snd iv <= ac_sp F + 16) W -> presP F (WRI F) m m'.
  Proof.
    intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 16))) -> outside W x).
    { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. lia. }
    unfold pclient, WRI, winVP, plib_w, GLOBALS_TOP, P_V_OFF, PRELRO_LO in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT. lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT. lia.
    - apply OUT. lia.
  Qed.

  Lemma rih_note_line_len : forall g, 0 <= gzh_time g < 2^64 -> 0 <= gzh_extra_len g < 2^32 -> 1 <= zlength (rih_note_line g) <= 239.
  Proof.
    intros g T X. unfold rih_note_line, zlength, nl. cbv delta [DslBytes.byte].
    pose proof (udecZ_length (gzh_time g)) as L1. pose proof (udecZ_length (gzh_extra_len g)) as L2.
    pose proof (sdecZ_length (gzh_done g)) as L3. pose proof (sdecZ_length (gzh_text g)) as L4.
    pose proof (sdecZ_length (gzh_xflags g)) as L5. pose proof (sdecZ_length (gzh_os g)) as L6. pose proof (sdecZ_length (gzh_hcrc g)) as L7.
    cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
    generalize dependent (udecZ (gzh_time g)). generalize dependent (udecZ (gzh_extra_len g)).
    generalize dependent (sdecZ (gzh_done g)). generalize dependent (sdecZ (gzh_text g)). generalize dependent (sdecZ (gzh_xflags g)).
    generalize dependent (sdecZ (gzh_os g)). generalize dependent (sdecZ (gzh_hcrc g)). intros.
    repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
  Qed.
  Lemma rih_note_line_bytes : forall g, Forall (fun ch => 0 <= ch < 256) (rih_note_line g).
  Proof.
    intros. unfold rih_note_line, nl.
    repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
                 | apply bytes_ok_cons; [lia|]].
  Qed.

  (** THE SITE (l.1437): from note_msg's return (target_run+0x102c) to keep's call (target_run+0x10e8) *)
  Lemma rih_siteO_IP : forall F (d : DS) st m c (ws0 ws1 : word) (r32 : list byte)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c ->
    rw_cells psegs m (ac_sp F) [C8 ws0; C8 ws1; CB 32 r32] ->
    rih_cells_r2 m (d_t d) ->
    d_out_bytes d + 4 * 239 < 2^63 -> frm0 fc ->
    implM psegs (ZArmsGen.report_ihdr ps_so set_so_ps (s"hdr") d) st
      (rihOM F d c m (d_t d) P_IP_KEEP x8 x9 x18 x20 x21 x25 x26 x27 (rih_lines (d_t d)))
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 (wz PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31) FR (wz P_IP_RET_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI SW RC OBR FRM0.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (pconsts_basis F m BAND) as BAS.
    pose proof (proj1 (rw_cells_app psegs m (ac_sp F) [C8 ws0; C8 ws1] [CB 32 r32]) SW) as [SW2 SR].
    cbn [cells_size csize Nat.add] in SR. change (Z.of_nat 16) with 16 in SR.
    pose proof RC as RC0. destruct RC as (h & e & n & cc & emax & nmax & cmax & pad & IH & RCASE).
    pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH) as (IH0 & IH8 & IH16 & IH24 & IH32 & IH36 & IH40).
    unfold ZArmsGen.report_ihdr, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
    destruct (zt_ihdr (d_t d) =? 0) eqn:IZ.
    - (* ===== no header requested: straight to keep ===== *)
      try rewrite IZ in RCASE. subst h.
      apply implMD_ret.
      eapply (oip_r0 _ (ac_sp F) 0 m FR fc); [lia| intros X; exfalso; apply X; reflexivity| exact IH0| exact BAS| |].
      + intros _. apply evt_done.
        exists x1, x5, x6, x7, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
        unfold rih_lines. rewrite IZ. cbn [vnotes_d vnotes_vmc fold_left snd].
        split; [reflexivity|]. split; [exact FRM0|]. split; [reflexivity|]. split; [exact MI|]. split; [exact RC0|].
        split; [pose proof (rw_cells_merge psegs m (ac_sp F) [] [C8 ws0; C8 ws1; CB 32 r32] [] ltac:(rewrite app_nil_r; exact SW)) as J4;
                cbn [cells_size csize Nat.add app] in J4; eexists; exact J4|].
        split; [intros a Ha HC; split; [reflexivity| intros X; exact X]|].
        split; [apply munch_refl| apply wmono_refl].
      + intros NZ. exfalso. apply NZ. reflexivity.
    - (* ===== a header was requested ===== *)
      try rewrite IZ in RCASE.
      set (g := hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) in *.
      set (b := ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) in *.
      destruct RCASE as (H0 & H8 & HA & HI & GT & GTI & GX & GO & GXL & GH & GD & RT & RTI & RX & RO & RXL & RH & RD & BE & BN & BC).
      fold (rih_note_line g).
      assert (L0 : 1 <= zlength (rih_note_line g) <= 239) by (apply rih_note_line_len; lia).
      (* ---- the ihdr test, its alignment, the fields, the two stack words, the note ---- *)
      eapply implMD_bind with (Q1 := rihOM F d c m (d_t d) P_IP_RET_RIH x8 x9 x18 x20 x21 x25 x26 x27 [rih_note_line g]).
      { apply implM_prefix'.
        eapply (oip_r0 _ (ac_sp F) h m FR fc); [lia| intros _; exact H8| exact IH0| exact BAS| |].
        - intros HZ. exfalso. clear - HZ H0. lia.
        - intros _ z11.
          rewrite <- (Z.add_0_r h) in GT.
          eapply (oip_r1 _ (ac_sp F) h (Z_to_bv 64 (gzh_text g)) (Z_to_bv 64 (gzh_time g)) (Z_to_bv 64 (gzh_xflags g)) (Z_to_bv 64 (gzh_os g))
                    (Z_to_bv 64 (gzh_extra_len g)) (Z_to_bv 64 (gzh_hcrc g)) (Z_to_bv 64 (gzh_done g)) ws0 ws1 m FR fc);
            [lia| lia| lia| lia| exact MEMI| rewrite Z.add_0_r in GT; exact GT| exact GTI| exact GX| exact GO
            | exact GXL| exact GH| exact GD| exact SW2| ].
          intros m1 SW1 MU1 WM1 MI1. apply evt_done.
          rewrite !(sx32_small (gzh_done g)), !(sx32_small (gzh_text g)), !(sx32_small (gzh_xflags g)), !(sx32_small (gzh_os g)),
                  !(sx32_small (gzh_hcrc g)) in * by lia.
          (* the relation at m1 (the stores hit only the scratch band [SPF, SPF+16)) *)
          assert (V1 : VAT psegs m1 (ac_sp F + 504) c).
          { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
          assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
          assert (BAND1 : PCONSTS_any F m1)
            by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia
                                          | unfold P_BANDB_OFF; cbn; lia]).
          assert (MC1 : MemInvPc librep hp F d st m1 c).
          { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
              try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                        | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
            all: try (eapply arena_chain_blocks_of; exact CH).
            all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
            all: unfold zlength in *; lia. }
          assert (PR1 : presP F (WRI F) m m1).
          { eapply (presP_WRI F st LA LBL m m1 _); [exact HP| exact AOK| exact MU1| exact WM1|]. repeat constructor; cbn; lia. }
          assert (SR1 : rw_cells psegs m1 (ac_sp F + 16) [CB 32 r32]) by (eapply rw_cells_transport; [exact SR| exact MU1| exact WM1| cbn; lia]).
          assert (SC1 : exists scr' : list byte, rw_cells psegs m1 (ac_sp F) [CB 48 scr']).
          { pose proof (proj2 (rw_cells_app psegs m1 (ac_sp F) [C8 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g))); C8 (Z_to_bv 64 (gzh_hcrc g))] [CB 32 r32])
                          (conj SW1 SR1)) as J.
            pose proof (rw_cells_merge psegs m1 (ac_sp F) [] _ [] ltac:(rewrite app_nil_r; exact J)) as J4.
            cbn [cells_size csize Nat.add app] in J4. eexists. exact J4. }
          assert (RC1 : rih_cells_r2 m1 (d_t d)).
          { eapply rih_cells_transport; [exact RC0| exact MU1| exact WM1|]. unfold rih_wok. repeat constructor. cbn [fst snd]. lia. }
          eapply implM_mono.
          { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d st m1 c ZF_done (rih_note_line g)
                      [PA_s (s"hdr"); PA_i (gzh_done g); PA_i (gzh_text g); PA_lu (gzh_time g); PA_i (gzh_xflags g); PA_i (gzh_os g);
                       PA_u (gzh_extra_len g); PA_i (gzh_hcrc g)]
                      P_IP_HFMT [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g)); Z_to_bv 64 (gzh_hcrc g)] []).
            - exact AOK.
            - exact MC1.
            - apply rw_cells_nil17; lia.
            - cbn; lia.
            - exact A16.
            - unfold P_VNOTE_DEPTH_r2; lia.
            - change (u64s [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g)); Z_to_bv 64 (gzh_hcrc g)])
                with (cells_bytes [C8 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g))); C8 (Z_to_bv 64 (gzh_hcrc g))]).
              apply rw_cells_bytes_at; exact SW1.
            - vm_compute; reflexivity.
            - cbn [args_static_r2 arg_static_r2 app].
              split; [vm_compute; reflexivity|].
              split; [split; [lia| apply rih_mod64_mod32]|].
              split; [split; [lia| apply rih_mod64_mod32]|].
              split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
              split; [split; [lia| apply rih_mod64_mod32]|].
              split; [split; [lia| apply rih_mod64_mod32]|].
              split; [split; [lia| rewrite rih_sx32_mod32; apply Z.mod_small; lia]|].
              split; [split; [lia| apply rih_mod64_mod32]| exact I].
            - unfold rih_note_line, nl; apply A_rihL.zline_done; [unfold zlength; cbn; lia| lia| lia| lia| lia| lia| lia| lia].
            - vm_compute; reflexivity.
            - exact L0.
            - apply rih_note_line_bytes.
            - unfold zlength; cbn [length Z.of_nat]; lia.
            - lia.
            - exact FRM0. }
          cbv beta. intros r st2 ms2 PO.
          eapply (rihOM_step F d c m (d_t d) P_IP_RET_RIH x8 x9 x18 x20 x21 x25 x26 x27 [] [rih_note_line g]);
            [ exact AOK | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
            | exact RC1 | exact SC1 | exact PR1 | eapply munch_weaken; [| exact MU1]; unfold sub_fp, noteW_G_r2; cbn [outside]; intros; lia
            | exact WM1 | exact PO ]. }
      cbv beta. intros [] d1 st1 ms1 M1.
      (* ---- the extra buffer ---- *)
      eapply implMD_bind with (Q1 := rihOM F d c m (d_t d) P_IP_RIH_NAME x8 x9 x18 x20 x21 x25 x26 x27
                                       ([rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b))).
      { unfold rihOM in M1.
        destruct M1 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR1 & fc1 & m1
                        & -> & FRM01 & D1 & MC1 & RC1 & SC1 & PR1 & MU1 & WM1).
        cbn [snd] in D1. subst d1.
        pose proof RC1 as RC1c. destruct RC1c as (h1 & e1 & n1 & cp1 & em1 & nm1 & cm1 & pad1 & IH1 & RCASE1).
        try rewrite IZ in RCASE1.
        destruct RCASE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BE1 & _ & _).
        pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH1) as (_ & IE1 & _ & _ & IEM1 & _ & _).
        assert (OB1 : d_out_bytes (vnotes_d [rih_note_line g] d) + 239 < 2^63).
        { pose proof (vnotes_out_bytes [rih_note_line g] d ltac:(repeat constructor; lia)) as X. cbn [length Z.of_nat] in X. lia. }
        destruct (ib_extra b) as [le|] eqn:EB.
        - try rewrite EB in BE1. destruct BE1 as (EP & EBY & EF & ECAP & ELEN & EHA & EHI). subst em1.
          apply implM_prefix'.
          eapply (oip_r2 _ (ac_sp F) e1 (zlength le) m1 FR1 fc1);
            [unfold zlength in *; lia| intros _; unfold zlength in *; lia| exact IE1| exact IEM1| |].
          + intros EZ. exfalso. lia.
          + intros _. apply evt_done.
            eapply implM_mono.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) (vnotes_d [rih_note_line g] d) st1 m1
                        (vnotes_vmc [rih_note_line g] c) (s"  hdr_extra") le P_IP_XTAG e1 0 []);
                [ exact AOK | exact MC1 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
                | vm_compute; reflexivity | cbn; lia | lia | exact EF | exact EBY | lia | clear -EP EHA AH; unfold zlength in *; lia
                | exact OB1 | exact FRM01 ]. }
            cbv beta. intros r st2 ms2 PO.
            eapply (rihOM_step F d c m (d_t d) P_IP_RIH_NAME x8 x9 x18 x20 x21 x25 x26 x27 [rih_note_line g]);
              [ exact AOK | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
              | exact RC1 | exact SC1 | exact PR1 | exact MU1 | exact WM1 | exact PO ].
        - try rewrite EB in BE1. cbn [rih_buf_r2] in BE1. subst e1. apply implMD_ret.
          eapply (oip_r2 _ (ac_sp F) 0 em1 m1 FR1 fc1);
            [lia| intros X; exfalso; apply X; reflexivity| exact IE1| exact IEM1| |].
          + intros _. apply evt_done. unfold rihOM.
            exists ra, t0, t1, t2, a0, a1, a2, (Z_to_bv 64 0), a4, a5, a6, a7, t3, t4, t5, t6, FR1, fc1, m1.
            cbn [rih_opt]. rewrite app_nil_r.
            split; [reflexivity|]. split; [exact FRM01|]. split; [reflexivity|]. split; [exact MC1|].
            split; [exact RC1|]. split; [exact SC1|]. split; [exact PR1|]. split; [exact MU1| exact WM1].
          + intros NZ. exfalso. apply NZ. reflexivity. }
      cbv beta. intros [] d2 st2 ms2 M2.
      (* ---- the name buffer ---- *)
      eapply implMD_bind with (Q1 := rihOM F d c m (d_t d) P_IP_RIH_COMM x8 x9 x18 x20 x21 x25 x26 x27
                                       ([rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b) ++ rih_opt (s"  hdr_name") (ib_name b))).
      { unfold rihOM in M2.
        destruct M2 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2
                        & -> & FRM02 & D2 & MC2 & RC2 & SC2 & PR2 & MU2 & WM2).
        cbn [snd] in D2. subst d2.
        pose proof RC2 as RC2c. destruct RC2c as (h2 & e2 & n2 & cp2 & em2 & nm2 & cm2 & pad2 & IH2 & RCASE2).
        try rewrite IZ in RCASE2.
        destruct RCASE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BN2 & _).
        pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH2) as (_ & _ & IN2 & _ & _ & INM2 & _).
        set (LE := [rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b)) in *.
        assert (OB2 : d_out_bytes (vnotes_d LE d) + 239 < 2^63).
        { destruct (rih_opt_ok (s"  hdr_extra") (ib_extra b)) as [OF OL].
          pose proof (vnotes_out_bytes LE d ltac:(unfold LE; apply Forall_app; split; [repeat constructor; lia| exact OF])) as X.
          assert (LL : (length LE <= 2)%nat) by (unfold LE; rewrite length_app; cbn [length]; clear - OL; lia).
          clear - X LL OBR. lia. }
        destruct (ib_name b) as [ln|] eqn:EN.
        - try rewrite EN in BN2. destruct BN2 as (NP & NBY & NF & NCAP & NLEN & NHA & NHI). subst nm2.
          apply implM_prefix'.
          eapply (oip_r3 _ (ac_sp F) n2 (zlength ln) m2 FR2 fc2);
            [unfold zlength in *; lia| intros _; unfold zlength in *; lia| exact IN2| exact INM2| |].
          + intros EZ. exfalso. lia.
          + intros _. apply evt_done.
            eapply implM_mono.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) (vnotes_d LE d) st2 m2
                        (vnotes_vmc LE c) (s"  hdr_name") ln P_IP_NTAG n2 0 []);
                [ exact AOK | exact MC2 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
                | vm_compute; reflexivity | cbn; lia | lia | exact NF | exact NBY | lia | clear -NP NHA AH; unfold zlength in *; lia
                | exact OB2 | exact FRM02 ]. }
            cbv beta. intros r st3 ms3 PO.
            eapply (rihOM_step F d c m (d_t d) P_IP_RIH_COMM x8 x9 x18 x20 x21 x25 x26 x27 LE);
              [ exact AOK | unfold LE; rewrite <- app_assoc; reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
              | exact RC2 | exact SC2 | exact PR2 | exact MU2 | exact WM2 | exact PO ].
        - try rewrite EN in BN2. cbn [rih_buf_r2] in BN2. subst n2. apply implMD_ret.
          eapply (oip_r3 _ (ac_sp F) 0 nm2 m2 FR2 fc2);
            [lia| intros X; exfalso; apply X; reflexivity| exact IN2| exact INM2| |].
          + intros _. apply evt_done. unfold rihOM.
            exists ra, t0, t1, t2, a0, a1, a2, (Z_to_bv 64 0), a4, a5, a6, a7, t3, t4, t5, t6, FR2, fc2, m2.
            cbn [rih_opt]. rewrite app_nil_r. fold LE.
            split; [reflexivity|]. split; [exact FRM02|]. split; [reflexivity|]. split; [exact MC2|].
            split; [exact RC2|]. split; [exact SC2|]. split; [exact PR2|]. split; [exact MU2| exact WM2].
          + intros NZ. exfalso. apply NZ. reflexivity. }
      cbv beta. intros [] d3 st3 ms3 M3.
      (* ---- the comment buffer, then keep's call site ---- *)
      unfold rihOM in M3.
      destruct M3 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
                      & -> & FRM03 & D3 & MC3 & RC3 & SC3 & PR3 & MU3 & WM3).
      cbn [snd] in D3. subst d3.
      pose proof RC3 as RC3c. destruct RC3c as (h3 & e3 & n3 & cp3 & em3 & nm3 & cm3 & pad3 & IH3 & RCASE3).
      try rewrite IZ in RCASE3.
      destruct RCASE3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BC3).
      pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH3) as (_ & _ & _ & IC3 & _ & _ & ICM3).
      set (LN := [rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b) ++ rih_opt (s"  hdr_name") (ib_name b)) in *.
      assert (OB3 : d_out_bytes (vnotes_d LN d) + 239 < 2^63).
      { destruct (rih_opt_ok (s"  hdr_extra") (ib_extra b)) as [OF1 OL1]. destruct (rih_opt_ok (s"  hdr_name") (ib_name b)) as [OF2 OL2].
        pose proof (vnotes_out_bytes LN d ltac:(unfold LN; apply Forall_app; split; [repeat constructor; lia| apply Forall_app; split; assumption]))
          as X.
        assert (LL : (length LN <= 3)%nat) by (unfold LN; rewrite !length_app; cbn [length]; clear - OL1 OL2; lia).
        clear - X LL OBR. lia. }
      destruct (ib_comm b) as [lc|] eqn:EC.
      + try rewrite EC in BC3. destruct BC3 as (CP & CBY & CF & CCAP & CLEN & CHA & CHI). subst cm3.
        apply implM_prefix'.
        eapply (oip_r4 _ (ac_sp F) cp3 (zlength lc) m3 FR3 fc3);
          [unfold zlength in *; lia| intros _; unfold zlength in *; lia| exact IC3| exact ICM3| |].
        * intros EZ. exfalso. lia.
        * intros _. apply evt_done.
          eapply implM_mono.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) (vnotes_d LN d) st3 m3
                      (vnotes_vmc LN c) (s"  hdr_comm") lc P_IP_CTAG cp3 0 []);
              [ exact AOK | exact MC3 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
              | vm_compute; reflexivity | cbn; lia | lia | exact CF | exact CBY | lia | clear -CP CHA AH; unfold zlength in *; lia
              | exact OB3 | exact FRM03 ]. }
          cbv beta. intros r st4 ms4 PO.
          assert (LSE : rih_lines (d_t d) = LN ++ [firstn 239 (report_line (s"  hdr_comm") 0 lc)]).
          { unfold rih_lines. rewrite IZ. cbv zeta. change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b.
            change (hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) with g. rewrite EC. unfold LN. cbn [rih_opt]. rewrite <- !app_assoc. reflexivity. }
          rewrite LSE.
          eapply (rihOM_step F d c m (d_t d) P_IP_KEEP x8 x9 x18 x20 x21 x25 x26 x27 LN);
            [ exact AOK | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
            | exact RC3 | exact SC3 | exact PR3 | exact MU3 | exact WM3 | exact PO ].
      + try rewrite EC in BC3. cbn [rih_buf_r2] in BC3. subst cp3. apply implMD_ret.
        eapply (oip_r4 _ (ac_sp F) 0 cm3 m3 FR3 fc3);
          [lia| intros X; exfalso; apply X; reflexivity| exact IC3| exact ICM3| |].
        * intros _. apply evt_done.
          assert (LSE : rih_lines (d_t d) = LN).
          { unfold rih_lines. rewrite IZ. cbv zeta. change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b.
            change (hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) with g. rewrite EC. unfold LN. cbn [rih_opt]. rewrite !app_nil_r. reflexivity. }
          rewrite LSE. unfold rihOM.
          exists ra, t0, t1, t2, a0, a1, a2, (Z_to_bv 64 0), a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
          split; [reflexivity|]. split; [exact FRM03|]. split; [reflexivity|]. split; [exact MC3|].
          split; [exact RC3|]. split; [exact SC3|]. split; [exact PR3|]. split; [exact MU3| exact WM3].
        * intros NZ. exfalso. apply NZ. reflexivity.
  Qed.

  (** the note site's D-state is DU PA_model's (text-identical definitions) *)
  Lemma vnote_d_r2_eq : forall f l (d : DS), vnote_d_r2 f l d = PA_model.vnote_d f l d.
  Proof. reflexivity. Qed.
  (** the D-state and V across a list of lines (l.1710-1738,    ) *)
  Lemma vnotes_d_dinv_IP : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
    d_out_bytes d + 239 * Z.of_nat (length ls) < 2^63 -> dinv d -> dinv (vnotes_d ls d).
  Proof.
    induction ls as [|l ls IH]; intros d FL OB DI; [exact DI|].
    inversion FL as [|l' ls' L1 FL']; subst. unfold vnotes_d in *. cbn [fold_left].
    cbn [length] in OB. rewrite Nat2Z.inj_succ in OB. pose proof (Nat2Z.is_nonneg (length ls)) as LN.
    pose proof (zlength_nonneg' l) as Z0.
    apply IH; [exact FL'| rewrite vnote_d_out_bytes; lia| try rewrite vnote_d_r2_eq; apply vnote_d_dinv; [exact L1| lia| exact DI]].
  Qed.
  Lemma vnote_d_pcfeU : forall l (d : DS), d_pc (vnote_d_r2 true l d) = d_pc d /\ d_fe (vnote_d_r2 true l d) = d_fe d
                                          /\ d_h (vnote_d_r2 true l d) = d_h d.
  Proof. intros l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; repeat split. Qed.
  Lemma vnotes_d_mf_IP : forall ls (d d0 : DS) k, mf k d0 d -> 0 <= k -> Forall (fun l => zlength l <= 239) ls -> d_pc d <= d_fe d ->
    mf (k + Z.of_nat (length ls)) d0 (vnotes_d ls d).
  Proof.
    induction ls as [|l ls IH]; intros d d0 k MF K0 FL PC.
    - cbn [length Z.of_nat]. rewrite Z.add_0_r. exact MF.
    - inversion FL as [|l' ls' L1 FL']; subst. unfold vnotes_d in *. cbn [fold_left length].
      replace (k + Z.of_nat (S (length ls))) with ((k + 1) + Z.of_nat (length ls)) by lia.
      pose proof (vnote_d_pcfeU l d) as (P1 & F1 & _).
      apply IH; [eapply mf_trans; [exact MF| try rewrite vnote_d_r2_eq; apply vnote_d_mf; [exact L1| exact PC]| exact K0| lia]| lia| exact FL'
                | rewrite P1, F1; exact PC].
  Qed.
  Lemma vnotes_d_pcfe_IP : forall ls (d : DS), d_pc (vnotes_d ls d) = d_pc d /\ d_fe (vnotes_d ls d) = d_fe d /\ d_h (vnotes_d ls d) = d_h d.
  Proof.
    induction ls as [|l ls IH]; intros d; [repeat split|]. unfold vnotes_d in *. cbn [fold_left].
    destruct (IH (vnote_d_r2 true l d)) as (P1 & F1 & H1). destruct (vnote_d_pcfeU l d) as (P2 & F2 & H2).
    rewrite P1, F1, H1, P2, F2, H2. repeat split.
  Qed.
  Lemma vnotes_vmc_pws_IP : forall ls c, pws (vnotes_vmc ls c) = pws c.
  Proof.
    induction ls as [|l ls IH]; intros c; [reflexivity|]. unfold vnotes_vmc in *. cbn [fold_left]. rewrite IH.
    unfold pws, vnote_vmc_f_r2. reflexivity.
  Qed.
  Lemma rih_lines_ok_IP : forall m t, rih_cells_r2 m t ->
    Forall (fun l => zlength l <= 239) (rih_lines t) /\ (length (rih_lines t) <= 4)%nat.
  Proof.
    intros m t RC. destruct RC as (h & e & n & cc & emax & nmax & cmax & pad & IH & RCASE).
    unfold rih_lines. destruct (zt_ihdr t =? 0) eqn:IZ; [split; [constructor| cbn; lia]|].
    try rewrite IZ in RCASE. cbv zeta in *.
    destruct RCASE as (H0 & H8 & HA & HI & GT & GTI & GX & GO & GXL & GH & GD & RT & RTI & RX & RO & RXL & RH & RD & BE & BN & BC).
    pose proof (rih_note_line_len (hd_lookup (zt_heads t) (zt_ihdr t)) RTI RXL) as L0.
    destruct (rih_opt_ok (s"  hdr_extra") (ib_extra (ib_lookup (zt_ibufs t) (zt_ihdr t)))) as [OF1 OL1].
    destruct (rih_opt_ok (s"  hdr_name") (ib_name (ib_lookup (zt_ibufs t) (zt_ihdr t)))) as [OF2 OL2].
    destruct (rih_opt_ok (s"  hdr_comm") (ib_comm (ib_lookup (zt_ibufs t) (zt_ihdr t)))) as [OF3 OL3].
    split.
    - apply Forall_app; split; [constructor; [lia| constructor]|]. apply Forall_app; split; [exact OF1|]. apply Forall_app; split; assumption.
    - rewrite !length_app. cbn [length]. lia.
  Qed.

  (** the scratch bands after report_ihdr: band 1 from the site, the other four kept (they lie off WRI) *)
  Lemma pscratch_rebuild1 : forall F m m', pscratch F m -> presP F (WRI F) m m' ->
    (exists scr' : list byte, rw_cells psegs m' (ac_sp F) [CB 48 scr']) -> pscratch F m'.
  Proof.
    intros F m m' (_ & (sc2 & S2) & (sc3 & S3) & (hl & S4) & (loc & S5)) PR S1. unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exact S1|].
    split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]];
      (eapply rw_cells_presP_offW; [eassumption| exact PR| lia|]);
      intros a Ha X; unfold WRI, winVP, P_V_OFF in X; cbn [cells_size csize Nat.add] in Ha; lia.
  Qed.

  (** 11-15 P_infpushO.v l.1019 KEEP_CUR_INF: the DU site                                          (      ) *)
  Hypothesis keep_cur_infO_stmt_r2 : keep_cur_infO_stmt_r2_stmt librep hp.

  (** PHASE J, target_run+0x10e8: keep(V, K_RAW, sc_out, produced) (oip_s8 + KEEP_CUR_INF), then target_run+0x10fc: the four
      cursors cleared (oip_s9, over the site's clear conjunct: the slot may have been evicted by keep's dsl_hput), the result
      in s10, the accounting exit. Model: [keep K_RAW produced ;;; ret (rc_ok ? DSL_OK : DSL_LIBERR)] (ZArmsGen.v l.701-702);
      11-15 P_infpushO.v l.2780-2967 *)
  Lemma ip_phJ : forall F (d dJ : DS) (m0 mJ : MEM) (st : PState) (cJ : vmc) (kJ : Z) (slot : N) (hnv : Z) (z : zstrm)
      (ist : inflate_state) (out : list Z) (sout rcv : Z)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dJ st mJ cJ -> pscratch F mJ -> presP F (winArmP F) m0 mJ -> dinv dJ -> d_pc dJ <= d_fe dJ ->
    mf kJ d dJ -> 0 <= kJ -> 239 * kJ <= ARM_OUT_MAX -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h dJ) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
    rw_cells psegs mJ AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] -> 0 <= sout < 2^64 ->
    bytes_at psegs mJ sout (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcv < 2^31 ->
    implM psegs (bindD (keepD raw_malloc raw_free K_RAW out)
                       (fun _ => retD (if ((rcv =? 0) || (rcv =? 1))%bool then DSL_OK else DSL_LIBERR)) dJ) st
      (fun pr s' ms' => implM psegs (accountD (Z.of_N 20) (fst pr) (snd pr)) s' (ARMPOST F d m0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (zlength out)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
               (wz P_FNV_BASIS) (wz rcv) (wz 20) (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) x26
               (wz (nthN slot (pws cJ) 0)) x28 x29 x30 x31) FR (wz P_IP_KEEP) fc None mJ (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK MC PS PR DI PC MFJ KJ0 KJM FC SLT NTH SOC SOR OB OBY OLEN RCR.
    destruct (ip_strm_facts F dJ st mJ cJ slot hnv z ist AOK MC SLT NTH)
      as (PV0 & PVT & PVA & _ & (LAs & LBLs & errvs & bs & _ & HPs & INBs & BS1 & BS2 & _)).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* sc_out is the scratch_ok's second payload: sout = A2 + 16 in block (p2, A2, 16400) *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI8 SCr]. cbn [cells_size csize Nat.add] in SCr. change (Z.of_nat 8) with 8 in SCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCr) as [SO8 _]. clear SCr.
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
    assert (SOE : sout = A2 + 16).
    { assert (E := rw_cells_C8_eqU mJ (PDSL_STATICS + 8 + 8) _ _ SO8 ltac:(unfold PDSL_STATICS; exact SOC)).
      apply (f_equal (@bv_unsigned 64)) in E. rewrite !unsigned_lit in E by lia. lia. }
    subst sout.
    set (pv := nthN slot (pws cJ) 0) in *.
    unfold wz.
    (* ==== +0x10e8: ld a2,16(s8) ; add a0,sp,504 ; li a1,1 ; mv a3,s0 ; jal keep ==== *)
    apply implM_prefix'.
    eapply (oip_s8 _ (ac_sp F) (A2 + 16) mJ FR fc); [lia| exact SOC|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (keep_cur_infO_stmt_r2 F dJ st mJ cJ LA LBL errv K_RAW out (A2 + 16) (p2, A2, 16400) slot z ist hnv pv);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO
              | exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST
              | exact DI| exact PC| (left; reflexivity)| exact OBY| (unfold zlength in *; lia)| exact OB| exact IN2L
              | (cbn [blk_addr blk_size fst snd]; lia)| (cbn [blk_addr blk_size fst snd]; unfold zlength in *; lia)
              | (rewrite unsigned_lit by (unfold P_IP_RET_KEEP; lia); vm_compute; reflexivity)| exact FC| exact SLT| exact NTH
              | reflexivity| idtac]. }
    intros u dK st' ms' PO.
    destruct PO as (ra & t0 & t1 & t2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c' & -> & FC'
                    & MC2 & PRV & DI2 & MF2 & _ & (ni & ai & no & ao & CUR) & CL).
    apply implMD_ret. cbn [fst snd].
    rewrite (ret_pc_even P_IP_RET_KEEP) by (unfold P_IP_RET_KEEP; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12
                       & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    destruct CUR as (C0 & C8 & C24 & C32). rewrite Z.add_0_r in C0.
    (* ==== +0x10fc: the four clears ; s10 := result ; s4 := 8 ; s11 := 1 ; j +0x2944 ==== *)
    eapply (oip_s9 _ (ac_sp F) pv rcv _ _ _ _ m' FR' fc'); [lia| lia| lia| exact MEMI2| exact C0| exact C8| exact C24| exact C32|].
    intros m'' z10 MU WM MI'' D0 D8 D24 D32.
    destruct (CL m'' (munch_cur4 _ _ _ MU) WM MI'') as [MC3 PRV3].
    { unfold zs_curwR. rewrite Z.add_0_r. split; [exact D0|]. split; [exact D8|]. split; [exact D24| exact D32]. }
    assert (PS' : pscratch F m'').
    { eapply (pscratch_frame F m' m'' _ (pscratch_presP_VP F mJ m' PS PRV) MU WM).
      apply Forall_cons; [cbn [fst snd]; right; right; right; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; right; right; right; left; lia| apply Forall_nil]. }
    assert (PR' : presP F (winArmP F) m0 m'').
    { eapply presP_trans; [exact PR|]. eapply presP_weakenU; [exact (winVP_arm F)| exact PRV3]. }
    assert (AF : arm_frame d dK).
    { eapply mf_arm_frame; [eapply mf_trans; [exact MFJ| exact MF2| exact KJ0| lia]| lia]. }
    replace (Z_to_bv 64 (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1))
      with (wz (if ((rcv =? 0) || (rcv =? 1))%bool then DSL_OK else DSL_LIBERR))
      by (destruct ((rcv =? 0) || (rcv =? 1))%bool; reflexivity).
    eapply (ip_exit F d dK m0 m'' st' c' _ ra t0 t1 t2 _ x9 z10 b1 b2 b3 b4 b5 b6 b7 x18 t3 t4 t5 t6 FR' fc').
    unfold acct_pre.
    split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
    split; [destruct ((rcv =? 0) || (rcv =? 1))%bool; unfold DSL_OK, DSL_LIBERR; lia|].
    split; [cbn; lia|]. split; [exact MC3|]. split; [exact PS'|]. split; [exact PR'|]. split; [exact DI2|].
    split; [exact AF| exact FC'].
  Qed.

  (** 11-15 P_infpushO.v l.2789 note_msg_siteO (PA_notemsg.v:117): the DU site                                      (      ) *)
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.

  (** the window [noteW_G_r2 F sp] (sp <= SPF) misses the sc_out cell and every heap byte (the stack floor lies above ATOP) *)
  Lemma noteW_off_heap : forall F sp A n, pactx_ok F -> sp <= ac_sp F + 16 -> 0 <= n -> A + n <= ATOP ->
    (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A) -> disjoint_from (noteW_G_r2 F sp) A n.
  Proof.
    intros F sp A n AOK SP N0 HA HI. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *. apply rih_disjoint. cbv delta [noteW_G_r2] beta. unfold P_V_OFF.
    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; lia.
  Qed.
  Lemma noteW_off_scout : forall F sp, pactx_ok F -> sp <= ac_sp F + 16 -> disjoint_from (noteW_G_r2 F sp) AddrU.d_sc_out 8.
  Proof.
    intros F sp AOK SP. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *. apply rih_disjoint. cbv delta [noteW_G_r2] beta. unfold P_V_OFF.
    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; lia.
  Qed.

  (** PHASE H, target_run+0x1020 (back from note_counters): note_msg(V, s) (oip_s7 + du/note_msg_siteO_r2), report_ihdr
      (rih_siteO_IP), then PHASE J. Model: [note_msg z' ;;; report_ihdr "hdr" ;;; keep K_RAW produced ;;; ret ..]
      (ZArmsGen.v l.699-702); 11-15 P_infpushO.v l.2785-2900 *)
  Lemma ip_phH : forall F (d dH : DS) (m0 mH : MEM) (st : PState) (cH : vmc) (kH : Z) (slot : N) (hnv : Z) (z : zstrm)
      (ist : inflate_state) (out : list Z) (sout rcv : Z)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dH st mH cH -> pscratch F mH -> presP F (winArmP F) m0 mH -> dinv dH -> d_pc dH <= d_fe dH ->
    mf kH d dH -> 0 <= kH -> 239 * (kH + 5) <= ARM_OUT_MAX -> d_out_bytes dH + 5 * 239 < 2^63 -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h dH) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
    rw_cells psegs mH AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] -> 0 <= sout < 2^64 -> sout + zlength out <= ATOP ->
    (sout + zlength out <= AddrU.img_lo \/ AddrU.img_hi <= sout) ->
    bytes_at psegs mH sout (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcv < 2^31 ->
    implM psegs (bindD (ZArmsGen.note_msg ps_so set_so_ps z)
                  (fun _ => bindD (ZArmsGen.report_ihdr ps_so set_so_ps (s"hdr"))
                  (fun _ => bindD (keepD raw_malloc raw_free K_RAW out)
                  (fun _ => retD (if ((rcv =? 0) || (rcv =? 1))%bool then DSL_OK else DSL_LIBERR)))) dH) st
      (fun pr s' ms' => implM psegs (accountD (Z.of_N 20) (fst pr) (snd pr)) s' (ARMPOST F d m0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (zlength out)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (wz rcv) (wz 20) (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) x26
               (wz (nthN slot (pws cH) 0)) x28 x29 x30 x31) FR (wz P_IP_RET_CNT) fc None mH (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK MC PS PR DI PC MFH KH0 KHM OBH FC SLT NTH SOC SOR SOA SOI OBY OB OLEN RCR.
    destruct (ip_strm_facts F dH st mH cH slot hnv z ist AOK MC SLT NTH) as (PV0 & PVT & PVA & _ & _).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX).
    destruct (LR_INF_MSG _ _ _ _ _ _ _ _ _ st (ac_lb F) LR HP SLT NTH) as (ma & ZM & MSGC & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (pv := nthN slot (pws cH) 0) in *.
    unfold wz.
    (* ==== +0x1020: add a0,sp,504 ; mv a1,s11 ; jal note_msg ==== *)
    apply implM_prefix'. eapply (oip_s7 _ (ac_sp F) mH FR fc). apply evt_done.
    eapply implMD_bind.
    { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F dH st mH cH z pv ma);
        [exact AOK| exact MC| exact ZM| exact MSGC| exact PVA| lia| lia| lia| exact FC]. }
    intros u d1 st1 ms1 PO.
    destruct PO as (t0 & t1 & t2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & FR1 & fc1 & m1 & -> & FC1 & D1E & MC1
                    & _ & PR1 & MU1 & WM1).
    cbn [snd] in D1E, MC1. subst d1.
    rewrite (ret_pc_even P_IP_RET_MSG) by (unfold P_IP_RET_MSG; lia).
    set (l1 := nm_lineP_r2 z) in *.
    assert (LL1 : zlength l1 <= 239) by (subst l1; unfold nm_lineP_r2; destruct (zs_msg z =? MSG_NULL);
                                        [vm_compute; discriminate| unfold zlength; rewrite length_firstn; lia]).
    set (dm := vnote_d_r2 true l1 dH) in *.
    set (cm := vnote_vmc_f_r2 true l1 cH (zlength l1) (vnote_emitted_r2 cH (zlength l1))) in *.
    assert (PWSm : pws cm = pws cH) by (subst cm; unfold pws, vnote_vmc_f_r2; reflexivity).
    destruct (vnote_d_pcfeU l1 dH) as (PCm & FEm & Hm).
    assert (OBm : d_out_bytes dm = d_out_bytes dH + zlength l1) by (subst dm; apply vnote_d_out_bytes).
    (* the scratch band, the sc_out cell, the output bytes at m1 *)
    assert (PS1 : pscratch F m1) by exact (pscratch_presP_VP F mH m1 PS PR1).
    pose proof PS1 as ((scr & SB1) & _).
    pose proof (rw_cells_split_CB psegs m1 (ac_sp F) [] 48 scr [] [8; 8; 32]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    pose proof (rw_cells_cb_words m1 (ac_sp F) [] 1 _ _ SBs) as SBw. cbn [zcells zjunks app map firstn skipn] in SBw.
    pose proof (rw_cells_cb_words m1 (ac_sp F) [_] 1 _ _ SBw) as SBw2. cbn [zcells zjunks app map firstn skipn] in SBw2.
    assert (SOC1 : rw_cells psegs m1 AddrU.d_sc_out [C8 (Z_to_bv 64 sout)]).
    { eapply rw_cells_transport; [exact SOC| exact MU1| exact WM1|]. apply noteW_off_scout; [exact AOK| lia]. }
    assert (OBY1 : bytes_at psegs m1 sout (to_bytes out)).
    { eapply bytes_at_transport; [exact OBY| exact MU1|]. rewrite to_bytes_length. fold (zlength out).
      apply noteW_off_heap; [exact AOK| lia| unfold zlength; lia| exact SOA| exact SOI]. }
    (* ==== +0x102c .. +0x10e8: report_ihdr ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1 & REL1 & WF1 & BAND1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21
                       & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1 & AUX1).
    pose proof (LR_RIH _ _ _ _ _ _ _ LR1 HP1) as RC1.
    assert (TD : d_t dm = d_t dH) by (subst dm; apply vnote_d_t).
    eapply implMD_bind.
    { eapply (rih_siteO_IP F dm st1 m1 cm _ _ _ (Z_to_bv 64 P_IP_RET_MSG) t0 t1 t2 _ x9 b0 b1 b2 b3 b4 b5 b6 b7 x18 x19
                (Z_to_bv 64 rcv) (Z_to_bv 64 20) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255)
                (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 (Z_to_bv 64 pv) t3 t4 t5 t6 FR1 fc1);
        [exact AOK| exact MC1| exact SBw2| exact RC1| lia| exact FC1]. }
    intros u2 dJ st2 ms2 RO.
    destruct RO as (ra & s0' & s1' & s2' & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR2 & fc2 & m2 & -> & FC2
                    & DJE & MC2 & RC2 & SC2 & PR2 & MU2 & WM2).
    cbn [snd] in DJE, MC2. subst dJ.
    rewrite TD in *.
    destruct (rih_lines_ok_IP m1 (d_t dH) RC1) as [RLF RLL].
    set (ls := rih_lines (d_t dH)) in *.
    destruct (vnotes_d_pcfe_IP ls dm) as (PC2 & FE2 & H2).
    assert (PWS2 : pws (vnotes_vmc ls cm) = pws cH) by (rewrite vnotes_vmc_pws_IP; exact PWSm).
    assert (DIm : dinv dm) by (subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_dinv; [exact LL1| lia| exact DI]).
    assert (DI2 : dinv (vnotes_d ls dm)) by (apply vnotes_d_dinv_IP; [exact RLF| lia| exact DIm]).
    assert (MFm : mf (kH + 1) d dm).
    { eapply mf_trans; [exact MFH| subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_mf; [exact LL1| exact PC]| exact KH0| lia]. }
    assert (MF2 : mf (kH + 1 + Z.of_nat (length ls)) d (vnotes_d ls dm)).
    { apply vnotes_d_mf_IP; [exact MFm| lia| exact RLF| rewrite PCm, FEm; exact PC]. }
    assert (SOC2 : rw_cells psegs m2 AddrU.d_sc_out [C8 (Z_to_bv 64 sout)]).
    { eapply rw_cells_transport; [exact SOC1| exact MU2| exact WM2|]. apply noteW_off_scout; [exact AOK| lia]. }
    assert (OBY2 : bytes_at psegs m2 sout (to_bytes out)).
    { eapply bytes_at_transport; [exact OBY1| exact MU2|]. rewrite to_bytes_length. fold (zlength out).
      apply noteW_off_heap; [exact AOK| lia| unfold zlength; lia| exact SOA| exact SOI]. }
    assert (PS2 : pscratch F m2) by (eapply pscratch_rebuild1; [exact PS1| exact PR2| exact SC2]).
    assert (PR02 : presP F (winArmP F) m0 m2).
    { eapply presP_trans; [eapply presP_trans; [exact PR| eapply presP_weakenU; [exact (winVP_arm F)| exact PR1]]|].
      eapply presP_weakenU; [exact (WRI_arm F)| exact PR2]. }
    assert (NTH2 : nthN slot (d_h (vnotes_d ls dm)) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}).
    { rewrite H2. subst dm. rewrite Hm. exact NTH. }
    replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws (vnotes_vmc ls cm)) 0)) by (rewrite PWS2; reflexivity).
    eapply (ip_phJ F d (vnotes_d ls dm) m0 m2 st2 (vnotes_vmc ls cm) (kH + 1 + Z.of_nat (length ls)) slot hnv z ist out sout rcv);
      [exact AOK| exact NOK| exact NLE| exact NSK| exact MC2| exact PS2| exact PR02| exact DI2| rewrite PC2, FE2, PCm, FEm; exact PC
      | exact MF2| lia| lia| exact FC2| exact SLT| exact NTH2| exact SOC2| exact SOR| exact OBY2| exact OB| exact OLEN| exact RCR].
  Qed.

  (** the counters line (11-15 P_infpushO.v l.537-549 nc_line / nc_line_len,    ; = du/note_counters_siteA_r2's inline line) *)
  Definition nc_line (z : zstrm) : list Z :=
    s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
    ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl.
  Lemma nc_line_len : forall z, 1 <= zlength (nc_line z) <= 239.
  Proof.
    intros z. unfold nc_line, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
    pose proof (udecZ_length (zs_total_in z)) as L1. pose proof (udecZ_length (zs_total_out z)) as L2.
    pose proof (P_fr_mut2.hexw_length 8 (zs_adler z)) as L3. pose proof (sdecZ_length (zs_data_type z)) as L4.
    cbv delta [DslBytes.byte] in L1, L2, L3, L4.
    generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
    generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
    repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
  Qed.

  (** 11-15 P_infpushO.v l.1008-1013 SREP_INF_CNT_P: the DU theme file du/LibRepCurInf_r2.v; the UBSan-only call site of
      note_counters (11-15 D17b/DU/Sp/A_notecnt.v l.72): du/note_counters_siteA_r2.v (      ) *)
  Hypothesis LibRepCur_inf_cnt_r2 : LibRepCur_inf_cnt_r2_stmt librep hp.
  Hypothesis note_counters_siteA_r2 : note_counters_siteA_r2_stmt.

  (** PHASE G, target_run+0x1014 (back from the report): note_counters(V, s) (oip_s6 + du/note_counters_siteA_r2), then
      PHASE H. 11-15 P_infpushO.v l.2716-2785 (plain: inline) / U_infpush (UBSan: the call) *)
  Lemma ip_phG : forall F (d dG : DS) (m0 mG : MEM) (st : PState) (cG : vmc) (kG : Z) (slot : N) (hnv : Z) (z : zstrm)
      (ist : inflate_state) (out : list Z) (sout rcv : Z)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dG st mG cG -> pscratch F mG -> presP F (winArmP F) m0 mG -> dinv dG -> d_pc dG <= d_fe dG ->
    mf kG d dG -> 0 <= kG -> 239 * (kG + 6) <= ARM_OUT_MAX -> d_out_bytes dG + 6 * 239 < 2^63 -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h dG) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
    rw_cells psegs mG AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] -> 0 <= sout < 2^64 -> sout + zlength out <= ATOP ->
    (sout + zlength out <= AddrU.img_lo \/ AddrU.img_hi <= sout) ->
    bytes_at psegs mG sout (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcv < 2^31 ->
    implM psegs (bindD (ZArmsGen.note_counters ps_so set_so_ps z)
                  (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps z)
                  (fun _ => bindD (ZArmsGen.report_ihdr ps_so set_so_ps (s"hdr"))
                  (fun _ => bindD (keepD raw_malloc raw_free K_RAW out)
                  (fun _ => retD (if ((rcv =? 0) || (rcv =? 1))%bool then DSL_OK else DSL_LIBERR))))) dG) st
      (fun pr s' ms' => implM psegs (accountD (Z.of_N 20) (fst pr) (snd pr)) s' (ARMPOST F d m0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (zlength out)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (wz rcv) (wz 20) (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) x26
               (wz (nthN slot (pws cG) 0)) x28 x29 x30 x31) FR (wz P_IP_RET_REPORT) fc None mG (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK MC PS PR DI PC MFG KG0 KGM OBG FC SLT NTH SOC SOR SOA SOI OBY OB OLEN RCR.
    assert (HPS : h_p (nthN slot (d_h dG) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
    destruct (ip_strm_facts F dG st mG cG slot hnv z ist AOK MC SLT NTH) as (PV0 & PVT & PVA & _ & _).
    pose proof (LibRepCur_inf_cnt_r2 F dG st mG cG slot z ist AOK MC SLT HPS) as CNT.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (pv := nthN slot (pws cG) 0) in *.
    unfold wz.
    (* ==== +0x1014: add a0,sp,504 ; mv a1,s11 ; jal note_counters ==== *)
    apply implM_prefix'. eapply (oip_s6 _ (ac_sp F) mG FR fc). apply evt_done.
    eapply implMD_bind.
    { eapply (note_counters_siteA_r2 librep hp LR_FRAME LR_VM TW F dG st mG cG z pv);
        [exact AOK| exact MC| exact CNT| exact PVA| lia| lia| lia| exact FC]. }
    intros u d1 st1 ms1 PO.
    destruct PO as (t0 & t1 & t2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & FR1 & fc1 & m1 & -> & FC1 & D1E & MC1
                    & _ & PR1 & MU1 & WM1).
    cbn [snd] in D1E, MC1. subst d1.
    rewrite (ret_pc_even P_IP_RET_CNT) by (unfold P_IP_RET_CNT; lia).
    change (s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
            ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl) with (nc_line z) in *.
    pose proof (nc_line_len z) as LLc.
    set (dm := vnote_d_r2 true (nc_line z) dG) in *.
    set (cm := vnote_vmc_f_r2 true (nc_line z) cG (zlength (nc_line z)) (vnote_emitted_r2 cG (zlength (nc_line z)))) in *.
    assert (PWSm : pws cm = pws cG) by (subst cm; unfold pws, vnote_vmc_f_r2; reflexivity).
    destruct (vnote_d_pcfeU (nc_line z) dG) as (PCm & FEm & Hm).
    assert (OBm : d_out_bytes dm = d_out_bytes dG + zlength (nc_line z)) by (subst dm; apply vnote_d_out_bytes).
    assert (DIm : dinv dm) by (subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_dinv; [lia| lia| exact DI]).
    assert (MFm : mf (kG + 1) d dm).
    { eapply mf_trans; [exact MFG| subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_mf; [lia| exact PC]| exact KG0| lia]. }
    assert (SOC1 : rw_cells psegs m1 AddrU.d_sc_out [C8 (Z_to_bv 64 sout)]).
    { eapply rw_cells_transport; [exact SOC| exact MU1| exact WM1|]. apply noteW_off_scout; [exact AOK| lia]. }
    assert (OBY1 : bytes_at psegs m1 sout (to_bytes out)).
    { eapply bytes_at_transport; [exact OBY| exact MU1|]. rewrite to_bytes_length. fold (zlength out).
      apply noteW_off_heap; [exact AOK| lia| unfold zlength; lia| exact SOA| exact SOI]. }
    assert (NTHm : nthN slot (d_h dm) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite Hm; exact NTH).
    replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws cm) 0)) by (rewrite PWSm; reflexivity).
    eapply (ip_phH F d dm m0 m1 st1 cm (kG + 1) slot hnv z ist out sout rcv);
      [exact AOK| exact NOK| exact NLE| exact NSK| exact MC1| exact (pscratch_presP_VP F mG m1 PS PR1)
      | eapply presP_trans; [exact PR| eapply presP_weakenU; [exact (winVP_arm F)| exact PR1]]
      | exact DIm| rewrite PCm, FEm; exact PC| exact MFm| lia| lia| lia| exact FC1| exact SLT| exact NTHm| exact SOC1| exact SOR
      | exact SOA| exact SOI| exact OBY1| exact OB| exact OLEN| exact RCR].
  Qed.

  (** PHASE F, target_run+0xff8 (back from the push line's note): report(V, "inf_push", rc, sc_out, produced) (oip_s5 +
      du/report_siteGP_r2), then PHASE G. 11-15 P_infpushO.v l.2677-2716 *)
  Lemma ip_phF : forall F (d dF : DS) (m0 mF : MEM) (st : PState) (cF : vmc) (kF : Z) (slot : N) (hnv : Z) (z : zstrm)
      (ist : inflate_state) (out : list Z) (sout rcv : Z)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dF st mF cF -> pscratch F mF -> presP F (winArmP F) m0 mF -> dinv dF -> d_pc dF <= d_fe dF ->
    mf kF d dF -> 0 <= kF -> 239 * (kF + 7) <= ARM_OUT_MAX -> d_out_bytes dF + 7 * 239 < 2^63 -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h dF) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
    rw_cells psegs mF AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] -> 0 < sout < 2^64 -> sout + zlength out <= ATOP ->
    (sout + zlength out <= AddrU.img_lo \/ AddrU.img_hi <= sout) ->
    bytes_at psegs mF sout (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcv < 2^31 ->
    implM psegs (bindD (zreport ps_so set_so_ps (s"inf_push") rcv out)
                  (fun _ => bindD (ZArmsGen.note_counters ps_so set_so_ps z)
                  (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps z)
                  (fun _ => bindD (ZArmsGen.report_ihdr ps_so set_so_ps (s"hdr"))
                  (fun _ => bindD (keepD raw_malloc raw_free K_RAW out)
                  (fun _ => retD (if ((rcv =? 0) || (rcv =? 1))%bool then DSL_OK else DSL_LIBERR)))))) dF) st
      (fun pr s' ms' => implM psegs (accountD (Z.of_N 20) (fst pr) (snd pr)) s' (ARMPOST F d m0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (zlength out)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (wz rcv) (wz 20) (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) x26
               (wz (nthN slot (pws cF) 0)) x28 x29 x30 x31) FR (wz P_IP_RET_NOTE) fc None mF (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK MC PS PR DI PC MFF KF0 KFM OBF FC SLT NTH SOC SOR SOA SOI OBY OB OLEN RCR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (pv := nthN slot (pws cF) 0) in *.
    unfold wz.
    (* ==== +0xff8: ld a3,16(s8) ; auipc ; add a1 = tag ; add a0,sp,504 ; mv a2,s4 ; mv a4,s0 ; jal dsl_report ==== *)
    apply implM_prefix'. eapply (oip_s5 _ (ac_sp F) sout mF FR fc); [lia| exact SOC|]. apply evt_done.
    eapply implMD_bind.
    { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) dF st mF cF (s"inf_push") out P_IP_RFMT sout rcv []);
        [ exact AOK | exact MC | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | vm_compute; reflexivity | cbn; lia | exact RCR | exact OB | exact OBY | lia | unfold zlength in *; lia
        | lia | exact FC ]. }
    intros u d1 st1 ms1 PO.
    destruct PO as (t0 & t1 & t2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & FR1 & fc1 & m1 & -> & FC1 & D1E & MC1
                    & _ & PR1 & MU1 & WM1).
    cbn [snd] in D1E, MC1. subst d1.
    rewrite (ret_pc_even P_IP_RET_REPORT) by (unfold P_IP_RET_REPORT; lia).
    set (lr := firstn 239 (report_line (s"inf_push") rcv out)) in *.
    assert (LLr : zlength lr <= 239) by (subst lr; unfold zlength; rewrite length_firstn; lia).
    set (dm := vnote_d_r2 true lr dF) in *.
    set (cm := vnote_vmc_f_r2 true lr cF (zlength lr) (vnote_emitted_r2 cF (zlength lr))) in *.
    assert (PWSm : pws cm = pws cF) by (subst cm; unfold pws, vnote_vmc_f_r2; reflexivity).
    destruct (vnote_d_pcfeU lr dF) as (PCm & FEm & Hm).
    assert (OBm : d_out_bytes dm = d_out_bytes dF + zlength lr) by (subst dm; apply vnote_d_out_bytes).
    assert (DIm : dinv dm)
      by (subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_dinv;
          [subst lr; cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite length_firstn; lia| lia| exact DI]).
    assert (MFm : mf (kF + 1) d dm).
    { eapply mf_trans; [exact MFF| subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_mf;
                        [subst lr; cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite length_firstn; lia| exact PC]| exact KF0| lia]. }
    assert (SOC1 : rw_cells psegs m1 AddrU.d_sc_out [C8 (Z_to_bv 64 sout)]).
    { eapply rw_cells_transport; [exact SOC| exact MU1| exact WM1|]. apply noteW_off_scout; [exact AOK| lia]. }
    assert (OBY1 : bytes_at psegs m1 sout (to_bytes out)).
    { eapply bytes_at_transport; [exact OBY| exact MU1|]. rewrite to_bytes_length. fold (zlength out).
      apply noteW_off_heap; [exact AOK| lia| unfold zlength; lia| exact SOA| exact SOI]. }
    assert (NTHm : nthN slot (d_h dm) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite Hm; exact NTH).
    replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws cm) 0)) by (rewrite PWSm; reflexivity).
    eapply (ip_phG F d dm m0 m1 st1 cm (kF + 1) slot hnv z ist out sout rcv);
      [exact AOK| exact NOK| exact NLE| exact NSK| exact MC1| exact (pscratch_presP_VP F mF m1 PS PR1)
      | eapply presP_trans; [exact PR| eapply presP_weakenU; [exact (winVP_arm F)| exact PR1]]
      | exact DIm| rewrite PCm, FEm; exact PC| exact MFm| lia| lia| lia| exact FC1| exact SLT| exact NTHm| exact SOC1| lia
      | exact SOA| exact SOI| exact OBY1| exact OB| exact OLEN| exact RCR].
  Qed.

  (** the push line (11-15 P_infpushO.v l.165-185 ipush_line / ipush_line_len / ipush_line_bytes,    ) *)
  Definition ipush_line (wb flush inn cap rcz left : Z) : list Z :=
    s"inf_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
    ++ s" rc=" ++ sdecZ rcz ++ s" left=" ++ udecZ left ++ nl.
  Lemma ipush_line_len : forall wb flush inn cap rcz left, 1 <= zlength (ipush_line wb flush inn cap rcz left) <= 239.
  Proof.
    intros wb flush inn cap rcz left. unfold ipush_line, zlength, nl. cbv delta [DslBytes.byte].
    pose proof (sdecZ_length wb) as L1. pose proof (sdecZ_length flush) as L2. pose proof (udecZ_length inn) as L3.
    pose proof (udecZ_length cap) as L4. pose proof (sdecZ_length rcz) as L5. pose proof (udecZ_length left) as L6.
    cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
    generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
    generalize dependent (udecZ cap). generalize dependent (sdecZ rcz). generalize dependent (udecZ left). intros.
    repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
  Qed.
  Lemma ipush_line_bytes : forall wb flush inn cap rcz left, Forall (fun ch => 0 <= ch < 256) (ipush_line wb flush inn cap rcz left).
  Proof.
    intros. unfold ipush_line, nl.
    repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
  Qed.

  (** PHASE E, target_run+0xfb0 (back from inflate, the model's hd_put_sync and hstore done): the overflow check's second
      half, produced, the push line (oip_s4 + du/note_siteG_r2), then PHASE F. 11-15 P_infpushO.v l.2594-2677 *)
  Lemma ip_phE : forall F (d dE : DS) (m0 mE : MEM) (st : PState) (cE : vmc) (kE : Z) (slot : N) (hnv : Z) (z : zstrm)
      (ist : inflate_state) (out : list Z) (sout rcv tp nin oc ain aout flv : Z)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dE st mE cE -> pscratch F mE -> presP F (winArmP F) m0 mE -> dinv dE -> d_pc dE <= d_fe dE ->
    mf kE d dE -> 0 <= kE -> 239 * (kE + 8) <= ARM_OUT_MAX -> d_out_bytes dE + 8 * 239 < 2^63 -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h dE) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
    rw_cells psegs mE AddrU.d_sc_out [C8 (Z_to_bv 64 sout)] -> 0 < sout < 2^64 -> sout + zlength out <= ATOP ->
    (sout + zlength out <= AddrU.img_lo \/ AddrU.img_hi <= sout) ->
    bytes_at psegs mE sout (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcv < 2^31 -> 0 < tp < 2^64 -> 0 <= nin <= 8192 -> 0 <= aout <= oc -> oc <= 16384 -> zlength out = oc - aout ->
    0 <= ain < 2^32 -> 0 <= flv <= 6 -> 0 <= hnv < 2^64 ->
    rw_cells psegs mE (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)] ->
    rw_cells psegs mE (nthN slot (pws cE) 0 + 8) [C4 (Z_to_bv 64 ain)] ->
    rw_cells psegs mE (nthN slot (pws cE) 0 + 32) [C4 (Z_to_bv 64 aout)] ->
    implM psegs (bindD (znote ps_so set_so_ps (ipush_line (DslZlib.WB_OF hnv) flv nin oc rcv ain))
                  (fun _ => bindD (zreport ps_so set_so_ps (s"inf_push") rcv out)
                  (fun _ => bindD (ZArmsGen.note_counters ps_so set_so_ps z)
                  (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps z)
                  (fun _ => bindD (ZArmsGen.report_ihdr ps_so set_so_ps (s"hdr"))
                  (fun _ => bindD (keepD raw_malloc raw_free K_RAW out)
                  (fun _ => retD (if ((rcv =? 0) || (rcv =? 1))%bool then DSL_OK else DSL_LIBERR))))))) dE) st
      (fun pr s' ms' => implM psegs (accountD (Z.of_N 20) (fst pr) (snd pr)) s' (ARMPOST F d m0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz tp) (wz nin) (wz rcv) x11 x12 x13 x14 x15 x16 x17
               (wz oc) (wz flv) x20 (wz 20) (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) x26
               (wz (nthN slot (pws cE) 0)) x28 x29 x30 x31) FR (wz P_IP_RET_INF) fc None mE (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK MC PS PR DI PC MFE KE0 KEM OBE FC SLT NTH SOC SOR SOA SOI OBY OB OLEN RCR TPR NIR
      AOR OCR OUTE AIR FLR HNR HN AI AO.
    destruct (ip_strm_facts F dE st mE cE slot hnv z ist AOK MC SLT NTH) as (PV0 & PVT & PVA & _ & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (pv := nthN slot (pws cE) 0) in *.
    unfold wz.
    (* ==== +0xfb0: bnez s0 ; mv s4,a0 ; the push line's arguments ; jal dsl_note ==== *)
    apply implM_prefix'.
    eapply (oip_s4 _ (ac_sp F) pv tp hnv nin oc ain aout flv (Z_to_bv 64 rcv) mE FR fc); [lia| lia| lia| lia| lia| lia| lia| lia| lia| lia
      | exact HN| exact AI| exact AO|].
    apply evt_done.
    assert (WBR : -64 <= DslZlib.WB_OF hnv < 192)
      by (unfold DslZlib.WB_OF, DslZlib.WB_BIAS; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; change (2^8) with 256;
          pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)); lia).
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) dE st mE cE ZF_inf_push_wb
                (ipush_line (DslZlib.WB_OF hnv) flv nin oc rcv ain)
                [PA_i (DslZlib.WB_OF hnv); PA_i flv; PA_lu nin; PA_lu oc; PA_i rcv; PA_lu ain] P_IP_FMT [] []).
      - exact AOK.
      - exact MC.
      - apply rw_cells_nil17; lia.
      - cbn; lia.
      - exact A16.
      - unfold P_VNOTE_DEPTH_r2; lia.
      - cbn [u64s map app]. apply bytes_at_nil; lia.
      - vm_compute; reflexivity.
      - cbn [args_static_r2 arg_static_r2 app].
        split; [split; [lia| apply rih_mod64_mod32]|].
        split; [split; [lia| apply rih_mod64_mod32]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| apply rih_mod64_mod32]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]| exact I].
      - unfold ipush_line, nl; apply A_ipushL.zline_inf_push; lia.
      - vm_compute; reflexivity.
      - apply ipush_line_len.
      - apply ipush_line_bytes.
      - unfold zlength; cbn [length Z.of_nat]; lia.
      - lia.
      - exact FC. }
    intros u d1 st1 ms1 PO.
    destruct PO as (t0 & t1 & t2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & FR1 & fc1 & m1 & -> & FC1 & D1E & MC1
                    & _ & PR1 & MU1 & WM1).
    cbn [snd] in D1E, MC1. subst d1.
    rewrite (ret_pc_even P_IP_RET_NOTE) by (unfold P_IP_RET_NOTE; lia).
    set (lp := ipush_line (DslZlib.WB_OF hnv) flv nin oc rcv ain) in *.
    pose proof (ipush_line_len (DslZlib.WB_OF hnv) flv nin oc rcv ain) as LLp. fold lp in LLp.
    set (dm := vnote_d_r2 true lp dE) in *.
    set (cm := vnote_vmc_f_r2 true lp cE (zlength lp) (vnote_emitted_r2 cE (zlength lp))) in *.
    assert (PWSm : pws cm = pws cE) by (subst cm; unfold pws, vnote_vmc_f_r2; reflexivity).
    destruct (vnote_d_pcfeU lp dE) as (PCm & FEm & Hm).
    assert (OBm : d_out_bytes dm = d_out_bytes dE + zlength lp) by (subst dm; apply vnote_d_out_bytes).
    assert (DIm : dinv dm) by (subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_dinv; [lia| lia| exact DI]).
    assert (MFm : mf (kE + 1) d dm).
    { eapply mf_trans; [exact MFE| subst dm; try rewrite vnote_d_r2_eq; apply vnote_d_mf; [lia| exact PC]| exact KE0| lia]. }
    assert (SOC1 : rw_cells psegs m1 AddrU.d_sc_out [C8 (Z_to_bv 64 sout)]).
    { eapply rw_cells_transport; [exact SOC| exact MU1| exact WM1|]. apply noteW_off_scout; [exact AOK| lia]. }
    assert (OBY1 : bytes_at psegs m1 sout (to_bytes out)).
    { eapply bytes_at_transport; [exact OBY| exact MU1|]. rewrite to_bytes_length. fold (zlength out).
      apply noteW_off_heap; [exact AOK| lia| unfold zlength; lia| exact SOA| exact SOI]. }
    assert (NTHm : nthN slot (d_h dm) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite Hm; exact NTH).
    replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws cm) 0)) by (rewrite PWSm; reflexivity).
    replace (Z_to_bv 64 (oc - aout)) with (Z_to_bv 64 (zlength out)) by (rewrite OUTE; reflexivity).
    eapply (ip_phF F d dm m0 m1 st1 cm (kE + 1) slot hnv z ist out sout rcv);
      [exact AOK| exact NOK| exact NLE| exact NSK| exact MC1| exact (pscratch_presP_VP F mE m1 PS PR1)
      | eapply presP_trans; [exact PR| eapply presP_weakenU; [exact (winVP_arm F)| exact PR1]]
      | exact DIm| rewrite PCm, FEm; exact PC| exact MFm| lia| lia| lia| exact FC1| exact SLT| exact NTHm| exact SOC1| exact SOR
      | exact SOA| exact SOI| exact OBY1| exact OB| exact OLEN| exact RCR].
  Qed.

  (* ==================================================================== *)
  (** ** the inflate step's D-state facts (11-15 P_infpushO.v l.486-650, restated by    )            *)
  (* ==================================================================== *)
  Lemma implMD_hd_put_syncU : forall {B} (id : Z) (h : GzHeader.gz_header) (k : unit -> MD PState bptr zt zobj B) (d : DS) st Q ms,
    implM psegs (k tt (inflate_siteP_r2.hd_put_sync_d_r2 id h d)) st Q ms ->
    implM psegs (bindD (ZArmsGen.hd_put_sync id h) k d) st Q ms.
  Proof.
    intros B id h k d st Q ms H. unfold ZArmsGen.hd_put_sync, inflate_siteP_r2.hd_put_sync_d_r2 in *.
    destruct (id =? 0).
    - eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, d) /\ s' = st /\ ms' = ms).
      + apply implMD_ret. apply evt_done. auto.
      + intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
    - set (t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)) in *.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t (sd_t d t1) (zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h)))) /\ s' = st /\ ms' = ms).
      + unfold ZArmsGen.hd_put.
        eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d t1) /\ s' = st /\ ms' = ms).
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
        * intros [] d' s' ms' (E & -> & ->). injection E as ->. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget.
          apply implMD_pure_bind. cbn [fst snd]. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tput.
          apply implMD_modify. apply evt_done. split; [reflexivity| auto].
      + intros [] d' s' ms' (E & -> & ->). injection E as ->.
        replace (sd_t (sd_t d t1) (zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h))))
          with (sd_t d (zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h)))) by (destruct d; reflexivity).
        exact H.
  Qed.

  Lemma nodup_app_intro20 : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
  Proof.
    intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
    - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
    - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
  Qed.
  Lemma ids_ok_grant20 : forall (nb bl : list (N * (bptr * Z))) n0 n, ids_ok bl n0 -> n0 <= n ->
    (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) -> ids_ok (nb ++ bl) n.
  Proof.
    intros nb bl n0 n [FA ND] Hn HB NDb. split.
    - apply Forall_app. split.
      + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
      + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
    - rewrite map_app. apply nodup_app_intro20; [exact NDb| exact ND|].
      intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
      rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
  Qed.
  Lemma dinv_hookS : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
  Proof.
    intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
    constructor; cbn; try assumption.
    destruct W; constructor; cbn; try assumption; lia.
  Qed.
  Lemma mf_hookS : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
    mf k d (sd_alloc_n (sd_blocks d bl) n).
  Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
  Lemma dinv_sd_t20 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
  Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
  Lemma mf_sd_t20 : forall k (d0 d : DS) t, mf k d0 d -> mf 0 d (sd_t d t).
  Proof.
    intros k d0 d t F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
    destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
  Qed.
  Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
    dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
    dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
  Proof.
    intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
    apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
  Qed.

  (** the scratch bands around the hn word SPF+264 (want_inf's out-cell, inside band 4): bands 1, 2, 3, 5 kept off a window
      [W] that covers at most V and the hn word; band 4 = the hn word and the 232 bytes after it (11-15 P_infpushO.v l.1835) *)
  Lemma pscratch_hnU : forall F m m' (W : Z -> Prop) (w : word) (h2 : list byte),
    pscratch F m -> presP F W m m' -> (forall a, W a -> winVP F a \/ (ac_sp F + 264 <= a < ac_sp F + 272)) ->
    rw_cells psegs m' (ac_sp F + 264) [C8 w] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] -> pscratch F m'.
  Proof.
    intros F m m' W w h2 ((scr & S1) & (sc2 & S2) & (sc3 & S3) & _ & (loc & S5)) PR HW HN SH.
    assert (OFF : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ winVP F a /\ ~ (ac_sp F + 264 <= a < ac_sp F + 272)) ->
              rw_cells psegs m' A cs).
    { intros A cs H LA HA. eapply rw_cells_presP_offW; [exact H| exact PR| exact LA|].
      intros a Ha X. destruct (HA a Ha) as [N1 N2]. destruct (HW a X); contradiction. }
    unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr; apply OFF; [exact S1| lia| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold winVP, P_V_OFF; lia]|].
    split; [exists sc2; apply OFF; [exact S2| lia| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold winVP, P_V_OFF; lia]|].
    split; [exists sc3; apply OFF; [exact S3| lia| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold winVP, P_V_OFF; lia]|].
    split; [| exists loc; apply OFF; [exact S5| lia| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold winVP, P_V_OFF; lia]].
    assert (SH' : rw_cells psegs m' (ac_sp F + 272) [CB 232 h2]).
    { apply OFF; [exact SH| lia| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold winVP, P_V_OFF; lia]. }
    pose proof (proj2 (rw_cells_app psegs m' (ac_sp F + 264) [C8 w] [CB 232 h2])) as J.
    cbn [cells_size csize Nat.add app] in J. change (Z.of_nat 8) with 8 in J. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in J by lia.
    pose proof (rw_cells_merge psegs m' (ac_sp F + 264) [] [C8 w; CB 232 h2] [] ltac:(rewrite app_nil_r; exact (J (conj HN SH')))) as J4.
    cbn [cells_size csize Nat.add app] in J4. eexists. exact J4.
  Qed.

  (** 11-15 P_infpushO.v l.1005 Z20 (R4: dsl.c fa6ddf48 l.1350-1381 = ZArmsGen.op_inf_push); l.991 WI, l.1003 STAGE,
      l.1015 ZI_INFLATE (+ HEAD_PUT_SYNC l.1016, SREP_INF_CUR and SREP_INF_CUR_FRAME): the DU sites du/want_inf_site_stmtO_r2.v, du/stage_siteP_stmt_r2.v,
      du/inflate_siteP_r2.v (      ) *)
  Hypothesis Z20 : zstepD 20%N = ZArmsGen.op_inf_push raw_malloc raw_free ps_so set_so_ps.
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis inflate_siteP_r2 : inflate_siteP_r2.inflate_siteP_r2_stmt librep hp.

  (** the model's two operand reads against the three dsl_u8 reads (11-15: PA_a26.bounded_sim + u8_sim, l.1947-1955; UBSan
      r2: dsl_u16 is two out-of-line dsl_u8 calls) *)
  Lemma ip_reads_sim : forall (PAY CFG : Z) (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    Z.of_N (fst (boundedD SC_OUT d)) = (u8_val c (to_bytes (d_prog d)) + 256 * u8_val (ip_v1 c) (to_bytes (d_prog d))) mod 16385
    /\ fst (choiceD 5 (snd (boundedD SC_OUT d))) = (Z.to_N (u8_val (ip_v2 c) (to_bytes (d_prog d))) mod 5)%N
    /\ vm_rel hp PAY CFG (snd (choiceD 5 (snd (boundedD SC_OUT d)))) (ip_v3 c)
    /\ vm_wf (snd (choiceD 5 (snd (boundedD SC_OUT d))))
    /\ dkeep d (snd (choiceD 5 (snd (boundedD SC_OUT d)))).
  Proof.
    intros PAY CFG d c R W.
    destruct (u8_sim hp PAY CFG d c R W) as (E1 & R1 & W1 & K1).
    destruct (u8_sim hp PAY CFG _ _ R1 W1) as (E2 & R2 & W2 & K2).
    destruct (u8_sim hp PAY CFG _ _ R2 W2) as (E3 & R3 & W3 & K3).
    pose proof K1 as (KP1 & _). pose proof K2 as (KP2 & _).
    pose proof (u8_val_range c (to_bytes (d_prog d))) as RA.
    pose proof (u8_val_range (set_pc c (u8_pc c)) (to_bytes (d_prog d))) as RB.
    unfold boundedD, u16D, choiceD, ip_v1, ip_v2, ip_v3 in *.
    destruct (u8D d) as [a d1] eqn:U1. cbn [fst snd] in *.
    destruct (u8D d1) as [b d2] eqn:U2. cbn [fst snd] in *.
    destruct (u8D d2) as [cb d3] eqn:U3. cbn [fst snd] in *.
    rewrite KP1 in E2. rewrite KP2, KP1 in E3.
    replace (if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) with SC_OUT by (vm_compute; reflexivity).
    cbn [fst snd].
    split; [| split; [rewrite E3; reflexivity| split; [exact R3| split; [exact W3| eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| exact K3]]]]]].
    rewrite N2Z.inj_mod by lia. rewrite Z2N.id by lia. rewrite E1, E2. reflexivity.
  Qed.

  (** hd_get: a pure read of the header table (11-15 P_infpushO.v l.1032 implMD_hd_getIP,    ) *)
  Lemma implMD_hd_getU : forall {B} (id : Z) (k : gz_header -> MD PState bptr zt zobj B) (d : DS) st Q ms,
    implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
  Proof.
    intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
  Qed.

  Lemma implMD_bind_cpsU : forall {A B} (mm : MD PState bptr zt zobj A) (k : A -> MD PState bptr zt zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun pr s' ms' => implM psegs (k (fst pr) (snd pr)) s' Q ms') ms -> implM psegs (bindD mm k d) st Q ms.
  Proof. intros A B mm k d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.

  (** the three operand reads are a 0-graded frame keeping dinv (11-15 P_infpushO.v l.1947-1955; PA_model.u8D_prstep) *)
  Lemma ip_reads_mf : forall (d : DS), dinv d -> d_pc d <= d_fe d ->
    mf 0 d (snd (choiceD 5 (snd (boundedD SC_OUT d)))) /\ dinv (snd (choiceD 5 (snd (boundedD SC_OUT d)))).
  Proof.
    intros d DI PC. unfold boundedD, u16D, choiceD.
    pose proof (u8D_prstep d) as P1. destruct (u8D d) as [a d1] eqn:U1. cbn [fst snd] in P1 |- *.
    pose proof (prstep_mf _ _ P1 PC) as M1. pose proof (prstep_dinv _ _ P1 PC DI) as D1. pose proof (mf_pcfe _ _ _ M1) as C1.
    pose proof (u8D_prstep d1) as P2. destruct (u8D d1) as [b d2] eqn:U2. cbn [fst snd] in P2 |- *.
    pose proof (prstep_mf _ _ P2 C1) as M2. pose proof (prstep_dinv _ _ P2 C1 D1) as D2. pose proof (mf_pcfe _ _ _ M2) as C2.
    pose proof (u8D_prstep d2) as P3. destruct (u8D d2) as [cb d3] eqn:U3. cbn [fst snd] in P3 |- *.
    split; [| exact (prstep_dinv _ _ P3 C2 D2)].
    replace 0 with (0 + 0 + 0) by reflexivity.
    eapply mf_trans; [eapply mf_trans; [exact M1| exact M2| lia| lia]| exact (prstep_mf _ _ P3 C2)| lia| lia].
  Qed.

  (** the scratch tail of a scratch_ok decomposition (ArmStmtP.scratch_ok: LA0 ++ [b4; b3; b2; b1]) is its last three blocks *)
  Lemma scr_tail_last4 : forall (LA LA0 : list block) b4 b3 b2 b1, LA = LA0 ++ [b4; b3; b2; b1] -> scr_tail LA = [b3; b2; b1].
  Proof.
    intros LA LA0 b4 b3 b2 b1 ->. unfold scr_tail. rewrite length_app. cbn [length].
    replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
    rewrite skipn_app. assert (E0 : skipn (length LA0 + 1) LA0 = []) by (apply skipn_all2; lia). rewrite E0.
    replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
  Qed.

  (** the five flush values lie in [Z_NO_FLUSH, Z_TREES] (ZArmsGen.v l.674) *)
  Lemma inf_flushes_rangeU : forall n, Z_NO_FLUSH <= ZArmsGen.inf_flushes n <= Z_TREES.
  Proof.
    intros n. unfold ZArmsGen.inf_flushes. rewrite nthN_nth.
    destruct (N.to_nat n) as [|[|[|[|[|k]]]]]; cbn [nth]; cbv [Z_NO_FLUSH Z_SYNC_FLUSH Z_FINISH Z_BLOCK Z_TREES]; try lia.
    destruct k; cbn [nth]; lia.
  Qed.

  (** hstore: one modify of the slot table (ZArmsGen.v l.80-81; 11-15 P_infpushO.v l.1040 implMD_hstoreIP,    ) *)
  Lemma implMD_hstoreU : forall {B} slot kind (o : zobj) n (k : unit -> MD PState bptr zt zobj B) (d : DS) st Q ms,
    implM psegs (k tt (sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))) st Q ms ->
    implM psegs (bindD (ZArmsGen.hstore slot kind o n) k d) st Q ms.
  Proof.
    intros B slot kind o n k d st Q ms H. unfold ZArmsGen.hstore.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))
                                                    /\ s' = st /\ ms' = ms).
    - try unfold DslPrimD.modify. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  Qed.

  (** the D-state after inflate's lift, hd_put_sync and hstore (11-15 P_infpushO.v l.486-650,    ) *)
  Lemma ip_dE_facts : forall k (d d4 d' : DS) (nb : list (N * (bptr * Z))) (id : Z) (hd : gz_header) (slot : N) (o : zobj) (hnv : Z),
    dinv d4 -> mf k d d4 -> 0 <= k ->
    d' = sd_alloc_n (sd_blocks d4 (nb ++ d_blocks d4)) (d_alloc_n d') ->
    d_alloc_n d4 <= d_alloc_n d' <= d_alloc_n d4 + 2 -> d_alloc_n d' < 2^31 ->
    (forall b, In b (map fst nb) -> d_alloc_n d4 <= Z.of_N b < d_alloc_n d') -> List.NoDup (map fst nb) ->
    lib_payload (Some o) = true -> 0 <= hnv < 2^64 -> (slot < 16)%N ->
    let d2 := inflate_siteP_r2.hd_put_sync_d_r2 id hd d' in
    let dE := sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some o; h_n := hnv |}) in
    dinv dE /\ mf (k + 2) d dE /\ d_pc dE <= d_fe dE
    /\ nthN slot (d_h dE) h_empty = {| h_kind := K_INF; h_p := Some o; h_n := hnv |}.
  Proof.
    intros k d d4 d' nb id hd slot o hnv DI4 MF4 K0 E' AN ANB BI ND LP HNR SLT d2 dE.
    pose proof (mf_pcfe _ _ _ MF4) as PC4.
    assert (DI' : dinv d').
    { rewrite E'. apply dinv_hookS; [exact DI4| | lia].
      eapply ids_ok_grant20; [exact (di_ids _ DI4)| lia| exact BI| exact ND]. }
    assert (MF' : mf 2 d4 d') by (rewrite E'; apply mf_hookS; [lia| exact PC4| lia]).
    assert (DI2 : dinv d2).
    { unfold d2, inflate_siteP_r2.hd_put_sync_d_r2. destruct (id =? 0); [exact DI'| apply dinv_sd_t20; exact DI']. }
    assert (MF2 : mf 0 d' d2).
    { unfold d2, inflate_siteP_r2.hd_put_sync_d_r2. destruct (id =? 0).
      - apply mf_refl; [lia| exact (mf_pcfe _ _ _ MF')].
      - exact (mf_sd_t20 _ _ _ _ MF'). }
    pose proof (mf_pcfe _ _ _ MF2) as PC2.
    assert (MFE : mf 0 d2 dE) by (apply sd_h_mf; exact PC2).
    assert (DIE : dinv dE) by (apply hstore_dinv; [exact DI2| exact LP| unfold K_INF; lia| exact HNR]).
    split; [exact DIE|]. split.
    - replace (k + 2) with (k + 2 + 0 + 0) by lia.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF4| exact MF'| exact K0| lia]| exact MF2| lia| lia]| exact MFE| lia| lia].
    - split; [exact (mf_pcfe _ _ _ MFE)|].
      assert (HE : d_h dE = set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some o; h_n := hnv |}) by (unfold dE; destruct d2; reflexivity).
      rewrite HE, nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. rewrite (vw_h_len _ (di_wf _ DI2)). lia.
  Qed.

  (** one cell carried across a footprint that misses it (the footprints of the live branch: V's words, sc_in's payload, the
      stack below SPF, the stream's cursor cells) *)
  Local Ltac ip_tr H MU WM :=
    eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold P_V_OFF, STAGE_DEPTHP, PDSL_STATICS; lia].

  (** a proposition lia does not open (     a disjunction kept out of every lia call but the one that needs it) *)
  Definition ip_hide (Pr : Prop) : Prop := Pr.

  (** PHASE C, target_run+0xeec (back from stage_bytes; 11-15 P_infpushO.v l.1940-2240): the model's two reads and hd_get
      against the three dsl_u8 calls (oip_s2), the clamp / choice / cursor stores (oip_s3, LibRepCur_inf4_frame_r2), inflate
      (du/inflate_siteP_r2), the model's hd_put_sync and hstore, then PHASE E. Model: ZArmsGen.v l.684-703 after the stage. *)
  Lemma ip_phC : forall F (d d2 d3 : DS) (m0 m2 m3 : MEM) (st : PState) (c2 c3 : vmc) (slot : N) (hnv : Z) (z : zstrm)
      (ist : inflate_state) (inb : list Z) (pv A1 A2 : Z) (LA LBL : list block) (b : block)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    d_alloc_n d + 64 < 2^31 -> d_out_bytes d + 239 * 64 < 2^62 ->
    MemInvPc librep hp F d3 st m3 c3 -> pscratch F m3 -> presP F (winArmP F) m0 m3 -> dinv d3 -> mf 1 d d3 -> frm0 fc ->
    mv_h c3 = mv_h c2 -> nthN slot (pws c2) 0 = pv -> 0 < pv < 2^64 -> (slot < 16)%N ->
    nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} -> 0 <= hnv < 2^64 ->
    rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)] ->
    rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] ->
    rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] ->
    munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176);
           (A1 + 16, A1 + 16 + 8192); (ac_sp F - STAGE_DEPTHP, ac_sp F)] m2 m3 -> wmono psegs m2 m3 ->
    rblock_range A1 8208 -> rblock_range A2 16400 ->
    bytes_at psegs m3 (A1 + 16) (to_bytes inb) -> Forall (fun ch => 0 <= ch < 256) inb -> zlength inb <= 8192 ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m2 -> In b LA -> rblock_range (blk_addr b) (blk_size b) ->
    blk_addr b + 16 <= pv -> pv + 112 <= blk_addr b + blk_size b ->
    (A1 + 16 + 8192 <= blk_addr b \/ blk_addr b + blk_size b <= A1 + 16) ->
    implM psegs
      (bindD (dsl_bounded Lz SC_OUT) (fun oc =>
       bindD (dsl_choice 5) (fun fl =>
       bindD (ZArmsGen.hd_get (is_head ist)) (fun hd =>
       bindD (zliftD raw_malloc raw_free req_fa G0
                (fun hk => InflateHead.inflate_hm ivar_16 hk ist {| zc_input := inb; zc_avail_out := Z.of_N oc; zc_strm := z |}
                             (ZArmsGen.inf_flushes fl) hd))
         (fun x => let '(st', zr, hd') := x in
          bindD (ZArmsGen.hd_put_sync (is_head ist) hd') (fun _ =>
          bindD (ZArmsGen.hstore slot K_INF (ZO_inf (zr_strm zr) st') hnv) (fun _ =>
          bindD (znote ps_so set_so_ps (ipush_line (DslZlib.WB_OF hnv) (ZArmsGen.inf_flushes fl) (zlength inb) (Z.of_N oc)
                                          (zr_rc zr) (zlength inb - zr_consumed zr))) (fun _ =>
          bindD (zreport ps_so set_so_ps (s"inf_push") (zr_rc zr) (zr_output zr)) (fun _ =>
          bindD (ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr)) (fun _ =>
          bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr)) (fun _ =>
          bindD (ZArmsGen.report_ihdr ps_so set_so_ps (s"hdr")) (fun _ =>
          bindD (keepD raw_malloc raw_free K_RAW (zr_output zr)) (fun _ =>
          retD (if ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool then DSL_OK else DSL_LIBERR))))))))))))) d3) st
      (fun pr s' ms' => implM psegs (accountD (Z.of_N 20) (fst pr) (snd pr)) s' (ARMPOST F d m0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (zlength inb)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 (wz 20) (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) x26
               (wz pv) x28 x29 x30 x31) FR (wz P_IP_RET_STAGE) fc None m3 (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK RM2 RM3 MC3 PS3 PRA3 DI3 MF03 FC EH3 PWSL PVP SLT NTH3 HNR N2 SI8 SO8 MU3 WM3 RB1 RB2
      DICTB3 IBY ILEN HP2 INb RBb LB1 LB2 SEPI.
    (*      lia runs in this context, so the disjunctive range facts stay folded (rblock_range, ip_hide) and are opened only
       inside the sentence that uses one; every arithmetic premise of a big call is its own assert *)
    pose proof AOK as (_ & CE & ALO & AAB & AB47 & _). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof RB1 as (Y1 & _ & Y3 & Y4 & _). pose proof RB2 as (X1 & _ & X3 & X4 & _). pose proof RBb as (Z1 & _ & Z3 & Z4 & _).
    assert (SEPH : ip_hide (A1 + 16 + 8192 <= blk_addr b \/ blk_addr b + blk_size b <= A1 + 16)) by exact SEPI. clear SEPI.
    assert (SPI : AddrU.img_hi <= ac_sp F) by lia. assert (SPB : ac_sp F + 1312 <= 2^64) by lia.
    pose proof (zlength_nonneg' inb) as ZL0.
    (* the invariant at m3 opened; the read precondition *)
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    pose proof (u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & _).
    pose proof REL3 as (F13 & _).
    assert (PB3 : u8ro psegs m3 (mv_prog c3) (to_bytes (d_prog d3))) by (unfold u8ro; rewrite F13; exact PAY3).
    (* the cells of the call across the stage footprint *)
    assert (SI83 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))])
      by (pose proof RB1 as (_ & _ & _ & _ & Y5); ip_tr SI8 MU3 WM3).
    assert (SO83 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))])
      by (pose proof RB1 as (_ & _ & _ & _ & Y5); ip_tr SO8 MU3 WM3).
    assert (HN3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by ip_tr N2 MU3 WM3.
    clear SI8 SO8 N2.
    (* ==== the model's reads: oc <- dsl_bounded SC_OUT ;; fl <- dsl_choice 5 ;; hd <- hd_get (is_head ist) ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_bounded Lz SC_OUT) (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta.
    apply implMD_hd_getU. cbv beta.
    destruct (ip_reads_sim (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (EOC & EFL & R4 & W4 & K34).
    destruct (ip_reads_mf d3 DI3 (mf_pcfe _ _ _ MF03)) as (MF34 & DI4).
    set (d4 := snd (choiceD 5 (snd (boundedD SC_OUT d3)))) in *.
    set (ocN := fst (boundedD SC_OUT d3)) in *.
    set (flN := fst (choiceD 5 (snd (boundedD SC_OUT d3)))) in *.
    set (P := to_bytes (d_prog d3)) in *.
    assert (MF04 : mf 1 d d4).
    { replace 1 with (1 + 0) by reflexivity. eapply mf_trans; [exact MF03| exact MF34| exact Z.le_0_1| exact (Z.le_refl 0)]. }
    pose proof (mf_alloc_n _ _ _ MF04) as AN4.
    (* ==== +0xeec: s1 := the staged count ; the three dsl_u8 calls ==== *)
    apply implM_prefix'.
    eapply (oip_s2 _ (ac_sp F) c3 P m3 FR fc); [exact SPI| exact SPB| exact V3| exact PB3| exact MEMI3| exact PRE3|].
    intros m4 u11 u12 u13 V4 PB4 MI4 MU34 WM34.
    assert (BAND4 : PCONSTS_any F m4).
    { eapply pconsts_transport; [exact BAND3| exact MU34| exact WM34| | |]; cbn; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; repeat split; lia. }
    assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU34| exact WM34| cbn; lia]).
    pose proof K34 as (KP4 & KC4 & KF4 & KH4 & KT4 & KA4 & KB4 & KS4 & KN4 & _).
    assert (MC4 : MemInvPc librep hp F d4 st m4 (ip_v3 c3)).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d3 d4 st m3 m4 _ c3 (ip_v3 c3) LA3 LBL3 errv3);
        try first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3
                  | exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact BAND4| exact MU34
                  | exact WM34| exact MI4| exact ST4| exact V4| exact R4| exact W4| exact KA4| exact KH4| exact KT4| exact KB4| exact KP4
                  | exact KC4| exact KS4| exact KN4| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH3).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; unfold P_V_OFF; lia).
      all: unfold zlength in *; lia. }
    assert (PR34 : presP F (winVP F) m3 m4).
    { eapply (presP_arm F st LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU34| exact WM34| | intros iv []].
      constructor; [right; left; cbn; unfold P_V_OFF; lia| constructor]. }
    clear V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 F13 PB3.
    assert (PS4 : pscratch F m4) by exact (pscratch_presP_VP F m3 m4 PS3 PR34).
    assert (SI84 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]) by ip_tr SI83 MU34 WM34.
    assert (SO84 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]) by ip_tr SO83 MU34 WM34.
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by ip_tr HN3 MU34 WM34.
    assert (IB4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact DICTB3| exact MU34|]. rewrite to_bytes_length. fold (zlength inb).
      apply rih_disjoint. apply Forall_cons; [cbn [fst snd]; unfold P_V_OFF; lia| apply Forall_nil]. }
    clear SI83 SO83 HN3 DICTB3.
    (* the slot's stream at m4 *)
    assert (PWS4 : nthN slot (pws (ip_v3 c3)) 0 = pv).
    { change (pws (ip_v3 c3)) with (pws c3). unfold pws. rewrite EH3. exact PWSL. }
    assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite KH4; exact NTH3).
    destruct (ip_strm_facts F d4 st m4 (ip_v3 c3) slot hnv z ist AOK MC4 SLT NTH4)
      as (_ & _ & PVA & (ni & ai & no & ao & Q0 & Q8 & Q24 & Q32) & _).
    rewrite PWS4 in PVA, Q0, Q8, Q24, Q32.
    (* ==== +0xf10: the clamp, the choice, the cursor stores, the flush ; jal inflate ==== *)
    assert (PV0 : 0 <= pv) by lia.
    assert (PVI : ip_hide (pv + 36 <= AddrU.img_lo \/ AddrU.img_hi <= pv))
      by (unfold ip_hide; pose proof RBb as (_ & _ & _ & _ & Z5); lia).
    assert (PVB : pv + 36 <= 2^64) by lia.
    assert (NIR : 0 <= zlength inb < 2^64) by lia.
    assert (SIR : 0 <= A1 + 16 < 2^64) by lia.
    assert (SOR : 0 <= A2 + 16 < 2^64) by lia.
    eapply (oip_s3 _ (ac_sp F) pv (u8_val c3 P) (u8_val (ip_v1 c3) P) (u8_val (ip_v2 c3) P) (zlength inb) (A1 + 16) (A2 + 16)
              m4 FR fc ni ai no ao);
      [exact SPI| exact SPB| exact PV0| exact PVA| exact PVI| exact PVB| apply u8_val_range| apply u8_val_range| apply u8_val_range
      | exact NIR| exact SIR| exact SOR| exact MI4| exact (pconsts_statics F m4 BAND4)| exact SI84| exact SO84
      | exact Q0| exact Q8| exact Q24| exact Q32|].
    intros m5 w8 w11 w12 w13 w18 w19 E8 E11 E18 E19 MU45 WM45 MI5 D0 D8 D24 D32. subst w8 w11 w18 w19.
    clear PVA PVI Q0 Q8 Q24 Q32.
    assert (HPS4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH4; reflexivity).
    assert (MC5 : MemInvPc librep hp F d4 st m5 (ip_v3 c3)).
    { eapply (LibRepCur_inf4_frame_r2 F d4 st m4 m5 (ip_v3 c3) slot z ist); [exact AOK| exact MC4| exact SLT| exact HPS4
        | rewrite PWS4, cur_ivlsR_eq; exact MU45| exact WM45| exact MI5|].
      unfold zs_curwR. rewrite PWS4, Z.add_0_r. split; [exact D0|]. split; [exact D8|]. split; [exact D24| exact D32]. }
    assert (PR45 : presP F (winVP F) m4 m5).
    { eapply (presP_lib_block F st LA LBL m2 m4 m5 _ (winVP F) b HP2 AOK INb MU45 WM45).
      apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
    assert (PS5 : pscratch F m5) by exact (pscratch_presP_VP F m4 m5 PS4 PR45).
    assert (SI85 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))])
      by (pose proof RBb as (_ & _ & _ & _ & Z5); ip_tr SI84 MU45 WM45).
    assert (SO85 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))])
      by (pose proof RBb as (_ & _ & _ & _ & Z5); ip_tr SO84 MU45 WM45).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by ip_tr HN4 MU45 WM45.
    assert (IB5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact IB4| exact MU45|]. rewrite to_bytes_length. fold (zlength inb).
      pose proof SEPH as SEPI. unfold ip_hide in SEPI.
      apply rih_disjoint. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
    clear SI84 SO84 HN4 IB4.
    (* the machine's operands are the model's *)
    assert (EFL' : Z.to_N (u8_val (ip_v2 c3) P mod 5) = flN).
    { rewrite EFL. rewrite Z2N.inj_mod by (pose proof (u8_val_range (ip_v2 c3) P); lia). reflexivity. }
    rewrite EFL'. rewrite <- EOC in D32 |- *.
    pose proof (Z.mod_pos_bound (u8_val c3 P + 256 * u8_val (ip_v1 c3) P) 16385 ltac:(lia)) as OCR0. rewrite <- EOC in OCR0.
    clear EOC EFL EFL'.
    pose proof (inf_flushes_rangeU flN) as FLR0. cbv [Z_NO_FLUSH Z_TREES] in FLR0.
    pose proof (Z.mod_pos_bound (u8_val (ip_v2 c3) P) 5 ltac:(lia)) as C5R.
    assert (CAPR : 0 <= Z.of_N ocN <= 16384) by lia.
    assert (TKS : d_alloc_n d4 + inflate_siteP_r2.ZIF_TICKS_r2 < 2^31) by (unfold inflate_siteP_r2.ZIF_TICKS_r2; lia).
    assert (X1E : bv_unsigned (Z_to_bv 64 P_IP_RET_INF) mod 2 = 0)
      by (rewrite unsigned_lit by (unfold P_IP_RET_INF; lia); vm_compute; reflexivity).
    apply evt_done.
    rewrite <- PWS4.
    (* ==== inflate(s, flush) (du/inflate_siteP_r2) ==== *)
    eapply implMD_bind.
    { eapply (inflate_siteP_r2 F d4 st m5 (ip_v3 c3) slot hnv z ist (A1 + 16) (A2 + 16) (Z.of_N ocN) (ZArmsGen.inf_flushes flN) inb);
        [ exact AOK| exact MC5| exact DI4| exact SLT| exact NTH4| exact SI85| exact IB5| exact IBY| exact ILEN| exact SO85| exact SOR
        | exact CAPR| rewrite PWS4, Z.add_0_r; exact D0| rewrite PWS4; exact D8| rewrite PWS4; exact D24| rewrite PWS4; exact D32
        | exact (inf_flushes_rangeU flN)| exact TKS| exact X1E| exact FC ]. }
    intros [[ist' zr] hd'] d5 st6 ms6 PO. cbv beta iota in PO |- *.
    destruct PO as (e0 & e1 & e2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & e3 & e4 & e5 & e6 & FR6 & fc6 & m6 & nb & junk' & -> & FC6 & RCR
                    & ED5 & AN5 & NB5 & NDB5 & MC6 & PR56 & SO86 & CONS & OLEN & OBT & CI6 & CA6 & CO6 & CAO6 & OUTC).
    clear MC4 MC5 MI4 MI5 D0 D8 D24 D32 SI85 SO85 IB5.
    rewrite (ret_pc_even P_IP_RET_INF) by (unfold P_IP_RET_INF; lia).
    unfold inflate_siteP_r2.ZIF_TICKS_r2 in AN5.
    (* ==== the model: hd_put_sync (is_head ist) hd' ;;; hstore slot K_INF (ZO_inf z' ist') hn ==== *)
    apply implMD_hd_put_syncU. cbv beta. apply implMD_hstoreU. cbv beta.
    assert (AN5b : d_alloc_n d5 < 2^31) by lia.
    destruct (ip_dE_facts 1 d d4 d5 nb (is_head ist) hd' slot (ZO_inf (zr_strm zr) ist') hnv DI4 MF04 Z.le_0_1 ED5 AN5 AN5b
                NB5 NDB5 eq_refl HNR SLT) as (DIE & MFE & PCE & NTHE).
    assert (PS6 : pscratch F m6) by exact (pscratch_presP_VP F m5 m6 PS5 PR56).
    assert (PRA6 : presP F (winArmP F) m0 m6).
    { eapply presP_trans; [exact PRA3|]. eapply presP_weakenU; [exact (winVP_arm F)|].
      eapply presP_trans; [exact PR34|]. eapply presP_trans; [exact PR45| exact PR56]. }
    assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply rw_cells_presP_offW; [exact HN5| exact PR56| lia|]. intros a Ha X. unfold winVP, P_V_OFF in X.
      cbn [cells_size csize Nat.add] in Ha. lia. }
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) OUTC) as [OUT1 _].
    pose proof (rw_cells_bytes_at _ _ _ _ OUT1) as OBY6. cbn [cells_bytes cbytes] in OBY6. rewrite ?app_nil_r in OBY6.
    pose proof (zlength_nonneg' (zr_output zr)) as OL0.
    pose proof (mf_out_bytes _ _ _ MFE) as OBE.
    match type of MFE with mf _ _ ?x => set (dE := x) in * end.
    (* the arithmetic of PHASE E's premises *)
    assert (KE0 : 0 <= 1 + 2) by lia.
    assert (KEM : 239 * (1 + 2 + 8) <= ARM_OUT_MAX) by (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia).
    assert (OBE' : d_out_bytes dE + 8 * 239 < 2^63) by lia.
    assert (SOR' : 0 < A2 + 16 < 2^64) by lia.
    assert (SOA : A2 + 16 + zlength (zr_output zr) <= ATOP) by lia.
    assert (OLEN' : zlength (zr_output zr) <= 16384) by lia.
    assert (TPR : 0 < P_IP_FTAB + 4 * (u8_val (ip_v2 c3) P mod 5) < 2^64) by (unfold P_IP_FTAB; lia).
    assert (NIR' : 0 <= zlength inb <= 8192) by lia.
    assert (AOR : 0 <= Z.of_N ocN - zlength (zr_output zr) <= Z.of_N ocN) by lia.
    assert (OUTE : zlength (zr_output zr) = Z.of_N ocN - (Z.of_N ocN - zlength (zr_output zr))) by lia.
    assert (AIR : 0 <= zlength inb - zr_consumed zr < 2^32) by lia.
    assert (FLR : 0 <= ZArmsGen.inf_flushes flN <= 6) by lia.
    assert (SOI : A2 + 16 + zlength (zr_output zr) <= AddrU.img_lo \/ AddrU.img_hi <= A2 + 16)
      by (pose proof RB2 as (_ & _ & _ & _ & X5); lia).
    (* ==== +0xfb0: PHASE E ==== *)
    eapply (ip_phE F d dE m0 m6 st6 (ip_v3 c3) (1 + 2) slot hnv (zr_strm zr) ist' (zr_output zr) (A2 + 16) (zr_rc zr)
              (P_IP_FTAB + 4 * (u8_val (ip_v2 c3) P mod 5)) (zlength inb) (Z.of_N ocN) (zlength inb - zr_consumed zr)
              (Z.of_N ocN - zlength (zr_output zr)) (ZArmsGen.inf_flushes flN));
      [ exact AOK| exact NOK| exact NLE| exact NSK| exact MC6| exact PS6| exact PRA6| exact DIE| exact PCE| exact MFE| exact KE0
      | exact KEM| exact OBE'| exact FC6| exact SLT| exact NTHE| exact SO86| exact SOR'| exact SOA| exact SOI| exact OBY6| exact OBT
      | exact OLEN'| exact RCR| exact TPR| exact NIR'| exact AOR| exact (proj2 CAPR)| exact OUTE| exact AIR| exact FLR| exact HNR
      | exact HN6| exact CA6| exact CAO6 ].
  Qed.

  (** THE CORE (11-15 P_infpushO.v l.1756 Theorem infpush_O): arm_stmtP 20 on the r2 UBSan pin *)
  Theorem infpush_coreU : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 20%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof PSCR as PSCR0. destruct PSCR as (_ & _ & _ & (hl & SB4) & _). unfold P_S_OFF in SB4.
    apply implMD_bind_cpsU.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 20%N d) with (zstepD 20%N d).
    rewrite Z20. unfold ZArmsGen.op_inf_push.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P_IP_ENTRY_arm. unfold wz in *.
    (* the hn word SPF+264 and the 232 bytes after it *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB4 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 _ _ SBs) as SBw. cbn [zcells zjunks app map firstn skipn] in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [N0 SH2]. cbn [cells_size csize Nat.add] in SH2.
    change (Z.of_nat 8) with 8 in SH2. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SBs SBw.
    (* ==== +0xeb0: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (oip_s0 _ (ac_sp F) _ m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia
                                    | unfold P_BANDB_OFF; cbn; lia]).
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (SH21 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 _]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (PR01 : presP F (fun a => ac_sp F + 264 <= a < ac_sp F + 272) m m1).
    { intros a Ha HC. split; [| intros X; apply WM1; exact X]. apply MU1. rewrite wa_unsigned by lia. cbn.
      unfold pclient in HC. destruct HC as [[H1 H2]|[HC|[HC _]]]; [lia| |].
      - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _). lia.
      - unfold GLOBALS_TOP in HC. lia. }
    clear V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX V1 ST1 BAND1.
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1' & IB2' & IB3'
                       & ERR & UP & UR & MEMI & ST & AUX).
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact N1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_IP_RET_WI) by (unfold P_IP_RET_WI; lia).
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PS2 : pscratch F m2).
    { eapply (pscratch_hnU F m m2 (fun a => winVP F a \/ (ac_sp F + 264 <= a < ac_sp F + 272)) w' _ PSCR0); [| | exact N2| exact SH2].
      - eapply presP_trans; [eapply presP_weakenU; [| exact PR01]; intros a X; right; exact X|].
        eapply presP_weakenU; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; lia].
      - intros a X. exact X. }
    assert (PRA2 : presP F (winArmP F) m m2).
    { eapply presP_trans; [eapply presP_weakenU; [| exact PR01]| eapply presP_weakenU; [| exact PR2]].
      - intros a X. cbv beta in X. unfold winArmP, P_S_OFF, P_SAVES_OFF. right; right; right. lia.
      - intros a [X|[_ X]]; [apply winVP_arm; exact X| unfold winArmP, P_S_OFF, P_SAVES_OFF; right; right; right; lia]. }
    (* ==== t <- zget ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI8 SCr]. cbn [cells_size csize Nat.add] in SCr. change (Z.of_nat 8) with 8 in SCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCr) as [SO8 _]. clear SCr.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
    (* ==== +0xec0: s10 := 2 ; the three NULL tests ; stage_bytes(V, sc_in, 8192, K_ZBUF) ==== *)
    apply implM_prefix'.
    eapply (oip_s1 _ (ac_sp F) pv (A1 + 16) (A2 + 16) m2 FR2 fc2); [lia| lia| exact PVR| lia| lia| exact MEMI2| exact SI8| exact SO8| | | |].
    - (* ===== want_inf gave NULL: DSL_SKIP ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret.
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      replace (Z_to_bv 64 2) with (wz DSL_SKIP) by reflexivity.
      eapply (ip_exit F d d2 m m2 st2 c2 DSL_SKIP).
      unfold acct_pre.
      split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [unfold DSL_SKIP; lia|].
      split; [cbn; lia|]. split; [exact MC2|]. split; [exact PS2|]. split; [exact PRA2|]. split; [exact DI2|].
      split; [exact AF2| exact FRM2].
    - intros _ SZ. exfalso. lia.
    - intros _ _ SZ. exfalso. lia.
    - (* ===== the stream at pv ===== *)
      intros PNZ _ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'.
      apply evt_done. cbn beta iota zeta. rewrite T1, T2. cbn [negb andb].
      (* ==== inb <- stage SC_IN K_ZBUF (du/stage_siteP_stmt_r2, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d2 st2 m2 c2 (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI8
          | lia | right; reflexivity | unfold STAGE_DEPTHP; lia | lia | Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3
                       & K23 & MF23 & DI3 & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even P_IP_RET_STAGE) by (unfold P_IP_RET_STAGE; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      (* the stream's arena block lies apart from sc_in's payload (both read off the invariant opened at m2) *)
      assert (HPS2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
      destruct (LR_ZSTRM _ _ _ _ _ _ _ LR2 SLT HPS2 eq_refl) as (pb & Ab & tb & INAb & LB1 & LB2). rewrite PWSL in LB1, LB2.
      assert (INbL : In (pb, Ab, tb) (ac_lb F ++ LA2 ++ LBL2))
        by (apply in_or_app; right; apply in_or_app; left; apply in_lib_arena; exact INAb).
      assert (SEPI : A1 + 16 + 8192 <= Ab \/ Ab + tb <= A1 + 16).
      { assert (TL2 : In (p1, A1, 8208) (scr_tail LA2)) by (rewrite (scr_tail_last4 LA2 LA0 _ _ _ _ ELA); right; right; left; reflexivity).
        assert (SI : scr_ivs LA2 [(A1 + 16, A1 + 16 + 8192)]).
        { intros iv [<-|[]]. exists (p1, A1, 8208). cbn [blk_addr blk_size fst snd]. split; [exact TL2| lia]. }
        pose proof (scr_facts_of st2 (ac_lb F) LA2 LBL2 _ m2 HP2 SI) as SF.
        destruct (sf_blk _ _ _ SF (A1 + 16, A1 + 16 + 8192) (pb, Ab, tb) (or_introl eq_refl) INbL
                    (lib_arena_not_tail st2 (ac_lb F) LA2 LBL2 m2 _ HP2 INAb)) as [SB|SB]; cbn [fst snd blk_addr blk_size] in SB; lia. }
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}).
      { pose proof K23 as (_ & _ & _ & KH2 & _). rewrite KH2. exact NTH. }
      assert (MF03 : mf 1 d d3).
      { replace 1 with (1 + 0) by reflexivity. eapply mf_trans; [exact MF2| exact MF23| exact Z.le_0_1| exact (Z.le_refl 0)]. }
      (* ==== +0xeec: PHASE C ==== *)
      eapply (ip_phC F d d2 d3 m m2 m3 st2 c2 c3 slot hnv z ist inb pv A1 A2 LA2 LBL2 (pb, Ab, tb));
        [ exact AOK| exact NOK| exact NLE| exact NSK| exact RM2| exact RM3| exact MC3| exact (pscratch_presP_VP F m2 m3 PS2 PR23)
        | eapply presP_trans; [exact PRA2| eapply presP_weakenU; [exact (winVP_arm F)| exact PR23]]
        | exact DI3| exact MF03| exact FRM2| exact EH3| exact PWSL| exact PVP| exact SLT| exact NTH3| exact HNR| exact N2| exact SI8
        | exact SO8| exact MU3| exact WM3| exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L)
        | exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L)| exact DICTB3| exact IBY| exact ILEN| exact HP2
        | apply in_lib_arena; exact INAb| exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 INbL)| exact LB1| exact LB2
        | exact SEPI ].
  Qed.

  (**      the budget lift's two keep facts for op 20 (BudLift / BlkLift at (fun _ => True);                op 20 is True in
      both builds) *)
  Hypothesis BK20 : BudLift.bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 20%N.
  Hypothesis BKK20 : BlkLift.blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 20%N.

  (** THE SEGMENT (                = arm_stmtPxB .. 20): the core lifted by arm_stmtPx_of and the shared     lift
      sites/du/ArmBud_r2.arm_stmtPxB_of0 (the three lines of              's                                        md5
              , the     's assignment       ; =          's U_A21_proof l.479-483) *)
  Theorem U_A20_proof : U_A20_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A20_stmt.
    exact (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 20%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 20%N infpush_coreU) BK20 BKK20).
  Qed.
End ArmU20.

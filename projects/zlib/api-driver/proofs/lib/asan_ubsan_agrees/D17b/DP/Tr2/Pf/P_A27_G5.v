(*                       arm 27 (mutate) on r2 PLAIN, glue part 5: the hput step PH3 (G3's Section hypothesis) PROVED from
               /       's D17b/DP/Tr2/Sp/PA_hput.hput_siteP (= 11-15 w2 D17b/DP/Sp/PA_hput.v:549, the byte-object dsl_hput call
   site, V @520). Route change against 11-15 (agreed with       , its message         ): 11-15 arm 27 inlined the dsl_hput walk
   (P_fr_mut.mut_ph3 / mut_hput_tail over P_mut_lib.tr_hput1 / tr_hput2 and the kill contracts); r2 uses the shared site, which
   is the same machine walk proved once. Then [li s11,0 ; j] (target_run+0x34f4) to the reload block +0x3958 = AtTail_r2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_fr_core P_u16_u64 P_mut_lib P_tr_M P_vop_lib PA_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require A26D.   (* qualified only: the u8D hputP_post names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_A27_G2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1 P_A27_W5 P_A27_G1 P_A27_G3.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** back from hput (target_run+0x34f4): li s11,0 ; j the reload block *)
Lemma tr_M8b_r2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 0) x28 x29 x30 x31)
                 F (Z_to_bv 64 P27_SKIP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_HPUT) fc None m (seg_rom psegs)).
Proof. intros until x31. intros K. unfold P27_RA_HPUT, P27_SKIP in *. zstep. zstep. exact K. Qed.

(** cells at/above SPF outside a window W survive [presP F W] (the window form of P_fr_core.rw_cells_presP_none) *)
Lemma rw_cells_presP_W : forall F (W : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F W m m' -> ac_sp F <= A -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegs m' A cs.
Proof.
  intros F W m m' A cs [[Hwf HB] HW0] PR LoA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
Qed.

(** the graded frame through dsl_hput's state steps: the slot byte (u8D), the victim's clear + kill (kill_frame), the filing
    (11-15 P_fr_mut.v l.652 + l.527, over hputP_post's shape) *)
Lemma mf_hput_post : forall k (d d9 dk d' : DS) (slot : N) hs,
  mf k d d9 -> dk = sd_blocks (hclr slot (snd (A26D.u8D d9))) (d_blocks dk) -> d' = sd_h dk hs -> mf k d d'.
Proof.
  intros k d d9 dk d' slot hs MF EK ED. subst d'. rewrite EK. unfold hclr, A26D.u8D.
  destruct (Z.leb_spec (d_fe d9) (d_pc d9)) as [L|L]; destruct MF; constructor; cbn; try assumption; lia.
Qed.

Section ArmG5.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_FILE : lr_file_stmt librep.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP librep hp P_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP librep hp P_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.

  Lemma mut_ph3_r2 : PH3_stmt zkill_def zkill_inf librep hp.
  Proof.
    unfold PH3_stmt. intros until fc. intros AOK FRM AI9 EA9 SCR9 K279 PR9 DINV9 MF9 CPY CL NR CBY KD LA4 DAR ZLOC LRS ETS HW9.
    subst A newn.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    pose proof AI9 as (V & REL & WF & BAND & CH & SC & HP & LR9 & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (LCH : length ((p, mv_arena c9, zlength copy + 16) :: LA) = length (d_arena d9)) by (eapply arena_chain_length; exact CH).
    rewrite DAR in LCH. cbn [length] in LCH.
    (* machine: the call's argument registers (target_run+0x34e0 .. dsl_hput), then dsl_hput's site *)
    apply implM_prefix. eapply tr_M7_r2. apply evt_done. cbv beta.
    change (Z_to_bv 64 P_DSL_HPUT') with (Z_to_bv 64 P_DSL_HPUT).
    eapply implMD_bind.
    { eapply (hput_siteP librep hp) with (sp := ac_sp F) (frame := []) (c := c9) (bs := copy) (o := obj_of_kind kind copy) (kind := kind)
        (pb := p) (tsz := zlength copy + 16) (ar := ar0) (LAg := (p, mv_arena c9, zlength copy + 16) :: LA) (m0 := mS) (d0 := dS) (ps0 := psS) (LBL0 := LBLS);
        first [ exact LR_FRAME | exact LR_VM | exact LR_CLEAR | exact LR_FILE | exact LR_KINDS | exact LR_ZSTRM | exact LR_HP_SOME | exact LR_HP_NONE
              | exact AM_KILL_DEF | exact AM_KILL_INF | exact LR_BYTES | exact AOK | exact DINV9 | exact CBY | exact FRM | exact LRS | exact ETS
              | exact DAR | exact CPY | exact CH | exact A16 | exact HW9 | idtac ].
      - eapply AINV_minvc. exact AI9.
      - split; [split; [exact I| apply bytes_at_nil; lia]| split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]]].
      - cbn. lia.
      - unfold KILL_STACK_P, ARM_STACK_P. lia.
      - destruct KD as [E|E]; [left| right]; (split; [exact E| subst kind; reflexivity]).
      - lia.
      - intros j ob Hj HPo LP. destruct (ZLOC j ob Hj HPo LP) as (p2 & A2 & t2 & IN2 & L1 & L2).
        apply in_lib_arena in IN2.
        pose proof (P_A27_G2.fresh_disjoint F st9 LA LBL m9 p _ _ (p2, A2, t2) HP (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
        cbn [blk_addr blk_size fst snd] in DJ. lia.
      - (* lia compares atoms syntactically: the length here carries hput_siteP's list type, so go by conversion *)
        injection LCH as LCH'. rewrite <- LCH'. exact LA4.
      - vm_compute. reflexivity. }
    intros slot d' st' ms' PO.
    destruct PO as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & dk & c' & -> & FRM' & MI' & FRC & PRV & ESL & KF & DIK & ED' & DI').
    apply implMD_ret.
    rewrite (ret_pc_even P27_RA_HPUT) by (unfold P27_RA_HPUT; cbn; lia).
    eapply tr_M8b_r2. apply evt_done. unfold AtTail_r2.
    exists ra, t0, t1, t2, x8, x9, a0, a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 (zlength copy)), (Z_to_bv 64 kind), x20, (Z_to_bv 64 (mv_arena c9 + 16)), x22, x24, x26,
      t3, t4, t5, t6, FR', fc', m', c'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|].
    assert (NV : forall A0 n0, ac_sp F <= A0 -> A0 + n0 <= ac_sp F + 520 \/ ac_sp F + 520 + 648 <= A0 -> forall a, A0 <= a < A0 + n0 -> ~ winVP F a).
    { intros A0 n0 H1 H2 a Ha. unfold winVP, P_V_OFF. lia. }
    split. { destruct SCR9 as ((scr & S1) & (hn & S2) & (hl & S3) & (lc & S4)). unfold pscratch. unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in *.
             split; [exists scr| split; [exists hn| split; [exists hl| exists lc]]];
               (eapply rw_cells_presP_W; [eassumption| exact PRV| lia| apply NV; cbn; lia]). }
    split. { eapply presP_trans; [exact PR9|]. eapply presP_mono; [| exact PRV]. intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right; right. lia. }
    split; [exact DI'|].
    split. { apply (mf_arm_frame 2); [| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
             eapply mf_hput_post; [exact MF9| exact (kf_eq _ _ KF)| exact ED']. }
    split; [(try unfold DSL_OK); lia|].
    unfold P_HN_OFF. eapply rw_cells_presP_W; [exact K279| exact PRV| lia| apply NV; cbn; lia].
  Qed.
End ArmG5.

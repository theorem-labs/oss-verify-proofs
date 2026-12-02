(*                         for        (claim              ,            ,    ): D17b/DU/Tr2/Sp/PA_minvR.v =       's
   D17b/DP/Tr2/Sp/PA_minvR.v (pre-C1 md5             ; the C1 text              differs only by the 7th pactx_ok name, and
   the UBSan pactx_ok keeps 6 conjuncts) carried to the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP},
   D17b/DU/Sp/USpPres, the DU Tr2/Sp twins PA_fr_lib / PA_minv (         ,              /             ), PA_lib
   (            ) and the UBSan image modules (AddrU, DUImg, DU RMalloc* / StdioFiles / RDriver_kit / RDriver_iface), by
                                     
   CHANGED STATEMENTS (UBSan frame values): armX's V window [sp + 520, sp + 1168) -> [sp + 504, sp + 1152)
   (DU P_V_OFF = 504, VSIZE 648), and armX_V_r2 : 504 = P_V_OFF /\ 1152 = P_V_OFF + 648. Every other statement as DP. *)
(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/PA_minvR.v = the 11-15 D17b/DP/Sp/PA_minvR.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of A_minvR.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144). *)
(*                       Orig r1 (inlined design, V = SPF + 536): (1) armX: the V window is [sp + 536, sp + 1184) = [P_V_OFF, P_V_OFF + 648) (the twin had the patched 496 / 1144); (2) minvc_close_lib takes ONE more premise, PCONSTS_any F m-prime, LAST (ArmStmtP r1 MemInvPc has the constant band after vm_wf; appended last, unit-d A_closeXP form). *)
(* [comment removed for export]






 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the exclusion set of a library-calling arm: stack below / V window of target_run's frame, scratch payload intervals, the tick counter *)
Definition armX (lo sp : Z) (S : list (Z * Z)) (a : Z) : Prop :=
  (lo <= a < sp \/ sp + 504 <= a < sp + 1152) \/ (exists iv, In iv S /\ fst iv <= a < snd iv) \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).
(*              (DU): the V window at r2 UBSan values: [sp + P_V_OFF, sp + P_V_OFF + 648) = [sp + 504, sp + 1152)
   (r2 plain: [sp + 520, sp + 1168); 11-15: [sp + 536, sp + 1184)) *)
Lemma armX_V_r2 : 504 = P_V_OFF /\ 1152 = P_V_OFF + 648. Proof. split; reflexivity. Qed.

Section AMinvR.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Section TransportsR.
    Variables (lo hi sp : Z) (S : list (Z * Z)) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis SI : scr_ivs LA S.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOHI : lo <= hi.
    Hypothesis PR : rpres L sp (armX lo hi S) m m'.

    Let SF := scr_facts_of st LB LA LBL S m HP SI.

    (** image data outside the allocator statics and the tick counter rides through *)
    Lemma pr_img : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS NP. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|[X|X]]; [Lia.lia| | exact (NP X)].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.

    (** a block of L outside the scratch tail rides through *)
    Lemma pr_blk : forall b a, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb NT Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact Hb| exact Ha]|].
      intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv Hb NT). all: Lia.lia.
    Qed.

    (** the 16-byte header of any arena block rides through *)
    Lemma pr_hdr : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      assert (HbL : In b L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact HbL| Lia.lia]|].
      intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_hdr _ _ _ SF iv b Hiv Hb); Lia.lia.
    Qed.

    Lemma rw_cells_agree' : forall A cs,
      rw_cells psegs m A cs ->
      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
      rw_cells psegs m' A cs.
    Proof.
      intros A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & BB). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (BB i Hi). unfold mrd.
        rewrite cells_bytes_length in Hi by assumption. destruct (AG (A + Z.of_nat i) ltac:(Lia.lia)) as [E _]. rewrite E. reflexivity.
      - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct (AG (A + i) ltac:(Lia.lia)) as [_ W]. apply W, WW, Hi.
    Qed.

    Lemma bytes_at_agree' : forall A bs,
      bytes_at psegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegs m' A bs.
    Proof.
      intros A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
      rewrite (AG (A + Z.of_nat i) ltac:(Lia.lia)). reflexivity.
    Qed.

    Lemma arena_chain_R : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_agree'; [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_hdr (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma librep_R : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. pose proof ATOP_lo as AL. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk b); [unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb| exact (lbl_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk b); [unfold L; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact (lib_arena_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - unfold PDSL_STATICS in Ha. apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma statics_ptrs_R : forall cs, rw_cells psegs m (PDSL_STATICS + 8) cs -> Z.of_nat (cells_size cs) <= 80 -> rw_cells psegs m' (PDSL_STATICS + 8) cs.
    Proof.
      intros cs RW SZ. eapply rw_cells_agree'; [exact RW|]. intros a Ha. unfold PDSL_STATICS in Ha.
      apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_R : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. split.
      - eapply rw_cells_agree'; [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - eapply rw_cells_agree'; [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma prelro_cells0_R : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pr_img a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia) ltac:(unfold PAEF_BLOCK; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_blk_R : forall b A bs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb NT LOb HIb BA. eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply (pr_blk b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma rw_cells_blk_R : forall b A cs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
      rw_cells psegs m A cs -> rw_cells psegs m' A cs.
    Proof.
      intros b A cs Hb NT LOb HIb RW. eapply rw_cells_agree'; [exact RW|]. intros a Ha. apply (pr_blk b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma stdout_file_R : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_agree'; [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - eapply rw_cells_agree'; [exact F3|]. intros a Ha. cbn in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.
  End TransportsR.

  (** closing [MemInvPc] after a library-calling arm segment *)
  Lemma minvc_close_lib : forall F (d d' : DS) st st' m m' S (c c' : vmc) LA LBL errv',
    (* the opened invariant at m *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    (* the segment *)
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (armX (ac_lo F) (ac_sp F) S) m m' -> scr_ivs LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL) m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    scratch_ok m' d' LA ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    PCONSTS_any F m' ->   (* Orig r1: the constant band at m-prime, LAST *)
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' S c c' LA LBL errv' V REL WF CH HP LR PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR SI MI' ST' HSO HP' ALLOCINJ' ERR' AUX' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists LA, LBL, errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact CH| intros b Hb; exact Hb]. }
    split; [exact SCR'|].
    split; [exact HP'|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply (librep_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact LR| eapply arena_chain_blocks_of; exact CH]. }
    split; [exact ALLOCINJ'|].
    split; [rewrite HSO; eapply (stdout_file_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UP|].
    split; [eapply (prelro_cells0_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVP F)] from the arm's client preservation *)
  Lemma presP_armR : forall F st LA LBL m m' S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (armX (ac_lo F) (ac_sp F) S) m m' ->
    scr_ivs LA S -> (forall iv, In iv S -> True) ->
    presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL m m' S HP AOK PR SI _ a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; Lia.lia|]. intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|]. intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
    - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
      intros [X|[X|X]]; [Lia.lia| | apply NU; left; unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  Qed.
End AMinvR.

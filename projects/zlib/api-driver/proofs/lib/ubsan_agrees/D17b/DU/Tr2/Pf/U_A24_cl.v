(*                                      = the r2 UBSan twin of          's                (md5                                 ; 11-15                         
   l.112-243 at r2), made by                    DU imports (DU A_closeXP          of          , DU PA_supd         ,       's
   DU HookU         ), my U_A24_lib for ibS / W24 / scratch_ok_flagsP, HookU.hook_X for the plain ZdStmtDP.hook_XP, the arm
   window's top SPF + 1208 (the r2 UBSan saves; plain 1224), the 6-name DU pactx_ok. *)
(*           (               ),             arm 24's close lemmas on r2 (api r2          PLAIN, lps         ), the 11-15
   D17b/DP/Sp/P_ibackO_cl.v (l.42-45, l.112-243) and P_ibackO_aux.v (l.118-147: the mf facts) carried to the r2 frame over
   the r2 A_closeXP (D17b/DP/Tr2/Sp/A_closeXP,        piece              ) and PA_supd (        ).
   r2 offsets: the z_stream [SPF+280, +392), the ib_ctx [SPF+1168, +1216) (src/P_A24_aux.v ibS / W24), ibH = SPF+1208 (the
   saves; 11-15: SPF+1240). pactx_ok has 7 conjuncts (           C1).
   NEW for the free librep (           ,    ): [lib_frame_ibX], the frame class of lr_frame_s / LibRepWin_r2.LR_WIN_SET
   (the library's blocks, the non-scratch arena, dsl.c's 88 statics bytes) kept by an arm-24 segment outside its XL; it
   replaces the 11-15 concrete-footprint lemmas LIB_FP_HOOK_PRES_O / LRX_HOOK_FRAME_O (P_ibackO.v l.118-129).
   Every proof is closed with Qed; no assumed statements. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec SpinePure ArmKitP DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require A_closeXP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_A24_lib.   (* LAST: ibS, W24, scratch_ok_flagsP *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the mf facts of the hooked D-state (11-15 P_ibackO_aux.v l.118-147) *)
(* ===================================================================== *)
Lemma mf_hook24P : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma mf_hookt24P : forall k (d : DS) t bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_blocks (sd_t (sd_alloc_n (sd_blocks d bl) n) t) (d_blocks d)).
Proof. intros k d t bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(* ===================================================================== *)
(** ** the footprint of an arm-24 segment (11-15 P_ibackO_cl.v l.42-45)   *)
(* ===================================================================== *)
(** A_closeXP's footprint, plus the two bands *)
Definition ibX (F : actxP) (XL : Z -> Prop) (a : Z) : Prop := A_closeXP.lupXH (ac_lo F) (ac_sp F) XL a \/ ibS F a.
(** the stack bound over which A_closeXP's transports are taken: above the arm's whole window (the saves, SPF+1208) *)
Definition ibH (F : actxP) : Z := ac_sp F + 1208.

Section W24X.
  Context {rc : runConstT}.

  (** the footprint over A_closeXP's transports: the stack bound raised above the arm's window *)
  Lemma ibX_H : forall F XL LB m m', pactx_ok F -> rpres LB (ac_sp F) (ibX F XL) m m' ->
    rpres LB (ibH F) (A_closeXP.lupXH (ac_lo F) (ibH F) XL) m m'.
  Proof.
    intros F XL LB m m' AOK PR. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    eapply rpres_weaken; [exact PR| unfold ibH; lia| intros b Hb; exact Hb|].
    intros a [[[X|X]|X]|X]; unfold ibH, A_closeXP.lupXH, lupX, ibS, P_V_OFF in *.
    - left. left. left. lia.
    - left. right. exact X.
    - right. exact X.
    - left. left. left. lia.
  Qed.

  (** [presP F (W24 F)] from an arm-24 segment's preservation *)
  Lemma presP_ibX : forall F st LA LBL XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (ibX F XL) m m' ->
    libdom LA LBL XL -> presP F (W24 F) m m'.
  Proof.
    intros F st LA LBL XL m m' HP AOK PR0 XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (ibX_H F XL _ m m' AOK PR0) as PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ibH F) by (unfold ibH; lia).
    unfold pclient, W24, winVP, ibS, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply PR0; [lia| left; exact H1|].
      intros [[[X|X]|X]|X].
      + unfold lupX, P_V_OFF in X. lia.
      + pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XLH a X). lia.
      + pose proof (A_closeXP.hook_X_img a X). lia.
      + unfold ibS in X. lia.
    - destruct HC as (b & Hb & Hr). apply (A_closeXP.pl_blkLBX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (A_closeXP.pl_imgX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [lia| lia| |].
      + intros R. apply NU. right. left. exact R.
      + intros HX. apply NU. left. unfold HookU.hook_X, PAEF_BLOCK in HX. lia.
  Qed.

  (** NEW (free librep): the library's frame class (lr_frame_s's: its blocks, the non-scratch arena, dsl.c's 88 statics
      bytes) is kept by an arm-24 segment outside XL *)
  Lemma lib_frame_ibX : forall F st LA LBL XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (ibX F XL) m m' ->
    libdom LA LBL XL ->
    forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> ~ XL a ->
      m' (wa a) = m (wa a).
  Proof.
    intros F st LA LBL XL m m' HP AOK PR0 XLH a Ha NXa.
    pose proof (ibX_H F XL _ m m' AOK PR0) as PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (LOSP : ac_lo F <= ibH F) by (unfold ibH; lia).
    assert (BLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b -> m' (wa a) = m (wa a)).
    { intros b HbL Hr.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
      apply (PR a); [lia| right; right; exists b; split; [exact HbL| exact Hr]|].
      intros [[X|X]|X].
      - unfold lupX, ibH, P_V_OFF in X. lia.
      - exact (NXa X).
      - pose proof (A_closeXP.hook_X_img a X). lia. }
    destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]].
    - apply (BLK b); [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
    - apply (BLK b); [apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact Hr].
    - unfold PDSL_STATICS in Hs.
      apply (A_closeXP.pl_imgX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR);
        unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
  Qed.
End W24X.

Section CloseIb.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** A_closeXP.minvc_close_hookX over the footprint ibX (its proof, the transports at ibH) *)
  Lemma minvc_close_ibX : forall F (d d' : DS) st st' m m' XL (c c' : vmc) LA LBL LBL' errv',
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (ibX F XL) m m' -> libdom LA LBL XL ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL') m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL' ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    PCONSTS_any F m' ->
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' XL c c' LA LBL LBL' errv' V REL WF CH SCR HP PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR0 XLH MI' ST' HSO HP' ALLOCINJ' ERR' AUX' LR' V' REL' WF' EAR EA ET EP EC BAND'.
    pose proof (ibX_H F XL _ m m' AOK PR0) as PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ibH F) by (unfold ibH; lia).
    exists LA, LBL', errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (A_closeXP.arena_chain_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split; [eapply (A_closeXP.scratch_ok_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact SCR| exact ET]|].
    split; [exact HP'|].
    split; [exact LR'|].
    split; [exact ALLOCINJ'|].
    split; [rewrite HSO; eapply (A_closeXP.stdout_file_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (A_closeXP.bytes_at_LBX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; lia| unfold zlength in *; rewrite to_bytes_length; lia| exact PAY]. }
    split. { rewrite EC. eapply (A_closeXP.bytes_at_LBX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (A_closeXP.ustdout_ptr_cells_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (A_closeXP.urelro_cells0_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** the same when the segment also changed the table's window (inflateBack): the table's four scratch flags kept in place
      of d_t d' = d_t d *)
  Lemma minvc_close_ibXW : forall F (d d' : DS) st st' m m' XL (c c' : vmc) LA LBL LBL' errv',
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (ibX F XL) m m' -> libdom LA LBL XL ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL') m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL' ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    zt_in_ok (d_t d') = zt_in_ok (d_t d) -> zt_out_ok (d_t d') = zt_out_ok (d_t d) ->
    zt_dict_ok (d_t d') = zt_dict_ok (d_t d) -> zt_win_ok (d_t d') = zt_win_ok (d_t d) ->
    PCONSTS_any F m' ->
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' XL c c' LA LBL LBL' errv' V REL WF CH SCR HP PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR0 XLH MI' ST' HSO HP' ALLOCINJ' ERR' AUX' LR' V' REL' WF' EAR EA EP EC T1 T2 T3 T4 BAND'.
    pose proof (ibX_H F XL _ m m' AOK PR0) as PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ibH F) by (unfold ibH; lia).
    exists LA, LBL', errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (A_closeXP.arena_chain_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split. { eapply (scratch_ok_flagsP m' d d'); [| exact T1| exact T2| exact T3| exact T4].
             eapply (A_closeXP.scratch_ok_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact SCR| reflexivity]. }
    split; [exact HP'|].
    split; [exact LR'|].
    split; [exact ALLOCINJ'|].
    split; [rewrite HSO; eapply (A_closeXP.stdout_file_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (A_closeXP.bytes_at_LBX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; lia| unfold zlength in *; rewrite to_bytes_length; lia| exact PAY]. }
    split. { rewrite EC. eapply (A_closeXP.bytes_at_LBX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (A_closeXP.ustdout_ptr_cells_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (A_closeXP.urelro_cells0_LX (ac_lo F) (ibH F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.
End CloseIb.

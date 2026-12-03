(*                         (api r2          UBSAN, lps         ;                       , for       ): D17b/DU/Tr2/Sp/PA_sites.v = the UBSan (DU)
   twin of            's                           (md5             , below): the SAME text and names, with (1) the image and vocabulary
   imports swapped to D17b/DU (AddrU; DUImg, DU RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_kit / RDriver_iface /
   RMalloc_ifaceP; DU/Pf F_printf_iface / F_pop_arg / Pf_iface; DU/Tr2 PSpFrame, ArmStmtP; DU/Sp USpPres for DP/Sp PSpPres (none of its
   names is used);           P_aflag, U_hclear (      's DU twin of P_hclear), PA_fr_lib, PA_lib, PA_minv, PA_model), (2) the r2 UBSan V
   end in minvKc_reframeA's footprint bound: ac_sp F + 1152 = P_V_OFF + 648 (plain 1168), (3) the DU pactx_ok has 6 conjuncts (CHANGES
   C1 is plain only): the destruct pattern drops PKC. Each change is marked (*               ... *). *)
(*                        (api r2         , lps         ; for        /       ,                    ): D17b/DP/Tr2/Sp/PA_sites.v =
   the 11-15 w2 D17b/DP/Sp/PA_sites.v (md5                                 ) RETARGETED to the r2 vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP} and the
   Tr2/Sp twins (P_aflag, P_hclear, PA_fr_lib, PA_lib, PA_minv, PA_model) by                       ; every change after the
   import swap is marked (*              ... *) in place. Same module and lemma names. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of A_sites.sub.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144). *)
(*                       Orig r2: minvKc_reframeA for the inlined design. (1) ONE more premise, PCONSTS_any F m-prime, LAST (ArmStmtP r1 MemInvPKc has the constant band after vm_wf; appended last so no old positional argument moves; unit-d PA_zsite / A_closeXP form). (2) the destructor writes lie below V end, ac_sp F + 1184 = P_V_OFF + 648 (the twin had the patched 1144), as P_fr_td.minvK_reframe. *)
(* [comment removed for export]












 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag U_hclear PA_fr_lib PA_lib PA_minv PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.



(* ---- from A_sites.v (md5         ) ---- *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Sites.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Lemma hs_rel_put : forall hs cs i e c0, hs_rel hp hs cs -> (i < length cs)%nat -> h_rel hp e c0 ->
    hs_rel hp (set_nth i hs e) (set_nth i cs c0).
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e c0 R Hi HR; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [_ R']. split; [exact HR| exact R'].
    - destruct R as [R1 R']. split; [exact R1|]. apply IH; [exact R'| lia| exact HR].
  Qed.
  Lemma hs_rel_clearA : forall hs cs i, hs_rel hp hs cs -> (i < length cs)%nat -> hs_rel hp (set_nth i hs h_empty) (hclear_list cs i).
  Proof.
    intros hs cs i R Hi. rewrite hclear_list_set_nth by exact Hi. apply hs_rel_put; [exact R| exact Hi|].
    unfold h_rel, hzero. cbn. repeat split; try lia. apply (proj2 (LR_HP_NONE 0)). reflexivity.
  Qed.

  (** chunks inside a window the destructor left untouched are still chunks (contents from [m], writability from a chunk at m') *)
  Lemma rw_cells_restore : forall m m' A cs,
    rw_cells psegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) ->
    stk psegs m' A (A + Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
  Proof.
    intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ ST. pose proof (cells_bytes_length cs Hwf) as CL.
    split; [split; [exact Hwf|]|].
    - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd. rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
    - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct ST as (_ & _ & S3). apply (proj1 (S3 (A + i) ltac:(lia))).
  Qed.

  (** the destructor's PRE after dsl_hclear's slot stores (su U_fr_td.minvK_reframe over the law texts) *)
  Lemma minvKc_reframeA : forall F (d dK : DS) i pv st m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) -> pactx_ok F ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1152) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->   (*               r2 UBSan V end 1152 = P_V_OFF + 648 (plain r2 1168, 11-15 1184) *)
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i dK) c' -> vm_wf dK -> mv_arena c' = mv_arena c ->
    set_nthN i (pws c') pv = pws c ->
    d_h dK = d_h d -> d_t dK = d_t d -> d_blocks dK = d_blocks d -> d_arena dK = d_arena d ->
    d_prog dK = d_prog d -> d_cfg dK = d_cfg d -> d_sched32 dK = d_sched32 d -> d_alloc_n dK = d_alloc_n d ->
    PCONSTS_any F m' ->   (* Orig r2: the constant band at m-prime, LAST *)
    MemInvPKc librep hp F i pv dK st m' c' LA LBL.
  Proof.
    intros F d dK i pv st m m' W c c' LA LBL errv V REL WF CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX AOK MU WM WB MI' ST' V' REL' WFK EAR PWS
           EH ET EB EA EP EC ES EN BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.   (*               the DU pactx_ok has 6 conjuncts (C1 is plain only) *) unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    exists errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WFK|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { rewrite PWS. apply (LR_VM m' d dK (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  Lemma implMD_bind_cps : forall {A B} (mm : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
  Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
End Sites.

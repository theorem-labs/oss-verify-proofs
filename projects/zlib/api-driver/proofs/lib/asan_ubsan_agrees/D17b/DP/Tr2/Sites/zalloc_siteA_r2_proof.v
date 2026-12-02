(*                      (                    ;                             ; proof owner       ;         R3.4 /     /     /     /
       /     ): PROOF of the PLAIN site zalloc_siteA_r2 (statement                                 by               , md5
           , unchanged; module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zalloc_siteA_r2). r2          PLAIN pin
                       , lps           Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zalloc_siteA_r2_proof.
   The DP twin of my UBSan proof                                          (        ), line for line. Route: the 11-15
   plain-tactic proof w2 D17b/DP/Sp/PA_zsite.v l.174 (zalloc_siteP; = UBSan A_sites.v zalloc_siteA); its Section hypotheses
   LR_FRAME, LR_VM, LR_ARENA, MALLOC, TW (l.91-99) are the statement's premises. r2 changes in the text: the Tr2 plain vocabulary
   (V at SPF + 520, 11-15: 536; pactx_ok's 7th conjunct PKC of                    C1, unused); the callee is the PROVED plain
   sites/dsl_zalloc_spec_r2_proof (         ,         ) in place of the 11-15 P_dsl_zalloc_spec.
   Not restated (   ): zgrow_rel, zgrow_wf, zgrant_fields, arena_chain_keep, In_lib_arena, presP_of_rpresV and the range tactics
   crngO / nwinO come from my placed plain site proof                            (        ), which states them over the same
   zgrant (zinl_mallocO_r2) and zgrow_c (zinl_grantO_r2); vm_rel_wf, arena_head_range, VAT_lengths, arena_chain_blocks_of from
   the built D17b/DP/Tr2/Pf/P_fr_lib; the rpres lemmas from DP/Sp/PSpPres. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 dsl_zalloc_spec_r2 dsl_zalloc_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_grantO_r2 zinl_grantO_r2_proof zalloc_siteA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** the site: 11-15 PA_zsite.v l.174 (zalloc_siteP), its Section hypotheses as the statement's premises *)
Theorem zalloc_siteA_r2_proof {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlib.zobj -> Z -> Prop) : zalloc_siteA_r2_stmt librep hp.
Proof.
  unfold zalloc_siteA_r2_stmt. intros LR_FRAME LR_VM LR_ARENA MALLOC TW. unfold zalloc_siteA_r2_body.
  intros until x31. intros AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST LOZ SPS SP16 NR FRM.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_ZALLOC_STACK, RMALLOC_STACK in *. unfold wz.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  (* vmc_wf c: the r2 PA_lib.u8_pre_ofA lines *)
  pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
  assert (WFC : vmc_wf c).
  { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
    all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
    all: exact (proj1 (VAT_lengths _ _ _ V)). }
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
  pose proof (vw_live _ WF) as RL.
  eapply implMD_mono.
  { eapply (dsl_zalloc_spec_r2_proof _ _ MALLOC DslZlib.Lz eq_refl eq_refl eq_refl sp (ac_sp F + 520) n (ac_lo F) (ac_ab F) c d st (ac_lb F ++ LA ++ LBL) m FR fc errv);
      [ exact V| exact WFC| clear - A16; Z.div_mod_to_equations; lia| lia| unfold VSIZE; lia
      | exact E26| rewrite E26; exact RL| lia| exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| lia
      | unfold P_ZALLOC_STACK, RMALLOC_STACK; lia| exact SP16| exact ERR| exact MEMI| exact FRM ]. }
  cbv beta. intros [b d'] st' ms' PO. unfold P_dsl_zalloc_post in PO.
  destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & SOE & ZP & CASE).
  (* the transports through the allocator call: client chunks outside V's arena/live words *)
  assert (T : forall A0 cs, rw_cells psegs m A0 cs -> rclient_range (ac_lb F ++ LA ++ LBL) sp A0 (Z.of_nat (cells_size cs)) ->
              (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> ~ vwin_al (ac_sp F + 520) a) -> rw_cells psegs m' A0 cs).
  { intros A0 cs H R NX. eapply rpres_rw_cells; [exact ZP| exact H| exact R| exact NX]. }
  assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                 rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
  { intros b0 A0 cs Hb B1 B2 H. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
    apply (T _ _ H); [right; right; exists b0; split; [exact HbL| lia]| unfold vwin_al; intros; lia]. }
  assert (COMMON : zsite_common F st st' d LA LBL sp m m' errv').
  { unfold zsite_common. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact SOE|].
    split. { destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LRr & AEF4). unfold aef_cells.
             split; [apply (T _ _ AEF1); [crngO| nwinO]|]. split; [apply (T _ _ AEF2); [crngO| nwinO]|]. split; [apply (T _ _ AEF3); [crngO| nwinO]|].
             exists rest. split; [exact LRr|].
             (*        the size of [CB 4096 _] fixed by conversion first (cbn on the unary 4096 is the slow part), then lia *)
             apply (T _ _ AEF4);
               match goal with |- context [Z.of_nat (cells_size ?cs)] => replace (Z.of_nat (cells_size cs)) with 4096 by reflexivity end.
             - unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_EXT. right; left. lia.
             - unfold vwin_al, PAEF_EXT. intros; lia. }
    split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
             exists flags, mode, tail, bufbytes. split; [apply (T _ _ F1); [crngO| nwinO]|]. split; [exact F2|]. split; [apply (T _ _ F3); [crngO| nwinO]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegs m' A0 bs).
    { intros A0 bs H B1 B2. eapply rpres_bytes_at; [exact ZP| exact H| right; right; exists (ac_buf F); split; [apply in_or_app; left; exact INB| lia]| unfold vwin_al; intros; lia]. }
    split. { apply (TB _ _ PAY); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { destruct UP as [U1 U2]. split; [apply (T _ _ U1); [crngO| nwinO]| apply (T _ _ U2); [crngO| nwinO]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha.
             eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| unfold vwin_al; lia| exact (UR a Ha)]. }
    split. { intros A0 cs H LO HI. unfold P_V_OFF in HI. apply (T _ _ H); [left; exact LO| unfold vwin_al; intros; lia]. }
    split. { eapply (presP_of_rpresV F st (LA ++ LBL) m m' sp); [exact HP| unfold P_V_OFF; exact ZP| lia| lia]. }
    unfold P_V_OFF. exact ZP. }
  (* the statics' scratch pointers and the scratch contents ride through *)
  pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
  assert (IN1 : In (p1, A1, 8208) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (IN2 : In (p2, A2, 16400) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (IN3 : In (p3, A3, 32784) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (SCC' : rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
    by (apply (T _ _ SCC); [crngO| nwinO]).
  assert (J1' : rw_cells psegs m' (A1 + 16) [CB 8192 j1]).
  { apply (TBLK _ _ _ IN1); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
  assert (J2' : rw_cells psegs m' (A2 + 16) [CB 16384 j2]).
  { apply (TBLK _ _ _ IN2); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
  assert (J3' : rw_cells psegs m' (A3 + 16) [CB 32768 j3]).
  { apply (TBLK _ _ _ IN3); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
  assert (CH' : arena_chain psegs m' (mv_arena c) (d_arena d) LA).
  { eapply arena_chain_keep; [| exact CH]. intros b0 A0 cs Hb B1 B2 H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact B1| exact B2| exact H]. }
  assert (LR' : librep m' d (pws c) LA LBL).
  { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH].
    intros a Ha.
    assert (HR : 0 <= a < 2^64 /\ rclient_addr (ac_lb F ++ LA ++ LBL) sp a /\ ~ vwin_al (ac_sp F + 520) a).
    { unfold rclient_addr, vwin_al, ralloc_static, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b0 & Hb & Hr). assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
        split; [lia|]. split; [right; right; exists b0; split; [exact HbL| exact Hr]| lia].
      - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
        split; [lia|]. split; [right; right; exists b0; split; [exact HbL| exact Hr]| lia].
      - split; [lia|]. split; [right; left; lia| lia]. }
    destruct HR as (Ha' & RC & NV). exact (proj1 (ZP a Ha' RC NV)). }
  destruct b.
  - (* granted *)
    destruct CASE as (p & A & m2 & Ed & Ea0 & BR & LOK & HPR & MU & WM & HEAP' & BLK & V'). subst d'.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    apply (proj1 (Startup_kit.rw_cells_app psegs m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
    destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', errv'.
    split; [subst a0; reflexivity|]. split; [exact COMMON|].
    exists p, A. split; [reflexivity|]. split; [exact Ea0|]. split; [exact BR|]. split; [rewrite <- E26; exact LOK|].
    split; [exact V'|]. split; [apply zgrow_rel; exact REL|]. split; [apply zgrow_wf; [exact WF| lia| rewrite <- E26; exact LOK]|].
    split. { pose proof (zgrant_fields d p (16 + n)) as (EA & _). rewrite EA. cbn [arena_chain].
             split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
    split. { unfold scratch_ok. pose proof (zgrant_fields d p (16 + n)) as (_ & _ & ET & _). rewrite ET.
             split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists ((p, A, 16 + n) :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity|].
             split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
    split. { eapply RHEAP_perm; [exact HEAP'|]. apply Permutation_middle. }
    split; [exact LR'| exact BP].
  - (* refused *)
    destruct CASE as (WHY & Ed & Ea0 & MU & WM & HEAP' & V'). subst d'.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', errv'.
    split; [subst a0; reflexivity|]. split; [exact COMMON|].
    split; [reflexivity|]. split; [exact Ea0|]. split; [exact V'|]. split; [exact CH'|].
    split. { unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|]. split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
    split; [exact HEAP'| exact LR'].
Qed.
(* Print Assumptions: in the separate check file Chk_zalloc_siteA_r2.v (              /     ). *)

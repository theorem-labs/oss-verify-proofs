(*                      (for       ,         R3.4 /     /     /     /     /     /    ): PROOF of the UBSan site zalloc_siteA_r2
   (statement                                    by          , unchanged; module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zalloc_siteA_r2). r2          UBSAN pin                     , lps          
   Route: the 11-15 proof w2 D17b/DU/Sp/A_sites.v l.184-284 (zalloc_siteA), same steps; its Section hypotheses LR_FRAME, LR_VM,
   LR_ARENA, MALLOC, TW (l.85-93) are the statement's premises. r2 changes in the text: the Tr2 UBSan vocabulary (V at SPF + 504,
   11-15: 448; PLIB_W_LO..HI for U_DSLC_LO..HI; PGOT_STDOUT / PSTDOUT_CONST / PRELRO_LO..HI of DU/RDriver_iface; presP / winVP);
   the callee is the PROVED du/dsl_zalloc_spec_r2_proof (         ) in place of the 11-15 dsl_zalloc_spec; vmc_wf c comes from
   the built DU Tr2/Sp/PA_fr_lib.vm_rel_wf as in the r2 plain PA_lib.u8_pre_ofA (11-15: A_lib.u8_pre_ofA, not built for DU).
   Used, built in        D17b/DU/Tr2/Sp/PA_fr_lib (In_lib_arena, arena_chain_blocks_of, vm_rel_wf, arena_head_range,
   VAT_lengths, dvcbn), DU/Sp/USpPres (the rpres lemmas), Lib/Frame, DU RMalloc_iface(P).
   Restated here under their 11-15 names (     small lemmas with no built r2 UBSan twin): zgrow_rel, zgrow_wf, zgrant_fields
   (A_sites.v l.55-70), arena_chain_keep (l.98), presP_of_rpresV (the r2 form of presU_of_rpresV, l.123; the plain twin
   D17b/DP/Sp/PA_zsite.v l.129), mod16_mod8_off (D17b/DP/Tr2/Sp/P_fr_note.v l.78; DU/Sp/U_fr_note not built). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 dsl_zalloc_spec_r2_proof zalloc_siteA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** 11-15 A_sites.v l.55-70: pure facts about the granted allocation (over du/dsl_zalloc_spec_r2.zgrant and
    du/zalloc_siteA_r2.zgrow_c) *)
Lemma zgrow_rel : forall hp PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrant d p t) (zgrow_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *. unfold zgrant, zgrow_c. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

(** D17b/DP/Tr2/Sp/P_fr_note.v l.78 *)
Lemma mod16_mod8_off : forall sp k, sp mod 16 = 0 -> (sp + 8 * k) mod 8 = 0.
Proof.
  intros sp k H. pose proof (Z_div_mod_eq_full sp 16) as E. rewrite H, Z.add_0_r in E. rewrite E.
  replace (16 * (sp / 16) + 8 * k) with ((2 * (sp / 16) + k) * 8) by lia. apply Z_mod_mult.
Qed.

Section ZallocSiteHelpers.
  Context {rc : runConstT}.

  (** 11-15 A_sites.v l.98: the arena chain rides through anything that keeps the blocks of [LA] *)
  Lemma arena_chain_keep : forall m m' head ar LA,
    (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
    - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
  Qed.

  (** 11-15 A_sites.v l.123 (presU_of_rpresV) in the r2 vocabulary (= the plain PA_zsite.v l.129 text): the client's view of
      an allocator call from an arm: nothing it may look at moved except V's arena/live words *)
  Lemma presP_of_rpresV : forall F st L m m' sp,
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F ++ L) sp (vwin_al (ac_sp F + P_V_OFF)) m m' -> sp <= ac_sp F -> ATOP <= ac_sp F ->
    presP F (winVP F) m m'.
  Proof.
    intros F st L m m' sp HP PR SPS CE a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right; destruct HC as (b & Hb & Hr); exists b; split; [apply in_or_app; left; exact Hb| exact Hr]| right; left].
      unfold plib_w, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. unfold pclient, winVP, vwin_al, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 Xa AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear -Hr Q1 Q4 Q5 Xa AL CE. lia.
      + clear -HC NU Xa AL CE. lia.
  Qed.
End ZallocSiteHelpers.

(** the 11-15 proof's two range tactics (A_sites.v l.203-205), with the r2 UBSan relro cell names *)
Ltac crngU := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS,
                     PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.
Ltac nwinU := unfold vwin_al, PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, PGOT_STDOUT, PSTDOUT_CONST; cbn; intros; lia.

(** ** the site: 11-15 A_sites.v l.168-284 (zalloc_siteA), its Section hypotheses as the statement's premises *)
Theorem zalloc_siteA_r2_proof {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlib.zobj -> Z -> Prop) : zalloc_siteA_r2_stmt librep hp.
Proof.
  unfold zalloc_siteA_r2_stmt. intros LR_FRAME LR_VM LR_ARENA MALLOC TW. unfold zalloc_siteA_r2_body.
  intros until x31. intros AOK V REL WF CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST LOZ SPS SP16 NR FRM.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, ZALLOC_STACK, RMALLOC_STACK in *. unfold wz.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  (* vmc_wf c: the r2 PA_lib.u8_pre_ofA lines (11-15: A_lib.u8_pre_ofA) *)
  pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
  assert (WFC : vmc_wf c).
  { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
    all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
    all: exact (proj1 (VAT_lengths _ _ _ V)). }
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
  pose proof (vw_live _ WF) as RL.
  eapply implMD_mono.
  { eapply (dsl_zalloc_spec_r2_proof _ _ MALLOC DslZlib.Lz eq_refl eq_refl eq_refl sp (ac_sp F + 504) n (ac_lo F) (ac_ab F) c d st (ac_lb F ++ LA ++ LBL) m FR fc errv);
      [ exact V| exact WFC| replace (ac_sp F + 504) with (ac_sp F + 8 * 63) by lia; apply mod16_mod8_off; exact A16| lia| unfold VSIZE; lia
      | exact E26| rewrite E26; exact RL| lia| exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| lia
      | unfold ZALLOC_STACK, RMALLOC_STACK; lia| exact SP16| exact ERR| exact MEMI| exact FRM ]. }
  cbv beta. intros [b d'] st' ms' PO. unfold dsl_zalloc_post in PO.
  destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & SOE & ZP & CASE).
  (* the transports through the allocator call: client chunks outside V's arena/live words *)
  assert (T : forall A0 cs, rw_cells psegs m A0 cs -> rclient_range (ac_lb F ++ LA ++ LBL) sp A0 (Z.of_nat (cells_size cs)) ->
              (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> ~ vwin_al (ac_sp F + 504) a) -> rw_cells psegs m' A0 cs).
  { intros A0 cs H R NX. eapply rpres_rw_cells; [exact ZP| exact H| exact R| exact NX]. }
  assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                 rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
  { intros b0 A0 cs Hb B1 B2 H. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
    apply (T _ _ H); [right; right; exists b0; split; [exact HbL| lia]| unfold vwin_al; intros; lia]. }
  assert (COMMON : zsite_common F st st' d LA LBL sp m m' errv').
  { unfold zsite_common. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact SOE|].
    split. { destruct ALLOCINJ as (AEF1 & AEF2 & AEF3 & rest & LRr & AEF4). unfold allocinj_cells.
             split; [apply (T _ _ AEF1); [crngU| nwinU]|]. split; [apply (T _ _ AEF2); [crngU| nwinU]|]. split; [apply (T _ _ AEF3); [crngU| nwinU]|].
             exists rest. split; [exact LRr|].
             (*        the size of [CB 4096 _] fixed by conversion first (cbn on the unary 4096 is the slow part), then lia *)
             apply (T _ _ AEF4);
               match goal with |- context [Z.of_nat (cells_size ?cs)] => replace (Z.of_nat (cells_size cs)) with 4096 by reflexivity end.
             - unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_EXT. right; left. lia.
             - unfold vwin_al, PAEF_EXT. intros; lia. }
    split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
             exists flags, mode, tail, bufbytes. split; [apply (T _ _ F1); [crngU| nwinU]|]. split; [exact F2|]. split; [apply (T _ _ F3); [crngU| nwinU]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegs m' A0 bs).
    { intros A0 bs H B1 B2. eapply rpres_bytes_at; [exact ZP| exact H| right; right; exists (ac_buf F); split; [apply in_or_app; left; exact INB| lia]| unfold vwin_al; intros; lia]. }
    split. { apply (TB _ _ PAY); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { destruct UP as [U1 U2]. split; [apply (T _ _ U1); [crngU| nwinU]| apply (T _ _ U2); [crngU| nwinU]]. }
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
    by (apply (T _ _ SCC); [crngU| nwinU]).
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
    assert (HR : 0 <= a < 2^64 /\ rclient_addr (ac_lb F ++ LA ++ LBL) sp a /\ ~ vwin_al (ac_sp F + 504) a).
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
(* Print Assumptions: in the separate check file Chk_zalloc_siteA_r2.v (RULING      ). *)

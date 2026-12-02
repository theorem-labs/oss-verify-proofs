(*                      (for       ,         R3.4 /     /     /     /     /     /    ): PROOF of the shared site zinl_grantO_r2
   (statement                                by          , unchanged; module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_grantO_r2). r2          PLAIN pin                     , lps          
   Route: the 11-15 proof w2 D17b/DP/Sp/P_zinlO.v l.241-355 (zinl_grantO), same steps; the 11-15 Section hypotheses LR_FRAME
   (l.202) and LR_ARENA (l.205) are the statement's first two premises. r2 changes in the text: V at SPF + 520 (11-15: 536);
   pactx_ok has the 7th conjunct of                    C1 (PKC), unused here.
   Used, built in        Tr2/Pf/P_fr_lib (arena_chain_blocks_of, dvcbn), DP/Sp/PSpPres (the rpres lemmas), Lib/Frame, RMalloc_iface(P);
   the sites zinl_mallocO_r2 (zinl_malP, zgrant, vwin_al) and dsl_zalloc_spec_r2 (zalloc_pres, the plain twin).
   Restated here under their 11-15 names (     small lemmas with no built r2 twin; the plain                  does not build in
         round l0c): zgrow_rel, zgrow_wf, zgrant_fields (D17b/DP/Sp/PA_zsite.v l.61-76), arena_chain_keep (l.104),
   presP_of_rpresV (l.129), In_lib_arena (D17b/DP/Sp/PA_fr_lib.v; r2 text Tr2/Sp/PA_fr_lib.v l.152). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 dsl_zalloc_spec_r2 zinl_grantO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** 11-15 D17b/DP/Sp/PA_zsite.v l.61-76: pure facts about the granted allocation (over zinl_mallocO_r2.zgrant and
    zinl_grantO_r2.zgrow_c) *)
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

Section ZinlGrantHelpers.
  Context {rc : runConstT}.

  (** 11-15 PA_zsite.v l.104: the arena chain rides through anything that keeps the blocks of [LA] *)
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

  (** 11-15 PA_fr_lib.v (r2 text Tr2/Sp/PA_fr_lib.v l.152) *)
  Lemma In_lib_arena : forall b LA, In b (lib_arena LA) -> In b LA.
  Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

  (** 11-15 PA_zsite.v l.129: the client's view of an allocator call from an arm: nothing it may look at moved except V's
      arena/live words *)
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
End ZinlGrantHelpers.

(** the 11-15 proof's two range tactics (P_zinlO.v l.286-288) *)
Ltac crngO := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS,
                     PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.
Ltac nwinO := unfold vwin_al, PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, PGOT_STDOUT, PSTDOUT_CONST; cbn; intros; lia.

(** ** the site: 11-15 P_zinlO.v l.222-355 (zinl_grantO), its Section hypotheses LR_FRAME / LR_ARENA as the premises *)
Theorem zinl_grantO_r2_proof {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlib.zobj -> Z -> Prop) : zinl_grantO_r2_stmt librep hp.
Proof.
  unfold zinl_grantO_r2_stmt. intros LR_FRAME LR_ARENA.
  intros F d st st' m m2 m' c LA LBL errv errv2 sp n p A AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST LOZ SPS SP16
         NR LOK MAL MU2 WM2 MI' BLK V'.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, ZINL_STACK_P, RMALLOC_STACK in *. unfold wz in *.
  destruct MAL as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
  pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  assert (LO0 : 0 <= ac_lo F) by (destruct ST as [? _]; assumption).
  (* the heap at m': the fresh block and V's two words are client writes *)
  assert (HEAP' : RHEAP st' ((p, A, 16 + n) :: ac_lb F ++ LA ++ LBL) m').
  { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
    constructor; [right; right; exists (p, A, 16 + n); split; [left; reflexivity| cbn; lia]|].
    constructor; [left; cbn; lia| constructor]. }
  (* the client view: P_zalloc.zalloc_pres_grant's own lines at the copy's footprint (no callee frame here) *)
  assert (GT : AddrP.img_hi <= ac_lo F) by lia.
  assert (ZP : zalloc_pres (ac_lb F ++ LA ++ LBL) sp (ac_sp F + 520) m m').
  { unfold zalloc_pres, rpres, vwin_al. intros a Ha HC NV.
    destruct (HPR a Ha HC) as [EQ1 WV1].
    assert (OUT : outside [(A, A + (16 + n)); (ac_sp F + 520 + 176, ac_sp F + 520 + 192)] a).
    { cbn. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HEAP' (or_introl eq_refl)) as BRX. cbn in BRX.
      destruct BRX as (B1 & B2 & B3 & B4 & B5).
      destruct HC as [HC|[HC|HC]].
      - repeat split; lia.
      - destruct HC as [HC _]. repeat split; lia.
      - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4' & _).
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HEAP') as ND. cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
        assert (NE : blk_id (p, A, 16 + n) <> blk_id b).
        { intros E. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E| exact Hb]. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HEAP' (or_introl eq_refl) (or_intror Hb) NE) as DJ.
        cbn in DJ. repeat split; lia. }
    split.
    - rewrite <- EQ1. apply MU2. rewrite wa_unsigned by lia. exact OUT.
    - intros W0. apply WM2. apply WV1. exact W0. }
  assert (ST' : stk psegs m' (ac_lo F) sp) by (eapply stk_transport_disjoint; [exact ST2| exact MU2| exact WM2| cbn; lia]).
  assert (ERR' : rw_cells psegs m' RERRNO [C4 errv2]).
  { eapply rw_cells_transport; [exact ERR2| exact MU2| exact WM2|]. cbn. unfold RERRNO. lia. }
  assert (AUX' : rauxv_ok m' (ac_ab F)).
  { eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|].
    constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]. }
  (* PA_zsite.zalloc_siteP's second half, from here: the transports through the client view *)
  assert (T : forall A0 cs, rw_cells psegs m A0 cs -> rclient_range (ac_lb F ++ LA ++ LBL) sp A0 (Z.of_nat (cells_size cs)) ->
              (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> ~ vwin_al (ac_sp F + 520) a) -> rw_cells psegs m' A0 cs).
  { intros A0 cs H R NX. eapply rpres_rw_cells; [exact ZP| exact H| exact R| exact NX]. }
  assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                 rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
  { intros b0 A0 cs Hb B1 B2 H. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
    apply (T _ _ H); [right; right; exists b0; split; [exact HbL| lia]| unfold vwin_al; intros; lia]. }
  assert (COMMON : zsite_common F st st' d LA LBL sp m m' errv2).
  { unfold zsite_common. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact SOE|].
    split. { destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LRr & AEF4). unfold aef_cells.
             split; [apply (T _ _ AEF1); [crngO| nwinO]|]. split; [apply (T _ _ AEF2); [crngO| nwinO]|]. split; [apply (T _ _ AEF3); [crngO| nwinO]|].
             exists rest. split; [exact LRr|].
             (*        the 11-15 [apply (T _ _ AEF4); [crngO| nwinO]] took 11 s (cbn on the unary 4096 of [CB 4096 _], twice);
                the size is fixed by conversion first, then the same lia without cbn *)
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
  (* the granted outcome *)
  apply (proj1 (Startup_kit.rw_cells_app psegs m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
  destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
  pose proof (vw_live _ WF) as RL.
  unfold zinl_grantP. split; [exact COMMON|]. split; [exact BR|]. split; [exact LOK|].
  split; [unfold P_V_OFF; exact V'|]. split; [apply zgrow_rel; exact REL|]. split; [apply zgrow_wf; [exact WF| lia| exact LOK]|].
  split. { pose proof (zgrant_fields d p (16 + n)) as (EA & _). rewrite EA. cbn [arena_chain].
           split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
  split. { unfold scratch_ok. pose proof (zgrant_fields d p (16 + n)) as (_ & _ & ET & _). rewrite ET.
           split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
           exists ((p, A, 16 + n) :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity|].
           split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
  split. { eapply RHEAP_perm; [exact HEAP'|]. apply Permutation_middle. }
  split; [exact LR'| exact BP].
Qed.
(* Print Assumptions: in the separate check file Chk_zinl_grantO_r2.v (RULING      ). *)

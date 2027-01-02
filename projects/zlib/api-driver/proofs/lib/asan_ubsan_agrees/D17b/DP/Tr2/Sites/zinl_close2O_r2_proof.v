(*                              PROOF of SITE zinl_close2O_r2 (statement sites/zinl_close2O_r2.v;         R3,    ,    ,    ).
   Route: the 11-15 D17b/DP/Sp/PA_zsite.v l.311-430 (minvc_close_growP, plain-tactic source in w2), over the FREE librep with
   its LR_FRAME premise; the only change is the librep conjunct: the 11-15 text grew it with LR_ARENA (librep_grow, l.116); here
   it is       's librepG, i.e. the pre-grant librep at [d] over the old arena list, framed from m1 to m2 with LR_FRAME (the
   same frame argument as librep_grow's). Small pure lemmas restated under their 11-15 names (   ): wgrow_outside / wgrow_disjoint
   (PA_zsite.v l.298, l.304), arena_chain_keep (PA_zsite.v l.104), In_lib_arena (PA_fr_lib.v l.152), nodup_map_split
   (PA_minv.v l.59). Built modules used read only (   ): D17b/DP/Tr2/Pf/P_fr_lib (arena_chain_blocks_of), RMalloc_ifaceP. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 LibRepGrant_r2 zinl_close2O_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** PA_zsite.v l.298 *)
Lemma wgrow_outside : forall W lo sp vA A n x,
  wgrow W lo sp vA A n -> (x < lo \/ sp <= x) -> ~ (vA <= x < vA + VSIZE) -> ~ (A + 16 <= x < A + 16 + n) -> outside W x.
Proof.
  intros W lo sp vA A n x WG H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WG as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.
(** PA_zsite.v l.304 *)
Lemma wgrow_disjoint : forall W lo sp vA A n B k,
  wgrow W lo sp vA A n -> (B + k <= lo \/ sp <= B) -> (B + k <= vA \/ vA + VSIZE <= B) -> (B + k <= A + 16 \/ A + 16 + n <= B) -> disjoint_from W B k.
Proof.
  intros W lo sp vA A n B k WG H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WG as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.
(** PA_fr_lib.v l.152 *)
Lemma In_lib_arena : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.
(** PA_minv.v l.59 *)
Lemma nodup_map_split : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1 l2 x y ND Hx Hy E. rewrite map_app in ND. revert ND Hx.
  induction l1 as [|a l1 IH]; intros ND Hx; [destruct Hx|]. cbn in ND. inversion ND as [|b l' NI ND']; subst.
  destruct Hx as [<-|Hx]; [| apply IH; assumption].
  apply NI. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
Qed.
(** PA_zsite.v l.104 *)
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

Lemma zgrant_arena_t : forall (d : DS) p t, d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_t (zgrant d p t) = d_t d.
Proof. intros d p t. split; reflexivity. Qed.

Theorem zinl_close2O_r2_proof {rc : runConstT} : @zinl_close2O_r2_stmt rc.
Proof.
  unfold zinl_close2O_r2_stmt.
  intros librep hp LR_FRAME F d d2 st st1 m m1 m2 W c c2 LA LBL errv1 p A n sp AOK IB1 IB2 IB3 G SPS N0
         MU WM WG MI2 ST2 BAND2 V2 REL2 WF2 EAR EHV EA EH ET EB EP EC ES EN.
  destruct G as (ZC & BR & LOK & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & LR1 & BP1).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *. unfold VSIZE in WG. pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
  destruct ZC as (MI1 & ST1 & ERR1 & AUX1 & SOE & AEF1 & SO1 & PAY1 & CFG1 & UP1 & UR1 & FRK & PR1 & ZP1).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  pose proof (zgrant_arena_t d p (16 + n)) as (EA1 & ET1). rewrite EA1 in CH1. cbn [arena_chain] in CH1.
  destruct CH1 as (_ & _ & _ & AP & TR & next & HC & CH1').
  assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH1').
  (* blocks of the old chain and of the library are disjoint from the fresh block and from the stack and V *)
  assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                 rw_cells psegs m1 A0 cs -> rw_cells psegs m2 A0 cs).
  { intros b0 A0 cs Hb B1 B2 H.
    assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
    { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
    assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND.
      intros E.
      rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
      apply NI. rewrite E. apply in_map. exact Hb. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
    cbn in DJ.
    eapply rw_cells_transport; [exact H| exact MU| exact WM|].
    eapply wgrow_disjoint; [exact WG| lia| lia| lia]. }
  #[local] Ltac img WG := eapply wgrow_disjoint; [exact WG| cbn; lia| cbn; lia| cbn; lia].
  exists ((p, A, 16 + n) :: LA), LBL, errv1.
  split; [exact V2|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND2|].
  split. { rewrite EAR, EA. cbn [arena_chain].
           split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact AP|]. split; [exact TR|]. exists next. split.
           - eapply rw_cells_transport; [exact HC| exact MU| exact WM| img WG].
           - eapply arena_chain_keep; [| exact CH1']. intros b0 A0 cs Hb Ba Bb H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact Ba| exact Bb| exact H]. }
  split. { pose proof SCR1 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
           rewrite ET1 in T1, T2, T3, T4.
           unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
           exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
           assert (INL : forall b0, In b0 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b0 (LA ++ LBL)).
           { intros b0 Hb. apply in_or_app. left. destruct LA0 as [|x LA0']; cbn in ELA.
             - injection ELA as E1 E2 E3 E4. rewrite E4. exact Hb.
             - injection ELA as E1 E2. rewrite E2. apply in_or_app. right. right. exact Hb. }
           split; [eapply rw_cells_transport; [exact SCC| exact MU| exact WM| unfold PDSL_STATICS; img WG]|].
           split. { apply (TBLK (p1, A1, 8208)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
           split. { apply (TBLK (p2, A2, 16400)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
           apply (TBLK (p3, A3, 32784)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
  split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU| exact WM|].
           eapply Forall_impl; [| exact WG]. intros [l h] X. unfold rclient_write_ok. cbn [fst snd] in X |- *.
           destruct X as [X|[X|X]]; [left; lia| left; lia| right; right]. exists (p, A, 16 + n). split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
  split. { (* THE r2 CHANGE:       's librepG, the pre-grant librep at [d] over [LA], framed from m1 to m2 *)
           exists p, A, (16 + n), LA, d.
           split; [reflexivity|]. split; [exact EA|]. split; [exact EH|]. split; [exact ET|]. split; [exact EB|].
           unfold pws. rewrite EHV. fold (pws c).
           apply (LR_FRAME m1 m2 d (pws c) LA LBL LR1); [| exact ABO].
           intros a Ha. apply MU. unfold PLIB_W_LO, PLIB_W_HI in Ha.
           assert (R : 0 <= a < 2^64 /\ ((exists b0, In b0 (LA ++ LBL) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0) \/ AddrP.d_fa_n <= a < AddrP.d_environ)).
           { destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
             - assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
               split; [lia|]. left. exists b0. split; [apply in_or_app; right; exact Hb| exact Hr].
             - apply In_lib_arena in Hb. assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact Hb).
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
               split; [lia|]. left. exists b0. split; [apply in_or_app; left; exact Hb| exact Hr].
             - split; [lia|]. right. exact Ha. }
           destruct R as [Ra R]. rewrite wa_unsigned by lia.
           destruct R as [(b0 & Hb & Hr)|R].
           + assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
             { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
             assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
             { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND. intros E.
               rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
               apply NI. rewrite E. apply in_map. exact Hb. }
             pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
             cbn in DJ. eapply wgrow_outside; [exact WG| lia| lia| lia].
           + eapply wgrow_outside; [exact WG| lia| lia| lia]. }
  split. { unfold aef_cells in AEF1 |- *. rewrite EC, ES, EN. destruct AEF1 as (Q1 & Q2 & Q3 & rest & LRr & Q4). unfold PAEF_BLOCK, PAEF_EXT in *.
           split; [eapply rw_cells_transport; [exact Q1| exact MU| exact WM| img WG]|].
           split; [eapply rw_cells_transport; [exact Q2| exact MU| exact WM| img WG]|].
           split; [eapply rw_cells_transport; [exact Q3| exact MU| exact WM| img WG]|].
           exists rest. split; [exact LRr|]. eapply rw_cells_transport; [exact Q4| exact MU| exact WM|].
           change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. img WG. }
  split. { destruct SO1 as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
           split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| img WG]|]. split; [exact F2|].
           split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| change (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024; img WG]| auto]. }
  assert (TB : forall A0 bs, bytes_at psegs m1 A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
               bytes_at psegs m2 A0 bs).
  { intros A0 bs H B1 B2.
    assert (NE : blk_id (p, A, 16 + n) <> blk_id (ac_buf F)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND. intros E. symmetry in E.
      exact (nodup_map_split blk_id (ac_lb F) (((p, A, 16 + n) :: LA) ++ LBL) (ac_buf F) (p, A, 16 + n) ND INB ltac:(apply in_or_app; left; left; reflexivity) E). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)
                  ltac:(apply in_or_app; left; exact INB) NE) as DJ. cbn in DJ.
    eapply bytes_at_transport; [exact H| exact MU|]. eapply wgrow_disjoint; [exact WG| lia| lia| lia]. }
  split. { rewrite EP. apply (TB _ _ PAY1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
  split. { rewrite EC. apply (TB _ _ CFG1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
  rewrite EP, EC. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
  split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR1| exact MU| exact WM| img WG]. }
  split. { destruct UP1 as [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *.
           split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| img WG]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| img WG]]. }
  split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR1 a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
           eapply wgrow_outside; [exact WG| lia| lia| lia]. }
  split; [exact MI2|]. split; [exact ST2|].
  eapply rauxv_ok_frame; [exact AUX1| exact MU| exact WM|].
  eapply Forall_impl; [| exact WG]. intros [l h] X. unfold VSIZE in X. cbn [fst snd] in X |- *. unfold RAUXV_CELL. lia.
Qed.

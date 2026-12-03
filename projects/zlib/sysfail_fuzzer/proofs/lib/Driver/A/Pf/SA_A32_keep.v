(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Export ShzArithA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP GlobShzTopSA ASpPresSA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AFake_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations. Open Scope Z_scope.
Local Lemma put_stack m lo hi a (v : word) : lo <= a -> a+8 <= hi ->
 mem_inv psegsAS m /\ stk psegsAS m lo hi ->
 let m' := write_to_mem m (wa a) (le8 v) in mem_inv psegsAS m' /\ stk psegsAS m' lo hi.
Proof.
 intros H1 H2 [MI ST]. pose proof ST as (L & H & W).
 assert (WR : wr_at psegsAS m a 8).
 { split; [lia|]. split; [lia|]. intros i I. apply (proj1 (W (a+i) ltac:(lia))). }
 split.
 - apply (mem_inv_store_cbytes psegsAS m (wa a) (C8 v)); [exact MI|exact I|].
   pose proof (wr_at_store_ok psegsAS m a 8 0 8 WR ltac:(lia) ltac:(lia)) as K. rewrite Z.add_0_r in K. exact K.
 - apply stk_write; [exact ST|lia|rewrite length_le8; lia].
Qed.
Local Definition put (m : word -> option byte) (a : Z) (w : word) := write_to_mem m (wa a) (le8 w).
Definition stat6_mem m B present size k2 k3 k4 k5 :=
  let a := B-32 in put (put (put (put (put (put m (B+80) present) (B+72) size) a k2) (a+8) k3) (a+16) k4) (a+24) k5.

Lemma stat6_writes m B p z w2 w3 w4 w5 :
  0 <= B-32 -> B+88 <= 2^64 ->
  let m' := stat6_mem m B p z w2 w3 w4 w5 in
  munch [(B-32,B+88)] m m' /\ wmono psegsAS m m'.
Proof.
  intros L H. cbv zeta. unfold stat6_mem, put. split.
  - do 6 (apply munch_write; [|lia|rewrite length_le8; lia|rewrite length_le8; left; split; cbn; lia]). apply munch_refl.
  - do 6 apply wmono_write. apply wmono_refl.
Qed.

Section Keep32.
Context {rc : runConstT}.
Variable librep : ArmStmtSA.mem -> DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj -> list Z -> list (AsanCtrl.aptr * Z * Z)%type -> list (AsanCtrl.aptr * Z * Z)%type -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.

Local Lemma stat6_rep_heap : forall hp AI F FB RNG d s m c LA LBL er p z k2 k3 k4 k5,
  actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
  ABase.ablk FB (FB + AFake_iface.fk_fsize 4) ->
  A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL er ->
  let m' := stat6_mem m (ac_s1 F) p z k2 k3 k4 k5 in
  librep m' d (pws c) LA LBL /\
  AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (A_minvA.LBa (arm_ctxA F FB) LA LBL) m' /\ astr_okSA m'.
Proof.
  intros hp AI F FB RNG d s m c LA LBL er p z k2 k3 k4 k5 OK E AL MO.
  pose proof (actx_site_pushA F FB OK AL) as SITE.
  pose proof OK as (_ & LOW & ROOM & SPAB & AB47 & _). unfold ARM_STACK_A in ROOM. unfold SA_DS_FRAME in E.
  pose proof (@ATOP_lo rc) as AL0.
  set (B := ac_s1 F) in *. set (W := [(B-32,B+88)]).
  pose proof (stat6_writes m B p z k2 k3 k4 k5 ltac:(lia) ltac:(lia)) as [MU WM]. fold W in MU.
  set (m' := stat6_mem m B p z k2 k3 k4 k5) in *.
  assert (WA : A_minvA.warmGA false (arm_ctxA F FB) 0 W []).
  { apply A_minvA.warmA_cons_stk; [change (ac_lo F + 4096 <= B-32); lia|change (B+88 <= ac_sp F); lia|apply A_minvA.warmA_nil]. }
  assert (SI : A_minvA.scr_ivsA LA []) by (intros iv []).
  pose proof MO as (_ & _ & _ & CH & _ & HP & LR & _).
  assert (AST : astr_okSA m) by (unfold A_minvA.MemInvAo in MO; tauto).
  assert (KB : false = true -> In (ds_fkblkA 0) (ac_fk (arm_ctxA F FB)) /\ 0 mod 32 = 0 /\ 0 <> ac_fr (arm_ctxA F FB)) by discriminate.
  split.
  - refine (@A_minvA.librep_frame_armA rc _ AI LR_FRAME false (arm_ctxA F FB) 0 RNG W [] s LA LBL m m' WA HP SI SITE MU WM KB d (pws c) LR _).
    eapply A_minvA.arena_chain_blocks_ofA; exact CH.
  - split.
    + eapply AMalloc_iface.AI_frame; [exact HP | exact MU | exact WM |].
      constructor; [|constructor]. left. left. cbn. split; lia.
    + exact (@A_minvA.astr_okSA_frame_armA rc AI false (arm_ctxA F FB) 0 RNG W [] s LA LBL m m' WA HP SI SITE MU WM KB AST).
Qed.
Lemma stat6_meminv : forall hp AI F FB RNG d s m c p z k2 k3 k4 k5,
 actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ABase.ablk FB (FB + AFake_iface.fk_fsize 4) ->
 MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
 MemInvAc librep hp AI (arm_ctxA F FB) RNG d s (stat6_mem m (ac_s1 F) p z k2 k3 k4 k5) c.
Proof.
 intros hp AI F FB RNG d s m c p z k2 k3 k4 k5 OK E AL H0.
 apply MemInvAc_iff in H0. destruct H0 as (LA & LBL & er & MO).
 pose proof (stat6_rep_heap hp AI F FB RNG d s m c LA LBL er p z k2 k3 k4 k5 OK E AL MO) as (LR1 & HP1 & AST1).
 pose proof (actx_site_pushA F FB OK AL) as AOK. set (G := arm_ctxA F FB) in *.
 set (B := ac_s1 F) in *. set (W := [(B-32,B+88)]). set (m' := stat6_mem m B p z k2 k3 k4 k5) in *.
 change (actx_siteA G) in AOK. change (ac_sp G = B + SA_DS_FRAME) in E. unfold SA_DS_FRAME in E.
 pose proof AOK as (_ & LOW & ROOM & SPAB & AB47 & _ & INB & _ & _ & FKA & (cl & INF & FS) & _).
 unfold ARM_STACK_A in ROOM. pose proof (@ATOP_lo rc) as AL0.
 pose proof (stat6_writes m B p z k2 k3 k4 k5 ltac:(lia) ltac:(lia)) as [MU WM]. fold W m' in MU. fold m' in WM.
 assert (WA : warmGA false G 0 W []) by (apply warmA_cons_stk; [lia|lia|apply warmA_nil]).
 assert (SI : scr_ivsA LA []) by (intros iv []).
 assert (KB : false = true -> In (ds_fkblkA 0) (ac_fk G) /\ 0 mod 32 = 0 /\ 0 <> ac_fr G) by discriminate.
 destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & SYS & SB & GZ & ASTR).
 fold (LBa G LA LBL) in HP.
 assert (INBr : In (ac_buf G) (ac_lb G ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
 assert (DJ : forall a n, a+n <= ATOP -> disjoint_from W a n) by (intros; unfold W; cbn; split; [left;lia|exact I]).
 assert (HW : ASpKitSA.win_amem W) by (constructor; [right; unfold HIGHMEM_LO; cbn; lia|constructor]).
 assert (VTOP : V_A G + VSIZE <= ATOP).
 { pose proof (FKA _ INF) as FKB. change (ABase.ablk (ac_fr G) (ac_fr G + AFake_iface.fk_fsize cl)) in FKB. unfold ABase.ablk, ABase.KLS in FKB. change (32 + 648 <= AFake_iface.fk_fsize cl) in FS. change (ac_fr G + 32 + 648 <= ATOP). lia. }
 assert (WFS : mem_inv psegsAS m' /\ stk psegsAS m' (ac_lo G) (ac_sp G)).
 { unfold m', stat6_mem. do 6 (apply put_stack; [lia|lia|]). split; assumption. }
 destruct WFS as [MI1 ST1].
 exists LA, LBL, er.
 split. { unfold VAT in *. eapply rw_cells_transport; [exact V|exact MU|exact WM|]. rewrite vcells_size. apply DJ. exact VTOP. }
 split; [exact REL|]. split; [exact WF|].
 split. { eapply arena_chain_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); try eassumption. intros b Hb; exact Hb. }
 split. { eapply ASpKitSA.scratch_okA_munchD; [exact SCR|reflexivity|exact MU|apply DJ;lia..|].
   intros b Hb. apply DJ. assert (HbL : In b (ac_lb G ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb). exact (proj2 (proj2 (blkA_range AI _ _ _ G LA LBL m b HP HbL))). }
 split; [exact HP1|]. split; [exact LR1|]. split; [eapply aef_cells_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); eassumption|].
 split. { eapply ASpPresSA.stdout_file_munchA; [exact SO|exact MU|apply DJ;lia|apply DJ;lia]. }
 split. { eapply bytes_at_blk_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
 split. { eapply bytes_at_blk_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
 split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
 split; [eapply errno_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); eassumption|]. split; [eapply astdout_ptr_cells_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); eassumption|].
 split; [exact MI1|]. split; [exact ST1|]. split; [eapply rauxv_ok_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); eassumption|]. split; [eapply rt_cells_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); eassumption|].
 split. { unfold stk_shz0 in *. eapply ASpKitSA.shz0_munch_band; [exact SZ0|exact MU|exact HW| | |]; unfold ARM_STACK_A; lia. }
 split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW|exact WM]. }
 split; [eapply shz0_V_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); eassumption|].
 split. { eapply GlobShzTopSA.glob_shzSA_magree; [exact (DrvAgree.magree_of_munch psegsAS W m m' MU WM)| |exact GLOB].
   intros x (y & R & ->). change (~ (B-32 <= AsanEmbed.shad y < B+88) /\ True). split; [|exact I]. assert (Hsh : AsanEmbed.shad y < ATOP). { unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. pose proof (div8_bounds y). lia. } lia. }
 split; [eapply vhull_okA_mono; [exact VH|exact WM|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
 split. { split; [eapply penvA_m_frame_armA with (m:=m) (F:=G) (W:=W) (AI:=AI) (RNG:=RNG) (s:=s) (LA:=LA) (LBL:=LBL) (loc:=false) (FB:=0) (S:=[]); eassumption|exact PENr]. }
 split; [exact ERRV|]. split; [eapply ASpPresSA.sys_cells_imgSA; [exact SYS|exact MU|apply DJ;lia]|].
 split; [eapply ASpPresSA.sbufs_cellsA_img; [exact SB|exact MU|apply DJ;lia]|]. split; [exact GZ|exact AST1].
Qed.
End Keep32.

(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (             ,                      ): the Both package's AU21e.LibA.Shadow / AU21e.Spec.AsanEmbed are      's LibA.Shadow / Spec.AsanEmbed (definitions identical); AU21e.LibA.StepF stays (placed there); paths only. *)
(*                             (      ): over                                                              3 border Require(s) re-pointed at the twin's D17b/ texts, 9 line(s) changed; nothing else differs *)
(* BOTH-image text                       (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdA4.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 4 such place(s) here.
   HELD AND BUILT by b6 (                ), seat of             , since             's marker of                   
   mmap-port's draft          byte for byte but for this note; first compile green in my twin over mmap-port's laid
   lower six. Every head is the template's; the four numbers are inside the proof. *)
(*         (ASan arm 16's contract A_irwStmt.inflateSetDictionary_stmtA r2, r0           ;          ): case G, the
   window UNSET and its zalloc GRANTED (U's isd_case_grant): the checks pass, updatewindow calls the zalloc hook, the
   hook grants a block at A, updatewindow sets the window W = A + 32 and copies the dictionary into it, returns 0;
   inflateSetDictionary sets havedict = 1 and returns Z_OK.
   - the model: ZiSetdictU.isd_run_grant (one ZA in the log); A_isdA3.implMDA_tail_mapU moves the hook's post to the
     call's value; the twin's run takes the grant's bytes in memory as the window's initial content
     (ZiSetdictRep.garb_of, ZSeqSD.SEQ_inflateSetDictionary), A_isdKit2A.isd_corrA relates UWK's result to uw_out;
   - the machine: as case D (A_isdA3) to the hook, then A_isdF.isdA_uw_ok;
   - the post: the heap by AI_frame and AI_perm (the grant joins the block list), the bytes by the hook's frame rule,
     the representation by A_isdKit3A.srep_infA_at_newU at the new window, the grant apart from every block by
     AI_blocks_disjoint / AI_blocks_nodup, CAR by InflateCarrier.car_setdict. NEW. *)
(* SPEED EDITION (             ,                 ;            's route (a) of          ;    , proof only). Every
   sentence below is the green ASan twin's speed edition (                               , md5                                            's
   Qed cuts over context dumps,            's fupdW_goF, the per-premise bracket split), relabelled by relabel_au r14
   (paths only: 128 path rewrites, 78 AddrA. qualifiers; its two REVIEW lines, VOCAB ArmStmtA and ZLIB
   f_inflateSetDictionary, are the same lines as in my Both port: a module import and a name, no walk), with the AU
   stack budget the AU contracts state (my AU A_isdF: lo + 256 <= sp, munch (sp - 256, ..)): the 49 forms
   lo + 240 / SPv - 240 / SP - 240 -> 256 (                 ); and one AU-side proof line as in my Both port: AU's
   A_hclearA has no A_rt_pages, so rt_cellsA_munch's side goal needs no unfold (                 ). It imports the same 91 modules as my Both port
   edition          (                ). isd_goalG and isd_case_grantA must print SAME as in that edition (Print / About
   dumps of both, before publishing); the other names are the twin's helper lemmas. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateIeq InflateIeqApi
  InflateCarDef InflateCarrier ModelRel.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAShadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwhookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwGDm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdKit2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdRunA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdKit3A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZSeqSD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               (proof only):            's fupdW_goF (its A_isyncA speed edition         ):      's
   A_isyncKitA.fupdW_goA with each field's disjointness lia run after `clear - B` (B: the base's bounds) *)
Local Ltac fupdW_goF B Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]; clear - B;
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
Local Notation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Ltac hideW H := let T := type of H in change (id T) in H.
Local Ltac unhideW H := unfold id in H.
Local Ltac djW := cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].

(*               (speed edition, proof only): the self / window block of a setter chain, as equations over variables, so
   the client-frame proof rewrites with them instead of leaving `cbn` conversions over the large states to the kernel
   (they cost ~2.8 s of one Qed) *)
Lemma isd_sb_hd : forall s v, is_self_blk (iset_havedict s v) = is_self_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_sb_win : forall s v, is_self_blk (iset_window s v) = is_self_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_sb_wh : forall s v, is_self_blk (iset_whave s v) = is_self_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_sb_wn : forall s v, is_self_blk (iset_wnext s v) = is_self_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_sb_ws : forall s v, is_self_blk (iset_wsize s v) = is_self_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_sb_wb : forall s v, is_self_blk (iset_window_blk s v) = is_self_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_wb_hd : forall s v, is_window_blk (iset_havedict s v) = is_window_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_wb_win : forall s v, is_window_blk (iset_window s v) = is_window_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_wb_wh : forall s v, is_window_blk (iset_whave s v) = is_window_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_wb_wn : forall s v, is_window_blk (iset_wnext s v) = is_window_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_wb_ws : forall s v, is_window_blk (iset_wsize s v) = is_window_blk s. Proof. intros; reflexivity. Qed.
Lemma isd_wb_wb : forall s v, is_window_blk (iset_window_blk s v) = v. Proof. intros; reflexivity. Qed.
Local Ltac isd_blk_rw := repeat first [rewrite isd_sb_hd | rewrite isd_sb_win | rewrite isd_sb_wh | rewrite isd_sb_wn
  | rewrite isd_sb_ws | rewrite isd_sb_wb | rewrite isd_wb_hd | rewrite isd_wb_win | rewrite isd_wb_wh | rewrite isd_wb_wn
  | rewrite isd_wb_ws | rewrite isd_wb_wb].
Local Ltac isd_blk_rw_in H := repeat first [rewrite isd_sb_hd in H | rewrite isd_sb_win in H | rewrite isd_sb_wh in H
  | rewrite isd_sb_wn in H | rewrite isd_sb_ws in H | rewrite isd_sb_wb in H | rewrite isd_wb_hd in H | rewrite isd_wb_win in H
  | rewrite isd_wb_wh in H | rewrite isd_wb_wn in H | rewrite isd_wb_ws in H | rewrite isd_wb_wb in H].

Section IsdG.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  Variables (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
            (HA : Z -> option Z) (m : mem)
            (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (FR : bvmap 5 word) (fc : bv 32) (lo pv dp : Z) (dc : list Z) (z : zstrm) (ist : inflate_state).
  Hypothesis PRE : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo A_irwStmt.ISDW_STACK_A.
  Hypothesis AU1 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis AU2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis SR : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist.
  Hypothesis PVB : exists b, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b.
  Hypothesis APT : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp.
  Hypothesis FPS : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist.
  Hypothesis BY : bytes_at psegs m dp (Stdio.to_bytes dc).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) dc.
  Hypothesis DL : zlength dc < 2^31.
  Hypothesis DP0 : 0 < dp.
  Hypothesis DBLK : exists b, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b.
  Hypothesis DAP : dp + zlength dc <= lo \/ bv_unsigned sp <= dp.
  Hypothesis DX : forall a, dp <= a < dp + zlength dc ->
    ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a.
  Hypothesis SLD : A_irwStmt.slice_okIA RNG m dp (Z.max 1 (zlength dc)).
  Hypothesis CAR : InflateCarDef.CAR ist.

  Definition isd_goalG : Prop :=
    implMDA RNG
      (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d) s
      (A_irwStmt.isdw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz dp) (wz (zlength dc)) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz A_irwStmt.A_INFLATESETDICTIONARY) fc None m (seg_rom psegs)).

  (*               (speed edition, proof only): the Qed cut of isd_case_grantA (one Qed of 5.2 s). After the body walk (isd_grant_bodyA) and after updatewindow's return (isd_grant_postA) the proof continues in these two lemmas, each over the proof context at its cut (generated from context dumps; they re-bind the Section's names the proof changed in place, with AHEAPa / CI spelled out; the old proof text unchanged inside) *)
  (*               (speed edition): isd_grant_postA's Qed (5.1 s) cut again: the twin's run and the stack's shadow window (isd_grant_twinA) and the client frame (isd_grant_frameA), each over the proof context at its cut, as above *)
  (*               (speed edition): the zlib stream's rep at m4, moved out of isd_grant_frameA's proof (Qed 5.1 s) as a lemma over the proof context inside that block (as above; the old proof text unchanged inside) *)
  Lemma isd_grant_srepA :
    forall (AI : AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z))
      (L : alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ablock)
      (HA : Z -> option Z)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo pv dp : Z)
      (dc : list Z)
      (z : zstrm)
      (ist : inflate_state)
      (PRE : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo A_irwStmt.ISDW_STACK_A)
      (AU1 : In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L))
      (AU2 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (SR : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist)
      (PVB : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b)
      (APT : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp)
      (FPS : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist)
      (BY : bytes_at psegs m dp (Stdio.to_bytes dc))
      (BR : Forall (fun b : Z => 0 <= b < 256) dc)
      (DL : Z.of_nat (length dc) < 2 ^ 31)
      (DP0 : 0 < dp)
      (DBLK : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b),
    let SPv : Z := bv_unsigned sp in
    forall (DAP : id (dp + Z.of_nat (length dc) <= lo \/ SPv <= dp))
      (DX : forall a : Z, dp <= a < dp + zlength dc -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a)
      (SLD : A_irwStmt.slice_okIA RNG m dp (1 `max` zlength dc))
      (CAR : id (InflateCarDef.CAR ist))
      (P : id (ZiSetdictU.isd_pass ist dc))
      (WBI : is_window_blk ist = None)
      (AB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (s' : inflate_state)
      (S h AS nS : Z)
      (ipad : list byte)
      (SQR : ZiSeqR.SEQr ist s')
      (SAt : id (ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S 0 h))
      (GEO : id (isdA_geo SPv lo pv S))
      (FP : id (isdA_fp RNG SPv pv S))
      (IPRE : id (isdA_pre m lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (WAP : id (0 <> 0 -> 0 + arr_len (is_window s') <= lo \/ SPv <= 0))
      (INS : In (AS, AS + nS) (A_irwStmt.strm_ivlsIA (LibRepA.bmapA (d_blocks d) LBL) pv ist))
      (AS1 : AS <= S)
      (AS2 : S + 7176 <= AS + nS)
      (SQ : InflateIeq.SEQ ist s')
      (EM : is_mode s' = is_mode ist)
      (EW : is_wrap s' = is_wrap ist)
      (EWB : is_window_blk s' = is_window_blk ist)
      (ESB : is_self_blk s' = is_self_blk ist)
      (EWBI : is_wbits s' = is_wbits ist)
      (EWS : is_wsize s' = is_wsize ist)
      (EWH : is_whave s' = is_whave ist)
      (EWN : is_wnext s' = is_wnext ist)
      (EHD : is_havedict s' = is_havedict ist)
      (WR : 0 <= is_wrap ist <= 7)
      (WB15 : is_wbits ist <= 15)
      (WBX : id (is_wbits ist = 0 /\ (is_mode ist = HEAD \/ is_mode ist = BAD \/ is_mode ist = SYNC) \/ 8 <= is_wbits ist <= 23))
      (WRB : id (is_wrap ist = 0 -> 8 <= is_wbits ist))
      (ZS : id (ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z))
      (GZ : ZRepA.gzh_addrA HA (is_head s') h)
      (SC : id (ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := 0 |} (iset_head s' h)))
      (LE : id (MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))))
      (WK : id (MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))))
      (CO : id (MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))))
      (WI : id (0 <> 0 -> MemRel.cells Segs6a.s6a_segs m 0 1 1 (arr_len (is_window s')) (arr_get (is_window s'))))
      (RG : id (ZiRepA.isk_rangesA s'))
      (SHs : id (ZiRepA.isk_shA m s' S 0 pv))
      (IV : id (ZiRepA.isk_invA s' S 0 pv))
      (APt : id (ZiRepA.isk_apartA pv S 0 s'))
      (WRb : id (ZiRepA.isk_wrA m s' S 0 pv))
      (BL : id (ZiRepA.isk_blocksA 32 (LibRepA.bmapA (d_blocks d) LBL) s' S 0))
      (S16 : S mod 16 = 0)
      (SI : AddrAU.img_hi <= S)
      (SH47 : S + ZiRepA.IS_SIZE_A <= 2 ^ 47)
      (SAM : amem_rng S ZiRepA.IS_SIZE_A)
      (PVI : AddrAU.img_hi <= pv)
      (PVM : amem_rng pv 112)
      (WSZ : id (is_wsize s' = 0 \/ 0 <> 0 /\ is_wsize s' = arr_len (is_window s')))
      (WIV : id (0 <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ 0 mod 16 = 0 /\ AddrAU.img_hi <= 0 /\ 0 + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng 0 (arr_len (is_window s'))))
      (WEQ : id (0 = 0 <-> is_window_blk s' = None))
      (WHN : id (is_wsize s' <> 0 -> is_wnext s' <= is_wsize s' /\ is_whave s' <= is_wsize s'))
      (WIN : id (is_wsize s' <> 0 -> is_whave s' < is_wsize s' -> is_wnext s' = is_whave s'))
      (WS0 : is_wsize s' = 0)
      (WHI : 0 <= is_whave ist <= is_wsize ist)
      (WNI : 0 <= is_wnext ist <= is_wsize ist)
      (WB8 : 8 <= is_wbits ist)
      (P' : ZiSetdictU.isd_pass s' dc)
      (RUN : Inflate.inflateSetDictionary_m (hooksD req_fa G0) ist {| zc_input := []; zc_avail_out := 0; zc_strm := z |} dc {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (shl32 1 (is_wbits ist))))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK, {| zg_tick := m32 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} + 1); zg_sched32 := zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_cfg := zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_log := ZA (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) (req_fa (shl32 1 (is_wbits ist)) 1) :: zg_log {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} |}))
      (CAR' : id (InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (2 ^ is_wbits s')))) 1))),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m)
      (RV0 : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI))
      (LREL : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ST : stk psegs m lo SPv)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4320 <= SPv)
      (SPT : SPv <= ABase.al_top L)
      (SP16 : SPv mod 16 = 0)
      (SZ0 : stk_shz0 psegs m SPv 4320)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (FIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (G1 : lo + 256 <= SPv)
      (G2 : SPv mod 16 = 0)
      (G3 : SPv <= 2 ^ 47)
      (G4 : HIGHMEM_LO <= SPv - 256)
      (G5 : 0 < pv)
      (G6 : pv mod 8 = 0)
      (G7 : id (amem_rng pv 112))
      (G8 : id (pv + 112 <= lo \/ SPv <= pv))
      (G9 : AddrAU.img_hi <= pv)
      (G10 : 0 < S)
      (G11 : S mod 8 = 0)
      (G12 : id (amem_rng S 7176))
      (G13 : id (S + 7176 <= lo \/ SPv <= S))
      (G14 : AddrAU.img_hi <= S)
      (G15 : id (pv + 112 <= S \/ S + 7176 <= pv))
      (G16 : AddrAU.img_hi <= lo)
      (pbd : aptrA)
      (Abd nbd : Z)
      (INd : In (pbd, Abd, nbd) (LB ++ LBL))
      (D1 : Abd <= dp)
      (D2 : dp + Z.of_nat (length dc) <= Abd + nbd)
      (DB1 : ABase.AIMG_HI <= Abd)
      (DB2 : 0 <= nbd)
      (DB3 : Abd + nbd <= ATOP)
      (IND0 : In (to_ablock (pbd, Abd, nbd)) LB0)
      (pbp : aptrA)
      (Abp nbp : Z)
      (INp : In (pbp, Abp, nbp) (LB ++ LBL))
      (PB1 : Abp <= pv)
      (PB2 : pv + 112 <= Abp + nbp)
      (INP0 : In (to_ablock (pbp, Abp, nbp)) LB0)
      (pS : aptrA)
      (AS0 nS0 : Z)
      (LS : LibRepA.bmapA (d_blocks d) LBL (is_self_blk s') = Some (pS, AS0, nS0))
      (ES : S = AS0 + 32)
      (ESZ : S + 7176 <= AS0 + nS0)
      (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0))
      (INS0 : In (to_ablock (pS, AS0, nS0)) LB0)
      (P2 : 256 <= 2 ^ is_wbits s' <= 32768)
      (SST : id (S + 7176 <= SPv - 4320 \/ SPv <= S))
      (DST : id (dp + Z.of_nat (length dc) <= SPv - 4320 \/ SPv <= dp))
      (PST : id (pv + 112 <= SPv - 4320 \/ SPv <= pv))
      (PSA : id (pv + 112 <= S \/ S + 7176 <= pv))
      (SAMu : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (PAMu : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (DXS : id (Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp))
      (CB0 : id (CkAShadow.ck_buf RNG m dp dc))
      (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)] |}))
      (m1 : mem)
      (junk : list byte)
      (y14 y15 y16 y17 : word)
      (POST1 : isdA_post m m1 lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (MU1 : munch [(SPv - 256, SPv)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (RT1 : rt_cellsA m1)
      (ST1 : stk psegs m1 lo (SPv - 80))
      (FR1 : isdA_frame SPv m1 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (ZC1 : rw_cells psegs m1 (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)])
      (HC1 : rw_cells psegs m1 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZP1 : shz0 psegs m1 pv 112)
      (SZS1 : shz0 psegs m1 S 7176)
      (PVR : 0 <= pv /\ pv + 112 <= 2 ^ 47)
      (SR47 : 0 <= S /\ S + 7176 <= 2 ^ 47)
      (KEEP1 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m1 (wa x) = m (wa x))
      (CB1 : CkAShadow.ck_buf RNG m1 dp dc)
      (m2 : mem)
      (z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 : word)
      (MU2 : munch [(SPv - 256, SPv - 80)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (RT2 : rt_cellsA m2)
      (ST2 : stk psegs m2 lo (SPv - 80))
      (FR2 : isdA_frame SPv m2 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC2 : rw_cells psegs m2 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS2 : shz0 psegs m2 S 7176)
      (MU12 : munch [(SPv - 256, SPv)] m m2)
      (WM12 : wmono psegs m m2)
      (KEEP2 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m2 (wa x) = m (wa x))
      (SHK2 : forall a : Z, 0 <= a < 2 ^ 47 -> m2 (wa (shadow_of a)) = m (wa (shadow_of a)))
      (AG2 : forall A n : Z, 0 <= A -> A + n <= 2 ^ 64 -> A + n <= SPv - 256 \/ SPv <= A -> ZiRepLawsA.agree_on m m2 A (A + n))
      (SZW2 : stk_shz0 psegs m2 (SPv - 192) AM_STK)
      (PS2 : rw_cells psegs m2 (pv + 56) [C8 (wz S)])
      (PZ2 : rw_cells psegs m2 (pv + 64) [C8 (wz A_hookStmt.A_FA_ZALLOC)])
      (PO2 : rw_cells psegs m2 (pv + 80) [C8 (wz 0)])
      (SZP2 : shz0 psegs m2 pv 112)
      (SC2 : A_updwinStmt.uw_blk m2 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0)
      (BY2 : bytes_at psegs m2 dp (Stdio.to_bytes dc))
      (HA2 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m2)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d)
      (d' : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (LE1 : ITreeAU2.fp_le RNG RNG1)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (m3 : mem)
      (p : aptrA)
      (ED : d' = sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1)) :: d_blocks d)) (m32 (d_alloc_n d + 1)))
      (A : Z)
      (HA3 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m3)
      (SO3 : psa_so s1' = psa_so s)
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d')
      (MI3 : mem_inv psegs m3)
      (RT3 : rt_cellsA m3)
      (ST3 : stk psegs m3 lo (SPv - 80))
      (SSZ3 : stk_shz0 psegs m3 (SPv - 192) 4096)
      (FR3 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> A_uwhookA.eqonU m2 m3 a)
      (wh' wn' : Z)
      (body bs' : list byte)
      (UO : A_updwinStmt.uw_out (is_wbits s') 0 (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body (Stdio.to_bytes dc) = (wh', wn', bs'))
      (SC3 : A_updwinStmt.uw_blk m3 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (HD3 : rw_cells psegs m3 A [C8 (wz (2 ^ is_wbits s'))])
      (WC3 : rw_cells psegs m3 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (SX1 : 2147450880 <= shadow_of (SPv - 4320))
      (SX2 : shadow_of (SPv - 4288) = shadow_of (SPv - 4320) + 4)
      (SX3 : shadow_of (SPv - 192) = shadow_of (SPv - 4320) + 516)
      (SX4 : shadow_of (SPv - 4320) + 540 <= 17594333495296)
      (SX5 : Z.of_nat (nshz (SPv - 4320) 4320) = 540)
      (SX6 : Z.of_nat (nshz (SPv - 4288) 4096) = 512)
      (K23 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m3 (wa a) = m2 (wa a))
      (FR3' : isdA_frame SPv m3 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC3 : rw_cells psegs m3 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (INN : In (HB p A (req_fa (2 ^ is_wbits s') 1)) (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0))
      (NK1 : 1 <= req_fa (2 ^ is_wbits s') 1)
      (NM16 : A mod 16 = 0)
      (NIMG : AddrAU.img_hi <= A)
      (NTOP : A + (32 + 2 ^ is_wbits s' * 1) <= ATOP)
      (NBK : ABase.ablk A (A + req_fa (2 ^ is_wbits s') 1))
      (NRNG : rng RNG1 A (req_fa (2 ^ is_wbits s') 1))
      (NAP : forall b : ablock, In b LB0 -> A + req_fa (2 ^ is_wbits s') 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= A)
      (NFS : id (S + 7176 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= S))
      (NFP : id (pv + 112 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= pv))
      (SZS3 : shz0 psegs m3 S 7176)
      (FP1 : isdA_fp RNG1 SPv pv S)
      (m4 : mem)
      (a1'' a2'' : word)
      (MU4 : munch [(S + 24, S + 28)] m3 m4)
      (WM4 : wmono psegs m3 m4)
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo SPv)
      (HC4 : rw_cells psegs m4 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') 1 (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS4 : shz0 psegs m4 S 7176)
      (SC4 : A_updwinStmt.uw_blk m4 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (WC4 : rw_cells psegs m4 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (KS : forall x : Z, S <= x < S + 7176 -> ~ S + 24 <= x < S + 28 -> ~ S + 68 <= x < S + 96 -> m4 (wa x) = m (wa x))
      (KP : forall x : Z, pv <= x < pv + 112 -> m4 (wa x) = m (wa x))
      (M4K : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv a -> ~ A_hookStmt.hook_XA a -> ~ S <= a < S + 7176 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m4 (wa a) = m (wa a))
      (SZW4 : shz0 psegs m4 (SPv - 4288) 4096)
      (SCL : forall x : Z, shadow_of (SPv - 4320) <= x < shadow_of (SPv - 4320) + 540 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv x)
      (DAN : d_alloc_n d' = d_alloc_n d + 1)
      (HA4 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m4)
      (LBs : length bs' = Z.to_nat (2 ^ is_wbits s'))
      (body' : list byte)
      (LB' : length body' = Z.to_nat (2 ^ is_wbits s'))
      (UO' : A_updwinStmt.uw_out (is_wbits s') 0 (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body' (Stdio.to_bytes dc) = (wh', wn', bs'))
      (ESB' : is_self_blk s' = is_self_blk ist)
      (EWB' : is_window_blk s' = is_window_blk ist)
      (EHD' : is_head s' = is_head ist)
      (A' : arr)
      (SQ' : InflateIeq.SEQ (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))))) wn') wh') A') 1))
      (EUW : ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) = iset_window (iset_whave (iset_wnext (iset_wsize (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))))) wn') wh') A')
      (AL' : arr_len A' = 2 ^ is_wbits s')
      (BL' : length bs' = Z.to_nat (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s')))))
      (AG' : forall i : Z, 0 <= i < 2 ^ is_wbits s' -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0)))
      (R1 : 0 <= wh' <= 2 ^ is_wbits s')
      (R2 : 0 <= wn' <= 2 ^ is_wbits s')
      (R3 : wh' < 2 ^ is_wbits s' -> wn' = wh'),
    exists s'0 : inflate_state, ZiSeqR.SEQr (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) s'0 /\ exists S0 W h0 : Z, ZiRepA.srep_infA_at_hz ZA0 ZF0 (ZRepA.hka_hdr ZRepA.HKA_FA) m4 (LibRepA.bmapA ((Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1)) :: d_blocks d) ((p, A, req_fa (2 ^ is_wbits s') 1) :: LBL)) HA pv z s'0 S0 W h0.
  Proof.
    intros AI__c RESV__c L__c RNG__c d__c s__c LB__c LBL__c FK__c HA__c m__c ra__c sp__c gp__c tp__c t0__c t1__c t2__c s0__c s1__c a3__c a4__c a5__c a6__c a7__c s2__c s3__c s4__c s5__c s6__c s7__c s8__c s9__c s10__c s11__c t3__c t4__c t5__c t6__c FR__c fc__c lo__c pv__c dp__c dc__c z__c ist__c PRE__c AU1__c AU2__c SR__c PVB__c APT__c FPS__c BY__c BR__c DL__c DP0__c DBLK__c SPv DAP__c DX__c SLD__c CAR__c P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' LB0 HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4 LBs body' LB' UO' ESB' EWB' EHD' A' SQ' EUW AL' BL' AG' R1 R2 R3.
    clear CAR SLD DX DAP DBLK DP0 DL BR BY FPS APT PVB SR AU2 AU1 PRE ist z dc dp pv lo fc FR t6 t5 t4 t3 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 a7 a6 a5 a4 a3 s1 s0 t2 t1 t0 tp gp sp ra m HA FK LBL LB s d RNG L RESV AI.
    rename AI__c into AI, RESV__c into RESV, L__c into L, RNG__c into RNG, d__c into d, s__c into s, LB__c into LB, LBL__c into LBL, FK__c into FK, HA__c into HA, m__c into m, ra__c into ra, sp__c into sp, gp__c into gp, tp__c into tp, t0__c into t0, t1__c into t1, t2__c into t2, s0__c into s0, s1__c into s1, a3__c into a3, a4__c into a4, a5__c into a5, a6__c into a6, a7__c into a7, s2__c into s2, s3__c into s3, s4__c into s4, s5__c into s5, s6__c into s6, s7__c into s7, s8__c into s8, s9__c into s9, s10__c into s10, s11__c into s11, t3__c into t3, t4__c into t4, t5__c into t5, t6__c into t6, FR__c into FR, fc__c into fc, lo__c into lo, pv__c into pv, dp__c into dp, dc__c into dc, z__c into z, ist__c into ist, PRE__c into PRE, AU1__c into AU1, AU2__c into AU2, SR__c into SR, PVB__c into PVB, APT__c into APT, FPS__c into FPS, BY__c into BY, BR__c into BR, DL__c into DL, DP0__c into DP0, DBLK__c into DBLK, DAP__c into DAP, DX__c into DX, SLD__c into SLD, CAR__c into CAR.
      eexists. split; [split; [exact SQ'|]|].
      { pose proof (ZiKeepRq.isetdict_rqp _ _ _ _ _ _ _ _ _ RUN) as RQM.
        cbn [zg_tick zg_sched32 zg_cfg zg_log] in RQM.
        rewrite <- EWBI, (InflateIeqApi.shl32_wbits23 (is_wbits s')) in RQM by (clear - WB8 WB15 EWBI; lia).
        transitivity (ZiSeqR.rqp ist); [exact (ZiSeqR.seqr_rqp _ _ SQR)| symmetry; exact RQM]. }
      exists S, (A + 32), h.
      unhideW SAt. unhideW RG.
      eapply (A_isdKit3A.srep_infA_at_newU m m4 _ _ HA pv z s' _ S 0 (A + 32) h SAt).
      - intros x Hx. apply KP. exact Hx.
      - intros x Hx. apply KS; clear - Hx; lia.
      - unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA4 (in_cons _ _ _ INS0))
          as (_ & _ & _ & _ & _ & WRS4 & _).
        eapply A_isyncKitA.wr_at_subI; [exact WRS4| cbn; clear - ES ESZ; lia| cbn; clear - ES ESZ; lia| clear; lia].
      - pose proof (isd_cells_hdA m4 S pv _ _ _ _ _ _ _ _ _ HC4 ltac:(clear; lia)) as C20.
        destruct (uw_cells_getA m4 S _ _ _ _ _ SC4 ltac:(clear - WB8 WB15 EWBI; lia) ltac:(clear - P2; lia)
                    ltac:(clear - R1 P2; lia) ltac:(clear - R2 P2; lia) ltac:(clear - NIMG NTOP AH P2; lia))
          as (C56 & C60 & C64 & C68 & C72).
        unhideW SC. unfold ISLayout.isl_scalars in SC |- *.
        eapply (A_isyncKitA.fields_fupdWA m m4 [(S + 24, S + 28); (S + 68, S + 96)] S _ _ _ 7176 SC
                  ISLayout.isl_layout_within);
          [intros x Hx HO; cbn [outside] in HO; apply KS; clear - Hx HO; lia| | clear - SR47; lia| clear - SR47; lia].
        unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
        fupdW_goF SR47 ltac:(first [exact C20| exact C56| exact C60| exact C64| exact C68| exact C72]).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros _. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL'.
        intros i Hi. rewrite AG' by exact Hi.
        pose proof (win_cells_of_rwA m4 (A + 32) _ bs' WC4) as WCC. rewrite Z2Nat.id in WCC by (clear - P2; lia).
        exact (WCC i Hi).
      - intros _. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL'.
        pose proof WC4 as (_ & WW). cbn [cells_size csize] in WW. rewrite Nat.add_0_r, Z2Nat.id in WW by (clear - P2; lia).
        exact WW.
      - apply A_isdKit3A.isk_rangesA_grantU;
          [exact RG| cbn [is_wbits iset_window iset_window_blk]; clear - P2; lia| clear - R1 P2; lia| clear - R2 P2; lia|].
        intros i Hi. rewrite AL' in Hi. rewrite AG' by exact Hi.
        pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) bs' (Z_to_bv 8 0))) as BU. unfold bv_modulus in BU.
        change (2 ^ Z.of_N 8) with 256 in BU. clear - BU. lia.
      - assert (NE : (Z.to_N (d_alloc_n d) =? is_self_blk s')%N = false).
        { apply N.eqb_neq. intros E. pose proof (A_isdKit3A.bmapA_some_inU _ _ _ _ LS) as INs.
          destruct IDS as (IDF & _). rewrite Forall_forall in IDF. apply in_map_iff in INs.
          destruct INs as ([b0 x0] & Eb & INb). cbn [fst] in Eb. pose proof (IDF _ INb) as LT. cbn [fst] in LT.
          subst b0. rewrite <- E in LT. rewrite Z2N.id in LT by (clear - AN0; lia). clear - LT; lia. }
        unfold ZiRepA.isk_blocksA, ZRepA.grant_atA, ZRepA.ogrant_atA.
        cbn [is_self_blk is_reqwrap is_reqbits is_window_blk is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize iset_window_blk].
        rewrite AL'. split.
        + exists (pS, AS0, nS0). split; [cbn [LibRepA.bmapA]; rewrite NE; exact LS|].
          cbn [fst snd]. clear - ES ESZ. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. lia.
        + exists (p, A, req_fa (2 ^ is_wbits s') 1). split; [cbn [LibRepA.bmapA]; rewrite N.eqb_refl; reflexivity|].
          cbn [fst snd]. unfold req_fa. clear. lia.
      - unfold ZiRepA.isk_apartA. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL'.
        unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
        split; [unhideW PSA; exact PSA|].
        intros _. unhideW NFS. unhideW NFP. split; [exact NFP| clear - NFS; lia].
      - unhideW IV. unfold ZiRepA.isk_invA in IV |- *.
        cbn [is_window_blk is_wbits is_wsize is_whave is_wnext is_window iset_havedict iset_window iset_whave iset_wnext
             iset_wsize iset_window_blk].
        rewrite AL'. destruct IV as (I1 & I2 & I3 & I4 & I5 & I6 & _).
        split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
        split; [exact I6|].
        split; [split; [intros E; exfalso; clear - E NIMG; lia| intros X; discriminate X]|].
        split.
        { intros _. split; [clear - WB8 WB15 EWBI; lia|]. split; [reflexivity|].
          split; [clear - NM16; Z.div_mod_to_equations; lia|]. split; [clear - NIMG; lia|].
          split; [clear - NTOP AH; lia|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, req_fa in NBK.
          unfold amem_rng, HIGHMEM_LO, SHB. clear - NBK AH NTOP. lia. }
        split; [right; split; [clear - NIMG; lia| reflexivity]|].
        split; [intros _; clear - R1 R2; lia|]. intros _ LT. exact (R3 LT).
      - unfold ZiRepA.isk_shA. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL'.
        unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
        split; [eapply (A_uwhookA.shz0_blkU AI _ _ _ _ _ pbp Abp nbp pv 112 HA4 (in_cons _ _ _ INP0));
                [clear - PB1; lia| clear - PB2; lia| exact G6| clear; reflexivity| clear; lia]|].
        split; [exact SZS4|].
        intros _. eapply (A_uwhookA.shz_blkU AI _ _ _ _ _ p A (req_fa (2 ^ is_wbits s') 1) (A + 32) (2 ^ is_wbits s') HA4 INN);
          [clear; lia| unfold req_fa; clear; lia| clear - P2; lia].
  Qed.

  (*               (speed edition): the srep block's opening cbn / unfold and its call of isd_grant_srepA, moved out of isd_grant_frameA (the kernel re-checked them there, 1.4 s of its Qed) *)
  Lemma isd_grant_srep0A :
    forall (AI : AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z))
      (L : alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ablock)
      (HA : Z -> option Z)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo pv dp : Z)
      (dc : list Z)
      (z : zstrm)
      (ist : inflate_state)
      (PRE : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo A_irwStmt.ISDW_STACK_A)
      (AU1 : In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L))
      (AU2 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (SR : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist)
      (PVB : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b)
      (APT : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp)
      (FPS : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist)
      (BY : bytes_at psegs m dp (Stdio.to_bytes dc))
      (BR : Forall (fun b : Z => 0 <= b < 256) dc)
      (DL : Z.of_nat (length dc) < 2 ^ 31)
      (DP0 : 0 < dp)
      (DBLK : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b),
    let SPv : Z := bv_unsigned sp in
    forall (DAP : id (dp + Z.of_nat (length dc) <= lo \/ SPv <= dp))
      (DX : forall a : Z, dp <= a < dp + zlength dc -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a)
      (SLD : A_irwStmt.slice_okIA RNG m dp (1 `max` zlength dc))
      (CAR : id (InflateCarDef.CAR ist))
      (P : id (ZiSetdictU.isd_pass ist dc))
      (WBI : is_window_blk ist = None)
      (AB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (s' : inflate_state)
      (S h AS nS : Z)
      (ipad : list byte)
      (SQR : ZiSeqR.SEQr ist s')
      (SAt : id (ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S 0 h))
      (GEO : id (isdA_geo SPv lo pv S))
      (FP : id (isdA_fp RNG SPv pv S))
      (IPRE : id (isdA_pre m lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (WAP : id (0 <> 0 -> 0 + arr_len (is_window s') <= lo \/ SPv <= 0))
      (INS : In (AS, AS + nS) (A_irwStmt.strm_ivlsIA (LibRepA.bmapA (d_blocks d) LBL) pv ist))
      (AS1 : AS <= S)
      (AS2 : S + 7176 <= AS + nS)
      (SQ : InflateIeq.SEQ ist s')
      (EM : is_mode s' = is_mode ist)
      (EW : is_wrap s' = is_wrap ist)
      (EWB : is_window_blk s' = is_window_blk ist)
      (ESB : is_self_blk s' = is_self_blk ist)
      (EWBI : is_wbits s' = is_wbits ist)
      (EWS : is_wsize s' = is_wsize ist)
      (EWH : is_whave s' = is_whave ist)
      (EWN : is_wnext s' = is_wnext ist)
      (EHD : is_havedict s' = is_havedict ist)
      (WR : 0 <= is_wrap ist <= 7)
      (WB15 : is_wbits ist <= 15)
      (WBX : id (is_wbits ist = 0 /\ (is_mode ist = HEAD \/ is_mode ist = BAD \/ is_mode ist = SYNC) \/ 8 <= is_wbits ist <= 23))
      (WRB : id (is_wrap ist = 0 -> 8 <= is_wbits ist))
      (ZS : id (ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z))
      (GZ : ZRepA.gzh_addrA HA (is_head s') h)
      (SC : id (ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := 0 |} (iset_head s' h)))
      (LE : id (MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))))
      (WK : id (MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))))
      (CO : id (MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))))
      (WI : id (0 <> 0 -> MemRel.cells Segs6a.s6a_segs m 0 1 1 (arr_len (is_window s')) (arr_get (is_window s'))))
      (RG : id (ZiRepA.isk_rangesA s'))
      (SHs : id (ZiRepA.isk_shA m s' S 0 pv))
      (IV : id (ZiRepA.isk_invA s' S 0 pv))
      (APt : id (ZiRepA.isk_apartA pv S 0 s'))
      (WRb : id (ZiRepA.isk_wrA m s' S 0 pv))
      (BL : id (ZiRepA.isk_blocksA 32 (LibRepA.bmapA (d_blocks d) LBL) s' S 0))
      (S16 : S mod 16 = 0)
      (SI : AddrAU.img_hi <= S)
      (SH47 : S + ZiRepA.IS_SIZE_A <= 2 ^ 47)
      (SAM : amem_rng S ZiRepA.IS_SIZE_A)
      (PVI : AddrAU.img_hi <= pv)
      (PVM : amem_rng pv 112)
      (WSZ : id (is_wsize s' = 0 \/ 0 <> 0 /\ is_wsize s' = arr_len (is_window s')))
      (WIV : id (0 <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ 0 mod 16 = 0 /\ AddrAU.img_hi <= 0 /\ 0 + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng 0 (arr_len (is_window s'))))
      (WEQ : id (0 = 0 <-> is_window_blk s' = None))
      (WHN : id (is_wsize s' <> 0 -> is_wnext s' <= is_wsize s' /\ is_whave s' <= is_wsize s'))
      (WIN : id (is_wsize s' <> 0 -> is_whave s' < is_wsize s' -> is_wnext s' = is_whave s'))
      (WS0 : is_wsize s' = 0)
      (WHI : 0 <= is_whave ist <= is_wsize ist)
      (WNI : 0 <= is_wnext ist <= is_wsize ist)
      (WB8 : 8 <= is_wbits ist)
      (P' : ZiSetdictU.isd_pass s' dc)
      (RUN : Inflate.inflateSetDictionary_m (hooksD req_fa G0) ist {| zc_input := []; zc_avail_out := 0; zc_strm := z |} dc {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (shl32 1 (is_wbits ist))))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK, {| zg_tick := m32 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} + 1); zg_sched32 := zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_cfg := zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_log := ZA (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) (req_fa (shl32 1 (is_wbits ist)) 1) :: zg_log {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} |}))
      (CAR' : id (InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (2 ^ is_wbits s')))) 1))),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m)
      (RV0 : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI))
      (LREL : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ST : stk psegs m lo SPv)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4320 <= SPv)
      (SPT : SPv <= ABase.al_top L)
      (SP16 : SPv mod 16 = 0)
      (SZ0 : stk_shz0 psegs m SPv 4320)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (FIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (G1 : lo + 256 <= SPv)
      (G2 : SPv mod 16 = 0)
      (G3 : SPv <= 2 ^ 47)
      (G4 : HIGHMEM_LO <= SPv - 256)
      (G5 : 0 < pv)
      (G6 : pv mod 8 = 0)
      (G7 : id (amem_rng pv 112))
      (G8 : id (pv + 112 <= lo \/ SPv <= pv))
      (G9 : AddrAU.img_hi <= pv)
      (G10 : 0 < S)
      (G11 : S mod 8 = 0)
      (G12 : id (amem_rng S 7176))
      (G13 : id (S + 7176 <= lo \/ SPv <= S))
      (G14 : AddrAU.img_hi <= S)
      (G15 : id (pv + 112 <= S \/ S + 7176 <= pv))
      (G16 : AddrAU.img_hi <= lo)
      (pbd : aptrA)
      (Abd nbd : Z)
      (INd : In (pbd, Abd, nbd) (LB ++ LBL))
      (D1 : Abd <= dp)
      (D2 : dp + Z.of_nat (length dc) <= Abd + nbd)
      (DB1 : ABase.AIMG_HI <= Abd)
      (DB2 : 0 <= nbd)
      (DB3 : Abd + nbd <= ATOP)
      (IND0 : In (to_ablock (pbd, Abd, nbd)) LB0)
      (pbp : aptrA)
      (Abp nbp : Z)
      (INp : In (pbp, Abp, nbp) (LB ++ LBL))
      (PB1 : Abp <= pv)
      (PB2 : pv + 112 <= Abp + nbp)
      (INP0 : In (to_ablock (pbp, Abp, nbp)) LB0)
      (pS : aptrA)
      (AS0 nS0 : Z)
      (LS : LibRepA.bmapA (d_blocks d) LBL (is_self_blk s') = Some (pS, AS0, nS0))
      (ES : S = AS0 + 32)
      (ESZ : S + 7176 <= AS0 + nS0)
      (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0))
      (INS0 : In (to_ablock (pS, AS0, nS0)) LB0)
      (P2 : 256 <= 2 ^ is_wbits s' <= 32768)
      (SST : id (S + 7176 <= SPv - 4320 \/ SPv <= S))
      (DST : id (dp + Z.of_nat (length dc) <= SPv - 4320 \/ SPv <= dp))
      (PST : id (pv + 112 <= SPv - 4320 \/ SPv <= pv))
      (PSA : id (pv + 112 <= S \/ S + 7176 <= pv))
      (SAMu : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (PAMu : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (DXS : id (Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp))
      (CB0 : id (CkAShadow.ck_buf RNG m dp dc))
      (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)] |}))
      (m1 : mem)
      (junk : list byte)
      (y14 y15 y16 y17 : word)
      (POST1 : isdA_post m m1 lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (MU1 : munch [(SPv - 256, SPv)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (RT1 : rt_cellsA m1)
      (ST1 : stk psegs m1 lo (SPv - 80))
      (FR1 : isdA_frame SPv m1 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (ZC1 : rw_cells psegs m1 (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)])
      (HC1 : rw_cells psegs m1 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZP1 : shz0 psegs m1 pv 112)
      (SZS1 : shz0 psegs m1 S 7176)
      (PVR : 0 <= pv /\ pv + 112 <= 2 ^ 47)
      (SR47 : 0 <= S /\ S + 7176 <= 2 ^ 47)
      (KEEP1 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m1 (wa x) = m (wa x))
      (CB1 : CkAShadow.ck_buf RNG m1 dp dc)
      (m2 : mem)
      (z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 : word)
      (MU2 : munch [(SPv - 256, SPv - 80)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (RT2 : rt_cellsA m2)
      (ST2 : stk psegs m2 lo (SPv - 80))
      (FR2 : isdA_frame SPv m2 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC2 : rw_cells psegs m2 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS2 : shz0 psegs m2 S 7176)
      (MU12 : munch [(SPv - 256, SPv)] m m2)
      (WM12 : wmono psegs m m2)
      (KEEP2 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m2 (wa x) = m (wa x))
      (SHK2 : forall a : Z, 0 <= a < 2 ^ 47 -> m2 (wa (shadow_of a)) = m (wa (shadow_of a)))
      (AG2 : forall A n : Z, 0 <= A -> A + n <= 2 ^ 64 -> A + n <= SPv - 256 \/ SPv <= A -> ZiRepLawsA.agree_on m m2 A (A + n))
      (SZW2 : stk_shz0 psegs m2 (SPv - 192) AM_STK)
      (PS2 : rw_cells psegs m2 (pv + 56) [C8 (wz S)])
      (PZ2 : rw_cells psegs m2 (pv + 64) [C8 (wz A_hookStmt.A_FA_ZALLOC)])
      (PO2 : rw_cells psegs m2 (pv + 80) [C8 (wz 0)])
      (SZP2 : shz0 psegs m2 pv 112)
      (SC2 : A_updwinStmt.uw_blk m2 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0)
      (BY2 : bytes_at psegs m2 dp (Stdio.to_bytes dc))
      (HA2 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m2)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d)
      (d' : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (LE1 : ITreeAU2.fp_le RNG RNG1)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (m3 : mem)
      (p : aptrA)
      (ED : d' = sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1)) :: d_blocks d)) (m32 (d_alloc_n d + 1)))
      (A : Z)
      (HA3 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m3)
      (SO3 : psa_so s1' = psa_so s)
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d')
      (MI3 : mem_inv psegs m3)
      (RT3 : rt_cellsA m3)
      (ST3 : stk psegs m3 lo (SPv - 80))
      (SSZ3 : stk_shz0 psegs m3 (SPv - 192) 4096)
      (FR3 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> A_uwhookA.eqonU m2 m3 a)
      (wh' wn' : Z)
      (body bs' : list byte)
      (UO : A_updwinStmt.uw_out (is_wbits s') 0 (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body (Stdio.to_bytes dc) = (wh', wn', bs'))
      (SC3 : A_updwinStmt.uw_blk m3 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (HD3 : rw_cells psegs m3 A [C8 (wz (2 ^ is_wbits s'))])
      (WC3 : rw_cells psegs m3 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (SX1 : 2147450880 <= shadow_of (SPv - 4320))
      (SX2 : shadow_of (SPv - 4288) = shadow_of (SPv - 4320) + 4)
      (SX3 : shadow_of (SPv - 192) = shadow_of (SPv - 4320) + 516)
      (SX4 : shadow_of (SPv - 4320) + 540 <= 17594333495296)
      (SX5 : Z.of_nat (nshz (SPv - 4320) 4320) = 540)
      (SX6 : Z.of_nat (nshz (SPv - 4288) 4096) = 512)
      (K23 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m3 (wa a) = m2 (wa a))
      (FR3' : isdA_frame SPv m3 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC3 : rw_cells psegs m3 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (INN : In (HB p A (req_fa (2 ^ is_wbits s') 1)) (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0))
      (NK1 : 1 <= req_fa (2 ^ is_wbits s') 1)
      (NM16 : A mod 16 = 0)
      (NIMG : AddrAU.img_hi <= A)
      (NTOP : A + (32 + 2 ^ is_wbits s' * 1) <= ATOP)
      (NBK : ABase.ablk A (A + req_fa (2 ^ is_wbits s') 1))
      (NRNG : rng RNG1 A (req_fa (2 ^ is_wbits s') 1))
      (NAP : forall b : ablock, In b LB0 -> A + req_fa (2 ^ is_wbits s') 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= A)
      (NFS : id (S + 7176 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= S))
      (NFP : id (pv + 112 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= pv))
      (SZS3 : shz0 psegs m3 S 7176)
      (FP1 : isdA_fp RNG1 SPv pv S)
      (m4 : mem)
      (a1'' a2'' : word)
      (MU4 : munch [(S + 24, S + 28)] m3 m4)
      (WM4 : wmono psegs m3 m4)
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo SPv)
      (HC4 : rw_cells psegs m4 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') 1 (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS4 : shz0 psegs m4 S 7176)
      (SC4 : A_updwinStmt.uw_blk m4 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (WC4 : rw_cells psegs m4 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (KS : forall x : Z, S <= x < S + 7176 -> ~ S + 24 <= x < S + 28 -> ~ S + 68 <= x < S + 96 -> m4 (wa x) = m (wa x))
      (KP : forall x : Z, pv <= x < pv + 112 -> m4 (wa x) = m (wa x))
      (M4K : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv a -> ~ A_hookStmt.hook_XA a -> ~ S <= a < S + 7176 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m4 (wa a) = m (wa a))
      (SZW4 : shz0 psegs m4 (SPv - 4288) 4096)
      (SCL : forall x : Z, shadow_of (SPv - 4320) <= x < shadow_of (SPv - 4320) + 540 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv x)
      (DAN : d_alloc_n d' = d_alloc_n d + 1)
      (HA4 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m4)
      (LBs : length bs' = Z.to_nat (2 ^ is_wbits s'))
      (body' : list byte)
      (LB' : length body' = Z.to_nat (2 ^ is_wbits s'))
      (UO' : A_updwinStmt.uw_out (is_wbits s') 0 (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body' (Stdio.to_bytes dc) = (wh', wn', bs'))
      (ESB' : is_self_blk s' = is_self_blk ist)
      (EWB' : is_window_blk s' = is_window_blk ist)
      (EHD' : is_head s' = is_head ist)
      (A' : arr)
      (SQ' : InflateIeq.SEQ (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))))) wn') wh') A') 1))
      (EUW : ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) = iset_window (iset_whave (iset_wnext (iset_wsize (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))))) wn') wh') A')
      (AL' : arr_len A' = 2 ^ is_wbits s')
      (BL' : length bs' = Z.to_nat (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s')))))
      (AG' : forall i : Z, 0 <= i < 2 ^ is_wbits s' -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0)))
      (R1 : 0 <= wh' <= 2 ^ is_wbits s')
      (R2 : 0 <= wn' <= 2 ^ is_wbits s')
      (R3 : wh' < 2 ^ is_wbits s' -> wn' = wh'),
    ZiRepA.srep_infA m4 (LibRepA.bmapA ([(Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1))] ++ d_blocks d) ([(p, A, req_fa (2 ^ is_wbits s') 1)] ++ LBL)) HA pv (zr_strm (zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK)) (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1).
  Proof.
    intros AI__c RESV__c L__c RNG__c d__c s__c LB__c LBL__c FK__c HA__c m__c ra__c sp__c gp__c tp__c t0__c t1__c t2__c s0__c s1__c a3__c a4__c a5__c a6__c a7__c s2__c s3__c s4__c s5__c s6__c s7__c s8__c s9__c s10__c s11__c t3__c t4__c t5__c t6__c FR__c fc__c lo__c pv__c dp__c dc__c z__c ist__c PRE__c AU1__c AU2__c SR__c PVB__c APT__c FPS__c BY__c BR__c DL__c DP0__c DBLK__c SPv DAP__c DX__c SLD__c CAR__c P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' LB0 HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4 LBs body' LB' UO' ESB' EWB' EHD' A' SQ' EUW AL' BL' AG' R1 R2 R3.
    clear CAR SLD DX DAP DBLK DP0 DL BR BY FPS APT PVB SR AU2 AU1 PRE ist z dc dp pv lo fc FR t6 t5 t4 t3 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 a7 a6 a5 a4 a3 s1 s0 t2 t1 t0 tp gp sp ra m HA FK LBL LB s d RNG L RESV AI.
    rename AI__c into AI, RESV__c into RESV, L__c into L, RNG__c into RNG, d__c into d, s__c into s, LB__c into LB, LBL__c into LBL, FK__c into FK, HA__c into HA, m__c into m, ra__c into ra, sp__c into sp, gp__c into gp, tp__c into tp, t0__c into t0, t1__c into t1, t2__c into t2, s0__c into s0, s1__c into s1, a3__c into a3, a4__c into a4, a5__c into a5, a6__c into a6, a7__c into a7, s2__c into s2, s3__c into s3, s4__c into s4, s5__c into s5, s6__c into s6, s7__c into s7, s8__c into s8, s9__c into s9, s10__c into s10, s11__c into s11, t3__c into t3, t4__c into t4, t5__c into t5, t6__c into t6, FR__c into FR, fc__c into fc, lo__c into lo, pv__c into pv, dp__c into dp, dc__c into dc, z__c into z, ist__c into ist, PRE__c into PRE, AU1__c into AU1, AU2__c into AU2, SR__c into SR, PVB__c into PVB, APT__c into APT, FPS__c into FPS, BY__c into BY, BR__c into BR, DL__c into DL, DP0__c into DP0, DBLK__c into DBLK, DAP__c into DAP, DX__c into DX, SLD__c into SLD, CAR__c into CAR.
      cbn [zr_strm zret0 zc_strm app]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
      exact (isd_grant_srepA AI RESV L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv dp dc z ist PRE AU1 AU2 SR PVB APT FPS BY BR DL DP0 DBLK DAP DX SLD CAR P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4 LBs body' LB' UO' ESB' EWB' EHD' A' SQ' EUW AL' BL' AG' R1 R2 R3).
  Qed.

  Lemma isd_grant_frameA :
    forall (AI : AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z))
      (L : alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ablock)
      (HA : Z -> option Z)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo pv dp : Z)
      (dc : list Z)
      (z : zstrm)
      (ist : inflate_state)
      (PRE : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo A_irwStmt.ISDW_STACK_A)
      (AU1 : In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L))
      (AU2 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (SR : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist)
      (PVB : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b)
      (APT : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp)
      (FPS : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist)
      (BY : bytes_at psegs m dp (Stdio.to_bytes dc))
      (BR : Forall (fun b : Z => 0 <= b < 256) dc)
      (DL : Z.of_nat (length dc) < 2 ^ 31)
      (DP0 : 0 < dp)
      (DBLK : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b),
    let SPv : Z := bv_unsigned sp in
    forall (DAP : id (dp + Z.of_nat (length dc) <= lo \/ SPv <= dp))
      (DX : forall a : Z, dp <= a < dp + zlength dc -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a)
      (SLD : A_irwStmt.slice_okIA RNG m dp (1 `max` zlength dc))
      (CAR : id (InflateCarDef.CAR ist))
      (P : id (ZiSetdictU.isd_pass ist dc))
      (WBI : is_window_blk ist = None)
      (AB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (s' : inflate_state)
      (S h AS nS : Z)
      (ipad : list byte)
      (SQR : ZiSeqR.SEQr ist s')
      (SAt : id (ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S 0 h))
      (GEO : id (isdA_geo SPv lo pv S))
      (FP : id (isdA_fp RNG SPv pv S))
      (IPRE : id (isdA_pre m lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (WAP : id (0 <> 0 -> 0 + arr_len (is_window s') <= lo \/ SPv <= 0))
      (INS : In (AS, AS + nS) (A_irwStmt.strm_ivlsIA (LibRepA.bmapA (d_blocks d) LBL) pv ist))
      (AS1 : AS <= S)
      (AS2 : S + 7176 <= AS + nS)
      (SQ : InflateIeq.SEQ ist s')
      (EM : is_mode s' = is_mode ist)
      (EW : is_wrap s' = is_wrap ist)
      (EWB : is_window_blk s' = is_window_blk ist)
      (ESB : is_self_blk s' = is_self_blk ist)
      (EWBI : is_wbits s' = is_wbits ist)
      (EWS : is_wsize s' = is_wsize ist)
      (EWH : is_whave s' = is_whave ist)
      (EWN : is_wnext s' = is_wnext ist)
      (EHD : is_havedict s' = is_havedict ist)
      (WR : 0 <= is_wrap ist <= 7)
      (WB15 : is_wbits ist <= 15)
      (WBX : id (is_wbits ist = 0 /\ (is_mode ist = HEAD \/ is_mode ist = BAD \/ is_mode ist = SYNC) \/ 8 <= is_wbits ist <= 23))
      (WRB : id (is_wrap ist = 0 -> 8 <= is_wbits ist))
      (ZS : id (ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z))
      (GZ : ZRepA.gzh_addrA HA (is_head s') h)
      (SC : id (ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := 0 |} (iset_head s' h)))
      (LE : id (MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))))
      (WK : id (MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))))
      (CO : id (MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))))
      (WI : id (0 <> 0 -> MemRel.cells Segs6a.s6a_segs m 0 1 1 (arr_len (is_window s')) (arr_get (is_window s'))))
      (RG : id (ZiRepA.isk_rangesA s'))
      (SHs : id (ZiRepA.isk_shA m s' S 0 pv))
      (IV : id (ZiRepA.isk_invA s' S 0 pv))
      (APt : id (ZiRepA.isk_apartA pv S 0 s'))
      (WRb : id (ZiRepA.isk_wrA m s' S 0 pv))
      (BL : id (ZiRepA.isk_blocksA 32 (LibRepA.bmapA (d_blocks d) LBL) s' S 0))
      (S16 : S mod 16 = 0)
      (SI : AddrAU.img_hi <= S)
      (SH47 : S + ZiRepA.IS_SIZE_A <= 2 ^ 47)
      (SAM : amem_rng S ZiRepA.IS_SIZE_A)
      (PVI : AddrAU.img_hi <= pv)
      (PVM : amem_rng pv 112)
      (WSZ : id (is_wsize s' = 0 \/ 0 <> 0 /\ is_wsize s' = arr_len (is_window s')))
      (WIV : id (0 <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ 0 mod 16 = 0 /\ AddrAU.img_hi <= 0 /\ 0 + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng 0 (arr_len (is_window s'))))
      (WEQ : id (0 = 0 <-> is_window_blk s' = None))
      (WHN : id (is_wsize s' <> 0 -> is_wnext s' <= is_wsize s' /\ is_whave s' <= is_wsize s'))
      (WIN : id (is_wsize s' <> 0 -> is_whave s' < is_wsize s' -> is_wnext s' = is_whave s'))
      (WS0 : is_wsize s' = 0)
      (WHI : 0 <= is_whave ist <= is_wsize ist)
      (WNI : 0 <= is_wnext ist <= is_wsize ist)
      (WB8 : 8 <= is_wbits ist)
      (P' : ZiSetdictU.isd_pass s' dc)
      (RUN : Inflate.inflateSetDictionary_m (hooksD req_fa G0) ist {| zc_input := []; zc_avail_out := 0; zc_strm := z |} dc {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (shl32 1 (is_wbits ist))))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK, {| zg_tick := m32 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} + 1); zg_sched32 := zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_cfg := zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_log := ZA (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) (req_fa (shl32 1 (is_wbits ist)) 1) :: zg_log {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} |}))
      (CAR' : id (InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (2 ^ is_wbits s')))) 1))),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m)
      (RV0 : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI))
      (LREL : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ST : stk psegs m lo SPv)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4320 <= SPv)
      (SPT : SPv <= ABase.al_top L)
      (SP16 : SPv mod 16 = 0)
      (SZ0 : stk_shz0 psegs m SPv 4320)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (FIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (G1 : lo + 256 <= SPv)
      (G2 : SPv mod 16 = 0)
      (G3 : SPv <= 2 ^ 47)
      (G4 : HIGHMEM_LO <= SPv - 256)
      (G5 : 0 < pv)
      (G6 : pv mod 8 = 0)
      (G7 : id (amem_rng pv 112))
      (G8 : id (pv + 112 <= lo \/ SPv <= pv))
      (G9 : AddrAU.img_hi <= pv)
      (G10 : 0 < S)
      (G11 : S mod 8 = 0)
      (G12 : id (amem_rng S 7176))
      (G13 : id (S + 7176 <= lo \/ SPv <= S))
      (G14 : AddrAU.img_hi <= S)
      (G15 : id (pv + 112 <= S \/ S + 7176 <= pv))
      (G16 : AddrAU.img_hi <= lo)
      (pbd : aptrA)
      (Abd nbd : Z)
      (INd : In (pbd, Abd, nbd) (LB ++ LBL))
      (D1 : Abd <= dp)
      (D2 : dp + Z.of_nat (length dc) <= Abd + nbd)
      (DB1 : ABase.AIMG_HI <= Abd)
      (DB2 : 0 <= nbd)
      (DB3 : Abd + nbd <= ATOP)
      (IND0 : In (to_ablock (pbd, Abd, nbd)) LB0)
      (pbp : aptrA)
      (Abp nbp : Z)
      (INp : In (pbp, Abp, nbp) (LB ++ LBL))
      (PB1 : Abp <= pv)
      (PB2 : pv + 112 <= Abp + nbp)
      (INP0 : In (to_ablock (pbp, Abp, nbp)) LB0)
      (pS : aptrA)
      (AS0 nS0 : Z)
      (LS : LibRepA.bmapA (d_blocks d) LBL (is_self_blk s') = Some (pS, AS0, nS0))
      (ES : S = AS0 + 32)
      (ESZ : S + 7176 <= AS0 + nS0)
      (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0))
      (INS0 : In (to_ablock (pS, AS0, nS0)) LB0)
      (P2 : 256 <= 2 ^ is_wbits s' <= 32768)
      (SST : id (S + 7176 <= SPv - 4320 \/ SPv <= S))
      (DST : id (dp + Z.of_nat (length dc) <= SPv - 4320 \/ SPv <= dp))
      (PST : id (pv + 112 <= SPv - 4320 \/ SPv <= pv))
      (PSA : id (pv + 112 <= S \/ S + 7176 <= pv))
      (SAMu : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (PAMu : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (DXS : id (Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp))
      (CB0 : id (CkAShadow.ck_buf RNG m dp dc))
      (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)] |}))
      (m1 : mem)
      (junk : list byte)
      (y14 y15 y16 y17 : word)
      (POST1 : isdA_post m m1 lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (MU1 : munch [(SPv - 256, SPv)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (RT1 : rt_cellsA m1)
      (ST1 : stk psegs m1 lo (SPv - 80))
      (FR1 : isdA_frame SPv m1 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (ZC1 : rw_cells psegs m1 (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)])
      (HC1 : rw_cells psegs m1 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZP1 : shz0 psegs m1 pv 112)
      (SZS1 : shz0 psegs m1 S 7176)
      (PVR : 0 <= pv /\ pv + 112 <= 2 ^ 47)
      (SR47 : 0 <= S /\ S + 7176 <= 2 ^ 47)
      (KEEP1 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m1 (wa x) = m (wa x))
      (CB1 : CkAShadow.ck_buf RNG m1 dp dc)
      (m2 : mem)
      (z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 : word)
      (MU2 : munch [(SPv - 256, SPv - 80)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (RT2 : rt_cellsA m2)
      (ST2 : stk psegs m2 lo (SPv - 80))
      (FR2 : isdA_frame SPv m2 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC2 : rw_cells psegs m2 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS2 : shz0 psegs m2 S 7176)
      (MU12 : munch [(SPv - 256, SPv)] m m2)
      (WM12 : wmono psegs m m2)
      (KEEP2 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m2 (wa x) = m (wa x))
      (SHK2 : forall a : Z, 0 <= a < 2 ^ 47 -> m2 (wa (shadow_of a)) = m (wa (shadow_of a)))
      (AG2 : forall A n : Z, 0 <= A -> A + n <= 2 ^ 64 -> A + n <= SPv - 256 \/ SPv <= A -> ZiRepLawsA.agree_on m m2 A (A + n))
      (SZW2 : stk_shz0 psegs m2 (SPv - 192) AM_STK)
      (PS2 : rw_cells psegs m2 (pv + 56) [C8 (wz S)])
      (PZ2 : rw_cells psegs m2 (pv + 64) [C8 (wz A_hookStmt.A_FA_ZALLOC)])
      (PO2 : rw_cells psegs m2 (pv + 80) [C8 (wz 0)])
      (SZP2 : shz0 psegs m2 pv 112)
      (SC2 : A_updwinStmt.uw_blk m2 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0)
      (BY2 : bytes_at psegs m2 dp (Stdio.to_bytes dc))
      (HA2 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m2)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d)
      (d' : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (LE1 : ITreeAU2.fp_le RNG RNG1)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (m3 : mem)
      (p : aptrA)
      (ED : d' = sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1)) :: d_blocks d)) (m32 (d_alloc_n d + 1)))
      (A : Z)
      (HA3 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m3)
      (SO3 : psa_so s1' = psa_so s)
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d')
      (MI3 : mem_inv psegs m3)
      (RT3 : rt_cellsA m3)
      (ST3 : stk psegs m3 lo (SPv - 80))
      (SSZ3 : stk_shz0 psegs m3 (SPv - 192) 4096)
      (FR3 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> A_uwhookA.eqonU m2 m3 a)
      (wh' wn' : Z)
      (body bs' : list byte)
      (UO : A_updwinStmt.uw_out (is_wbits s') 0 (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body (Stdio.to_bytes dc) = (wh', wn', bs'))
      (SC3 : A_updwinStmt.uw_blk m3 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (HD3 : rw_cells psegs m3 A [C8 (wz (2 ^ is_wbits s'))])
      (WC3 : rw_cells psegs m3 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (SX1 : 2147450880 <= shadow_of (SPv - 4320))
      (SX2 : shadow_of (SPv - 4288) = shadow_of (SPv - 4320) + 4)
      (SX3 : shadow_of (SPv - 192) = shadow_of (SPv - 4320) + 516)
      (SX4 : shadow_of (SPv - 4320) + 540 <= 17594333495296)
      (SX5 : Z.of_nat (nshz (SPv - 4320) 4320) = 540)
      (SX6 : Z.of_nat (nshz (SPv - 4288) 4096) = 512)
      (K23 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m3 (wa a) = m2 (wa a))
      (FR3' : isdA_frame SPv m3 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC3 : rw_cells psegs m3 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (INN : In (HB p A (req_fa (2 ^ is_wbits s') 1)) (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0))
      (NK1 : 1 <= req_fa (2 ^ is_wbits s') 1)
      (NM16 : A mod 16 = 0)
      (NIMG : AddrAU.img_hi <= A)
      (NTOP : A + (32 + 2 ^ is_wbits s' * 1) <= ATOP)
      (NBK : ABase.ablk A (A + req_fa (2 ^ is_wbits s') 1))
      (NRNG : rng RNG1 A (req_fa (2 ^ is_wbits s') 1))
      (NAP : forall b : ablock, In b LB0 -> A + req_fa (2 ^ is_wbits s') 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= A)
      (NFS : id (S + 7176 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= S))
      (NFP : id (pv + 112 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= pv))
      (SZS3 : shz0 psegs m3 S 7176)
      (FP1 : isdA_fp RNG1 SPv pv S)
      (m4 : mem)
      (a1'' a2'' : word)
      (MU4 : munch [(S + 24, S + 28)] m3 m4)
      (WM4 : wmono psegs m3 m4)
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo SPv)
      (HC4 : rw_cells psegs m4 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') 1 (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS4 : shz0 psegs m4 S 7176)
      (SC4 : A_updwinStmt.uw_blk m4 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (WC4 : rw_cells psegs m4 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (KS : forall x : Z, S <= x < S + 7176 -> ~ S + 24 <= x < S + 28 -> ~ S + 68 <= x < S + 96 -> m4 (wa x) = m (wa x))
      (KP : forall x : Z, pv <= x < pv + 112 -> m4 (wa x) = m (wa x))
      (M4K : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv a -> ~ A_hookStmt.hook_XA a -> ~ S <= a < S + 7176 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m4 (wa a) = m (wa a))
      (SZW4 : shz0 psegs m4 (SPv - 4288) 4096)
      (SCL : forall x : Z, shadow_of (SPv - 4320) <= x < shadow_of (SPv - 4320) + 540 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv x)
      (DAN : d_alloc_n d' = d_alloc_n d + 1)
      (HA4 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m4)
      (LBs : length bs' = Z.to_nat (2 ^ is_wbits s'))
      (body' : list byte)
      (LB' : length body' = Z.to_nat (2 ^ is_wbits s'))
      (UO' : A_updwinStmt.uw_out (is_wbits s') 0 (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body' (Stdio.to_bytes dc) = (wh', wn', bs'))
      (ESB' : is_self_blk s' = is_self_blk ist)
      (EWB' : is_window_blk s' = is_window_blk ist)
      (EHD' : is_head s' = is_head ist)
      (A' : arr)
      (SQ' : InflateIeq.SEQ (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))))) wn') wh') A') 1))
      (EUW : ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) = iset_window (iset_whave (iset_wnext (iset_wsize (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))) (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s'))))) wn') wh') A')
      (AL' : arr_len A' = 2 ^ is_wbits s')
      (BL' : length bs' = Z.to_nat (2 ^ is_wbits (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s')))))
      (AG' : forall i : Z, 0 <= i < 2 ^ is_wbits s' -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0)))
      (R1 : 0 <= wh' <= 2 ^ is_wbits s')
      (R2 : 0 <= wn' <= 2 ^ is_wbits s')
      (R3 : wh' < 2 ^ is_wbits s' -> wn' = wh'),
    (forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SPv a -> ~ A_irwStmt.isdX (LibRepA.bmapA (d_blocks d) LBL) pv ist a -> m4 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m4 (wa a) <> None)) /\ - 2 ^ 31 <= zr_rc (zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK) < 2 ^ 31 /\ Permutation (map fst [(Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1))] ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1)) /\ ZiRepA.srep_infA m4 (LibRepA.bmapA ([(Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1))] ++ d_blocks d) ([(p, A, req_fa (2 ^ is_wbits s') 1)] ++ LBL)) HA pv (zr_strm (zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK)) (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1)) /\ is_head (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) = is_head ist.
  Proof.
    intros AI__c RESV__c L__c RNG__c d__c s__c LB__c LBL__c FK__c HA__c m__c ra__c sp__c gp__c tp__c t0__c t1__c t2__c s0__c s1__c a3__c a4__c a5__c a6__c a7__c s2__c s3__c s4__c s5__c s6__c s7__c s8__c s9__c s10__c s11__c t3__c t4__c t5__c t6__c FR__c fc__c lo__c pv__c dp__c dc__c z__c ist__c PRE__c AU1__c AU2__c SR__c PVB__c APT__c FPS__c BY__c BR__c DL__c DP0__c DBLK__c SPv DAP__c DX__c SLD__c CAR__c P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' LB0 HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4 LBs body' LB' UO' ESB' EWB' EHD' A' SQ' EUW AL' BL' AG' R1 R2 R3.
    clear CAR SLD DX DAP DBLK DP0 DL BR BY FPS APT PVB SR AU2 AU1 PRE ist z dc dp pv lo fc FR t6 t5 t4 t3 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 a7 a6 a5 a4 a3 s1 s0 t2 t1 t0 tp gp sp ra m HA FK LBL LB s d RNG L RESV AI.
    rename AI__c into AI, RESV__c into RESV, L__c into L, RNG__c into RNG, d__c into d, s__c into s, LB__c into LB, LBL__c into LBL, FK__c into FK, HA__c into HA, m__c into m, ra__c into ra, sp__c into sp, gp__c into gp, tp__c into tp, t0__c into t0, t1__c into t1, t2__c into t2, s0__c into s0, s1__c into s1, a3__c into a3, a4__c into a4, a5__c into a5, a6__c into a6, a7__c into a7, s2__c into s2, s3__c into s3, s4__c into s4, s5__c into s5, s6__c into s6, s7__c into s7, s8__c into s8, s9__c into s9, s10__c into s10, s11__c into s11, t3__c into t3, t4__c into t4, t5__c into t5, t6__c into t6, FR__c into FR, fc__c into fc, lo__c into lo, pv__c into pv, dp__c into dp, dc__c into dc, z__c into z, ist__c into ist, PRE__c into PRE, AU1__c into AU1, AU2__c into AU2, SR__c into SR, PVB__c into PVB, APT__c into APT, FPS__c into FPS, BY__c into BY, BR__c into BR, DL__c into DL, DP0__c into DP0, DBLK__c into DBLK, DAP__c into DAP, DX__c into DX, SLD__c into SLD, CAR__c into CAR.
    (* the client frame *)
    split.
    { intros a Ha HC NX.
      assert (NH : ~ A_hookStmt.hook_XA a) by (intros X; apply NX; unfold A_irwStmt.isdX; right; right; exact X).
      assert (NS : ~ (S <= a < S + 7176)).
      { intros Hin. apply NX. unfold A_irwStmt.isdX. right; left. exists (is_self_blk ist), (pS, AS0, nS0).
        split; [left; reflexivity|]. split; [exact LS'|]. unfold ab3_addr, ab3_size; cbn [fst snd]. clear - Hin ES ESZ; lia. }
      assert (E : m4 (Mem.wa a) = m (Mem.wa a)).
      { destruct (Z_lt_le_dec a (shadow_of (SPv - 4288))) as [X1|X1];
          [| destruct (Z_lt_le_dec a (shadow_of (SPv - 192))) as [X2|X2]].
        - apply M4K; [exact Ha| exact HC| exact NH| exact NS| clear - X1; lia].
        - rewrite (A_i2wKitA.shz0_byteA m4 (SPv - 4288) 4096 a SZW4)
            by first [rewrite SX6; clear - X1 X2 SX2 SX3; lia| clear - X1 X2 SX1 SX2 SX3 SX4; lia].
          rewrite (A_i2wKitA.shz0_byteA m (SPv - 4320) 4320 a SZ0)
            by first [rewrite SX5; clear - X1 X2 SX2 SX3; lia| clear - X1 X2 SX1 SX2 SX3 SX4; lia].
          reflexivity.
        - apply M4K; [exact Ha| exact HC| exact NH| exact NS| clear - X2; lia]. }
      split; [exact E| exact (A_isdKit3A.wview_eqU m m4 (Mem.wa a) E)]. }
    split; [cbv [zr_rc zret0 Z_OK]; clear; lia|].
    split.
    { pose proof (ZiRepLawsA.SEQ_ids _ _ SQ') as (E1 & E2 & _).
      (*      the setter projections by rewriting over variables (was `cbn [..] in E1, E2` and on the goal) *)
      isd_blk_rw_in E1. isd_blk_rw_in E2.
      unfold LibRepA.inf_blksA. isd_blk_rw. cbn [map fst app].
      rewrite <- E1, <- E2, WBI, ESB. cbn [LibRepA.oblkA]. apply perm_swap. }
    split.
    {
      exact (isd_grant_srep0A AI RESV L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv dp dc z ist PRE AU1 AU2 SR PVB APT FPS BY BR DL DP0 DBLK DAP DX SLD CAR P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4 LBs body' LB' UO' ESB' EWB' EHD' A' SQ' EUW AL' BL' AG' R1 R2 R3). }
    split; [intros _; unhideW CAR'; exact CAR'|].
    pose proof (ZiRepLawsA.SEQ_ids _ _ SQ') as (_ & _ & E3).
    cbn [is_head iset_havedict iset_window iset_whave iset_wnext iset_wsize iset_window_blk] in E3 |- *.
    rewrite <- E3. exact EHD'.
  Qed.

  Lemma isd_grant_twinA :
    forall (AI : AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z))
      (L : alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ablock)
      (HA : Z -> option Z)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo pv dp : Z)
      (dc : list Z)
      (z : zstrm)
      (ist : inflate_state)
      (PRE : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo A_irwStmt.ISDW_STACK_A)
      (AU1 : In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L))
      (AU2 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (SR : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist)
      (PVB : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b)
      (APT : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp)
      (FPS : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist)
      (BY : bytes_at psegs m dp (Stdio.to_bytes dc))
      (BR : Forall (fun b : Z => 0 <= b < 256) dc)
      (DL : Z.of_nat (length dc) < 2 ^ 31)
      (DP0 : 0 < dp)
      (DBLK : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b),
    let SPv : Z := bv_unsigned sp in
    forall (DAP : id (dp + Z.of_nat (length dc) <= lo \/ SPv <= dp))
      (DX : forall a : Z, dp <= a < dp + zlength dc -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a)
      (SLD : A_irwStmt.slice_okIA RNG m dp (1 `max` zlength dc))
      (CAR : id (InflateCarDef.CAR ist))
      (P : id (ZiSetdictU.isd_pass ist dc))
      (WBI : is_window_blk ist = None)
      (AB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (s' : inflate_state)
      (S h AS nS : Z)
      (ipad : list byte)
      (SQR : ZiSeqR.SEQr ist s')
      (SAt : id (ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S 0 h))
      (GEO : id (isdA_geo SPv lo pv S))
      (FP : id (isdA_fp RNG SPv pv S))
      (IPRE : id (isdA_pre m lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (WAP : id (0 <> 0 -> 0 + arr_len (is_window s') <= lo \/ SPv <= 0))
      (INS : In (AS, AS + nS) (A_irwStmt.strm_ivlsIA (LibRepA.bmapA (d_blocks d) LBL) pv ist))
      (AS1 : AS <= S)
      (AS2 : S + 7176 <= AS + nS)
      (SQ : id (InflateIeq.SEQ ist s'))
      (EM : is_mode s' = is_mode ist)
      (EW : is_wrap s' = is_wrap ist)
      (EWB : is_window_blk s' = is_window_blk ist)
      (ESB : is_self_blk s' = is_self_blk ist)
      (EWBI : is_wbits s' = is_wbits ist)
      (EWS : is_wsize s' = is_wsize ist)
      (EWH : is_whave s' = is_whave ist)
      (EWN : is_wnext s' = is_wnext ist)
      (EHD : is_havedict s' = is_havedict ist)
      (WR : 0 <= is_wrap ist <= 7)
      (WB15 : is_wbits ist <= 15)
      (WBX : id (is_wbits ist = 0 /\ (is_mode ist = HEAD \/ is_mode ist = BAD \/ is_mode ist = SYNC) \/ 8 <= is_wbits ist <= 23))
      (WRB : id (is_wrap ist = 0 -> 8 <= is_wbits ist))
      (ZS : id (ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z))
      (GZ : ZRepA.gzh_addrA HA (is_head s') h)
      (SC : id (ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := 0 |} (iset_head s' h)))
      (LE : id (MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))))
      (WK : id (MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))))
      (CO : id (MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))))
      (WI : id (0 <> 0 -> MemRel.cells Segs6a.s6a_segs m 0 1 1 (arr_len (is_window s')) (arr_get (is_window s'))))
      (RG : id (ZiRepA.isk_rangesA s'))
      (SHs : id (ZiRepA.isk_shA m s' S 0 pv))
      (IV : id (ZiRepA.isk_invA s' S 0 pv))
      (APt : id (ZiRepA.isk_apartA pv S 0 s'))
      (WRb : id (ZiRepA.isk_wrA m s' S 0 pv))
      (BL : id (ZiRepA.isk_blocksA 32 (LibRepA.bmapA (d_blocks d) LBL) s' S 0))
      (S16 : S mod 16 = 0)
      (SI : AddrAU.img_hi <= S)
      (SH47 : S + ZiRepA.IS_SIZE_A <= 2 ^ 47)
      (SAM : amem_rng S ZiRepA.IS_SIZE_A)
      (PVI : AddrAU.img_hi <= pv)
      (PVM : amem_rng pv 112)
      (WSZ : id (is_wsize s' = 0 \/ 0 <> 0 /\ is_wsize s' = arr_len (is_window s')))
      (WIV : id (0 <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ 0 mod 16 = 0 /\ AddrAU.img_hi <= 0 /\ 0 + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng 0 (arr_len (is_window s'))))
      (WEQ : id (0 = 0 <-> is_window_blk s' = None))
      (WHN : id (is_wsize s' <> 0 -> is_wnext s' <= is_wsize s' /\ is_whave s' <= is_wsize s'))
      (WIN : id (is_wsize s' <> 0 -> is_whave s' < is_wsize s' -> is_wnext s' = is_whave s'))
      (WS0 : is_wsize s' = 0)
      (WHI : 0 <= is_whave ist <= is_wsize ist)
      (WNI : 0 <= is_wnext ist <= is_wsize ist)
      (WB8 : 8 <= is_wbits ist)
      (P' : id (ZiSetdictU.isd_pass s' dc))
      (RUN : id (Inflate.inflateSetDictionary_m (hooksD req_fa G0) ist {| zc_input := []; zc_avail_out := 0; zc_strm := z |} dc {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (shl32 1 (is_wbits ist))))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK, {| zg_tick := m32 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} + 1); zg_sched32 := zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_cfg := zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_log := ZA (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) (req_fa (shl32 1 (is_wbits ist)) 1) :: zg_log {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} |})))
      (CAR' : id (InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (2 ^ is_wbits s')))) 1))),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m)
      (RV0 : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI))
      (LREL : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ST : stk psegs m lo SPv)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4320 <= SPv)
      (SPT : SPv <= ABase.al_top L)
      (SP16 : SPv mod 16 = 0)
      (SZ0 : stk_shz0 psegs m SPv 4320)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (FIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (G1 : lo + 256 <= SPv)
      (G2 : SPv mod 16 = 0)
      (G3 : SPv <= 2 ^ 47)
      (G4 : HIGHMEM_LO <= SPv - 256)
      (G5 : 0 < pv)
      (G6 : pv mod 8 = 0)
      (G7 : id (amem_rng pv 112))
      (G8 : id (pv + 112 <= lo \/ SPv <= pv))
      (G9 : AddrAU.img_hi <= pv)
      (G10 : 0 < S)
      (G11 : S mod 8 = 0)
      (G12 : id (amem_rng S 7176))
      (G13 : id (S + 7176 <= lo \/ SPv <= S))
      (G14 : AddrAU.img_hi <= S)
      (G15 : id (pv + 112 <= S \/ S + 7176 <= pv))
      (G16 : AddrAU.img_hi <= lo)
      (pbd : aptrA)
      (Abd nbd : Z)
      (INd : In (pbd, Abd, nbd) (LB ++ LBL))
      (D1 : Abd <= dp)
      (D2 : dp + Z.of_nat (length dc) <= Abd + nbd)
      (DB1 : ABase.AIMG_HI <= Abd)
      (DB2 : 0 <= nbd)
      (DB3 : Abd + nbd <= ATOP)
      (IND0 : In (to_ablock (pbd, Abd, nbd)) LB0)
      (pbp : aptrA)
      (Abp nbp : Z)
      (INp : In (pbp, Abp, nbp) (LB ++ LBL))
      (PB1 : Abp <= pv)
      (PB2 : pv + 112 <= Abp + nbp)
      (INP0 : In (to_ablock (pbp, Abp, nbp)) LB0)
      (pS : aptrA)
      (AS0 nS0 : Z)
      (LS : LibRepA.bmapA (d_blocks d) LBL (is_self_blk s') = Some (pS, AS0, nS0))
      (ES : S = AS0 + 32)
      (ESZ : S + 7176 <= AS0 + nS0)
      (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0))
      (INS0 : In (to_ablock (pS, AS0, nS0)) LB0)
      (P2 : 256 <= 2 ^ is_wbits s' <= 32768)
      (SST : id (S + 7176 <= SPv - 4320 \/ SPv <= S))
      (DST : id (dp + Z.of_nat (length dc) <= SPv - 4320 \/ SPv <= dp))
      (PST : id (pv + 112 <= SPv - 4320 \/ SPv <= pv))
      (PSA : id (pv + 112 <= S \/ S + 7176 <= pv))
      (SAMu : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (PAMu : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (DXS : id (Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp))
      (CB0 : id (CkAShadow.ck_buf RNG m dp dc))
      (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)] |}))
      (m1 : mem)
      (junk : list byte)
      (y14 y15 y16 y17 : word)
      (POST1 : isdA_post m m1 lo SPv pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (MU1 : munch [(SPv - 256, SPv)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (RT1 : rt_cellsA m1)
      (ST1 : stk psegs m1 lo (SPv - 80))
      (FR1 : isdA_frame SPv m1 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (ZC1 : rw_cells psegs m1 (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)])
      (HC1 : rw_cells psegs m1 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZP1 : shz0 psegs m1 pv 112)
      (SZS1 : shz0 psegs m1 S 7176)
      (PVR : 0 <= pv /\ pv + 112 <= 2 ^ 47)
      (SR47 : 0 <= S /\ S + 7176 <= 2 ^ 47)
      (KEEP1 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m1 (wa x) = m (wa x))
      (CB1 : CkAShadow.ck_buf RNG m1 dp dc)
      (m2 : mem)
      (z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 : word)
      (MU2 : munch [(SPv - 256, SPv - 80)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (RT2 : rt_cellsA m2)
      (ST2 : stk psegs m2 lo (SPv - 80))
      (FR2 : isdA_frame SPv m2 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC2 : rw_cells psegs m2 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS2 : shz0 psegs m2 S 7176)
      (MU12 : munch [(SPv - 256, SPv)] m m2)
      (WM12 : wmono psegs m m2)
      (KEEP2 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SPv - 256 \/ SPv <= x -> m2 (wa x) = m (wa x))
      (SHK2 : forall a : Z, 0 <= a < 2 ^ 47 -> m2 (wa (shadow_of a)) = m (wa (shadow_of a)))
      (AG2 : forall A n : Z, 0 <= A -> A + n <= 2 ^ 64 -> A + n <= SPv - 256 \/ SPv <= A -> ZiRepLawsA.agree_on m m2 A (A + n))
      (SZW2 : stk_shz0 psegs m2 (SPv - 192) AM_STK)
      (PS2 : rw_cells psegs m2 (pv + 56) [C8 (wz S)])
      (PZ2 : rw_cells psegs m2 (pv + 64) [C8 (wz A_hookStmt.A_FA_ZALLOC)])
      (PO2 : rw_cells psegs m2 (pv + 80) [C8 (wz 0)])
      (SZP2 : shz0 psegs m2 pv 112)
      (SC2 : A_updwinStmt.uw_blk m2 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0)
      (BY2 : bytes_at psegs m2 dp (Stdio.to_bytes dc))
      (HA2 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m2)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d)
      (d' : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (LE1 : ITreeAU2.fp_le RNG RNG1)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (m3 : mem)
      (p : aptrA)
      (ED : d' = sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1)) :: d_blocks d)) (m32 (d_alloc_n d + 1)))
      (A : Z)
      (HA3 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m3)
      (SO3 : psa_so s1' = psa_so s)
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d')
      (MI3 : mem_inv psegs m3)
      (RT3 : rt_cellsA m3)
      (ST3 : stk psegs m3 lo (SPv - 80))
      (SSZ3 : stk_shz0 psegs m3 (SPv - 192) 4096)
      (FR3 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> A_uwhookA.eqonU m2 m3 a)
      (wh' wn' : Z)
      (body bs' : list byte)
      (UO : A_updwinStmt.uw_out (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body (Stdio.to_bytes dc) = (wh', wn', bs'))
      (SC3 : A_updwinStmt.uw_blk m3 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (HD3 : rw_cells psegs m3 A [C8 (wz (2 ^ is_wbits s'))])
      (WC3 : rw_cells psegs m3 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (SX1 : 2147450880 <= shadow_of (SPv - 4320))
      (SX2 : shadow_of (SPv - 4288) = shadow_of (SPv - 4320) + 4)
      (SX3 : shadow_of (SPv - 192) = shadow_of (SPv - 4320) + 516)
      (SX4 : shadow_of (SPv - 4320) + 540 <= 17594333495296)
      (SX5 : Z.of_nat (nshz (SPv - 4320) 4320) = 540)
      (SX6 : Z.of_nat (nshz (SPv - 4288) 4096) = 512)
      (K23 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SPv - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m3 (wa a) = m2 (wa a))
      (FR3' : isdA_frame SPv m3 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC3 : rw_cells psegs m3 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (INN : In (HB p A (req_fa (2 ^ is_wbits s') 1)) (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0))
      (NK1 : 1 <= req_fa (2 ^ is_wbits s') 1)
      (NM16 : A mod 16 = 0)
      (NIMG : AddrAU.img_hi <= A)
      (NTOP : A + (32 + 2 ^ is_wbits s' * 1) <= ATOP)
      (NBK : ABase.ablk A (A + req_fa (2 ^ is_wbits s') 1))
      (NRNG : rng RNG1 A (req_fa (2 ^ is_wbits s') 1))
      (NAP : forall b : ablock, In b LB0 -> A + req_fa (2 ^ is_wbits s') 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= A)
      (NFS : id (S + 7176 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= S))
      (NFP : id (pv + 112 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= pv))
      (SZS3 : shz0 psegs m3 S 7176)
      (FP1 : isdA_fp RNG1 SPv pv S)
      (m4 : mem)
      (a1'' a2'' : word)
      (MU4 : munch [(S + 24, S + 28)] m3 m4)
      (WM4 : wmono psegs m3 m4)
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo SPv)
      (HC4 : rw_cells psegs m4 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') 1 (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS4 : shz0 psegs m4 S 7176)
      (SC4 : A_updwinStmt.uw_blk m4 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (WC4 : rw_cells psegs m4 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (KS : forall x : Z, S <= x < S + 7176 -> ~ S + 24 <= x < S + 28 -> ~ S + 68 <= x < S + 96 -> m4 (wa x) = m (wa x))
      (KP : forall x : Z, pv <= x < pv + 112 -> m4 (wa x) = m (wa x))
      (M4K : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv a -> ~ A_hookStmt.hook_XA a -> ~ S <= a < S + 7176 -> ~ shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192) -> m4 (wa a) = m (wa a))
      (SZW4 : shz0 psegs m4 (SPv - 4288) 4096)
      (SCL : forall x : Z, shadow_of (SPv - 4320) <= x < shadow_of (SPv - 4320) + 540 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 SPv x)
      (DAN : d_alloc_n d' = d_alloc_n d + 1)
      (HA4 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m4),
    ITreeAU2.fp_le RNG RNG1 /\ exists (t7 t8 t9 a1 a2 a0 a8 a9 a10 a11 t10 t11 t12 t13 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (aptrA * Z))) (NL : list ablk3), MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz 0) a1'' a2'' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR (ret_pc ra) fc None m4 (seg_rom psegs) = MS (mkR ra sp gp tp t7 t8 t9 s0 s1 (wz (zr_rc (zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK))) a1 a2 a0 a8 a9 a10 a11 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t10 t11 t12 t13) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ LibRepA.lbl_relA nb NL /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s1' = psa_so s /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ rt_cellsA m' /\ stk psegs m' lo SPv /\ stk_shz0 psegs m' SPv A_irwStmt.ISDW_STACK_A /\ (forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SPv a -> ~ A_irwStmt.isdX (LibRepA.bmapA (d_blocks d) LBL) pv ist a -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) /\ - 2 ^ 31 <= zr_rc (zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK) < 2 ^ 31 /\ Permutation (map fst nb ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1)) /\ ZiRepA.srep_infA m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm (zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK)) (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1)) /\ is_head (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1) = is_head ist.
  Proof.
    intros AI__c RESV__c L__c RNG__c d__c s__c LB__c LBL__c FK__c HA__c m__c ra__c sp__c gp__c tp__c t0__c t1__c t2__c s0__c s1__c a3__c a4__c a5__c a6__c a7__c s2__c s3__c s4__c s5__c s6__c s7__c s8__c s9__c s10__c s11__c t3__c t4__c t5__c t6__c FR__c fc__c lo__c pv__c dp__c dc__c z__c ist__c PRE__c AU1__c AU2__c SR__c PVB__c APT__c FPS__c BY__c BR__c DL__c DP0__c DBLK__c SPv DAP__c DX__c SLD__c CAR__c P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' LB0 HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4.
    clear CAR SLD DX DAP DBLK DP0 DL BR BY FPS APT PVB SR AU2 AU1 PRE ist z dc dp pv lo fc FR t6 t5 t4 t3 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 a7 a6 a5 a4 a3 s1 s0 t2 t1 t0 tp gp sp ra m HA FK LBL LB s d RNG L RESV AI.
    rename AI__c into AI, RESV__c into RESV, L__c into L, RNG__c into RNG, d__c into d, s__c into s, LB__c into LB, LBL__c into LBL, FK__c into FK, HA__c into HA, m__c into m, ra__c into ra, sp__c into sp, gp__c into gp, tp__c into tp, t0__c into t0, t1__c into t1, t2__c into t2, s0__c into s0, s1__c into s1, a3__c into a3, a4__c into a4, a5__c into a5, a6__c into a6, a7__c into a7, s2__c into s2, s3__c into s3, s4__c into s4, s5__c into s5, s6__c into s6, s7__c into s7, s8__c into s8, s9__c into s9, s10__c into s10, s11__c into s11, t3__c into t3, t4__c into t4, t5__c into t5, t6__c into t6, FR__c into FR, fc__c into fc, lo__c into lo, pv__c into pv, dp__c into dp, dc__c into dc, z__c into z, ist__c into ist, PRE__c into PRE, AU1__c into AU1, AU2__c into AU2, SR__c into SR, PVB__c into PVB, APT__c into APT, FPS__c into FPS, BY__c into BY, BR__c into BR, DL__c into DL, DP0__c into DP0, DBLK__c into DBLK, DAP__c into DAP, DX__c into DX, SLD__c into SLD, CAR__c into CAR.
    (* the twin's run: the grant's bytes as the window's initial content *)
    pose proof WC3 as WC3'. destruct WC3' as [[[LBs _] _] _]. cbn [cell_wf] in LBs.
    rewrite WS0 in UO.
    assert (BODY : exists body', length body' = Z.to_nat (2 ^ is_wbits s')
                   /\ A_updwinStmt.uw_out (is_wbits s') 0 (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body'
                        (Stdio.to_bytes dc) = (wh', wn', bs')).
    { destruct (Z_lt_le_dec (Z.of_nat (length dc)) (2 ^ is_wbits s')) as [Cs|Cb].
      - exists body. split; [| exact UO].
        (*                the bracket list as one sentence per premise, in order *)
        eapply A_isdKit2A.uw_out_body_lenI.
        1: exact UO.
        1: clear - Cs; lia.
        1: unfold Stdio.to_bytes; rewrite length_map; first [solve [clear - Cs; lia]| solve [clear; lia]| lia].
        1: exact LBs.
      - exists bs'. split; [exact LBs|]. rewrite <- UO. apply A_uwGDm.uw_out_bs_irrelA. exact Cb. }
    destruct BODY as (body' & LB' & UO').
    unhideW RUN. unhideW SQ. unhideW P'.
    pose proof (ZiRepLawsA.SEQ_ids _ _ SQ) as (ESB' & EWB' & EHD').
    pose proof (ZSeqSD.SEQ_inflateSetDictionary req_fa G0 (ZiSetdictRep.garb_of body') ist s' (mkZCall [] 0 z) dc SQ
                  (InflateIeq.SEQ_dict_check _ _ SQ) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as SR2.
    rewrite RUN in SR2.
    rewrite (ZiSetdictU.isd_run_grant req_fa (ZiSetdictRep.garb_of body') s' (mkZCall [] 0 z) dc
               (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) P' ltac:(rewrite EWB; exact WBI) AB) in SR2.
    cbn [ModelRel.mrel ModelRel.st_rel fst snd zg_tick zg_sched32 zg_cfg zg_log] in SR2. destruct SR2 as ((_ & SQ') & _).
    cbn [fst snd] in SQ'.
    rewrite <- EWBI, (InflateIeqApi.shl32_wbits23 (is_wbits s')) in SQ' by (clear - WB8 WB15 EWBI; lia).
    destruct (isd_corrA dc (iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d))))
                              (iarr_u8_of (ZiSetdictRep.garb_of body' (d_alloc_n d)) 0 (2 ^ is_wbits s')))
                wh' wn' bs' DL BR) as (A' & EUW & AL' & BL' & AG' & R1 & R2 & R3);
      [ cbn [is_wbits iset_window iset_window_blk]; clear - WB8 WB15 EWBI; lia
      | left; cbn [is_wsize iset_window iset_window_blk]; exact WS0
      | cbn [is_wbits is_window iset_window iset_window_blk]; unfold iarr_u8_of; rewrite arr_len_init; reflexivity
      | cbn [is_whave is_wsize iset_window iset_window_blk]; rewrite EWH, EWS; clear - WHI; lia
      | cbn [is_wnext is_wsize iset_window iset_window_blk]; rewrite EWN, EWS; clear - WNI; lia
      | cbn [is_wsize iset_window iset_window_blk]; rewrite WS0; intros N; exfalso; exact (N eq_refl)
      | cbn [is_window iset_window iset_window_blk]; intros j Hj; apply ZiSetdictRep.garb_bytes;
        unfold iarr_u8_of in Hj; rewrite arr_len_init in Hj; exact Hj
      | cbn [is_wbits is_wsize is_whave is_wnext is_window iset_window iset_window_blk];
        rewrite (ZiSetdictRep.win_bytes_garb body' (2 ^ is_wbits s') (d_alloc_n d)) by first [exact LB'| clear - P2; lia];
        rewrite WS0; unfold zlength; exact UO'
      | ].
    rewrite EUW in SQ'.
    cbn [is_wbits iset_window iset_window_blk] in AL', AG', R1, R2, R3.
    split; [exact LE1|].
    exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m4,
      [(Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1))], [(p, A, req_fa (2 ^ is_wbits s') 1)].
    split; [reflexivity|]. split; [exact FRM|].
    split; [rewrite ED, A_isdA3.d_alloc_n_sdU; reflexivity|].
    split; [rewrite DAN; clear; lia|].
    split; [intros b [E|[]]; cbn [fst] in E; subst b; rewrite DAN, Z2N.id by (clear - AN0; lia); clear; lia|].
    split; [constructor; [intros []| constructor]|].
    split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _
                (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0)); [| exact HA4].
      unfold LB0. rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
    split; [exact SO3|].
    split.
    { eapply A_i2wKitA.aef_cells_munchA; [exact AEF3| exact MU4| exact WM4|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
      split; [clear - HX SI; lia| exact I]. }
    split; [exact MI4|].
    split; [eapply A_hclearA.rt_cellsA_munch; [exact RT3| exact MU4| exact WM4|]; intros x Hx; cbn [outside];
            split; [clear - Hx SI; lia| exact I]|].
    split; [exact ST4|].
    (* the stack's shadow window: kept below and above the memcpy window's, zero after inside it *)
    split.
    { unfold stk_shz0. unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK.
      replace (80 + 112 + (32 + 4096)) with 4320 by (clear; lia).
      apply A_isdA2.shz0_of_zeroW; [clear - LOS LOH; lia| clear; lia| clear - G3; lia|].
      intros x Hx. rewrite SX5 in Hx.
      assert (OUT : ~ (shadow_of (SPv - 4288) <= x < shadow_of (SPv - 192)) -> m4 (Mem.wa x) = m (Mem.wa x)).
      { intros NS. apply M4K; [clear - Hx SX1 SX4; lia| exact (SCL x Hx)
                              | intros HX; apply A_uwhookA.hook_XA_imgU in HX; clear - HX Hx SX1; lia
                              | unhideW SAMu; clear - Hx SAMu SX1 SX4; lia| exact NS]. }
      destruct (Z_lt_le_dec x (shadow_of (SPv - 4288))) as [X1|X1].
      - rewrite OUT by (clear - X1; lia).
        apply (A_i2wKitA.shz0_byteA m (SPv - 4320) 4320 x SZ0); [rewrite SX5; clear - Hx; lia| clear - Hx SX1 SX4; lia].
      - destruct (Z_lt_le_dec x (shadow_of (SPv - 192))) as [X2|X2].
        + apply (A_i2wKitA.shz0_byteA m4 (SPv - 4288) 4096 x SZW4); [rewrite SX6; clear - X1 X2 SX2 SX3; lia
                                                                  | clear - Hx SX1 SX4; lia].
        + rewrite OUT by (clear - X2; lia).
          apply (A_i2wKitA.shz0_byteA m (SPv - 4320) 4320 x SZ0); [rewrite SX5; clear - Hx; lia| clear - Hx SX1 SX4; lia]. }
    exact (isd_grant_frameA AI RESV L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv dp dc z ist PRE AU1 AU2 SR PVB APT FPS BY BR DL DP0 DBLK DAP DX SLD CAR P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4 LBs body' LB' UO' ESB' EWB' EHD' A' SQ' EUW AL' BL' AG' R1 R2 R3).
  Qed.

  Lemma isd_grant_postA :
    forall (AI : AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z))
      (L : alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ablock)
      (HA : Z -> option Z)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo pv dp : Z)
      (dc : list Z)
      (z : zstrm)
      (ist : inflate_state)
      (PRE : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo A_irwStmt.ISDW_STACK_A)
      (AU1 : In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L))
      (AU2 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (SR : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist)
      (PVB : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b)
      (APT : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp)
      (FPS : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist)
      (BY : bytes_at psegs m dp (Stdio.to_bytes dc))
      (BR : Forall (fun b : Z => 0 <= b < 256) dc)
      (DL : Z.of_nat (length dc) < 2 ^ 31)
      (DP0 : 0 < dp)
      (DBLK : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b),
    let SP : Z := bv_unsigned sp in
    forall (DAP : id (dp + Z.of_nat (length dc) <= lo \/ SP <= dp))
      (DX : forall a : Z, dp <= a < dp + zlength dc -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a)
      (SLD : A_irwStmt.slice_okIA RNG m dp (1 `max` zlength dc))
      (CAR : id (InflateCarDef.CAR ist))
      (P : id (ZiSetdictU.isd_pass ist dc))
      (WBI : is_window_blk ist = None)
      (AB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (s' : inflate_state)
      (S h AS nS : Z)
      (ipad : list byte)
      (SQR : ZiSeqR.SEQr ist s')
      (SAt : id (ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S 0 h))
      (GEO : id (isdA_geo SP lo pv S))
      (FP : id (isdA_fp RNG SP pv S))
      (IPRE : id (isdA_pre m lo SP pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (WAP : id (0 <> 0 -> 0 + arr_len (is_window s') <= lo \/ SP <= 0))
      (INS : In (AS, AS + nS) (A_irwStmt.strm_ivlsIA (LibRepA.bmapA (d_blocks d) LBL) pv ist))
      (AS1 : AS <= S)
      (AS2 : S + 7176 <= AS + nS)
      (SQ : id (InflateIeq.SEQ ist s'))
      (EM : is_mode s' = is_mode ist)
      (EW : is_wrap s' = is_wrap ist)
      (EWB : is_window_blk s' = is_window_blk ist)
      (ESB : is_self_blk s' = is_self_blk ist)
      (EWBI : is_wbits s' = is_wbits ist)
      (EWS : is_wsize s' = is_wsize ist)
      (EWH : is_whave s' = is_whave ist)
      (EWN : is_wnext s' = is_wnext ist)
      (EHD : is_havedict s' = is_havedict ist)
      (WR : 0 <= is_wrap ist <= 7)
      (WB15 : is_wbits ist <= 15)
      (WBX : id (is_wbits ist = 0 /\ (is_mode ist = HEAD \/ is_mode ist = BAD \/ is_mode ist = SYNC) \/ 8 <= is_wbits ist <= 23))
      (WRB : id (is_wrap ist = 0 -> 8 <= is_wbits ist))
      (ZS : id (ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z))
      (GZ : ZRepA.gzh_addrA HA (is_head s') h)
      (SC : id (ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := 0 |} (iset_head s' h)))
      (LE : id (MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))))
      (WK : id (MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))))
      (CO : id (MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))))
      (WI : id (0 <> 0 -> MemRel.cells Segs6a.s6a_segs m 0 1 1 (arr_len (is_window s')) (arr_get (is_window s'))))
      (RG : id (ZiRepA.isk_rangesA s'))
      (SHs : id (ZiRepA.isk_shA m s' S 0 pv))
      (IV : id (ZiRepA.isk_invA s' S 0 pv))
      (APt : id (ZiRepA.isk_apartA pv S 0 s'))
      (WRb : id (ZiRepA.isk_wrA m s' S 0 pv))
      (BL : id (ZiRepA.isk_blocksA 32 (LibRepA.bmapA (d_blocks d) LBL) s' S 0))
      (S16 : S mod 16 = 0)
      (SI : AddrAU.img_hi <= S)
      (SH47 : S + ZiRepA.IS_SIZE_A <= 2 ^ 47)
      (SAM : amem_rng S ZiRepA.IS_SIZE_A)
      (PVI : AddrAU.img_hi <= pv)
      (PVM : amem_rng pv 112)
      (WSZ : id (is_wsize s' = 0 \/ 0 <> 0 /\ is_wsize s' = arr_len (is_window s')))
      (WIV : id (0 <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ 0 mod 16 = 0 /\ AddrAU.img_hi <= 0 /\ 0 + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng 0 (arr_len (is_window s'))))
      (WEQ : id (0 = 0 <-> is_window_blk s' = None))
      (WHN : id (is_wsize s' <> 0 -> is_wnext s' <= is_wsize s' /\ is_whave s' <= is_wsize s'))
      (WIN : id (is_wsize s' <> 0 -> is_whave s' < is_wsize s' -> is_wnext s' = is_whave s'))
      (WS0 : is_wsize s' = 0)
      (WHI : 0 <= is_whave ist <= is_wsize ist)
      (WNI : 0 <= is_wnext ist <= is_wsize ist)
      (WB8 : 8 <= is_wbits ist)
      (P' : id (ZiSetdictU.isd_pass s' dc))
      (RUN : id (Inflate.inflateSetDictionary_m (hooksD req_fa G0) ist {| zc_input := []; zc_avail_out := 0; zc_strm := z |} dc {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (shl32 1 (is_wbits ist))))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK, {| zg_tick := m32 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} + 1); zg_sched32 := zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_cfg := zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_log := ZA (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) (req_fa (shl32 1 (is_wbits ist)) 1) :: zg_log {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} |})))
      (CAR' : id (InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (2 ^ is_wbits s')))) 1))),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m)
      (RV0 : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI))
      (LREL : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ST : stk psegs m lo SP)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4320 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ0 : stk_shz0 psegs m SP 4320)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (FIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (G1 : lo + 256 <= SP)
      (G2 : SP mod 16 = 0)
      (G3 : SP <= 2 ^ 47)
      (G4 : HIGHMEM_LO <= SP - 256)
      (G5 : 0 < pv)
      (G6 : pv mod 8 = 0)
      (G7 : id (amem_rng pv 112))
      (G8 : id (pv + 112 <= lo \/ SP <= pv))
      (G9 : AddrAU.img_hi <= pv)
      (G10 : 0 < S)
      (G11 : S mod 8 = 0)
      (G12 : id (amem_rng S 7176))
      (G13 : id (S + 7176 <= lo \/ SP <= S))
      (G14 : AddrAU.img_hi <= S)
      (G15 : id (pv + 112 <= S \/ S + 7176 <= pv))
      (G16 : AddrAU.img_hi <= lo)
      (pbd : aptrA)
      (Abd nbd : Z)
      (INd : In (pbd, Abd, nbd) (LB ++ LBL))
      (D1 : Abd <= dp)
      (D2 : dp + Z.of_nat (length dc) <= Abd + nbd)
      (DB1 : ABase.AIMG_HI <= Abd)
      (DB2 : 0 <= nbd)
      (DB3 : Abd + nbd <= ATOP)
      (IND0 : In (to_ablock (pbd, Abd, nbd)) LB0)
      (pbp : aptrA)
      (Abp nbp : Z)
      (INp : In (pbp, Abp, nbp) (LB ++ LBL))
      (PB1 : Abp <= pv)
      (PB2 : pv + 112 <= Abp + nbp)
      (INP0 : In (to_ablock (pbp, Abp, nbp)) LB0)
      (pS : aptrA)
      (AS0 nS0 : Z)
      (LS : LibRepA.bmapA (d_blocks d) LBL (is_self_blk s') = Some (pS, AS0, nS0))
      (ES : S = AS0 + 32)
      (ESZ : S + 7176 <= AS0 + nS0)
      (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0))
      (INS0 : In (to_ablock (pS, AS0, nS0)) LB0)
      (P2 : 256 <= 2 ^ is_wbits s' <= 32768)
      (SST : id (S + 7176 <= SP - 4320 \/ SP <= S))
      (DST : id (dp + Z.of_nat (length dc) <= SP - 4320 \/ SP <= dp))
      (PST : id (pv + 112 <= SP - 4320 \/ SP <= pv))
      (PSA : id (pv + 112 <= S \/ S + 7176 <= pv))
      (SAMu : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (PAMu : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (DXS : id (Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp))
      (CB0 : id (CkAShadow.ck_buf RNG m dp dc))
      (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)] |}))
      (m1 : mem)
      (junk : list byte)
      (y14 y15 y16 y17 : word)
      (POST1 : isdA_post m m1 lo SP pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (MU1 : munch [(SP - 256, SP)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (RT1 : rt_cellsA m1)
      (ST1 : stk psegs m1 lo (SP - 80))
      (FR1 : isdA_frame SP m1 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (ZC1 : rw_cells psegs m1 (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)])
      (HC1 : rw_cells psegs m1 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZP1 : shz0 psegs m1 pv 112)
      (SZS1 : shz0 psegs m1 S 7176)
      (PVR : 0 <= pv /\ pv + 112 <= 2 ^ 47)
      (SR47 : 0 <= S /\ S + 7176 <= 2 ^ 47)
      (KEEP1 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SP - 256 \/ SP <= x -> m1 (wa x) = m (wa x))
      (CB1 : CkAShadow.ck_buf RNG m1 dp dc)
      (m2 : mem)
      (z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 : word)
      (MU2 : munch [(SP - 256, SP - 80)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (RT2 : rt_cellsA m2)
      (ST2 : stk psegs m2 lo (SP - 80))
      (FR2 : isdA_frame SP m2 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC2 : rw_cells psegs m2 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS2 : shz0 psegs m2 S 7176)
      (MU12 : munch [(SP - 256, SP)] m m2)
      (WM12 : wmono psegs m m2)
      (KEEP2 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SP - 256 \/ SP <= x -> m2 (wa x) = m (wa x))
      (SHK2 : forall a : Z, 0 <= a < 2 ^ 47 -> m2 (wa (shadow_of a)) = m (wa (shadow_of a)))
      (AG2 : forall A n : Z, 0 <= A -> A + n <= 2 ^ 64 -> A + n <= SP - 256 \/ SP <= A -> ZiRepLawsA.agree_on m m2 A (A + n))
      (SZW2 : stk_shz0 psegs m2 (SP - 192) AM_STK)
      (PS2 : rw_cells psegs m2 (pv + 56) [C8 (wz S)])
      (PZ2 : rw_cells psegs m2 (pv + 64) [C8 (wz A_hookStmt.A_FA_ZALLOC)])
      (PO2 : rw_cells psegs m2 (pv + 80) [C8 (wz 0)])
      (SZP2 : shz0 psegs m2 pv 112)
      (SC2 : A_updwinStmt.uw_blk m2 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0)
      (BY2 : bytes_at psegs m2 dp (Stdio.to_bytes dc))
      (HA2 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m2)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d)
      (d' : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (LE1 : ITreeAU2.fp_le RNG RNG1)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (m3 : mem)
      (p : aptrA)
      (ED : d' = sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (p, req_fa (2 ^ is_wbits s') 1)) :: d_blocks d)) (m32 (d_alloc_n d + 1)))
      (A : Z)
      (HA3 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m3)
      (SO3 : psa_so s1' = psa_so s)
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d')
      (MI3 : mem_inv psegs m3)
      (RT3 : rt_cellsA m3)
      (ST3 : stk psegs m3 lo (SP - 80))
      (SSZ3 : stk_shz0 psegs m3 (SP - 192) 4096)
      (FR3 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SP - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SP - 4288) <= a < shadow_of (SP - 192) -> A_uwhookA.eqonU m2 m3 a)
      (wh' wn' : Z)
      (body bs' : list byte)
      (UO : A_updwinStmt.uw_out (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') (Z.of_nat (length dc)) body (Stdio.to_bytes dc) = (wh', wn', bs'))
      (SC3 : A_updwinStmt.uw_blk m3 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32))
      (HD3 : rw_cells psegs m3 A [C8 (wz (2 ^ is_wbits s'))])
      (WC3 : rw_cells psegs m3 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs'])
      (SX1 : 2147450880 <= shadow_of (SP - 4320))
      (SX2 : shadow_of (SP - 4288) = shadow_of (SP - 4320) + 4)
      (SX3 : shadow_of (SP - 192) = shadow_of (SP - 4320) + 516)
      (SX4 : shadow_of (SP - 4320) + 540 <= 17594333495296)
      (SX5 : Z.of_nat (nshz (SP - 4320) 4320) = 540)
      (SX6 : Z.of_nat (nshz (SP - 4288) 4096) = 512)
      (K23 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB0 (SP - 80) a -> ~ A_hookStmt.hook_XA a -> ~ S + 68 <= a < S + 96 -> ~ shadow_of (SP - 4288) <= a < shadow_of (SP - 192) -> m3 (wa a) = m2 (wa a))
      (FR3' : isdA_frame SP m3 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC3 : rw_cells psegs m3 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (INN : In (HB p A (req_fa (2 ^ is_wbits s') 1)) (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0))
      (NK1 : 1 <= req_fa (2 ^ is_wbits s') 1)
      (NM16 : A mod 16 = 0)
      (NIMG : AddrAU.img_hi <= A)
      (NTOP : A + (32 + 2 ^ is_wbits s' * 1) <= ATOP)
      (NBK : ABase.ablk A (A + req_fa (2 ^ is_wbits s') 1))
      (NRNG : rng RNG1 A (req_fa (2 ^ is_wbits s') 1))
      (NAP : forall b : ablock, In b LB0 -> A + req_fa (2 ^ is_wbits s') 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= A)
      (NFS : id (S + 7176 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= S))
      (NFP : id (pv + 112 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= pv))
      (SZS3 : shz0 psegs m3 S 7176)
      (FP1 : isdA_fp RNG1 SP pv S)
      (m4 : mem)
      (a1'' a2'' : word)
      (MU4 : munch [(S + 24, S + 28)] m3 m4)
      (WM4 : wmono psegs m3 m4)
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo SP)
      (HC4 : rw_cells psegs m4 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') 1 (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS4 : shz0 psegs m4 S 7176),
    A_irwStmt.isdw_postA AI ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK, d') s1' RNG1 (MS (mkR ra (wz SP) gp tp t0' t1' t2' s0 s1 (wz 0) a1'' a2'' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR (ret_pc ra) fc None m4 (seg_rom psegs)).
  Proof.
    intros AI__c RESV__c L__c RNG__c d__c s__c LB__c LBL__c FK__c HA__c m__c ra__c sp__c gp__c tp__c t0__c t1__c t2__c s0__c s1__c a3__c a4__c a5__c a6__c a7__c s2__c s3__c s4__c s5__c s6__c s7__c s8__c s9__c s10__c s11__c t3__c t4__c t5__c t6__c FR__c fc__c lo__c pv__c dp__c dc__c z__c ist__c PRE__c AU1__c AU2__c SR__c PVB__c APT__c FPS__c BY__c BR__c DL__c DP0__c DBLK__c SP DAP__c DX__c SLD__c CAR__c P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' LB0 HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4.
    clear CAR SLD DX DAP DBLK DP0 DL BR BY FPS APT PVB SR AU2 AU1 PRE ist z dc dp pv lo fc FR t6 t5 t4 t3 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 a7 a6 a5 a4 a3 s1 s0 t2 t1 t0 tp gp sp ra m HA FK LBL LB s d RNG L RESV AI.
    rename AI__c into AI, RESV__c into RESV, L__c into L, RNG__c into RNG, d__c into d, s__c into s, LB__c into LB, LBL__c into LBL, FK__c into FK, HA__c into HA, m__c into m, ra__c into ra, sp__c into sp, gp__c into gp, tp__c into tp, t0__c into t0, t1__c into t1, t2__c into t2, s0__c into s0, s1__c into s1, a3__c into a3, a4__c into a4, a5__c into a5, a6__c into a6, a7__c into a7, s2__c into s2, s3__c into s3, s4__c into s4, s5__c into s5, s6__c into s6, s7__c into s7, s8__c into s8, s9__c into s9, s10__c into s10, s11__c into s11, t3__c into t3, t4__c into t4, t5__c into t5, t6__c into t6, FR__c into FR, fc__c into fc, lo__c into lo, pv__c into pv, dp__c into dp, dc__c into dc, z__c into z, ist__c into ist, PRE__c into PRE, AU1__c into AU1, AU2__c into AU2, SR__c into SR, PVB__c into PVB, APT__c into APT, FPS__c into FPS, BY__c into BY, BR__c into BR, DL__c into DL, DP0__c into DP0, DBLK__c into DBLK, DAP__c into DAP, DX__c into DX, SLD__c into SLD, CAR__c into CAR.
    subst SP. rewrite Z_to_bv_bv_unsigned.
    unfold A_irwStmt.isdw_postA. cbv beta iota.
    set (SPv := bv_unsigned sp) in *.
    (* what the walk keeps *)
    assert (SC4 : A_updwinStmt.uw_blk m4 S (is_wbits s') (2 ^ is_wbits s') wh' wn' (A + 32)).
    { destruct SC3 as (SC3a & SC3b). split.
      - eapply rw_cells_transport; [exact SC3a| exact MU4| exact WM4| unfold A_updwinStmt.uw_cells; djW].
        split; [clear; lia| exact I].
      - eapply rw_cells_transport; [exact SC3b| exact MU4| exact WM4| djW]. split; [clear; lia| exact I]. }
    assert (WC4 : rw_cells psegs m4 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs']).
    { eapply rw_cells_transport; [exact WC3| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]].
      rewrite Nat.add_0_r, Z2Nat.id by (clear - P2; lia). split; [unhideW NFS; clear - NFS; lia| exact I]. }
    assert (KS : forall x, S <= x < S + 7176 -> ~ (S + 24 <= x < S + 28) -> ~ (S + 68 <= x < S + 96) ->
                 m4 (Mem.wa x) = m (Mem.wa x)).
    { intros x Hx N1 N2.
      assert (Hx64 : 0 <= x < 2^64) by (clear - Hx SR47; lia).
      assert (E4 : m4 (Mem.wa x) = m3 (Mem.wa x)).
      { apply (A_pureA.munch_atP _ m3 m4 x MU4 Hx64). cbn [outside]. split; [clear - N1; lia| exact I]. }
      assert (E3 : m3 (Mem.wa x) = m2 (Mem.wa x)).
      { apply K23; [exact Hx64| | | exact N2| ].
        - right; right; left. exists (to_ablock (pS, AS0, nS0)). split; [exact INS0| cbn; clear - Hx ES ESZ; lia].
        - intros HX. apply A_uwhookA.hook_XA_imgU in HX. clear - HX Hx SI. lia.
        - unhideW SAMu. clear - Hx SAMu SX1 SX2 SX3 SX4. lia. }
      rewrite E4, E3. apply KEEP2; [exact Hx64| unhideW SST; clear - SST Hx; lia]. }
    assert (KP : forall x, pv <= x < pv + 112 -> m4 (Mem.wa x) = m (Mem.wa x)).
    { intros x Hx.
      assert (Hx64 : 0 <= x < 2^64) by (clear - Hx PVR; lia).
      assert (E4 : m4 (Mem.wa x) = m3 (Mem.wa x)).
      { apply (A_pureA.munch_atP _ m3 m4 x MU4 Hx64). cbn [outside]. split; [unhideW PSA; clear - Hx PSA; lia| exact I]. }
      assert (E3 : m3 (Mem.wa x) = m2 (Mem.wa x)).
      { apply K23; [exact Hx64| | | |].
        - right; right; left. exists (to_ablock (pbp, Abp, nbp)). split; [exact INP0| cbn; clear - Hx PB1 PB2; lia].
        - intros HX. apply A_uwhookA.hook_XA_imgU in HX. clear - HX Hx PVI. lia.
        - unhideW PSA. clear - Hx PSA. lia.
        - unhideW PAMu. clear - Hx PAMu SX1 SX2 SX3 SX4. lia. }
      rewrite E4, E3. apply KEEP2; [exact Hx64| unhideW PST; clear - PST Hx; lia]. }
    assert (M4K : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB0 SPv a ->
                  ~ A_hookStmt.hook_XA a -> ~ (S <= a < S + 7176) ->
                  ~ (shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192)) -> m4 (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha HC HX HS HW.
      pose proof (A_i2wKitA.aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPA.
      assert (E4 : m4 (Mem.wa a) = m3 (Mem.wa a)).
      { apply (A_pureA.munch_atP _ m3 m4 a MU4 Ha). cbn [outside]. split; [clear - HS; lia| exact I]. }
      assert (E3 : m3 (Mem.wa a) = m2 (Mem.wa a)).
      { apply K23; [exact Ha| exact (A_i2wKitA.aclient_lowerA AI _ SPv (SPv - 80) a ltac:(clear; lia) HC)| exact HX
                   | clear - HS; lia| exact HW]. }
      rewrite E4, E3. apply KEEP2; [exact Ha| clear - SPA LOA LOS; lia]. }
    assert (SZW4 : shz0 psegs m4 (SPv - 4288) 4096).
    { unfold stk_shz0 in SSZ3. replace (SPv - 192 - 4096) with (SPv - 4288) in SSZ3 by (clear; lia).
      unfold shz0, u8ro in SSZ3 |- *. eapply ZiRepLawsA.bytes_keepK; [exact SSZ3|]. rewrite repeat_length, SX6.
      intros x Hx. apply (A_pureA.munch_atP _ m3 m4 x MU4); [clear - Hx SX1 SX2 SX4; lia|].
      cbn [outside]. split; [unhideW SAMu; clear - Hx SAMu SX1 SX2 SX3 SX4; lia| exact I]. }
    assert (SCL : forall x, shadow_of (SPv - 4320) <= x < shadow_of (SPv - 4320) + 540 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB0 SPv x).
    { intros x Hx. right; right; right.
      exists (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
      split; [left| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.shad_unshad].
      clear - Hx LOS LOA LOH G3. unfold shadow_of, SHB in Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx. Z.div_mod_to_equations. lia. }
    assert (DAN : d_alloc_n d' = d_alloc_n d + 1)
      by (rewrite ED, A_isdA3.d_alloc_n_sdU; apply A_isdA3.m32_smallU; clear - AN0 AN1; lia).
    assert (HA4 : AHEAPa L RNG1 (psa_m s1') (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0) m4).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HA3 MU4 WM4).
      constructor; [| constructor]. right; left. exists (to_ablock (pS, AS0, nS0)).
      split; [right; exact INS0| cbn; clear - ES ESZ; lia]. }
    exact (isd_grant_twinA AI RESV L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv dp dc z ist PRE AU1 AU2 SR PVB APT FPS BY BR DL DP0 DBLK DAP DX SLD CAR P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4 SC4 WC4 KS KP M4K SZW4 SCL DAN HA4).
  Qed.

  Lemma isd_grant_bodyA :
    forall (AI : AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z))
      (L : alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ablock)
      (HA : Z -> option Z)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo pv dp : Z)
      (dc : list Z)
      (z : zstrm)
      (ist : inflate_state)
      (PRE : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo A_irwStmt.ISDW_STACK_A)
      (AU1 : In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L))
      (AU2 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (SR : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist)
      (PVB : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b)
      (APT : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp)
      (FPS : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist)
      (BY : bytes_at psegs m dp (Stdio.to_bytes dc))
      (BR : Forall (fun b : Z => 0 <= b < 256) dc)
      (DL : Z.of_nat (length dc) < 2 ^ 31)
      (DP0 : 0 < dp)
      (DBLK : exists b : ablk3, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b),
    let SP : Z := bv_unsigned sp in
    forall (DAP : id (dp + Z.of_nat (length dc) <= lo \/ SP <= dp))
      (DX : forall a : Z, dp <= a < dp + zlength dc -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a)
      (SLD : A_irwStmt.slice_okIA RNG m dp (1 `max` zlength dc))
      (CAR : id (InflateCarDef.CAR ist))
      (P : id (ZiSetdictU.isd_pass ist dc))
      (WBI : is_window_blk ist = None)
      (AB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (s' : inflate_state)
      (S h AS nS : Z)
      (ipad : list byte)
      (SQR : ZiSeqR.SEQr ist s')
      (SAt : id (ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S 0 h))
      (GEO : id (isdA_geo SP lo pv S))
      (FP : id (isdA_fp RNG SP pv S))
      (IPRE : id (isdA_pre m lo SP pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (WAP : id (0 <> 0 -> 0 + arr_len (is_window s') <= lo \/ SP <= 0))
      (INS : In (AS, AS + nS) (A_irwStmt.strm_ivlsIA (LibRepA.bmapA (d_blocks d) LBL) pv ist))
      (AS1 : AS <= S)
      (AS2 : S + 7176 <= AS + nS)
      (SQ : id (InflateIeq.SEQ ist s'))
      (EM : is_mode s' = is_mode ist)
      (EW : is_wrap s' = is_wrap ist)
      (EWB : is_window_blk s' = is_window_blk ist)
      (ESB : is_self_blk s' = is_self_blk ist)
      (EWBI : is_wbits s' = is_wbits ist)
      (EWS : is_wsize s' = is_wsize ist)
      (EWH : is_whave s' = is_whave ist)
      (EWN : is_wnext s' = is_wnext ist)
      (EHD : is_havedict s' = is_havedict ist)
      (WR : 0 <= is_wrap ist <= 7)
      (WB15 : is_wbits ist <= 15)
      (WBX : id (is_wbits ist = 0 /\ (is_mode ist = HEAD \/ is_mode ist = BAD \/ is_mode ist = SYNC) \/ 8 <= is_wbits ist <= 23))
      (WRB : id (is_wrap ist = 0 -> 8 <= is_wbits ist))
      (ZS : id (ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z))
      (GZ : ZRepA.gzh_addrA HA (is_head s') h)
      (SC : id (ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := 0 |} (iset_head s' h)))
      (LE : id (MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))))
      (WK : id (MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))))
      (CO : id (MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))))
      (WI : id (0 <> 0 -> MemRel.cells Segs6a.s6a_segs m 0 1 1 (arr_len (is_window s')) (arr_get (is_window s'))))
      (RG : id (ZiRepA.isk_rangesA s'))
      (SHs : id (ZiRepA.isk_shA m s' S 0 pv))
      (IV : id (ZiRepA.isk_invA s' S 0 pv))
      (APt : id (ZiRepA.isk_apartA pv S 0 s'))
      (WRb : id (ZiRepA.isk_wrA m s' S 0 pv))
      (BL : id (ZiRepA.isk_blocksA 32 (LibRepA.bmapA (d_blocks d) LBL) s' S 0))
      (S16 : S mod 16 = 0)
      (SI : AddrAU.img_hi <= S)
      (SH47 : S + ZiRepA.IS_SIZE_A <= 2 ^ 47)
      (SAM : amem_rng S ZiRepA.IS_SIZE_A)
      (PVI : AddrAU.img_hi <= pv)
      (PVM : amem_rng pv 112)
      (WSZ : id (is_wsize s' = 0 \/ 0 <> 0 /\ is_wsize s' = arr_len (is_window s')))
      (WIV : id (0 <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ 0 mod 16 = 0 /\ AddrAU.img_hi <= 0 /\ 0 + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng 0 (arr_len (is_window s'))))
      (WEQ : id (0 = 0 <-> is_window_blk s' = None))
      (WHN : id (is_wsize s' <> 0 -> is_wnext s' <= is_wsize s' /\ is_whave s' <= is_wsize s'))
      (WIN : id (is_wsize s' <> 0 -> is_whave s' < is_wsize s' -> is_wnext s' = is_whave s'))
      (WS0 : is_wsize s' = 0)
      (WHI : 0 <= is_whave ist <= is_wsize ist)
      (WNI : 0 <= is_wnext ist <= is_wsize ist)
      (WB8 : 8 <= is_wbits ist)
      (P' : id (ZiSetdictU.isd_pass s' dc))
      (RUN : id (Inflate.inflateSetDictionary_m (hooksD req_fa G0) ist {| zc_input := []; zc_avail_out := 0; zc_strm := z |} dc {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (shl32 1 (is_wbits ist))))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK, {| zg_tick := m32 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} + 1); zg_sched32 := zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_cfg := zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}; zg_log := ZA (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) (req_fa (shl32 1 (is_wbits ist)) 1) :: zg_log {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} |})))
      (CAR' : id (InflateCarDef.CAR (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})))) (iarr_u8_of (G0 (zg_tick {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})) 0 (2 ^ is_wbits s')))) 1))),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) L RNG (psa_m s) LB0 m)
      (RV0 : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI))
      (LREL : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ST : stk psegs m lo SP)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4320 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ0 : stk_shz0 psegs m SP 4320)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FSTK : rng RNG lo (ABase.al_top L - lo))
      (FSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (FIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (TOP47 : ABase.al_top L <= 2 ^ 47)
      (G1 : lo + 256 <= SP)
      (G2 : SP mod 16 = 0)
      (G3 : SP <= 2 ^ 47)
      (G4 : HIGHMEM_LO <= SP - 256)
      (G5 : 0 < pv)
      (G6 : pv mod 8 = 0)
      (G7 : id (amem_rng pv 112))
      (G8 : id (pv + 112 <= lo \/ SP <= pv))
      (G9 : AddrAU.img_hi <= pv)
      (G10 : 0 < S)
      (G11 : S mod 8 = 0)
      (G12 : id (amem_rng S 7176))
      (G13 : id (S + 7176 <= lo \/ SP <= S))
      (G14 : AddrAU.img_hi <= S)
      (G15 : id (pv + 112 <= S \/ S + 7176 <= pv))
      (G16 : AddrAU.img_hi <= lo)
      (pbd : aptrA)
      (Abd nbd : Z)
      (INd : In (pbd, Abd, nbd) (LB ++ LBL))
      (D1 : Abd <= dp)
      (D2 : dp + Z.of_nat (length dc) <= Abd + nbd)
      (DB1 : ABase.AIMG_HI <= Abd)
      (DB2 : 0 <= nbd)
      (DB3 : Abd + nbd <= ATOP)
      (IND0 : In (to_ablock (pbd, Abd, nbd)) LB0)
      (pbp : aptrA)
      (Abp nbp : Z)
      (INp : In (pbp, Abp, nbp) (LB ++ LBL))
      (PB1 : Abp <= pv)
      (PB2 : pv + 112 <= Abp + nbp)
      (INP0 : In (to_ablock (pbp, Abp, nbp)) LB0)
      (pS : aptrA)
      (AS0 nS0 : Z)
      (LS : LibRepA.bmapA (d_blocks d) LBL (is_self_blk s') = Some (pS, AS0, nS0))
      (ES : S = AS0 + 32)
      (ESZ : S + 7176 <= AS0 + nS0)
      (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0))
      (INS0 : In (to_ablock (pS, AS0, nS0)) LB0)
      (P2 : 256 <= 2 ^ is_wbits s' <= 32768)
      (SST : id (S + 7176 <= SP - 4320 \/ SP <= S))
      (DST : id (dp + Z.of_nat (length dc) <= SP - 4320 \/ SP <= dp))
      (PST : id (pv + 112 <= SP - 4320 \/ SP <= pv))
      (PSA : id (pv + 112 <= S \/ S + 7176 <= pv))
      (SAMu : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (PAMu : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (DXS : id (Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp))
      (CB0 : id (CkAShadow.ck_buf RNG m dp dc))
      (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)] |}))
      (m1 : mem)
      (junk : list byte)
      (y14 y15 y16 y17 : word)
      (POST1 : isdA_post m m1 lo SP pv S ZA0 ZF0 (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (MU1 : munch [(SP - 256, SP)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (RT1 : rt_cellsA m1)
      (ST1 : stk psegs m1 lo (SP - 80))
      (FR1 : isdA_frame SP m1 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (ZC1 : rw_cells psegs m1 (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)])
      (HC1 : rw_cells psegs m1 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZP1 : shz0 psegs m1 pv 112)
      (SZS1 : shz0 psegs m1 S 7176)
      (PVR : 0 <= pv /\ pv + 112 <= 2 ^ 47)
      (SR47 : 0 <= S /\ S + 7176 <= 2 ^ 47)
      (KEEP1 : forall x : Z, 0 <= x < 2 ^ 64 -> x < SP - 256 \/ SP <= x -> m1 (wa x) = m (wa x))
      (CB1 : CkAShadow.ck_buf RNG m1 dp dc)
      (m2 : mem)
      (z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 : word)
      (MU2 : munch [(SP - 256, SP - 80)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (RT2 : rt_cellsA m2)
      (ST2 : stk psegs m2 lo (SP - 80))
      (FR2 : isdA_frame SP m2 junk ra s0 s1 s2 s3 s4 s5 s6 s7)
      (HC2 : rw_cells psegs m2 S (isd_cellsA pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s') (is_reqwrap s') ipad))
      (SZS2 : shz0 psegs m2 S 7176),
    implMDA RNG ((replayD (amallocD RESV) afreeD [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)];;; modifyD (fun d0 : DS => sd_alloc_n d0 (m32 (d_alloc_n d + 1)));;; retD (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 (2 ^ is_wbits s')))) 1, zret0 (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := z |}) Z_OK)) d) s (A_irwStmt.isdw_postA AI ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m) (MS (mkR (wz A_ISD_RA_UW) (wz (SP - 80)) gp tp z5 z6 z7 (wz (S + 8)) z9 (wz pv) (wz (dp + Z.of_nat (length dc))) (wz (Z.of_nat (length dc))) z13 z14 z15 z16 z17 z18 (wz SHB) (wz S) (wz ((Z.shiftr (S + 8) 3) + SHB)) z22 z23 s8 s9 s10 s11 z28 z29 z30 z31) FR (wz A_updwinStmt.A_UW) fc None m2 (seg_rom psegs)).
  Proof.
    intros AI__c RESV__c L__c RNG__c d__c s__c LB__c LBL__c FK__c HA__c m__c ra__c sp__c gp__c tp__c t0__c t1__c t2__c s0__c s1__c a3__c a4__c a5__c a6__c a7__c s2__c s3__c s4__c s5__c s6__c s7__c s8__c s9__c s10__c s11__c t3__c t4__c t5__c t6__c FR__c fc__c lo__c pv__c dp__c dc__c z__c ist__c PRE__c AU1__c AU2__c SR__c PVB__c APT__c FPS__c BY__c BR__c DL__c DP0__c DBLK__c SP DAP__c DX__c SLD__c CAR__c P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' LB0 HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2.
    clear CAR SLD DX DAP DBLK DP0 DL BR BY FPS APT PVB SR AU2 AU1 PRE ist z dc dp pv lo fc FR t6 t5 t4 t3 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 a7 a6 a5 a4 a3 s1 s0 t2 t1 t0 tp gp sp ra m HA FK LBL LB s d RNG L RESV AI.
    rename AI__c into AI, RESV__c into RESV, L__c into L, RNG__c into RNG, d__c into d, s__c into s, LB__c into LB, LBL__c into LBL, FK__c into FK, HA__c into HA, m__c into m, ra__c into ra, sp__c into sp, gp__c into gp, tp__c into tp, t0__c into t0, t1__c into t1, t2__c into t2, s0__c into s0, s1__c into s1, a3__c into a3, a4__c into a4, a5__c into a5, a6__c into a6, a7__c into a7, s2__c into s2, s3__c into s3, s4__c into s4, s5__c into s5, s6__c into s6, s7__c into s7, s8__c into s8, s9__c into s9, s10__c into s10, s11__c into s11, t3__c into t3, t4__c into t4, t5__c into t5, t6__c into t6, FR__c into FR, fc__c into fc, lo__c into lo, pv__c into pv, dp__c into dp, dc__c into dc, z__c into z, ist__c into ist, PRE__c into PRE, AU1__c into AU1, AU2__c into AU2, SR__c into SR, PVB__c into PVB, APT__c into APT, FPS__c into FPS, BY__c into BY, BR__c into BR, DL__c into DL, DP0__c into DP0, DBLK__c into DBLK, DAP__c into DAP, DX__c into DX, SLD__c into SLD, CAR__c into CAR.
    assert (MU12 : munch [(SP - 256, SP)] m m2).
    { eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]].
      intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & _). split; [clear - H1; lia| exact I]. }
    assert (WM12 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (KEEP2 : forall x, 0 <= x < 2^64 -> (x < SP - 256 \/ SP <= x) -> m2 (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx Ho; apply (A_pureA.munch_atP _ m m2 x MU12); [exact Hx| cbn [outside]; split; [clear - Ho; lia| exact I]]).
    assert (SHK2 : forall a, 0 <= a < 2^47 -> m2 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))).
    { intros a Ha. pose proof (A_pureA.shadow_belowP a Ha) as SB'. unfold HIGHMEM_LO in SB'.
      apply KEEP2; [clear - SB'; lia| clear - SB' LOH LOS; lia]. }
    assert (AG2 : forall A n, 0 <= A -> A + n <= 2^64 -> (A + n <= SP - 256 \/ SP <= A) ->
              ZiRepLawsA.agree_on m m2 A (A + n))
      by (intros A n H0 H1 H2 x Hx; apply KEEP2; [clear - H0 H1 Hx; lia| clear - H2 Hx; lia]).
    (* the hook's facts at m2 *)
    assert (SZW2 : stk_shz0 psegs m2 (SP - 192) AM_STK).
    { unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      eapply shz0_keep_allR; [clear - LOS LOH; lia| clear; lia| clear - G3; lia| | exact SHK2].
      eapply (ShadowKitA.shz0_sub psegs m (SP - 4320) 4320);
        [clear - LOS LOH; lia| clear; lia| clear; lia| clear; lia| clear - G3; lia| exact SZ0]. }
    assert (PS2 : rw_cells psegs m2 (pv + 56) [C8 (wz S)]).
    { unhideW ZS. pose proof ZS as (ZS56 & _). eapply ZiRepLawsA.rw_cells_keepK; [exact ZS56|]. djW.
      apply AG2; [clear - PVR; lia| clear - PVR; lia| unhideW PST; clear - PST; lia]. }
    assert (PZ2 : rw_cells psegs m2 (pv + 64) [C8 (wz A_hookStmt.A_FA_ZALLOC)]).
    { unhideW ZS. pose proof ZS as (_ & ZS64 & _). eapply ZiRepLawsA.rw_cells_keepK; [exact ZS64|]. djW.
      apply AG2; [clear - PVR; lia| clear - PVR; lia| unhideW PST; clear - PST; lia]. }
    assert (PO2 : rw_cells psegs m2 (pv + 80) [C8 (wz 0)]).
    { unhideW ZS. pose proof ZS as (_ & _ & _ & ZS80 & _). eapply ZiRepLawsA.rw_cells_keepK; [exact ZS80|]. djW.
      apply AG2; [clear - PVR; lia| clear - PVR; lia| unhideW PST; clear - PST; lia]. }
    assert (SZP2 : shz0 psegs m2 pv 112).
    { unhideW SHs. destruct SHs as (SZP0 & _). eapply shz0_keep_allR; [clear - PVR; lia| clear; lia| clear - PVR; lia
                                                                     | exact SZP0| exact SHK2]. }
    assert (SC2 : A_updwinStmt.uw_blk m2 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0).
    { unhideW SC. unhideW WRb. destruct WRb as (WS & _).
      unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS.
      pose proof (uw_cellsA_ofA m S pv 0 _ SC ltac:(clear - SR47; lia) ltac:(clear - SR47; lia) WS) as UC0.
      cbn [is_wbits is_wsize is_whave is_wnext iset_head] in UC0.
      destruct UC0 as (UC0a & UC0b). unhideW SST. split.
      - eapply ZiRepLawsA.rw_cells_keepK; [exact UC0a|]. unfold A_updwinStmt.uw_cells. djW.
        apply AG2; [clear - SR47; lia| clear - SR47; lia| clear - SST; lia].
      - eapply ZiRepLawsA.rw_cells_keepK; [exact UC0b|]. djW.
        apply AG2; [clear - SR47; lia| clear - SR47; lia| clear - SST; lia]. }
    assert (BY2 : bytes_at psegs m2 dp (Stdio.to_bytes dc)).
    { eapply ZiRepLawsA.bytes_keepK; [exact BY|]. unfold Stdio.to_bytes. rewrite length_map.
      apply AG2; [clear - DP0; lia| clear - D2 DB3 AH; lia| unhideW DST; clear - DST; lia]. }
    assert (HA2 : AHEAPa L RNG (psa_m s) LB0 m2).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m2 _ HP MU12 WM12).
      constructor; [left; left; cbn [fst snd]; clear - LOS LOA G3; lia| constructor]. }
    assert (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d).
    { eapply A_i2wKitA.aef_cells_munchA; [exact AEF| exact MU12| exact WM12|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
      split; [clear - HX LOS LOH; lia| exact I]. }
    (* the hook grants *)
    eapply (A_isdA3.implMDA_tail_mapU (amallocD RESV) afreeD RNG
              [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)] (m32 (d_alloc_n d + 1))
              (@Some (Prog.blk * (Z -> Z)) (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)))).
    { apply (proj1 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 (fun hk => zalloc hk (2 ^ is_wbits s') 1) d
                      _ _ RNG s _ _ ZRD)).
      eapply (A_uwhookA.uw_hook_okA AI RESV G0 L RNG d s LB0 m2 FR fc (SP - 80) lo pv S (dp + Z.of_nat (length dc))
                (Z.of_nat (length dc)) (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0 (Stdio.to_bytes dc));
        [ unhideW GEO; exact (isd_uw_geoA SP lo pv S GEO LOS LOH)
        | unhideW GEO; unhideW FP;
          exact (isd_uw_fpA RNG SP lo pv S GEO FP LOS ltac:(eapply rng_sub; [exact FSTK| clear; lia| clear - LOS SPT; lia]))
        | exact ST2| exact MI2| exact RT2| exact PS2| exact PZ2| exact PO2| exact SC2
        | eapply (ShadowKitA.shz0_sub psegs m2 pv 112);
            [clear - PVR; lia| clear; lia| clear; lia| clear; lia| clear - PVR; lia| exact SZP2]
        | eapply (ShadowKitA.shz0_sub psegs m2 S 7176);
            [clear - SR47; lia| clear; lia| clear; lia| clear; lia| clear - SR47; lia| exact SZS2]
        | rewrite EWBI; clear - WB8 WB15; lia
        | left; exact WS0
        | rewrite EWH, EWS; clear - WHI; lia| rewrite EWN, EWS; clear - WNI; lia
        | clear; lia| clear - DL; lia| clear - DP0; lia| clear - D2 DB3 AH; lia| exact TP
        | replace (SP - 80 - 112) with (SP - 192) by (clear; lia); exact SZW2
        | exact HA2| exact RV0| exact HCI| exact LOA
        | unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; clear - LOS; lia
        | clear - SPT; lia| exact AU1| exact AU2| exact AEF2| exact SCH| clear - AN0 AN1; lia| exact CFG
        | unfold A_hookStmt.HOOK_HDR_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX; clear - P2; lia
        | exact FSTK
        | unfold A_uwhookA.in_lbU; exists pS, AS0, nS0; split; [exact INS0| clear - ES ESZ; lia]
        | replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia); exact BY2
        | unfold Stdio.to_bytes; rewrite length_map; reflexivity
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unhideW DST; clear - DST; lia
        | replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia);
          unhideW CB0; destruct CB0 as (_ & _ & _ & RG' & _); exact RG'
        | intros Cp; replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia);
          split; [unfold A_uwhookA.in_lbU; exists pbd, Abd, nbd; split; [exact IND0| clear - D1 D2; lia]
                 | unhideW DXS; clear - DXS Cp; lia] ]. }
    intros d' s1' RNG1 ms1 POST.
    unfold A_uwhookA.uw_hook_postA in POST. cbv beta iota in POST.
    destruct POST as (LE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & nb & NL
                      & ED & HA3 & SO3 & AEF3 & MI3 & RT3 & ST3 & SSZ3 & FR3 & _ & p & A & wh' & wn' & body & bs'
                      & Enb & ENL & UO & EMS & SC3 & HD3 & WC3).
    subst ms1 nb NL. cbn [app] in ED, HA3.
    unfold A_hookStmt.HOOK_HDR_A in SC3, WC3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SSZ3, FR3.
    replace (SP - 80 - 112 - 4096) with (SP - 4288) in FR3 by (clear; lia).
    replace (SP - 80 - 112) with (SP - 192) in FR3, SSZ3 by (clear; lia).
    assert (SHX : 2147450880 <= shadow_of (SP - 4320) /\ shadow_of (SP - 4288) = shadow_of (SP - 4320) + 4
                  /\ shadow_of (SP - 192) = shadow_of (SP - 4320) + 516 /\ shadow_of (SP - 4320) + 540 <= 17594333495296
                  /\ Z.of_nat (nshz (SP - 4320) 4320) = 540 /\ Z.of_nat (nshz (SP - 4288) 4096) = 512).
    { clear - SP16 LOS LOH G3. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHX as (SX1 & SX2 & SX3 & SX4 & SX5 & SX6).
    (* the hook's frame rule, at its caller's sp *)
    assert (K23 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB0 (SP - 80) a ->
                  ~ A_hookStmt.hook_XA a -> ~ (S + 68 <= a < S + 96) ->
                  ~ (shadow_of (SP - 4288) <= a < shadow_of (SP - 192)) -> m3 (Mem.wa a) = m2 (Mem.wa a))
      by (intros a Ha HC HX H1 H2; exact (proj1 (FR3 a Ha HC HX H1 H2))).
    assert (FR3' : isdA_frame SP m3 junk ra s0 s1 s2 s3 s4 s5 s6 s7).
    { unfold isdA_frame in FR2 |- *. eapply ZiRepLawsA.rw_cells_keepK; [exact FR2|]. djW. intros x Hx.
      apply K23; [clear - Hx G3 LOS LOH; lia| left; clear - Hx G3; lia
                 | intros HX; apply A_uwhookA.hook_XA_imgU in HX; clear - HX Hx G16 LOS; lia
                 | unhideW SST; clear - SST Hx; lia| clear - Hx SX3 SX4 LOS LOH; lia]. }
    assert (HC3 : rw_cells psegs m3 S (isd_cellsA pv (is_mode s') (is_last s' mod 2^32) (is_wrap s')
                                         (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s')
                                         (is_reqwrap s') ipad)).
    { eapply ZiRepLawsA.rw_cells_keepK; [exact HC2|]. unfold isd_cellsA. djW. intros x Hx.
      apply K23; [clear - Hx SR47; lia
                 | right; right; left; exists (to_ablock (pS, AS0, nS0)); split; [exact INS0| cbn; clear - Hx ES ESZ; lia]
                 | intros HX; apply A_uwhookA.hook_XA_imgU in HX; clear - HX Hx SI; lia
                 | clear - Hx; lia| unhideW SAMu; clear - Hx SAMu SX1 SX2 SX3 SX4; lia]. }
    (* the new block: in the heap, apart from every block of LB0 *)
    assert (INN : In (HB p A (req_fa (2 ^ is_wbits s') 1)) (HB p A (req_fa (2 ^ is_wbits s') 1) :: LB0))
      by (left; reflexivity).
    pose proof (A_uwhookA.blk_boundsU AI _ _ _ _ _ p A _ HA3 INN) as (NK1 & NM16 & NIMG & NTOP & NBK & NRNG).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, req_fa in NIMG, NTOP.
    assert (NAP : forall b, In b LB0 ->
                  A + req_fa (2 ^ is_wbits s') 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                     + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= A).
    { intros b Hb. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA3) as ND.
      apply NoDup_cons_iff in ND. destruct ND as (NIN & _).
      assert (NE : HB p A (req_fa (2 ^ is_wbits s') 1) <> b) by (intros E; apply NIN; rewrite E; exact Hb).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA3 INN
                  (in_cons _ _ _ Hb) NE) as [X|X];
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in X;
        [left| right]; exact X. }
    assert (NFS : S + 7176 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= S).
    { destruct (NAP _ INS0) as [X|X]; cbn in X; unfold req_fa in X; [right| left]; clear - X ES ESZ; lia. }
    assert (NFP : pv + 112 <= A + 32 \/ A + 32 + 2 ^ is_wbits s' <= pv).
    { destruct (NAP _ INP0) as [X|X]; cbn in X; unfold req_fa in X; [right| left]; clear - X PB1 PB2; lia. }
    hideW NFS. hideW NFP.
    assert (SZS3 : shz0 psegs m3 S 7176).
    { eapply (A_uwhookA.shz0_blkU AI _ _ _ _ _ pS AS0 nS0 S 7176 HA3 (in_cons _ _ _ INS0));
        [clear - ES; lia| clear - ESZ; lia| clear - S16; Z.div_mod_to_equations; lia| clear; reflexivity| clear; lia]. }
    assert (FP1 : isdA_fp RNG1 SP pv S).
    { unhideW FP. destruct FP as (F1 & F2 & F3 & F4 & F5 & F6).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply ITreeAU2.rng_fp_le; eassumption. }
    (* updatewindow returned 0: havedict = 1, Z_OK *)
    eapply (isdA_uw_ok RNG1 FR fc SP lo pv S _ m3 junk (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad
              ra s0 s1 s2 s3 s4 s5 s6 s7);
      [unhideW GEO; exact GEO| exact FP1| |].
    { unhideW IPRE. destruct IPRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MR & WR' & LR & HR & FLR & DMR & CKR).
      unfold isdA_tpre. split; [exact ST3|]. split; [exact MI3|]. split; [exact FR3'|]. split; [exact HC3|].
      split; [exact SZS3|]. split; [clear - MR; lia|]. exact (conj WR' (conj LR (conj HR (conj FLR (conj DMR CKR))))). }
    intros m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4.
    exact (isd_grant_postA AI RESV L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv dp dc z ist PRE AU1 AU2 SR PVB APT FPS BY BR DL DP0 DBLK DAP DX SLD CAR P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2 MU12 WM12 KEEP2 SHK2 AG2 SZW2 PS2 PZ2 PO2 SZP2 SC2 BY2 HA2 AEF2 d' s1' RNG1 LE1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 p ED A HA3 SO3 AEF3 MI3 RT3 ST3 SSZ3 FR3 wh' wn' body bs' UO SC3 HD3 WC3 SX1 SX2 SX3 SX4 SX5 SX6 K23 FR3' HC3 INN NK1 NM16 NIMG NTOP NBK NRNG NAP NFS NFP SZS3 FP1 m4 a1'' a2'' MU4 WM4 MI4 ST4 HC4 SZS4).
  Qed.

  Lemma isd_case_grantA : ZiSetdictU.isd_pass ist dc -> is_window_blk ist = None ->
    aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false -> isd_goalG.
  Proof.
    intros P WBI AB. unfold isd_goalG.
    destruct (isd_openA AI RESV L RNG d s LB LBL FK HA m ra sp tp fc lo pv z ist PRE SR APT FPS CAR)
      as (s' & S & W & h & AS & nS & ipad & SQR & SAt & GEO & FP & IPRE & WAP & INS & AS1 & AS2).
    pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
    pose proof (seq_coreA _ _ SQ) as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
    pose proof (car_factsA _ CAR) as (WR & WB15 & WBX & WRB).
    pose proof SAt as (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WRb & APt & IV & SHs).
    pose proof IV as (S16 & SI & SH47 & SAM & PVI & PVM & WEQ & WIV & WSZ & WHN & WIN).
    assert (W0 : W = 0) by (apply (proj2 WEQ); rewrite EWB; exact WBI).
    subst W.
    assert (WS0 : is_wsize s' = 0) by (destruct WSZ as [X|(X & _)]; [exact X| exfalso; exact (X eq_refl)]).
    pose proof SQ as SQ0.
    destruct SQ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WDW0 & _).
    destruct WDW0 as (_ & _ & WHI & WNI & _).
    assert (WB8 : 8 <= is_wbits ist).
    { clear - P WRB WBX. destruct P as (_ & WDI & _). destruct WDI as [W0'|MD'].
      - exact (WRB W0').
      - destruct WBX as [(_ & HM)|X]; [| lia]. exfalso. rewrite MD' in HM. unfold DICT, HEAD, BAD, SYNC in HM. lia. }
    (* the model: the run is granted the window's zalloc *)
    assert (P' : ZiSetdictU.isd_pass s' dc).
    { clear - P EM EW SQ. destruct P as (C & WDI & CKI). split; [unfold Inflate.inflateStateCheck in *; rewrite EM; exact C|].
      split; [rewrite EW, EM; exact WDI|].
      intros MD'. rewrite EM in MD'. rewrite (InflateIeq.SEQ_dict_check _ _ SQ MD'). exact (CKI MD'). }
    pose proof (ZiSetdictU.isd_run_grant req_fa G0 ist (mkZCall [] 0 z) dc (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  P WBI AB) as RUN.
    pose proof (InflateCarrier.car_setdict _ (hooksD req_fa G0) ist (mkZCall [] 0 z) dc _ _ _ _ BR
                  ltac:(clear - DL; unfold zlength in *; lia) RUN CAR) as CAR'.
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 _ d _ _ RNG s _ _ RUN)).
    cbn [zg_log zg_tick rev app].
    rewrite <- EWBI, (InflateIeqApi.shl32_wbits23 (is_wbits s')) in CAR' |- * by (clear - WB8 WB15 EWBI; lia).
    (* the facts of the prologue *)
    pose proof PRE as (HP & RV0 & HCI & LREL & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT
                       & SP16 & SZ0 & TP & RA2 & FRM & FSTK & FSTKS & FIMG & FIMGS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK
      in LOS, SZ0.
    replace (80 + 112 + (32 + 4096)) with 4320 in LOS, SZ0 by (clear; lia).
    unfold HIGHMEM_LO in LOH. unfold ATOP_MAX in AH.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
    set (LB0 := map to_ablock (LB ++ LBL) ++ FK) in *.
    (* the dictionary's block, the z_stream's, the state's *)
    pose proof DBLK as (bd & INd & D1 & D2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock bd) HP
                  ltac:(unfold LB0; apply in_or_app; left; apply in_map; exact INd)) as (DB1 & DB2 & DB3).
    assert (IND0 : In (to_ablock bd) LB0) by (unfold LB0; apply in_or_app; left; apply in_map; exact INd).
    destruct bd as [[pbd Abd] nbd]. unfold ab3_addr, ab3_size in D1, D2. cbn in DB1, DB2, DB3. cbn [fst snd] in D1, D2.
    pose proof PVB as (bp & INp & PB1 & PB2).
    assert (INP0 : In (to_ablock bp) LB0) by (unfold LB0; apply in_or_app; left; apply in_map; exact INp).
    destruct bp as [[pbp Abp] nbp]. unfold ab3_addr, ab3_size in PB1, PB2. cbn [fst snd] in PB1, PB2.
    unfold zlength in DL, D2, DAP.
    pose proof BL as BL0. destruct BL0 as (GS & _). destruct GS as ([[pS AS0] nS0] & LS & ES & ESZ).
    cbn [fst snd ZRepA.hka_hdr] in ES, ESZ.
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ESZ.
    assert (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0)) by (rewrite <- ESB; exact LS).
    assert (INS0 : In (to_ablock (pS, AS0, nS0)) LB0)
      by (unfold LB0; apply in_or_app; left; apply in_map; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ LS)).
    (* the arithmetic, each fact from its own premises *)
    assert (P2 : 256 <= 2 ^ is_wbits s' <= 32768).
    { clear - WB8 WB15 EWBI. rewrite EWBI. split; [change 256 with (2 ^ 8)| change 32768 with (2 ^ 15)];
        apply Z.pow_le_mono_r; lia. }
    assert (SST : S + 7176 <= bv_unsigned sp - 4320 \/ bv_unsigned sp <= S) by (clear - G13 LOS; lia).
    assert (DST : dp + Z.of_nat (length dc) <= bv_unsigned sp - 4320 \/ bv_unsigned sp <= dp) by (clear - DAP LOS; lia).
    assert (PST : pv + 112 <= bv_unsigned sp - 4320 \/ bv_unsigned sp <= pv) by (clear - G8 LOS; lia).
    assert (PSA : pv + 112 <= S \/ S + 7176 <= pv) by (clear - G15; lia).
    assert (SAMu : (0 <= S /\ S + 7176 <= 2147450880) \/ (17594333495296 <= S /\ S + 7176 <= 2^47))
      by (clear - G12; unfold amem_rng, HIGHMEM_LO, SHB in G12; lia).
    assert (PAMu : (0 <= pv /\ pv + 112 <= 2147450880) \/ (17594333495296 <= pv /\ pv + 112 <= 2^47))
      by (clear - G7; unfold amem_rng, HIGHMEM_LO, SHB in G7; lia).
    assert (DXS : Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp).
    { destruct (Z.eq_dec (Z.of_nat (length dc)) 0) as [Z0|ZP]; [left; exact Z0| right].
      apply (A_isdKit2A.apart_of_pointwiseI dp (Z.of_nat (length dc)) S 7176); [clear - ZP; lia| clear; lia|].
      intros x Hx Hs. apply (proj2 (DX x ltac:(clear - Hx; unfold zlength; lia))).
      exists (is_self_blk ist), (pS, AS0, nS0). split; [left; reflexivity|]. split; [exact LS'|].
      unfold ab3_addr, ab3_size. cbn [fst snd]. clear - Hs ES ESZ. lia. }
    (* the dictionary's facts at m *)
    assert (CB0 : CkAShadow.ck_buf RNG m dp dc).
    { apply A_isdA1.ck_buf_ofI; [exact BY| exact BR| clear - DP0; lia| clear - D2 DB3 AH; lia| | |].
      - intros Hn. destruct (SLD dp (Z.of_nat (length dc)) ltac:(clear; lia) ltac:(clear; unfold zlength; lia)
                               ltac:(clear - Hn; lia)) as (SZ & _). exact SZ.
      - destruct (Z.lt_ge_cases 0 (Z.of_nat (length dc))) as [Lp|L0].
        + destruct (SLD dp (Z.of_nat (length dc)) ltac:(clear; lia) ltac:(clear; unfold zlength; lia) Lp)
            as (_ & _ & RG' & _). exact RG'.
        + replace (Z.of_nat (length dc)) with 0 by (clear - L0; lia).
          destruct (SLD dp 1 ltac:(clear; lia) ltac:(clear; unfold zlength; lia) ltac:(clear; lia)) as (_ & _ & RG' & _).
          eapply rng_sub; [exact RG'| clear; lia| clear; lia].
      - intros Hn. destruct (SLD dp (Z.of_nat (length dc)) ltac:(clear; lia) ltac:(clear; unfold zlength; lia)
                               ltac:(clear - Hn; lia)) as (_ & _ & _ & WS'). exact WS'. }
    (* the zalloc's run: granted *)
    assert (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  = Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)),
                               mkG (m32 (d_alloc_n d + 1)) (d_sched32 d) (d_cfg d)
                                   [ZA (Z.to_N (d_alloc_n d)) (req_fa (2 ^ is_wbits s') 1)])).
    { clear - AB. unfold hooksD. cbn [zalloc zg_tick zg_sched32 zg_cfg zg_log]. rewrite AB. reflexivity. }
    hideW G7. hideW G8. hideW G12. hideW G13. hideW G15. hideW DAP. hideW DXS. hideW WBX. hideW APt.
    hideW WSZ. hideW IV. hideW WHN. hideW WIN. hideW WIV. hideW WEQ. hideW P. hideW P'. hideW SQ. hideW SAt.
    hideW ZS. hideW SC. hideW LE. hideW WK. hideW CO. hideW WI. hideW RG. hideW WRb. hideW SHs. hideW SST.
    hideW DST. hideW PST. hideW PSA. hideW SAMu. hideW PAMu. hideW WAP. hideW GEO.
    hideW FP. hideW IPRE. hideW CAR. hideW CAR'. hideW WRB. hideW CB0. hideW RUN. hideW BL.
    (* the machine, to the checks' end *)
    apply A_zallocA.implMDA_prefix.
    rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
    unfold A_irwStmt.A_INFLATESETDICTIONARY. change AddrAU.f_inflateSetDictionary with A_ISD.
    eapply (isdA_checks RNG FR fc SP lo pv S _ m dp (zlength dc) ZA0 ZF0 (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad);
      [unhideW GEO; exact GEO| unhideW FP; exact FP| unhideW IPRE; exact IPRE| clear - DP0 D2 DB3 AH; lia|].
    intros m1 junk y14 y15 y16 y17 POST1.
    pose proof POST1 as (MU1 & WM1 & MI1 & RT1 & ST1 & FR1 & ZC1 & HC1 & SZP1 & SZS1).
    assert (PVR : 0 <= pv /\ pv + 112 <= 2^47) by (unhideW PAMu; clear - PAMu; lia).
    assert (SR47 : 0 <= S /\ S + 7176 <= 2^47) by (unhideW SAMu; clear - SAMu; lia).
    assert (KEEP1 : forall x, 0 <= x < 2^64 -> (x < SP - 256 \/ SP <= x) -> m1 (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx Ho; apply (A_pureA.munch_atP _ m m1 x MU1); [exact Hx| cbn [outside]; split; [clear - Ho; lia| exact I]]).
    assert (CB1 : CkAShadow.ck_buf RNG m1 dp dc).
    { unhideW CB0. unhideW DST. eapply (ck_buf_atI RNG m m1 dp dc _ lo CB0 MU1);
        [ cbn [CkAShadow.wabove]; split; [clear - LOS; lia| exact I]
        | cbn [disjoint_from]; split; [clear - DST; lia| exact I]
        | clear - D2 DB3 AH; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; clear - LOH; lia]. }
    (* the body: to updatewindow's entry *)
    eapply (isd_to_uwA RNG FR fc SP lo pv S _ m1 junk dp dc (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad);
      [ unhideW GEO; exact GEO| unhideW FP; exact FP
      | unhideW IPRE; eapply A_isdA1.isd_bpre_ofA; [exact POST1| exact IPRE| rewrite EW; clear - WR; lia]
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; clear - LOH; lia
      | eapply rng_sub; [exact FSTK| clear; lia| clear - LOS SPT; lia]
      | clear - DP0; lia| clear - DL; lia| clear - D2 DB3 AH; lia| unhideW DAP; exact DAP| exact CB1
      | unhideW P'; destruct P' as (_ & WDI & _); exact WDI
      | intros MD'; rewrite (A_isdA1.isd_adlerA dc BR); unhideW P'; destruct P' as (_ & _ & CKI); exact (CKI MD')
      | ].
    intros m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2.
    apply evtF_done. cbv beta.
    exact (isd_grant_bodyA AI RESV L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv dp dc z ist PRE AU1 AU2 SR PVB APT FPS BY BR DL DP0 DBLK DAP DX SLD CAR P WBI AB s' S h AS nS ipad SQR SAt GEO FP IPRE WAP INS AS1 AS2 SQ EM EW EWB ESB EWBI EWS EWH EWN EHD WR WB15 WBX WRB ZS GZ SC LE WK CO WI RG SHs IV APt WRb BL S16 SI SH47 SAM PVI PVM WSZ WIV WEQ WHN WIN WS0 WHI WNI WB8 P' RUN CAR' HP RV0 HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM FSTK FSTKS FIMG FIMGS AL AH TOP47 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 pbd Abd nbd INd D1 D2 DB1 DB2 DB3 IND0 pbp Abp nbp INp PB1 PB2 INP0 pS AS0 nS0 LS ES ESZ LS' INS0 P2 SST DST PST PSA SAMu PAMu DXS CB0 ZRD m1 junk y14 y15 y16 y17 POST1 MU1 WM1 MI1 RT1 ST1 FR1 ZC1 HC1 SZP1 SZS1 PVR SR47 KEEP1 CB1 m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2).
  Qed.
End IsdG.

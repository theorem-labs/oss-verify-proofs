(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (             ,                      ): the Both package's AU21e.LibA.Shadow / AU21e.Spec.AsanEmbed are      's LibA.Shadow / Spec.AsanEmbed (definitions identical); AU21e.LibA.StepF stays (placed there); paths only.
   SPEED (             ,                      ,     proof only,          's edit of the green ASan twin carried word for word):            's fupdW_goF and its call (twin l.49-59 / l.560; my round b9: 2.48 s user). *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* BOTH-image text                       (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdA3.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 4 such place(s) here.
   HELD AND BUILT by b6 (                ), seat of             , since             's marker of                   
   mmap-port's draft          byte for byte but for this note; first compile green in my twin over mmap-port's laid
   lower six. Every head is the template's; the four numbers are inside the proof. *)
(*         (ASan arm 16's contract A_irwStmt.inflateSetDictionary_stmtA r2, r0           ;          ): case D, the
   window UNSET and its zalloc REFUSED (U's isd_case_den): the checks pass, updatewindow calls the zalloc hook, the
   hook refuses, updatewindow returns 1, inflateSetDictionary sets mode = MEM and returns Z_MEM_ERROR.
   - the model: ZiSetdictU.isd_run_den (one ZD in the log); implMDA_tail_mapU moves the hook's post (the run of
     [zalloc hk (2^wbits) 1] under zliftD) to the call's value;
   - the machine: A_isdF's checks, the body to updatewindow's entry (A_isdRunA.isd_to_uwA),       's
     A_uwhookA.uw_hook_okA (every contract laid), then A_isdF.isdA_uw_fail;
   - the post: the heap by AI_frame, the bytes by the hook's frame rule over the client addresses (the memcpy window's
     shadow is zero before and after), the representation by A_isdKit3A.srep_infA_at_newU at the twin
     iset_mode s' MEM (ZSeqSD.SEQ_mode_MEM), CAR by InflateCarrier.car_setdict. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateIeq InflateCarDef
  InflateCarrier ModelRel.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAShadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdKit2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdRunA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdKit3A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZSeqSD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               (proof only):            's fupdW_goF (its A_isyncA speed edition         ):      's
   A_isyncKitA.fupdW_goA with each field's disjointness lia run after `clear - B` (B: the base's bounds);
   carried from the ASan twin by               *)
Local Ltac fupdW_goF B Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]; clear - B;
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Ltac hideW H := let T := type of H in change (id T) in H.
Local Ltac unhideW H := unfold id in H.
Local Ltac djW := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].

Lemma m32_smallU : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.m32 x = x.
Proof.
  intros x H. unfold DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_small; lia.
Qed.

Lemma d_alloc_n_sdU : forall (d : DS) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d x) = x.
Proof. intros [] x; reflexivity. Qed.

(** a replay-then-value run with the post of its value [a] moved to another value [b]: the hook's contract is stated
    for the zalloc's own run; the call's model ends with the same replay and counter, then the call's value *)
Lemma implMDA_tail_mapU : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} {A B} (dmalloc : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA (option aptrA))
    (dfree : aptrA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA unit) RNG l t (a : A) (b : B) (d : DS) s
    (Q1 : A * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop)
    (Q : B * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD dmalloc dfree (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) l)
                 (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 t)) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.retD a)) d) s Q1 ms ->
  (forall d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG' (Q (b, d') s' RNG') ms') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD dmalloc dfree (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) l)
                 (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 t)) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.retD b)) d) s Q ms.
Proof.
  intros rc A B dmalloc dfree RNG l t a b d s Q1 Q ms H K.
  apply ZLiftSplitA.implMDA_bindD_invA in H.
  eapply ZLiftSplitA.implMDA_bindD_fwdA; [exact H|].
  intros u d1 s1 RNG1 ms1 H1. cbv beta in H1. cbn [fst snd] in H1.
  apply ZLiftSplitA.implMDA_bindD_invA in H1.
  eapply ZLiftSplitA.implMDA_bindD_fwdA; [exact H1|].
  intros u2 d2 s2 RNG2 ms2 H2. cbv beta in H2. cbn [fst snd] in H2.
  apply A_zallocA.implMDA_retD.
  change (evtF psegs RNG2 (Q1 (a, d2) s2 RNG2) ms2) in H2.
  eapply evtF_cut; [exact H2|]. intros ms3 H3. exact (K d2 s2 RNG2 ms3 H3).
Qed.

Section IsdU.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  Variables (L : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock)
            (HA : Z -> option Z) (m : mem)
            (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (FR : bvmap 5 word) (fc : bv 32) (lo pv dp : Z) (dc : list Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state).
  Hypothesis PRE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A.
  Hypothesis AU1 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis AU2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z ist.
  Hypothesis PVB : exists b, In b (LB ++ LBL) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= pv /\ pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b.
  Hypothesis APT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist lo sp.
  Hypothesis FPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist.
  Hypothesis BY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes dc).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) dc.
  Hypothesis DL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc < 2^31.
  Hypothesis DP0 : 0 < dp.
  Hypothesis DBLK : exists b, In b (LB ++ LBL) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= dp /\ dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b.
  Hypothesis DAP : dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc <= lo \/ bv_unsigned sp <= dp.
  Hypothesis DX : forall a, dp <= a < dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc ->
    ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) a.
  Hypothesis SLD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA RNG m dp (Z.max 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc)).
  Hypothesis CAR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist.

  Definition isd_goalU : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.inflateSetDictionary_m hk ist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 z) dc) d) s
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.isdw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz dp) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc)) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.A_INFLATESETDICTIONARY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  Lemma isd_case_denA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_pass ist dc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk ist = None ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = true -> isd_goalU.
  Proof.
    intros P WBI AB. unfold isd_goalU.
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
    (* the model: the run refuses the window's zalloc *)
    assert (P' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_pass s' dc).
    { clear - P EM EW SQ. destruct P as (C & WDI & CKI). split; [unfold Inflate.inflateStateCheck in *; rewrite EM; exact C|].
      split; [rewrite EW, EM; exact WDI|].
      intros MD'. rewrite EM in MD'. rewrite (InflateIeq.SEQ_dict_check _ _ SQ MD'). exact (CKI MD'). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_run_den req_fa G0 ist (mkZCall [] 0 z) dc (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  P WBI AB) as RUN.
    pose proof (InflateCarrier.car_setdict _ (hooksD req_fa G0) ist (mkZCall [] 0 z) dc _ _ _ _ BR
                  ltac:(clear - DL; unfold zlength in *; lia) RUN CAR) as CAR'.
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 _ d _ _ RNG s _ _ RUN)).
    cbn [zg_log zg_tick rev app].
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
    (* the zalloc's run: refused *)
    assert (ZRD : zalloc (hooksD req_fa G0) (2 ^ is_wbits s') 1 (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  = Prog.MRet (None, mkG (m32 (d_alloc_n d + 1)) (d_sched32 d) (d_cfg d) [ZD (d_alloc_n d)])).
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
    (* the hook refuses *)
    eapply (implMDA_tail_mapU (amallocD RESV) afreeD RNG [ZD (d_alloc_n d)] (m32 (d_alloc_n d + 1))
              (@None (Prog.blk * (Z -> Z)))).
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
                      & ED & HA3 & SO3 & AEF3 & MI3 & RT3 & ST3 & SSZ3 & FR3 & Enb & ENL & EMS & SC3).
    subst ms1 nb NL. cbn [app] in ED, HA3.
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
    assert (SZS3 : shz0 psegs m3 S 7176).
    { eapply (A_uwhookA.shz0_blkU AI _ _ _ _ _ pS AS0 nS0 S 7176 HA3 INS0);
        [clear - ES; lia| clear - ESZ; lia| clear - S16; Z.div_mod_to_equations; lia| clear; reflexivity| clear; lia]. }
    assert (FP1 : isdA_fp RNG1 SP pv S).
    { unhideW FP. destruct FP as (F1 & F2 & F3 & F4 & F5 & F6).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply ITreeAU2.rng_fp_le; eassumption. }
    (* updatewindow returned 1: mode = MEM, Z_MEM_ERROR *)
    eapply (isdA_uw_fail RNG1 FR fc SP lo pv S _ m3 junk (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad
              ra s0 s1 s2 s3 s4 s5 s6 s7);
      [unhideW GEO; exact GEO| exact FP1| |].
    { unhideW IPRE. destruct IPRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MR & WR' & LR & HR & FLR & DMR & CKR).
      unfold isdA_tpre. split; [exact ST3|]. split; [exact MI3|]. split; [exact FR3'|]. split; [exact HC3|].
      split; [exact SZS3|]. split; [clear - MR; lia|]. exact (conj WR' (conj LR (conj HR (conj FLR (conj DMR CKR))))). }
    intros m4 MU4 WM4 MI4 ST4 HC4 SZS4.
    subst SP. rewrite Z_to_bv_bv_unsigned.
    unfold A_irwStmt.isdw_postA. cbv beta iota.
    set (SPv := bv_unsigned sp) in *.
    (* what the walk keeps *)
    assert (SC4 : A_updwinStmt.uw_blk m4 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') 0).
    { destruct SC3 as (SC3a & SC3b). split.
      - eapply rw_cells_transport; [exact SC3a| exact MU4| exact WM4| unfold A_updwinStmt.uw_cells; djW].
        split; [clear; lia| exact I].
      - eapply rw_cells_transport; [exact SC3b| exact MU4| exact WM4| djW]. split; [clear; lia| exact I]. }
    assert (KS : forall x, S <= x < S + 7176 -> ~ (S + 8 <= x < S + 12) -> ~ (S + 68 <= x < S + 96) ->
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
      by (rewrite ED, d_alloc_n_sdU; apply m32_smallU; clear - AN0 AN1; lia).
    assert (HA4 : AHEAPa L RNG1 (psa_m s1') LB0 m4).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HA3 MU4 WM4).
      constructor; [| constructor]. right; left. exists (to_ablock (pS, AS0, nS0)).
      split; [exact INS0| cbn; clear - ES ESZ; lia]. }
    split; [exact LE1|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m4, [], [].
    split; [reflexivity|]. split; [exact FRM|].
    split; [rewrite ED, d_alloc_n_sdU; reflexivity|].
    split; [rewrite DAN; clear; lia|].
    split; [intros b []|]. split; [constructor|]. split; [exact I|].
    split; [cbn [app]; exact HA4|].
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
    split; [cbv [zr_rc zret0 Z_MEM_ERROR]; clear; lia|].
    split; [cbn [map app]; apply Permutation_refl|].
    split.
    { cbn [zr_strm zret0 zc_strm app]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
      exists (iset_mode s' MEM).
      split; [split; [unhideW SQ; exact (ZSeqSD.SEQ_mode_MEM _ _ SQ)|]|].
      { unhideW RUN. pose proof (ZiKeepRq.isetdict_rqp _ _ _ _ _ _ _ _ _ RUN) as RQM.
        transitivity (ZiSeqR.rqp ist); [exact (ZiSeqR.seqr_rqp _ _ SQR)| symmetry; exact RQM]. }
      exists S, 0, h.
      unhideW SAt. unhideW RG.
      pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
      destruct RG0 as (MR0 & _ & _ & _ & _ & _ & _ & _ & WBR & WSR & WHR & WNR & _).
      eapply (A_isdKit3A.srep_infA_at_newU m m4 _ _ HA pv z s' (iset_mode s' MEM) S 0 0 h SAt).
      - intros x Hx. apply KP. exact Hx.
      - intros x Hx. apply KS; clear - Hx; lia.
      - unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA4 INS0)
          as (_ & _ & _ & _ & _ & WRS4 & _).
        eapply A_isyncKitA.wr_at_subI; [exact WRS4| cbn; clear - ES ESZ; lia| cbn; clear - ES ESZ; lia| clear; lia].
      - pose proof (A_isdKit3A.isd_cells_mdA m4 S pv _ _ _ _ _ _ _ _ _ HC4 ltac:(unfold ISD_MEM; clear; lia)) as C8m.
        destruct (uw_cells_getA m4 S _ _ _ _ _ SC4 ltac:(clear - WBR; lia) ltac:(clear - WSR; lia)
                    ltac:(clear - WHR; lia) ltac:(clear - WNR; lia) ltac:(clear; lia))
          as (C56 & C60 & C64 & C68 & C72).
        unhideW SC.
        eapply (A_isyncKitA.isl_fupdWA m m4 [(S + 8, S + 12); (S + 68, S + 96)] S _ (iset_head s' h) _ SC);
          [clear - SR47; lia| clear - SR47; lia| intros x Hx HO; cbn [outside] in HO; apply KS; clear - Hx HO; lia|].
        unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
        fupdW_goF SR47 ltac:(first [exact C8m| exact C56| exact C60| exact C64| exact C68| exact C72]).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros N. exfalso. exact (N eq_refl).
      - intros N. exfalso. exact (N eq_refl).
      - unfold ZiRepA.isk_rangesA in RG |- *.
        cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
             is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
             is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window iset_mode].
        destruct RG as (_ & RG'). split; [unfold HEAD, SYNC, MEM; clear; lia| exact RG'].
      - unhideW BL. unfold ZiRepA.isk_blocksA in BL |- *. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk is_window iset_mode]. exact BL.
      - unhideW APt. unfold ZiRepA.isk_apartA in APt |- *. cbn [is_window iset_mode]. exact APt.
      - unhideW IV. unfold ZiRepA.isk_invA in IV |- *.
        cbn [is_window_blk is_wbits is_wsize is_whave is_wnext is_window iset_mode]. exact IV.
      - unfold ZiRepA.isk_shA. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
        split; [| split; [exact SZS4| intros N; exfalso; exact (N eq_refl)]].
        eapply (A_uwhookA.shz0_blkU AI _ _ _ _ _ pbp Abp nbp pv 112 HA4 INP0);
          [clear - PB1; lia| clear - PB2; lia| exact G6| clear; reflexivity| clear; lia]. }
    split; [intros _; unhideW CAR'; exact CAR'|].
    reflexivity.
  Qed.
End IsdU.

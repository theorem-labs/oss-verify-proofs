(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzqStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzqLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ArmSlotCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof ItemSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
Module SC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmSlotCallSA.

Tactic Notation "dbgE" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section Arm49Gzerr.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Variable kP : Z.

  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.

  #[local] Abbreviation E45c := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemSlotA.E45c librep hp AI).

  Hypothesis LR_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with ?A -> _ => exact A end).
  Hypothesis LR_VM :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> ?A -> _ => exact A end).
  Hypothesis GS_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_FILE :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_BUF :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> _ -> ?A -> _ => exact A end).

  Hypothesis LR_GZ49 : forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) (g : gzst),
    librep m d ps LA LBL -> (i < 16)%N ->
    List.NoDup (map fst (d_blocks d)) ->
    List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStateA.gz_handle_invA gz_defrep gz_infrep gz_rhinv gz_whinv m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) (nthN i ps 0) g
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_in_heapA
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) g LBL.

  Local Ltac slot49 :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.slot_okA, SA_DS_LOC, SA_DS_FKN; cbn; lia.

  Lemma gzerr_pre49 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (slot : N) (g : gzst) (pv : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + 1024) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dinv d ->
    0 < pv -> (slot < 16)%N ->
    h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    nthN slot (pws c) 0 = pv ->
    (exists msg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_cells psegsAS m pv
                   (GzStateS.gz_mode g) (GzStateS.gz_err g) msg)
    /\ shbase_ok psegsAS m /\ gz_blkA m pv /\ gz_fpA RNG pv
    /\ pv + 248 <= ATOP
    /\ (forall lo hi, LK.slot_winA FB lo hi -> hi <= pv \/ pv + 248 <= lo)
    /\ stk psegsAS m (ac_lo F) (ac_sp F)
    /\ (GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
  Proof.
    intros F FB RNG d s m c slot g pv BK MC DI PV SL HPG PW.

    pose proof MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                      & SPC & MI & STK & AUX & RT & REST).
    assert (ND1 : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
    assert (ND2 : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL)).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL
               (ac_fk (arm_ctxA F FB))
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP)). }
    destruct (LR_GZ49 m d (pws c) LA LBL slot g LR SL ND1 ND2 HPG) as (HI & IH).
    rewrite PW in HI.
    pose proof HI as (HR & _).
    assert (SUB : forall k, In k LBL ->
              In (to_ablock k) (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB))).
    { intros k Hk. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. right. exact Hk. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzSlotLeafSA.gz_slot_leafA gz_defrep gz_infrep AI _ _ _ _ m _ g LBL pv
                HP SUB RT HR IH PV) as (_ & _ & GE & SHBK & GB & GF).
    assert (SELF : exists k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL (GzStateS.gz_self g) = Some k
                             /\ ab3_addr k = pv /\ 248 <= ab3_size k).
    { destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hs & _). exact Hs. }
    assert (MD : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
    { first [ (destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                               & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & _); exact Hm)
            | dbgE "GP_MODE"; fail 1 ]. }
    destruct SELF as (k & Hk & HA & Hn).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStateA.gz_in_heapA_blk _ g LBL (GzStateS.gz_self g) k IH
                  (or_introl eq_refl) Hk) as KIN.
    assert (IN : In k (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; right; exact KIN).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP IN) as (BB & N1 & TOP).
    split; [exact GE|]. split; [exact SHBK|]. split; [exact GB|]. split; [exact GF|].
    split; [lia|].
    split; [| split; [exact STK| exact MD]].
    intros lo hi WIN.
    assert (P : hi <= ab3_addr k \/ ab3_addr k + ab3_size k <= lo)
      by (eapply LK.slot_blk_apartA; [exact HP| exact IN| exact BK| exact WIN]).
    lia.
  Qed.

  Hypothesis FALIGN : forall F FB RNG d s m c, MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> FB mod 64=0.
  Theorem errnum :
    ltac:(first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.GZERR45_stmt RESV librep hp AI E45c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.GZERR45_stmt rc RESV librep hp AI E45c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.GZERR45_stmt RESV librep hp AI E45c kP) ]).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.GZERR45_stmt.
    intros Q F FB RNG d0 d s m sv zw bs slot hn g' pv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 FR fc CTX EE0 RM FRM K.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    destruct EE0 as (CELL & SL & PV & c & EE & HPG & PW).
    destruct RM as (AR & GZ & MF & DI & CAP).
    pose proof BK as BK1.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in BK1.
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    assert (F64:FB mod 64=0) by (eapply FALIGN;exact MC).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c 176 4 22 1 ltac:(slot49) FP MC) as (R1 & R2).
    destruct (LK.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    pose proof (LK.slot_bandsA FB BK1) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INBUF & ATP & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (I0 : 0 <= AddrAS.img_hi) by (vm_compute; discriminate).
    destruct (gzerr_pre49 F FB RNG d s m c slot g' pv BK1 MC DI (proj1 PV) SL HPG PW)
      as ((msg & GC) & SHBK & GB & GF & PTOP & PAP & STK & MD).
    pose proof GC as (_ & _ & _ & ES & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_s32 in ES.
    assert (MODEOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
    { first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gz_mode_ok;
               destruct MD as [-> | ->]; [reflexivity| apply orb_true_r])
            | (destruct MD as [E | E]; rewrite E; vm_compute; reflexivity)
            | dbgE "GE_MODEOK"; fail 1 ]. }
    assert (S1B : ac_lo F + 4096 + 16 <= ac_s1 F /\ ac_s1 F + 224 = ac_sp F /\ 0 <= ac_s1 F /\ ac_s1 F < 2 ^ 64).
    { first [ (unfold ARM_STACK_A, SA_DS_FRAME in *; lia) | dbgE "GE_S1B"; fail 1 ]. }
    destruct S1B as (S1a & S1b & S1c & S1d).
    assert (US : bv_unsigned (wz (ac_s1 F)) = ac_s1 F).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned (ac_s1 F) (conj S1c S1d)). }
    destruct (stk_split psegsAS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as (STL & STU).
    assert (P0 : (pv =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (Q0 : (FB + 176 =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (NZ : nshz (FB + 176) 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : (FB + 176 + 4 - 1) / 8 = (FB + 176) / 8) by (clear - F64; Z.div_mod_to_equations; lia).
      rewrite E. replace ((FB + 176) / 8 - (FB + 176) / 8 + 1) with 1 by lia. reflexivity. }
    assert (ESH : shadow_of (FB + 176) = shadow_of FB + 22)
      by (rewrite !shadow_of_div; clear - F64; Z.div_mod_to_equations; lia).
    assert (RP : ret_pc (wz SA45_RET_GZERR) = wz SA45_RET_GZERR).
    { first [ (apply bv_eq; vm_compute; reflexivity)
            | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | dbgE "GE_RP"; fail 1 ]. }
    assert (WSL : LK.slot_winA FB (FB + 176) (FB + 176 + 4))
      by (unfold LK.slot_winA; left; unfold SA_DS_LOC, SA_DS_FKN; lia).
    unfold arm_regsSA.
    eapply (GzqLeafPfA.gzerror_stmtSA_proof RNG _ pv (FB + 176) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg (ac_lo F) m
              FR fc); rewrite ?US.
    - exact MI.
    - exact STL.
    - lia.
    - lia.
    - destruct FP as (FP1 & _).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia].
    - destruct FP as (_ & _ & FP3 & _). exact FP3.
    - right. split; [exact GC|]. split; [exact SHBK|]. split; [exact GB|]. split; [exact GF|]. left. lia.
    - right. split; [lia|]. split; [lia|].
      split; [exists (wz 0); exact RL|].
      split; [eapply (LK.shz_scope4A FB m 176); [exact F64| reflexivity| lia| lia| exact RS]|].
      split; [unfold amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, HIGHMEM_LO, SHB in *; lia|].
      split; [exact R1|].
      split; [rewrite ESH, NZ; exact R2|].
      split; [destruct (PAP _ _ WSL) as [X|X]; [left; lia| right; lia]|].
      left. lia.
    - 
      intros m' y11 y12 y13 y14 y15 y16 NST MU WM MI' STK'. exfalso.
      first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_stores in NST; rewrite P0, Q0 in NST;
               cbn [negb andb] in NST; rewrite Bool.andb_true_r in NST; rewrite MODEOK in NST; discriminate NST)
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_stores in NST;
               rewrite ?P0, ?Q0, ?MODEOK in NST; cbn in NST; discriminate NST)
            | dbgE "GE_NOSTORE"; fail 1 ].
    - 
      intros m' y11 y12 y13 y14 y15 y16 ST RLS MU WM MI' STK'. rewrite ?US in *.
      destruct (SC.arm_slot_call2A librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m m' c sv 176 22
                  [C4 (wz 0)] [C4 (wz (GzStateS.gz_err g'))] [Z_to_bv 8 4] (ac_s1 F - 16) (ac_s1 F)
                  AOK ESP BK F64 LSV ltac:(slot49) EE ltac:(lia) ltac:(lia) ltac:(lia) MU WM MI' STK' RLS eq_refl)
        as (SL' & PR').
      destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL') as (_ & _ & _ & _ & RL' & RS').
      rewrite RP. apply K.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.gzerr_post45.
      eexists. exists fc, m', (Z_to_bv 8 4).
      split; [first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ret45, arm_regsSA;
                       do 16 eexists; reflexivity) | dbgE "GE_RET"; fail 1 ]|].
      assert (valid : GzqS.gz_valid g'=true).
      { exact MODEOK. }

      split; [exact FRM|].
      split; [first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gz_errnum; lia)
                    | exact ES | dbgE "GE_ERANGE"; fail 1 ]|].
      split; [exact MI'|].
      split; [first [ exact RL' | exact RLS | dbgE "GE_CELL"; fail 1 ]|].
      split; [first [ exact RS' | dbgE "GE_SHCELL"; fail 1 ]|].
      split; [exact R1|]. split; [exact R2|].
      split; [exact PR'|].

      intros m4 MU4 WM4 MI4 CS4.
      replace (shadow_of FB + 23) with (shadow_of FB + 22 + Z.of_nat (length [Z_to_bv 8 4])) in MU4 by (cbn; lia).
      destruct (LK.arm_slot_shA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m' m4 c sv 176 22
                  [C4 (wz (GzStateS.gz_err g'))] [Z_to_bv 8 4] [Z_to_bv 8 (-8)]
                  AOK ESP BK F64 LSV ltac:(slot49) SL' MU4 WM4 MI4 CS4 eq_refl) as (SL4 & PR4).
      destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL4) as (_ & _ & _ & GS4 & _ & _).
      assert (E8 : nth (Z.to_nat 22) SA_DS_SHPAT 0 = -8) by reflexivity.
      rewrite <- E8 in SL4.
      destruct (LK.arm_slot_close1A librep hp AI F FB RNG d s m4 c sv 176 22 [C4 (wz (GzStateS.gz_err g'))]
                  ltac:(slot49) SL4) as (FP4 & MC4 & DF4 & DK4).
      assert (CELL4:rw_cells psegsAS m4 (ac_s1 F+80) [C8 zw]).
      { eapply rw_cells_transport;[|exact MU4|exact WM4|];[eapply rw_cells_transport;[exact CELL|exact MU|exact WM|]|];
        unfold ARM_STACK_A,SA_DS_FRAME in *; cbn [disjoint_from cells_size csize length];repeat split;first [exact I|right;lia]. }
      split; [| exact PR4].
      first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c;
               exists c; exact (conj FP4 (conj MC4 (conj (conj DF4 CELL4) (conj DK4 (conj MI4 GS4))))))
            | dbgE "GE_ST4"; fail 1 ].
  Qed.
End Arm49Gzerr.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmSlotCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation KGZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module SC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSlotCallSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gz_defrep := GzRepsCAU.gz_defrepCA.
Local Notation gz_infrep := GzRepsCAU.gz_infrepCA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MessageStringAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Lemma field_unique : forall segs m A (x y : word), rw_cells segs m A [C8 x] -> rw_cells segs m A [C8 y] -> x = y.
Proof.
  intros segs m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Section Message.
  Context {rc:runConstT}.
  Lemma note_apart F FB RNG st LA LBL m id a n :
    ac_sp F=ac_s1 F+SAU_DS_FRAME -> actx_okA F -> AMalloc_iface.AHEAP AI (ac_L F) RNG st (A_minvA.LBa (arm_ctxA F FB) LA LBL) m ->
    In (ABase.HB id a n) (A_minvA.LBa (arm_ctxA F FB) LA LBL) ->
    disjoint_from (A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) a n.
  Proof.
    intros ESP OK AH BI.
    pose proof OK as (_ & LO & SP & AB & HI & _ & _ & _ & FRA & _ & (k & FK & SZ) & _).
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ id a n AH BI) as (_ & (BK & _ & _ & _) & _).
    pose proof (ABase.ablk_lin _ _ BK) as (AIH & A0 & EN & _).
    pose proof (ABase.ablk_disj_band _ _ BK) as BAND.
    pose proof (ABase.ablk_lin _ _ FRA) as (_ & F0 & FN & _).
    pose proof (AInstanceFSAU.AHI_hb_fake _ _ _ _ _ id a n AH BI) as DF.
    assert (FK' : In (ABase.mkABlock (ABase.ABFake k) (ac_fr F) (AFake_iface.fk_fsize k)) (ac_fk (arm_ctxA F FB))) by (right;exact FK).
    pose proof (A_minvA.blkA_disjoint AI _ _ _ (arm_ctxA F FB) LA LBL _ _ _ AH BI (A_minvA.In_LBa_fk _ _ _ _ FK') ltac:(discriminate)) as V.
    cbn [ABase.ab_addr ABase.ab_size] in V. pose proof (@ATOP_lo rc) as AL.
    assert (CB: RSTDOUT+232 <= ABase.AIMG_HI /\ RSTDOUT_BUF+1024<=ABase.AIMG_HI) by (vm_compute;split;discriminate).
    unfold A_nsiteS.noteWA, arm_ctxA,push_fkA,V_A. cbn [ac_lo ac_L ac_fr disjoint_from].
    unfold SAU_V_SIZE,SAU_V_OFF,AFake_iface.FAKESZ in *.
    unfold SAU_DS_FRAME,ARM_STACK_A,ABase.KLS,ATOP_MIN in *. rewrite !shadow_of_div. unfold SHB.
    Z.div_mod_to_equations. repeat split;try exact I;lia.
  Qed.
  Lemma view F FB RNG (d:DS) (s:PStateA) m c i g pv msg :
    ac_sp F=ac_s1 F+SAU_DS_FRAME -> actx_okA F -> fpA (arm_ctxA F FB) RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    dinv d -> 0<pv -> (i<16)%N -> h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) -> nthN i (pws c) 0=pv ->
    rw_cells psegsAUS m (pv+128) [C8 (wz msg)] -> 0<=msg<2^64 ->
    (exists bs, GzqS.gz_msgstr g=Some bs /\ MessageStringAU.string_data RNG m
      (GzqLeaf.gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 pv (GzStateS.gz_mode g) (GzStateS.gz_err g) msg) bs) /\
    disjoint_from (A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) (pv+128) 8.
  Proof.
    intros ESP OK FP MC DI PV SL HPG PW CM MR.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & REST).
    assert (ND1 : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
    assert (ND2 : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL)).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL
               (ac_fk (arm_ctxA F FB))
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP)). }
    destruct (LibRepAP.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
              gz_defrep gz_infrep GzRhinvCAU.gz_rhinvCA m d (pws c) LA LBL i g LR SL ND1 ND2 HPG) as (HI & IH).
    rewrite PW in HI.
    pose proof HI as (HR & _).
    assert (SUB : forall k, In k LBL ->
              In (to_ablock k) (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB))).
    { intros k Hk. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. right. exact Hk. }

    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
      SELF & CEL & _ & _ & _ & _ & RG & (_ & _ & _ & MOK & _) & _ & MD & _).
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m pv _ 25 1 CEL) as X.
    change (rw_cells psegsAUS m (pv+128) [C8 (wz ma)]) in X.
    pose proof (f_equal bv_unsigned (field_unique _ _ _ _ _ CM X)) as EQ. rewrite wa_unsigned in EQ by lia.
    assert (VAL: GzqS.gz_valid g=true) by (unfold GzqS.gz_valid;destruct MD as [->| ->];reflexivity).
    split.
    - pose proof FP as (_ & _ & IMG & IMGSH & _).
      pose proof REST as (_ & _ & _ & (GS & _) & _).
      unfold GzqLeaf.gzerror_ret,GzqS.gz_msgstr. rewrite VAL. change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) with (GzqS.gz_valid g). rewrite VAL. rewrite (proj2 (Z.eqb_neq pv 0) ltac:(lia)). cbn [negb]. change Z_MEM_ERROR with (-4).
      destruct (Z.eqb_spec (GzStateS.gz_err g) (-4)) as [|NE].
      + exists GzqS.gz_oom_bytes. split;[reflexivity|].
        eapply MessageStringAU.static_string;[exact MessageStringAU.oom_static|vm_compute;repeat constructor;discriminate|exact MI|exact GS|exact IMG|exact IMGSH].
      + pose proof (GzBytesS.gz_bytes_ok_msg g (GzBytesS.gz_ranges_bytes g RG)) as BY.
        unfold GzBytesS.msg_bytes_ok in BY. unfold GzStateAU.msg_okA in MOK.
        destruct (GzStateS.gz_msg g) as [|b str] eqn:EM.
        * subst ma. change (bv_unsigned (wz 0)) with 0 in EQ. subst msg. exists []. split;[reflexivity|].
          eapply MessageStringAU.static_string;[exact MessageStringAU.empty_static|constructor|exact MI|exact GS|exact IMG|exact IMGSH].
        * destruct MOK as (_ & ([[id a] n] & LK0 & HA & HN) & BS & SH & _).
          change (a=ma) in HA. change (Z.of_nat (length str)+1<=n) in HN. subst a.
          pose proof (SUB _ (LibBlkMapA.bmapA_In _ _ _ _ LK0)) as BI.
          pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP BI) as (_ & (BK & _ & _ & _) & _).
          pose proof (ABase.ablk_lin _ _ BK) as (AP & _ & _ & MX).
          change (ABase.AIMG_HI<=ma) in AP. change (ma+n+8<=2^47) in MX.
          assert (POS:0<ma<2^64) by (clear - AP MX HN; assert (0<ABase.AIMG_HI) by (vm_compute;reflexivity);lia).
          rewrite wa_unsigned in EQ by lia. subst msg. rewrite (proj2 (Z.eqb_neq ma 0) ltac:(lia)).
          exists str. split;[reflexivity|]. eapply MessageStringAU.heap_string;[exact HP|exact BI|exact HN| |exact SH|exact BY].
          pose proof (rw_cells_bytes_at _ _ _ _ BS) as BYTES. cbn [cells_bytes cbytes] in BYTES. rewrite app_nil_r in BYTES.
          unfold GzStateP.zbytes in BYTES. rewrite map_app in BYTES. exact BYTES.
    - destruct SELF as ([[id a] n] & K & E & N). change (a=pv) in E. change (248<=n) in N. subst a.
      pose proof (SUB _ (LibBlkMapA.bmapA_In _ _ _ _ K)) as BI.
      pose proof (note_apart _ _ _ _ _ _ _ _ _ _ ESP OK HP BI) as AP.
      assert (SHRINK:forall W, disjoint_from W pv n -> disjoint_from W (pv+128) 8).
      { intro W. induction W as [|[l h] W SMALL];intros HA;cbn [disjoint_from] in *;[exact I|]. destruct HA as (D & D2). split;[lia|exact (SMALL D2)]. } exact (SHRINK _ AP).
  Qed.
End Message.

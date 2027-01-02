(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Export ShzArithA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_vnvA ShadowKitA LibRepA NoteKitA A_serfrSAU A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA GlobShzA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Open Scope Z_scope.
#[local] Abbreviation Saddr F := (ac_sp F + SAU_S_OFF).
#[local] Abbreviation Wret F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F) ++ [(Saddr F, Saddr F + 20)]).
#[local] Abbreviation FB3 f := (ABase.mkABlock (ABase.ABFake 3) f (AFake_iface.fk_fsize 3)).
#[local] Abbreviation Wrel F f := ([(f,f+8); (shadow_of f,shadow_of f+64);
   (AFake_iface.fflag (ac_L F) 3 f, AFake_iface.fflag (ac_L F) 3 f+1)]).

#[local] Abbreviation DWIN := AddrAUS.d_ser_win.
#[local] Abbreviation Wdict F := ((DWIN,DWIN+32768)::Wret F).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGzipReturnAU GzipPrintfPreservationAU.
Section Restore.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis LAWS : LibRepA.lib_lawsA librep hp.
  Local Notation HA := (AMalloc_iface.AHEAP AI).

  Hypothesis FFLAG : FrameFlagA.fake_flag_a AI.
  Hypothesis FREL : FrameA.fake_release_a HA.
  Hypothesis RTMS : forall L RNG st LB m, HA L RNG st LB m -> Callee6a.rt_real_memset m.

  Local Lemma release_frame : forall F K SPE RNG st LB mt f,
    SAUSpInv.spctx_okSAU F K SPE -> NoteKitA.lb_ablk LB -> f mod 64 = 0 ->
    HA (ac_L F) RNG st (FB3 f :: LB) mt ->
    (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB (Wret F) x -> outside (Wrel F f) x) /\
    disjoint_from (Wrel F f) (Saddr F) 20 /\
    disjoint_from (Wrel F f) (shadow_of (ac_sp F - ARM_STACK_A))
          (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A)).
  Proof.
    intros F K SPE RNG st LB mt f CTX LK F64 HAX.
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FK & _).
    pose proof (FFLAG _ _ _ _ _ 3 f _ HAX (or_introl eq_refl))
      as (_ & _ & FLB & FLA & FLD & _ & FLIN & FIN & FEND).
    change (f+512 <= ABase.al_fake (ac_L F)+AFake_iface.FAKESZ) in FEND.
    pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
    pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HAX) as ND.
    inversion ND as [|b bs NIN NDT]; subst.
    assert (SEP : forall b, In b LB -> f+512 <= ABase.ab_addr b \/ ABase.ab_addr b+ABase.ab_size b <= f).
    { intros b IN. assert (NE : FB3 f <> b) by (intro E; apply NIN; rewrite E; exact IN).
      exact (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HAX (or_introl eq_refl) (or_intror IN) NE). }
    assert (ABF : ABase.ablk f (f+512)) by (unfold ABase.ablk in FK |- *; lia).
    assert (SHIN : shadow_of (ABase.al_fake (ac_L F)) <= shadow_of f /\
        shadow_of f+64 <= shadow_of (ABase.al_fake (ac_L F))+AFake_iface.FAKESZ/8).
    { clear - FIN FEND F64. rewrite !ShzArithA.shadow_of_div. unfold AFake_iface.FAKESZ in *. Z.div_mod_to_equations; lia. }
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABF,FLB,FK.
    split.
    - intros x HX [OX|[(b & IN & B)|(x' & (cl & A & n & IN & B) & ->)]].
      + unfold A_vnvA.vnv_entW in OX. cbn [app outside] in OX |- *.
        clear - OX FLIN FIN FEND SHIN. unfold AFake_iface.FAKESZ in *. repeat split; try exact I; lia.
      + pose proof (LK _ IN) as BK. pose proof (SEP _ IN) as BF. pose proof (FLD _ (or_intror IN)) as BL.
        unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in BK. cbn [outside].
        clear - B BK BF BL ABF TL TH. rewrite ShzArithA.shadow_of_div. unfold SHB. repeat split; try exact I; Z.div_mod_to_equations; lia.
      + pose proof (LK _ IN) as BK. pose proof (SEP _ IN) as BF.
        cbn [ABase.ab_addr ABase.ab_size] in BK,BF. unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in BK.
        cbn [outside]. clear - B BK BF ABF FLB F64 TL TH. rewrite !ShzArithA.shadow_of_div.
        unfold SHB. repeat split; try exact I; Z.div_mod_to_equations; lia.
    - split; cbn [disjoint_from]; rewrite ?ShzArithA.nshz_val by (unfold ARM_STACK_A in *; lia);
        rewrite !ShzArithA.shadow_of_div; unfold ARM_STACK_A, SAU_S_OFF, SHB in *;
        clear - ABF FLB FLA LO ROOM AB AB47 TL TH; repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

  Lemma release_dictionary : forall F K SPE RNG d st c LA LBL errv m0 m stream (F' : Z) (hdr : word)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let SPF := ac_sp F in let L := ac_L F in let LB := LBa F LA LBL in
    let FL := AFake_iface.fflag L 3 F' in
    KeepDefsSAU.astr_okSAU m0 -> SAUSpInv.spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m0 c LA LBL errv ->
    A_serKeptA.ser_keepA LB (Wdict F) m0 m -> SerializerGzipReturnAU.dictionary_storage m -> wmono psegsAUS m0 m ->
    stk_shz0 psegsAUS m SPF ARM_STACK_A -> SAU_ser_callS.PS_cellsNSAU m F stream -> frm0 fc ->
    F' mod 64 = 0 -> HA L RNG (psa_m st) (FB3 F' :: LB) m ->
    rw_cells psegsAUS m F' [C8 hdr] -> rw_cells psegsAUS m (F'+504) [C8 (wz FL)] ->
    rw_cells psegsAUS m (SPF + -104) (A_serfrSAU.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    MemRel.mapped m (shadow_of F') 64 -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG F' 512 -> rng RNG (shadow_of F') 64 ->
    rng RNG (SPF-160) 160 ->
    evtF psegsAUS RNG (SAU_ser_callS.ser_postSAU (DriverAstrSerializationFrameAU.with_string librep) hp AI F RNG m0 stream d st x1 (wz SPF) x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 x4 y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160)) y10 y11 y12 y13
               y14 y15 y16 y17 (Z_to_bv 64 (shadow_of F')) (Z_to_bv 64 F') (wz 0) y21 y22 y23 y24 (Z_to_bv 64 F') y26 y27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_serfrSAU.A_SER_TAIL) fc None m (seg_rom psegsAUS)).

  Proof.
    intros until fc. intros SPF L LB FL buffer CTX MO KP BUF WM SZ SC FC F64 HAX HDR TAIL SAV MAPPED MI RIMG RF RSH RST.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    change (HA L RNG (psa_m st) LB m0) in HP.
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FKR & FKA & _).
    fold SPF in SP32,ROOM,AB. fold L in FKR.
    assert (LK : NoteKitA.lb_ablk LB) by (unfold LB; eapply NoteKitA.lb_ablk_LBa; [exact HP|exact FKA]).
    pose proof (FFLAG _ _ _ _ _ 3 F' _ HAX (or_introl eq_refl)) as (FLC & RFL & FLB & FLA & _ & _ & FLIN & FIN & FEND).
    fold FL in FLC,RFL,FLB,FLA,FLIN. change (F'+512 <= ABase.al_fake L+AFake_iface.FAKESZ) in FEND.
    assert (AF : ABase.ablk F' (F'+512)) by (unfold ABase.ablk in FKR |- *; lia).
    pose proof (@ATOP_lo rc) as TAL. pose proof (@ATOP_hi rc) as TAH.
    assert (FRG : 0 <= F' /\ F'+512 <= ATOP) by (unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI in AF; lia).
    assert (SFE : 8*(shadow_of F'-SHB) = F') by (clear - F64; rewrite ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia).
    eapply A_serfrSAU.ser_relA with (hdr := hdr) (fv := Z_to_bv 8 1) (LB := LB) (L := L) (st := psa_m st)
          (x1 := x1) (x8 := x8) (x9 := x9) (x18 := x18) (x19 := x19) (x20 := x20) (x21 := x21)
          (x22 := x22) (x23 := x23) (x24 := x24) (x25 := x25) (x26 := x26) (x27 := x27);
      cbv zeta beta; try fold FL; try eassumption;
      try solve [clear - AF FLB FLA FIN FLIN SP32 AB AB47 LO ROOM TAL TAH SFE FRG;
                 unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI,ARM_STACK_A,SHB in *; lia].
    intros mr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MUR GR MIR HPR.
    pose proof (ShadowKitA.wmono_grow psegsAUS _ _ GR) as WMR.
    destruct (release_frame F K SPE RNG (psa_m st) LB m F' CTX LK F64 HAX) as (KEEP & SD & ZD).
    assert (KP' : A_serKeptA.ser_keepA LB (Wdict F) m0 mr) by
      (eapply A_serKeptA.ser_keep_stepA; [exact KP|exact MUR|intros x X H; eapply KEEP;[exact X|eapply A_serKeptA.ser_kept_sub;[|exact H];intros y O;exact (proj2 O)]]).
    assert (SZ' : stk_shz0 psegsAUS mr SPF ARM_STACK_A) by
      (eapply ASpPresSAU.shz0_munchA; [exact SZ|exact MUR|exact ZD]).
    assert (BUFR : SerializerGzipReturnAU.dictionary_storage mr).
    { destruct BUF as (data & C). exists data. eapply ASpPresSAU.rw_cells_munchD;[exact C|exact MUR|].
      change (disjoint_from (Wrel F F') DWIN 32768).
      cbn [disjoint_from]. fold L FL. rewrite ShzArithA.shadow_of_div.
      unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,SHB in AF,FLB |- *;repeat split; try exact I;left;Z.div_mod_to_equations;lia. }
    destruct (SerializerGzipReturnAU.gz_return_restoreSAU librep hp AI LAWS F K SPE RNG d st c LA LBL errv m0 mr CTX MO KP'
        (wmono_trans psegsAUS _ _ _ WM WMR) MIR HPR SZ' BUFR) as (MC & PRES & SS).
    exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR,fc,mr.
    split; [reflexivity|]. split; [exact FC|]. split.
    - exists c. apply DriverAstrSerializationFrameAU.cells; [exact MC|].
      eapply GzipPrintfPreservationAU.outside_writes with (W:=Wdict F); [|exact (wmono_trans _ _ _ _ WM WMR)| |exact buffer].
      + exact (A_serKeptA.ser_keep_munchA _ _ _ _ KP').
      + apply (SerializerGzipReturnAU.dict_img F K SPE CTX); lia.
    -
    split; [|exact (conj PRES SS)]. unfold SAU_ser_callS.PS_cellsNSAU in SC |- *.
    eapply ASpPresSAU.rw_cells_munchD; [exact SC|exact MUR|exact SD].
  Qed.
  Lemma gz_releaseSAU : forall F K SPE RNG d st c LA LBL errv m0 m stream (F' : Z) (hdr : word)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let SPF := ac_sp F in let L := ac_L F in let LB := LBa F LA LBL in
    let FL := AFake_iface.fflag L 3 F' in
    KeepDefsSAU.astr_okSAU m0 -> SAUSpInv.spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m0 c LA LBL errv ->
    A_serKeptA.ser_keepA LB (Wret F) m0 m -> wmono psegsAUS m0 m ->
    stk_shz0 psegsAUS m SPF ARM_STACK_A -> SAU_ser_callS.PS_cellsNSAU m F stream -> frm0 fc ->
    F' mod 64 = 0 -> HA L RNG (psa_m st) (FB3 F' :: LB) m ->
    rw_cells psegsAUS m F' [C8 hdr] -> rw_cells psegsAUS m (F'+504) [C8 (wz FL)] ->
    rw_cells psegsAUS m (SPF + -104) (A_serfrSAU.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    MemRel.mapped m (shadow_of F') 64 -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG F' 512 -> rng RNG (shadow_of F') 64 ->
    rng RNG (SPF-160) 160 ->
    evtF psegsAUS RNG (SAU_ser_callS.ser_postSAU (DriverAstrSerializationFrameAU.with_string librep) hp AI F RNG m0 stream d st x1 (wz SPF) x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 x4 y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160)) y10 y11 y12 y13
               y14 y15 y16 y17 (Z_to_bv 64 (shadow_of F')) (Z_to_bv 64 F') (wz 0) y21 y22 y23 y24 (Z_to_bv 64 F') y26 y27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_serfrSAU.A_SER_TAIL) fc None m (seg_rom psegsAUS)).

  Proof.
    intros until fc. cbv zeta. intros buffer CTX MO KP WM SZ SC FC F64 HAX HD TL SV MAP MI RI RF RQ RS.
    eapply release_dictionary with (hdr:=hdr)(c:=c)(K:=K)(SPE:=SPE)(LA:=LA)(LBL:=LBL)(errv:=errv);try eassumption.
    - intros x X H. apply KP;[exact X|eapply A_serKeptA.ser_kept_sub;[|exact H];intros y O;exact (proj2 O)].
    - pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & (bytes & B)) & _).
      exists bytes. eapply ASpPresSAU.rw_cells_munchD;[exact B|eapply A_serKeptA.ser_keep_munchA;exact KP|].
      change (disjoint_from (Wret F) DWIN 32768);apply SerializerGzipReturnAU.ret_img with (K:=K)(SPE:=SPE);first [exact CTX|lia].
  Qed.
End Restore.

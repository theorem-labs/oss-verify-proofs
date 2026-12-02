(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt.

 

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA ZLiftSplitA ArmKeepKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmtS A_hookFS ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitHookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdInitA1 ZdInitLibA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.

 
Lemma cont_dA : forall (D : DS) t (nb : list (N * (aptrA * Z))) x,
  sd_alloc_n (sd_alloc_n (sd_blocks (sd_alloc_n D t) (nb ++ d_blocks (sd_alloc_n D t))) x) (d_alloc_n D)
  = sd_blocks D (nb ++ d_blocks D).
Proof. intros D t nb x. destruct D. reflexivity. Qed.

Section HookStep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlibS.zt) (H:=DslZlibS.zobj)).

   
  Lemma hk_rw_cellsA : forall LB SP X (m m' : mem) A cs,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hpresA CI LB SP X m m' -> rw_cells psegsAS m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB SP x /\ ~ X x) ->
    rw_cells psegsAS m' A cs.
  Proof.
    intros LB SP X m m' A cs HPR RW K. pose proof RW as [_ (W0 & W1 & _)].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepLawsA.rw_cells_keepK; [exact RW|].
    intros x R. destruct (K x R) as [C NX]. exact (proj1 (HPR x ltac:(lia) C NX)).
  Qed.

  Lemma hook_stepA : forall {C} (t : Z) (L : alayout) (RNG : footprint) (D : DS) (s : PStateA) (LH : list ablock)
      (m : mem) (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (SP lo items size : Z) (rest : list zev) (K : MDA C) Q
      (CL : list (Z * list cell)) (SH : list (Z * Z)),
    AHEAPa L RNG (psa_m s) LH m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hook_ciA CI ->
    mem_inv psegsAS m -> stk psegsAS m lo SP -> ATOP + 4096 <= lo -> lo <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.HOOK_STACK_A -> SP mod 16 = 0 ->
    SP <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
    aef_cells psegsAS PAEF_BLOCK PAEF_EXT m (sd_alloc_n D t) ->
    0 <= d_sched32 D < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg D) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
     
    Forall (fun c => rw_cells psegsAS m (fst c) (snd c)
                     /\ ((exists blk, In blk LH /\ ab_addr blk <= fst c
                                      /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                         \/ (SP <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL ->
     
    Forall (fun r => shz0 psegsAS m (fst r) (snd r)
                     /\ (exists p A n, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A n) LH
                                       /\ A <= fst r /\ fst r + snd r <= A + n)
                     /\ 0 <= fst r /\ fst r mod 8 = 0 /\ 0 < snd r) SH ->
    (forall (og : option (aptrA * Z * list byte)) s' RNG' (m' : mem)
            (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.isnoneA og = aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t ->
       ITreeAU2.fp_le RNG RNG' ->
       AHEAPa L RNG' (psa_m s') (map to_ablock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.onlA og (req_fa items size)) ++ LH) m' ->
       psa_so s' = psa_so s ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.obodyA m' og (Z.to_nat (items * size)) ->
       aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' (sd_alloc_n D (DslBytes.m32 (t + 1))) ->
       mem_inv psegsAS m' -> stk psegsAS m' lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hpresA CI LH SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hook_XA m m' ->
       Forall (fun c => rw_cells psegsAS m' (fst c) (snd c)) CL ->
       Forall (fun r => shz0 psegsAS m' (fst r) (snd r)) SH ->
       implMDA RNG' (bindD (RP rest) (fun _ => K)
                           (sd_blocks D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.onbA og t (req_fa items size) ++ d_blocks D))) s' Q
         (MS (mkR ra (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) u0 u1 u2 s0 s1 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitLibA.ovalA og))
                  b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
    implMDA RNG
      (bindD (RP (ZdInitHookU.zev_of (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) t items size :: rest)) (fun _ => K) D)
      s Q
      (MS (mkR ra (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.A_FA_ZALLOC) fc None m (seg_rom psegsAS)).
  Proof.
    intros C t L RNG D s LH m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      SP lo items size rest K Q CL SH HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH TR CFG HI HS HN FSTK FIMG
      FCL FSH KONT.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitA1.za_replayA AI RESV t L RNG D s LH m);
      [exact HA| exact RV| exact CIH| exact MI| exact ST| exact LOA| exact LOS| exact SP16| exact STOP| exact U2
      | exact U1| exact RT| exact AEF| exact SCH| exact TR| exact CFG| exact HI| exact HS| exact HN| exact FSTK
      | exact FIMG| ].
    intros d' s' RNG' ms' POST.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmtS.zalloc_hook_postA in POST.
    destruct POST as (FPLE & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & nb & NL & EMS & ED
                      & HNB & HP' & PSO & HBLK & AEF' & MI' & ST' & RT' & HPR).
    subst ms' d'. rewrite cont_dA.
     
    assert (FCL' : Forall (fun c => rw_cells psegsAS m' (fst c) (snd c)) CL).
    { eapply Forall_impl; [| exact FCL]. intros [A cs] [RW BL]. cbn [fst snd] in RW, BL |- *.
      eapply hk_rw_cellsA; [exact HPR| exact RW|]. intros x Hx.
      destruct BL as [(blk & IN & B1 & B2)|(B1 & B2)].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN)
          as (BB & _ & BT).
        split; [right; right; left; exists blk; split; [exact IN| lia]|].
        assert (FIpos : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_n + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi) by (vm_compute; congruence). assert (AEpos : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi) by (vm_compute; congruence). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmtS.hook_XA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *. lia.
      - split; [left; lia|]. assert (FIpos : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_n + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi) by (vm_compute; congruence). assert (AEpos : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi) by (vm_compute; congruence). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmtS.hook_XA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK in *. lia. }
    assert (FSH' : Forall (fun r => shz0 psegsAS m' (fst r) (snd r)) SH).
    { eapply Forall_impl; [| exact FSH]. intros [P len] (SZ & (p & A & n & IN & B1 & B2) & P0 & P8 & L0).
      cbn [fst snd] in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact SZ|]. intros a Ha.
      exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a HA IN HP' (in_or_app _ _ _ (or_intror IN))
                      ltac:(lia))). }
     
    revert HNB. destruct (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) eqn:BIT; intros HNB; cbv beta iota in HNB.
    -  
      destruct HNB as [-> ->].
      exact (KONT None s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 eq_refl FPLE HP' PSO I AEF' MI' ST' RT'
                  HPR FCL' FSH').
    -  
      destruct HNB as (EB & p & A & -> & ->).
      destruct (HBLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & FRB & FRBS).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr] in HDR, BODY, FRB, FRBS.
      assert (LBODY : length body = Z.to_nat (items * size)) by (destruct BODY as [[[W _] _] _]; exact W).
      exact (KONT (Some (p, A, body)) s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 eq_refl FPLE HP' PSO
                  (conj BODY LBODY) AEF' MI' ST' RT' HPR FCL' FSH').
  Qed.
End HookStep.

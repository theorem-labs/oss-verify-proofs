(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ZLiftSplitA ArmKeepKitSAU ASpKitE0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS HookStateAU ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcAllocA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitModelHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS ZdInitA1 ZdInitHookA1 ZdInitLibZcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitHookZcA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressSig.
Definition sites : list Z := [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateInit2_ + 0x13c].
Lemma init_return : forall r, In r sites -> 4096 <= r < 2 ^ 63 /\ r mod 2 = 0 /\ r <> AMALLOC_PC.
Proof.
  intros r H. unfold sites in H. cbn [In] in H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
  destruct H as [<-|[]]; vm_compute; repeat split; congruence.
Qed.

Section HookStep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlibS.zt) (H:=DslZlibS.zobj)).

  Lemma allocate : forall {C} (t : Z) (errv0 : word) (l : list (option (aptrA * Z * list byte))) (L : alayout)
      (RNG : footprint) (D : DS) (s : PStateA)
      (LH : list ablock) (m : mem) (rr : Z)
      (gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (SP lo items size : Z) (rest : list zev) (K : MDA C) Q
      (CL : list (Z * list cell)) (SH : list (Z * Z)),
    AHEAPa L RNG (psa_m s) LH m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
    ZdInitLibZcA.hook_ciZ CI ->
    mem_inv psegsAUS m -> stk psegsAUS m lo SP -> ATOP + 4096 <= lo -> lo <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A -> SP mod 16 = 0 ->
    SP <= al_top L ->

    Forall (fun r => In [AMALLOC_PC; r] (al_U L)) sites ->
    In rr sites -> bv_unsigned s0 <= SP -> SP + 16 < al_top L ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    ZdInitLibZcA.aefV m (sd_alloc_n D t) (ZdInitLibZcA.zd_errcA errv0 l) ->
    0 <= d_sched32 D < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg D) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX -> 1 <= items * size ->
    rng RNG lo (al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->

    Forall (fun c => rw_cells psegsAUS m (fst c) (snd c)
                     /\ ((exists blk, In blk LH /\ ab_addr blk <= fst c
                                      /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                         \/ (SP <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL ->

    Forall (fun r => shz0 psegsAUS m (fst r) (snd r)
                     /\ (exists blk, In blk LH /\ ab_addr blk <= fst r /\ fst r + snd r <= ab_addr blk + ab_size blk)
                     /\ 0 <= fst r /\ 0 < snd r) SH ->
    (forall (og : option (aptrA * Z * list byte)) s' RNG' (m' : mem)
            (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       ZdInitLibZcA.isnoneA og = aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t ->
       ITreeAU2.fp_le RNG RNG' ->
       AHEAPa L RNG' (psa_m s') (map to_ablock (ZdInitLibZcA.onlA og (items * size)) ++ LH) m' ->
       psa_so s' = psa_so s ->
       ZdInitLibZcA.obodyA m' og (Z.to_nat (items * size)) ->
       (forall p A bytes, og = Some (p, A, bytes) ->
          rng RNG' A (items * size) /\
          rng RNG' (AsanEmbed.shad A) (AsanEmbed.shlen (items * size + 7))) ->
       ZdInitLibZcA.aefV m' (sd_alloc_n D (DslBytes.m32 (t + 1))) (ZdInitLibZcA.zd_errcA errv0 (og :: l)) ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI LH SP ZcHkStmtIA.zcXA m m' ->
       Forall (fun c => rw_cells psegsAUS m' (fst c) (snd c)) CL ->
       Forall (fun r => shz0 psegsAUS m' (fst r) (snd r)) SH ->
       implMDA RNG' (bindD (RP rest) (fun _ => K)
                           (sd_blocks D (ZdInitLibZcA.onbA og t (items * size) ++ d_blocks D))) s' Q
         (MS (mkR (Z_to_bv 64 rr) (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) u0 u1 u2 s0 s1
                  (Z_to_bv 64 (ZdInitLibZcA.ovalA og)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F (ret_pc (Z_to_bv 64 rr)) fc None m' (seg_rom psegsAUS))) ->
    implMDA RNG
      (bindD (RP (ZdInitModelHzU.zev_of_r req_zc (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) t items size :: rest))
             (fun _ => K) D)
      s Q
      (MS (mkR (Z_to_bv 64 rr) (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items)
               (Z_to_bv 64 size) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ZcAllocA.A_ZCALLOC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros C t errv0 l L RNG D s LH m rr gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
      fc SP lo items size rest K Q CL SH HA RV (CIH & CIE) MI ST LOA LOS SP16 STOP U2 IRR S0B SPT RT (AEF & EERR) SCH TR
      CFG HI HS HN HN1 FSTK FIMG FCL FSH KONT.
    set (errv := ZdInitLibZcA.zd_errcA errv0 l) in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (proj1 ST) as LO0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in LOS.
    destruct (init_return rr IRR) as (RR1 & RR2 & RR3).
    assert (EREQ : req_zc items size = items * size)
      by (apply ZcAllocA.zc_req_A; [lia| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX in HN; lia]).

    assert (UNW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw m L RNG lo AMALLOC_PC (Z_to_bv 64 SP) s0
                    (Z_to_bv 64 rr) []).
    { left. rewrite !unsigned_lit by lia. split; [lia|]. split.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop. intros (X1 & _). lia.
      - split; [cbn; lia|]. split; [exact (proj1 (Forall_forall _ _) U2 rr IRR)| exact FSTK]. }

     
    assert (TCI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tmalloc_ciA CI).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tmalloc_ciA. rewrite ZdInitHookZcA1.tm_errno_rerrnoA.
      destruct CIH as (_ & CB & CX). exact (conj CB (conj CX CIE)). }
    assert (EV : Z_to_bv 64 (bv_unsigned errv) = errv) by (apply Z_to_bv_bv_unsigned).
    assert (ERR0 : rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tm_errno [C4 (Z_to_bv 64 (bv_unsigned errv))])
      by (rewrite ZdInitHookZcA1.tm_errno_rerrnoA, EV; exact EERR).

    pose proof (ZcAllocA.zc_zalloc_hookA_ok AI RESV L RNG
                  (sd_alloc_n (sd_t D (DslZlibS.zt_set_errno (d_t D) (bv_unsigned errv))) t) s LH m (Z_to_bv 64 rr) gp
                  t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc SP lo items size []
                  HA RV TCI MI ST LOA
                  ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.TMALLOC_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK;
                        lia)
                  SP16 STOP UNW ltac:(lia) ltac:(rewrite unsigned_lit by lia; lia)
                  ltac:(rewrite unsigned_lit by lia; exact RR3) RT AEF ERR0 SCH ltac:(cbn [d_alloc_n sd_alloc_n]; lia) CFG
                  HI HS ltac:(lia) FSTK FIMG (ZdInitHookZcA1.rng_errnoA RNG FIMG)) as HK.
    destruct (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) eqn:BIT; cbn [ZdInitModelHzU.zev_of_r];
      [ eapply (ZdInitHookZcA1.za_replay_genS RESV t (DslZlibS.zt_set_errno (d_t D) (bv_unsigned errv)) (ZD t) None _ RNG D s _ items size
                  rest K Q _); [cbv beta iota zeta delta [ZIface.zalloc ZHooksS.gh_z ZHooksS.hooksS ZHooksS.tramp_alloc ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg sd_alloc_n sd_t d_cfg d_sched32 d_alloc_n]; rewrite BIT; reflexivity| reflexivity| exact HK|]
      | eapply (ZdInitHookZcA1.za_replay_genS RESV t (DslZlibS.zt_set_errno (d_t D) (bv_unsigned errv)) (ZA (Z.to_N t) (req_zc items size))
                  (Some (Z.to_N t, G0 t)) _ RNG D s _ items size rest K Q _);
          [cbv beta iota zeta delta [ZIface.zalloc ZHooksS.gh_z ZHooksS.hooksS ZHooksS.tramp_alloc ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg sd_alloc_n sd_t d_cfg d_sched32 d_alloc_n]; rewrite BIT; reflexivity| reflexivity| exact HK|] ].
    all: intros d' s' RNG' ms' POST.
    all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tramp_malloc_postA in POST.
    all: destruct POST as (FPLE & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & nb & NL & e'
                           & EMS & ED & HNB & HP' & PSO & HBLK & AEF' & ERR' & MI' & ST' & RT' & HPR).
    all: subst ms' d'; rewrite ZdInitHookZcA1.cont_dS.
    all: pose proof (ZdInitHookZcA1.hpres_tm_zcA _ _ _ _ _ HPR) as HPZ.

    all: assert (FCL' : Forall (fun c => rw_cells psegsAUS m' (fst c) (snd c)) CL).
    all: try (eapply Forall_impl; [| exact FCL]; intros [A cs] [RW BL]; cbn [fst snd] in RW, BL |- *;
              eapply (ZdInitHookA1.hk_rw_cellsA AI); [exact HPZ| exact RW|]; intros x Hx;
              destruct BL as [(blk & IN & B1 & B2)|(B1 & B2)];
              [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN)
                  as (BB & _ & BT);
                split; [right; right; left; exists blk; split; [exact IN| lia]|];
                unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;
                lia
              | split; [left; lia|];
                unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;
                lia ]).
    all: assert (FSH' : Forall (fun r => shz0 psegsAUS m' (fst r) (snd r)) SH).
    all: try (eapply Forall_impl; [| exact FSH]; intros [P len] (SZ & (blk & IN & B1 & B2) & P0 & L0); cbn [fst snd] in *;
              eapply (ZdInitHookZcA1.hk_shz0Z AI L RNG (psa_m s) L RNG' (psa_m s') LH NL SP ZcHkStmtIA.zcXA m m' blk P len HA HP' IN HPZ);
              [ intros a XA; unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *; lia
              | exact B1| exact B2| exact P0| exact L0| exact SZ ]).

    -  
      destruct HNB as (-> & -> & ->).
      rewrite ZdInitHookZcA1.tm_errno_rerrnoA in ERR'.
      exact (KONT None s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
                  ltac:(first [exact eq_refl| (cbn [ZdInitLibZcA.isnoneA]; symmetry; exact BIT)]) FPLE HP' PSO I ltac:(intros; discriminate)
                  (conj AEF' ERR') MI' ST' RT' HPZ FCL' FSH').
    -  
      destruct HNB as (EB & EG & EE & p & A & -> & ->).
      destruct (HBLK _ (or_introl eq_refl)) as ((body & BODY) & FRB & FRBS).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr] in BODY, FRB, FRBS.
      rewrite EREQ in BODY.
      assert (LBODY : length body = Z.to_nat (items * size)) by (destruct BODY as [[[W _] _] _]; exact W).
      rewrite EREQ in HP'. rewrite EREQ.
      assert (ERRG : rw_cells psegsAUS m' RERRNO_A [C4 errv]).
      { rewrite <- ZdInitHookZcA1.tm_errno_rerrnoA. rewrite <- EV. rewrite EE in ERR'. exact ERR'. }
      exact (KONT (Some (p, A, body)) s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
                  ltac:(first [exact eq_refl| (cbn [ZdInitLibZcA.isnoneA]; symmetry; exact BIT)]) FPLE HP' PSO
                  (conj BODY LBODY) ltac:(intros p' A' bytes E; injection E as <- <- <-; rewrite EREQ in FRB, FRBS; exact (conj FRB FRBS)) (conj AEF' ERRG) MI' ST' RT' HPZ FCL' FSH').
  Qed.

End HookStep.

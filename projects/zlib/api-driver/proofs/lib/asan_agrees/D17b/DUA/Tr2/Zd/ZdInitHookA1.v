(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitHookA1.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 02709d4157cdcd669c2267641f4ac458 *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): ONE ZALLOC HOOK STEP of deflateInit2_'s replay,
   in the form the five calls (state, window, prev, head, pending_buf) share. ZdInitA1.za_replayA runs the hook; its post
   gives the outcome as an optional grant [og] (ZdInitLibA), NULL exactly when the schedule bit denies, the grant's block
   in front of the heap list and its entry in front of the table,          's tick advanced; the caller's cells (in
   heap blocks or on the stack at or above the hook's sp) and shadow-zero ranges (in heap blocks) are kept. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ZLiftSplitA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_hookF ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitHookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdInitA1 ZdInitLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.

(** the hook's table, with the call's counter written back *)
Lemma cont_dA : forall (D : DS) t (nb : list (N * (aptrA * Z))) x,
  sd_alloc_n (sd_alloc_n (sd_blocks (sd_alloc_n D t) (nb ++ d_blocks (sd_alloc_n D t))) x) (d_alloc_n D)
  = sd_blocks D (nb ++ d_blocks D).
Proof. intros D t nb x. destruct D. reflexivity. Qed.

Section HookStep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj)).

  (** cells kept by a hook call: client addresses, off what it writes (A_i2wA.hpres_rw_cellsA, restated) *)
  Lemma hk_rw_cellsA : forall LB SP X (m m' : mem) A cs,
    A_hookStmt.hpresA CI LB SP X m m' -> rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP x /\ ~ X x) ->
    rw_cells psegs m' A cs.
  Proof.
    intros LB SP X m m' A cs HPR RW K. pose proof RW as [_ (W0 & W1 & _)].
    eapply ZiRepLawsA.rw_cells_keepK; [exact RW|].
    intros x R. destruct (K x R) as [C NX]. exact (proj1 (HPR x ltac:(lia) C NX)).
  Qed.

  Lemma hook_stepA : forall {C} (t : Z) (L : alayout) (RNG : footprint) (D : DS) (s : PStateA) (LH : list ablock)
      (m : mem) (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (SP lo items size : Z) (rest : list zev) (K : MDA C) Q
      (CL : list (Z * list cell)) (SH : list (Z * Z)),
    AHEAPa L RNG (psa_m s) LH m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    A_hookStmt.hook_ciA CI ->
    mem_inv psegs m -> stk psegs m lo SP -> ATOP + 4096 <= lo -> lo <= SP - A_hookStmt.HOOK_STACK_A -> SP mod 16 = 0 ->
    SP <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m (sd_alloc_n D t) ->
    0 <= d_sched32 D < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg D) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    A_hookStmt.HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (* the caller's cells: in a heap block of LH, or on the stack at or above SP *)
    Forall (fun c => rw_cells psegs m (fst c) (snd c)
                     /\ ((exists blk, In blk LH /\ ab_addr blk <= fst c
                                      /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                         \/ (SP <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL ->
    (* the caller's shadow-zero ranges, in heap blocks of LH *)
    Forall (fun r => shz0 psegs m (fst r) (snd r)
                     /\ (exists p A n, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LH
                                       /\ A <= fst r /\ fst r + snd r <= A + n)
                     /\ 0 <= fst r /\ fst r mod 8 = 0 /\ 0 < snd r) SH ->
    (forall (og : option (aptrA * Z * list byte)) s' RNG' (m' : mem)
            (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       ZdInitLibA.isnoneA og = aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t ->
       ITreeAU2.fp_le RNG RNG' ->
       AHEAPa L RNG' (psa_m s') (map to_ablock (ZdInitLibA.onlA og (req_fa items size)) ++ LH) m' ->
       psa_so s' = psa_so s ->
       ZdInitLibA.obodyA m' og (Z.to_nat (items * size)) ->
       aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n D (DslBytes.m32 (t + 1))) ->
       mem_inv psegs m' -> stk psegs m' lo SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       A_hookStmt.hpresA CI LH SP A_hookStmt.hook_XA m m' ->
       Forall (fun c => rw_cells psegs m' (fst c) (snd c)) CL ->
       Forall (fun r => shz0 psegs m' (fst r) (snd r)) SH ->
       implMDA RNG' (bindD (RP rest) (fun _ => K)
                           (sd_blocks D (ZdInitLibA.onbA og t (req_fa items size) ++ d_blocks D))) s' Q
         (MS (mkR ra (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) u0 u1 u2 s0 s1 (Z_to_bv 64 (ZdInitLibA.ovalA og))
                  b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG
      (bindD (RP (ZdInitHookU.zev_of (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) t items size :: rest)) (fun _ => K) D)
      s Q
      (MS (mkR ra (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_hookStmt.A_FA_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros C t L RNG D s LH m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      SP lo items size rest K Q CL SH HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH TR CFG HI HS HN FSTK FIMG
      FCL FSH KONT.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    eapply (ZdInitA1.za_replayA AI RESV t L RNG D s LH m);
      [exact HA| exact RV| exact CIH| exact MI| exact ST| exact LOA| exact LOS| exact SP16| exact STOP| exact U2
      | exact U1| exact RT| exact AEF| exact SCH| exact TR| exact CFG| exact HI| exact HS| exact HN| exact FSTK
      | exact FIMG| ].
    intros d' s' RNG' ms' POST.
    unfold A_hookStmt.zalloc_hook_postA in POST.
    destruct POST as (FPLE & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & nb & NL & EMS & ED
                      & HNB & HP' & PSO & HBLK & AEF' & MI' & ST' & RT' & HPR).
    subst ms' d'. rewrite cont_dA.
    (* the caller's cells and shadow across the hook *)
    assert (FCL' : Forall (fun c => rw_cells psegs m' (fst c) (snd c)) CL).
    { eapply Forall_impl; [| exact FCL]. intros [A cs] [RW BL]. cbn [fst snd] in RW, BL |- *.
      eapply hk_rw_cellsA; [exact HPR| exact RW|]. intros x Hx.
      destruct BL as [(blk & IN & B1 & B2)|(B1 & B2)].
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN)
          as (BB & _ & BT).
        split; [right; right; left; exists blk; split; [exact IN| lia]|].
        unfold A_hookStmt.hook_XA, PAEF_BLOCK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *. lia.
      - split; [left; lia|]. unfold A_hookStmt.hook_XA, PAEF_BLOCK, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *. lia. }
    assert (FSH' : Forall (fun r => shz0 psegs m' (fst r) (snd r)) SH).
    { eapply Forall_impl; [| exact FSH]. intros [P len] (SZ & (p & A & n & IN & B1 & B2) & P0 & P8 & L0).
      cbn [fst snd] in *.
      eapply ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact SZ|]. intros a Ha.
      exact (proj1 (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a HA IN HP' (in_or_app _ _ _ (or_intror IN))
                      ltac:(lia))). }
    (* the outcome *)
    revert HNB. destruct (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) eqn:BIT; intros HNB; cbv beta iota in HNB.
    - (* denied *)
      destruct HNB as [-> ->].
      exact (KONT None s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 eq_refl FPLE HP' PSO I AEF' MI' ST' RT'
                  HPR FCL' FSH').
    - (* granted: the grant's block, header and body *)
      destruct HNB as (EB & p & A & -> & ->).
      destruct (HBLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & FRB & FRBS).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr] in HDR, BODY, FRB, FRBS.
      assert (LBODY : length body = Z.to_nat (items * size)) by (destruct BODY as [[[W _] _] _]; exact W).
      exact (KONT (Some (p, A, body)) s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 eq_refl FPLE HP' PSO
                  (conj BODY LBODY) AEF' MI' ST' RT' HPR FCL' FSH').
  Qed.
End HookStep.

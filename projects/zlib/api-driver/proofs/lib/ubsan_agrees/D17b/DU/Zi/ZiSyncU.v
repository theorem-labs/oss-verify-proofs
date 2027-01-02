(*                  , zlib 1.4: ZI_SYNC_U, the UBSan image's inflateSync against the HOOKED row
   InflateSync.V14.inflateSync_m (ZiStmt2DU.inflateSync_stmtU), the U twin of                The 1.3.1 text (       
             ) walked the pure row with the reset inlined; at 1.4 the function is 199 instructions (              
   U inflateSync,        ), keeps six registers in a 64-byte frame (the 4-byte search buffer at sp + 12), and CALLS
   inflateReset on a found sync point.
   The walk: the frame; the checks (with UBSan's alignment traps); Z_BUF_ERROR on no input and bits < 8; outside
   SYNC the bit buffer's whole bytes drained (unrolled, up to four) into the stack buffer and searched; the input
   searched (UBSan's pointer tests); then Z_DATA_ERROR, or the call (taken by the hooked reset's strong contract
   ZiReset2UProof.inflateReset_stmtU_cur under ZcLift.zliftD_seq) and the tail (DU/Zi/ZiSyncTailU). The model's cut
   is DP/Zi/ZiSync14P's and the twins' lemmas DP/Zi/ZiSyncFinP's (image-free), the representation's lemmas
   DU/Zi/ZiSyncLemU's / ZiSyncFinU's, the heap side of the posts DU/Zi/ZiSyncPostU's.
   STATEMENT PROVED: [inflateSync_stmtU_ck] = ZiStmt2DU.inflateSync_stmtU ZiRepU.srep_inf with ONE more premise,
   `is_wrap ist = 0 -> is_flags ist = -1` (the     's                it becomes a conjunct of InflateCarReq.CARw
   in a deep round; until then it is named here). Without it the statement is false on the found path (the
   check's tie of the twins, see ZiSyncFinP.sync14_fin_seq). *)
(*           decmapU: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiEndWalkU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiEndWalkUProof. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiLawsU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem ZiApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog InflateCarReq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcLift.            (* zliftD_seq: the call under the row's zliftD *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require HookRawUProof ZiReset2UProof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiSyncLemP ZiSyncFinP ZiSync14P.   (* the image-free lemmas *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiSyncLemU ZiSyncFinU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiSyncTailU ZiSyncPostU.
(*                                  step 3 /      (TEXT-LOCAL, proof only; for          ):         's LiaFastL as the
   LAST import (Require only, so its export hint stays out) and lia redefined LOCALLY to its lia_fast (never weaker:
   it ends with Zify.zify; xlia zchecker). The Ltac profile (u14) put ~90% of every slow zstep in the stepper's own lia
   (transport_chunks_sc), 85% of it in Zify's Z.div_mod_to_equations over the context *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                           step 1 (proof only; for          ) *)
(*                                  speed (proof only; for          's G11): [dlia] = lia first WITHOUT the context's
   disjunctions, iffs and (non-negation) implications; lia itself is the fallback, so every goal lia proved is still
   proved. No Section hypothesis of this file (Section SyncU has only Context {rc}) is touched *)
Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].

(** hide a hypothesis from the stepper's disjointness checks (lia splits on every disjunction and mod in context) *)
Local Ltac hidec H := let T := type of H in change (hide T) in H.
Local Ltac tclear H := try clear H.

Section SyncU.
  Context {rc : runConstT}.

  (** ZiStmt2DU.inflateSync_stmtU ZiRepU.srep_inf, its text, with the premise the lead ruled into CARw (the last
      premise, CKTIE) *)
  Definition inflateSync_stmtU_ck : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv inp no ao : Z) (errv : word) (inb : list Z) (z : zstrm)
           (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->
      InflateCarReq.CARw ist ->
      InflateInvW.WCL ist -> is_bits ist < 40 ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      zi_cursors m pv inp (ZIface.zlength inb) no ao ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> ZIface.zlength inb < 2^32 ->
      (forall a, inp <= a < inp + ZIface.zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rclient_range LB (bv_unsigned sp) inp (ZIface.zlength inb) ->
      inp + ZIface.zlength inb <= ab ->
      (is_wrap ist = 0 -> is_flags ist = -1) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ 0 <= zr_consumed zr <= ZIface.zlength inb
                /\ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao
                /\ InflateCarReq.CARq ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATESYNC) fc None m (seg_rom psegs)).

  (** the zliftD of a return (DP/Zc/ZcC2MainP.zliftD_ret, its text) *)
  Lemma zliftD_ret_l : forall {A} (a : A) (d : DS) s Q ms,
    evt psegs (Q (a, d) s) ms -> implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun _ => ZIface.sret a) d) s Q ms.
  Proof.
    intros A a d s Q ms H.
    apply (proj2 (ZcLift.zliftD_unfold psegs raw_malloc raw_free req_fa G0 (fun _ => ZIface.sret a) d a
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) s Q ms eq_refl)).
    change (implM psegs (retD a (sd_alloc_n d (d_alloc_n d))) s Q ms).
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    apply implM_ret. exact H.
  Qed.

  (** the walk's two munches up to the searched state (the drain / search through mX, then the stores of have, next_in,
      avail_in, total_in) in one *)
  Lemma sync_munch_pre : forall (m mX mS : mem) SPz S pv,
    munch [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
    munch [(S + 156, S + 160); (pv, pv + 24)] mX mS ->
    munch [(SPz + -64, SPz); (S, S + 7176); (pv, pv + 112)] m mS.
  Proof.
    intros m mX mS SPz S pv M1 M2. apply (munch_trans _ m mX mS).
    - eapply munch_weaken; [| exact M1]. subfp.
    - eapply munch_weaken; [| exact M2]. subfp.
  Qed.

  Theorem zi_sync_U_ck : ZiReset2UProof.inflateReset_stmtU_cur -> inflateSync_stmtU_ck.
  Proof.
    intros RESET. unfold inflateSync_stmtU_ck.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FRf fc lo ab pv inp no ao errv inb z ist PRE SR CQ CW WC BITS PVAB PVB CUR INB INR INL INAP INRR INAB CKTIE.
    set (L := bmap (d_blocks d) LBL) in *.
    assert (RC : -2^31 <= Z_OK < 2^31 /\ -2^31 <= Z_DATA_ERROR < 2^31) by (unfold Z_OK, Z_DATA_ERROR; dlia).
    pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    destruct (ZiApiU.srep_inf_open_r _ _ _ _ _ _ SR)
      as (st' & S & W & h0 & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    destruct (ZiUpdU.seq_core3 ist st' SQ) as (EMD & ESB & EWB).
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR. unfold ZI_STACK_U in LOSP. unfold ZSTRM_SIZE' in PVAB.
    destruct CUR as (CNI & CAI & CNO & CAO).
    assert (NLT : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).
    (* placement: the z_stream (a block of LB), the state struct (a library block) and the input lie off the frame *)
    pose proof SAt as (_ & _ & SC & SA & _ & RG & BLK & _ & APt & IV).
    pose proof BLK as (GS & _). rewrite ESB in GS.
    assert (IBL : forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LBL)
      by (intros b blk _ Lb; exact (bmap_In _ _ _ _ Lb)).
    destruct (ZiUpdU.struct_blk L LBL ist S GS IBL) as (sb & SBL & SB0 & SB1). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB1.
    assert (SBin : In sb (LB ++ LBL)) by (apply in_or_app; right; exact SBL).
    pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & _).
    destruct PVB as (pb & PBin & PB0 & PB1). unfold ZSTRM_SIZE' in PB1.
    pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP (in_or_app _ _ _ (or_introl PBin))) as (_ & _ & _ & PR4 & _).
    assert (PVF : pv + 112 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= pv) by (left; clear - PB1 PR4 ATL LOSP; dlia).
    assert (INF : inp + ZIface.zlength inb <= bv_unsigned sp - 64 \/ bv_unsigned sp <= inp).
    { destruct INRR as [H|[H|(b & Hb & H1 & H2)]]; [right; dlia| left; clear - H ATL LOSP AL; dlia|].
      pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      left; clear - H2 R4 ATL LOSP; dlia. }
    (* UBSan's tests on next_in: it is not null, and next_in + n does not wrap *)
    assert (INP0 : 0 < inp).
    { destruct INRR as [H|[H|(b & Hb & H1 & H2)]]; [clear - H ATL LOSP AL; dlia| clear - H; dlia|].
      pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (in_or_app _ _ _ (or_introl Hb))) as (R0 & _). clear - H1 R0; dlia. }
    assert (INTOP : inp + ZIface.zlength inb < 2^64) by (clear - INAB AB; dlia).
    assert (SF : S + 7176 <= bv_unsigned sp - 64) by (clear - SB1 BR3 ATL LOSP; dlia).
    assert (PVSa : pv + 112 <= S \/ S + 7176 <= pv) by (destruct APt as (APa & _); unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in APa; exact APa).
    assert (XS : forall a, S <= a < S + 7176 -> fp_blks L (inf_blks ist) a).
    { intros a Ha. apply (ZdLawsU.grant_in L (is_self_blk ist) S ZiRepU.IS_SIZE a);
        [exact GS| apply ZiLawsU.in_inf_self| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; dlia]. }
    (* the representation's footprint (the z_stream and the twin's blocks) is a set of real addresses off the frame *)
    pose proof (@ATOP_hi rc) as AH.
    assert (IBLE : inf_blks st' = inf_blks ist) by (unfold inf_blks; rewrite ESB, EWB; reflexivity).
    assert (FPB : forall a, fp_strm pv a \/ fp_blks L (inf_blks st') a ->
                  0 <= a < 2^64 /\ ~ (bv_unsigned sp - 64 <= a < bv_unsigned sp)).
    { intros a [Ha|(b & blk & Hb & Lb & Ha)].
      - unfold fp_strm, DslZlib.SIZEOF_z_stream in Ha. cbn in Ha. clear - Ha PVF PV0 PVH. dlia.
      - pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP
                      (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Lb)))) as (R0 & _ & _ & R4 & _).
        clear - Ha R0 R4 ATL LOSP AL AH. dlia. }
    (* the twin's core scalars are the model's *)
    pose proof SQ as (CORE & _). unfold InflateIeq.icoreq in CORE.
    injection CORE as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
      Enext Esane Eback Eself.
    assert (BRG : 0 <= is_bits st' < 2^32) by (unfold ZiRepU.isk_ranges in RG; tauto). rewrite Ebits in BRG.
    assert (CKF : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; dlia. }
    (* the cells the early paths read: bits *)
    pose proof (IS6.is6_bits _ _ _ _ SC) as CBITS. cbn [is_bits iset_head] in CBITS. rewrite Ebits in CBITS.
    assert (BTC : rw_cells psegs m (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]) by (eapply ZiUpdU.cell_rw_C4; [exact CBITS| exact WRS| dlia| dlia]).
    pose proof (IS6.is6_have _ _ _ _ SC) as CHAVE. cbn [is_have iset_head] in CHAVE.
    assert (HVC : rw_cells psegs m (S + 156) [C4 (Z_to_bv 64 (is_have st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CHAVE| exact WRS| dlia| dlia]).
    assert (HVR : 0 <= is_have st' < 2^32) by (unfold ZiRepU.isk_ranges in RG; tauto).
    (* the representation across a frame-only change: its blocks and the z_stream are off the frame *)
    assert (SAT_FR : forall (m' : mem) s, munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' ->
              inf_blks s = inf_blks st' -> ZiRepU.srep_inf_at m L HA pv z s S W h0 -> ZiRepU.srep_inf_at m' L HA pv z s S W h0).
    { intros m' s MU' EIB SAs. apply (ZiLawsU.srep_inf_at_frame_gen m m' L HA pv z s S W h0 SAs).
      - intros a Ha. rewrite EIB in Ha. destruct (FPB a (or_intror Ha)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64.
        cbn [outside]. split; [dlia| exact I].
      - pose proof SAs as (ZSs & _). apply (ZdLawsU.zsrep_agree m m' pv S z ZSs). intros x Hx.
        assert (FS : fp_strm pv x) by (unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; dlia).
        destruct (FPB x (or_introl FS)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64. cbn [outside]. split; [dlia| exact I].
      - pose proof SAs as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & WZs) & _).
        eapply ZdLawsU.wr_at_agree; [exact WZs|]. intros x Hx.
        assert (FS : fp_strm pv x) by (unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; dlia).
        destruct (FPB x (or_introl FS)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64. cbn [outside]. split; [dlia| exact I]. }
    (* what the leaves need of the entry, out of the stepper's sight *)
    assert (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)) by exact PRE. clear PRE.
    assert (RESETh : hide ZiReset2UProof.inflateReset_stmtU_cur) by exact RESET. clear RESET.
    hidec CKTIE.
    clear ALLOCINJ LBR SCH AN0 AN1 CFG IDS ERR.
    pose proof (bytes_at_bound psegs m inp (to_bytes inb) INB) as INBB. unfold to_bytes in INBB. rewrite length_map in INBB.
    assert (INBh : hide (bytes_at psegs m inp (to_bytes inb))) by exact INB. clear INB.
    (* the frame (with the 4-byte search buffer); the state's and z_stream's stores get their own munch later *)
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    apply ZiCopyWalkULem.implM_prefix'.
    (* add sp,sp,-64 ; sd ra,56(sp) ; sd s0,48(sp) ; sd s1,40(sp) ; sd s2,32(sp) ; sd s3,24(sp) ; sd s4,16(sp) *)
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    (* li a1,-2 ; beqz a0 ; and a2,a0,7 ; bnez a2 (UBSan's trap) *)
    zstep. zstep. bf B0. zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; dlia). try clear B1.
    (* ld a2,64(a0) zalloc ; beqz ; ld a2,72(a0) zfree ; beqz *)
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    (* ld s1,56(a0) state ; beqz s1 ; and a2,s1,7 ; bnez a2 (UBSan's trap) *)
    zstep. zstep. bf B4. zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; dlia). try clear B5.
    (* ld a2,0(s1) strm ; bne a2,a0 (not taken) *)
    zstep. zstep. bf B6.
    (* lw a2,8(s1) mode ; lui ; add ; addw ; li a4,31 ; bltu a4,a3 (not taken) *)
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by dlia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by dlia. rewrite (ZiEndWalkUProof.mode_ltu_e (is_mode ist)) by dlia. bf B7.
    (* lw a5,8(a0) avail_in ; bnez a5 *)
    zstep. zstep.
    (* both paths that get past the Z_BUF_ERROR test meet at +0x88, differing only in the dead a1 / a3 *)
    match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (BODY : forall x1 x3 : word, (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false ->
                 evt sg Q (MS (bvmap_set (13%bv : reg) x3 (bvmap_set (11%bv : reg) x1 R)) FF
                             (Z_to_bv 64 (addr! (AddrU.f_inflateSync + 0x88))) fcc rv mm ro))
    end.
    { intros x1 x3 NBUF.
      (* lui a1,4 ; addw a3,a1,-173 (SYNC) ; beq a2,a3 (already in SYNC) *)
      zstep. zstep. zstep.
      (* phase B, at +0x1b0: the input search and what follows; memory then represents pre_sync st' (both arms meet
         here; a1 is read back from the state's have; a5 = avail_in as loaded) *)
      match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv _ ?ro) =>
        assert (BODY2 : forall (mX : mem) (g : Z) (y1 y2 y3 y4 y6 y7 yt0 : word) (junkX : list byte),
          munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
          wmono psegs m mX -> mem_inv psegs mX -> stk psegs mX lo (bv_unsigned sp + -64) ->
          rw_cells psegs mX (bv_unsigned sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
          ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0 -> is_have (pre_sync st') = g -> 0 <= g < 2^32 ->
          rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] -> rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] ->
          rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] -> rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] ->
          bytes_at psegs mX inp (to_bytes inb) ->
          evt sg Q (MS (bvmap_set (5%bv : reg) yt0 (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4
                         (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) y1 R)))))))
                       FF (Z_to_bv 64 (addr! (AddrU.f_inflateSync + 0x1b0))) fcc rv mX ro))
      end.
      { intros mX g w1 w2 w3 w4 w6 w7 wt0 junkX MUX WMX MIX STX FRX SAX EGX RGX CNIX CAIX CNOX CAOX INBX.
        (* the have cell, read at once *)
        pose proof SAX as (_ & _ & SCX0 & _ & _ & _ & _ & (WRSX0 & _) & _ & _).
        unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRSX0.
        pose proof (IS6.is6_have _ _ _ _ SCX0) as CHX0. cbn [is_have iset_head] in CHX0. rewrite EGX in CHX0.
        assert (HVX0 : rw_cells psegs mX (S + 156) [C4 (Z_to_bv 64 g)]) by (eapply ZiUpdU.cell_rw_C4; [exact CHX0| exact WRSX0| dlia| dlia]).
        clear CHX0 SCX0 WRSX0.
        (* ld a2,0(a0) next_in ; lw a1,156(s1) have *)
        zstep. zstep.
        assert (NL0 : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).
        (* +0x230, after the search: (G, N) = the input search from g; a1 = got, a2 = next_in, a3 = the count *)
        match goal with |- evt ?sg ?Q (MS ?R2 ?FF _ ?fcc ?rv _ ?ro) =>
          assert (BODY3 : forall G N (u4 u5 u6 u7 ut0 ut1 : word), InflateSync.syncsearch_loop inb g 0 = (G, N) ->
                    0 <= G < 2^32 -> 0 <= N <= ZIface.zlength inb ->
                    evt sg Q (MS (bvmap_set (6%bv : reg) ut1 (bvmap_set (5%bv : reg) ut0 (bvmap_set (17%bv : reg) u7 (bvmap_set (16%bv : reg) u6
                                 (bvmap_set (15%bv : reg) u5 (bvmap_set (14%bv : reg) u4 (bvmap_set (13%bv : reg) (Z_to_bv 64 N)
                                 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 G)) R2))))))))
                               FF (Z_to_bv 64 (addr! (AddrU.f_inflateSync + 0x230))) fcc rv mX ro))
        end.
        { intros G N u4 u5 u6 u7 ut0 ut1 ESS RGG RNN.
          clear HVX0.
          assert (NR32 : 0 <= N < 2^32) by (clear - RNN INL; dlia).
          (* what follows needs none of the entry's other facts (nor the frame-time memory's): out of the stepper's
             side conditions *)
          tclear SR; tclear INAP; tclear INRR; tclear INR; tclear ZST; tclear ZZA; tclear ZZF; tclear ZOP; tclear ISTRM; tclear IMODE;
          tclear SLO; tclear MR; tclear EMD; tclear ESB; tclear EWB; tclear SC; tclear SA; tclear RG; tclear BLK; tclear APt; tclear IV;
          tclear BR0; tclear BR1; tclear BR2; tclear BR3; tclear INF; tclear IBLE; tclear FPB;
          tclear Elast; tclear Ehd; tclear Edmax; tclear Etotal; tclear Ehead; tclear Ewsize; tclear Ewhave; tclear Ewnext;
          tclear Elc; tclear Edc; tclear Enext; tclear Esane; tclear Eback; tclear Eself; tclear CBITS; tclear CHAVE; tclear HVR;
          tclear SAT_FR; tclear INBB; tclear INBh; tclear SAt; tclear CNI; tclear CAI; tclear CNO; tclear CAO; tclear BTC; tclear HVC;
          tclear MU; tclear WM; tclear MI; tclear ST; tclear FR; tclear PV8; tclear S8; tclear HP; tclear IBL; tclear AUX.
          (* the cells the stores read and write, at mX *)
          pose proof SAX as (ZSX & _ & SCX & _ & _ & RGX2 & _ & WRX & _ & _).
          destruct WRX as (WRSX & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRSX.
          pose proof (IS6.is6_have _ _ _ _ SCX) as CHX. cbn [is_have iset_head] in CHX. rewrite EGX in CHX.
          assert (HVX : rw_cells psegs mX (S + 156) [C4 (Z_to_bv 64 g)]) by (eapply ZiUpdU.cell_rw_C4; [exact CHX| exact WRSX| dlia| dlia]).
          pose proof ZSX as (_ & _ & _ & _ & TINX & TOUTX & _).
          assert (TOR : 0 <= zs_total_out z < 2^64).
          { pose proof ZSX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTO & _). exact RTO. }
          clear CHX SCX RGX2 WRSX ZSX.
          assert (MUXh : hide (munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX)) by exact MUX.
          assert (WMXh : hide (wmono psegs m mX)) by exact WMX. clear MUX WMX.
          assert (SAXh : hide (ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0)) by exact SAX. clear SAX.
          pose proof (munch_refl [(S + 156, S + 160); (pv, pv + 24)] mX) as MUB1. pose proof (wmono_refl psegs mX) as WMB1.
          (* sw a1,156(s1) have ; lw a5,8(a0) avail_in ; sll a4,a3,32 ; srl a4,a4,32 ; subw a5,a5,a3 ; add a3,a2,a4 ;
             sw a5,8(a0) avail_in *)
          zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          (* bltu a3,a2: UBSan's next_in + N overflow test (to the trap), not taken *)
          zstep. br_f_by B11 ltac:(rewrite ?land32_small in B11 by dlia; rewrite ?land64_id in B11 by dlia; dlia).
          (* snez a2,a2 ; seqz a5,a3 ; xor a2,a2,a5 ; beqz a2: UBSan's null / non-null test on next_in + N, not taken *)
          zstep. zstep. zstep. zstep.
          rewrite (proj2 (Z.ltb_lt 0 inp)) by dlia. rewrite (land32_small N NR32).
          rewrite (land64_id (inp + N)) by dlia. rewrite (proj2 (Z.ltb_ge (inp + N) 1)) by dlia.
          if_cases B12; [exfalso; vm_compute in B12; discriminate B12|].
          (* ld s2,16(a0) total_in ; sext.w a1,a1 ; add s2,s2,a4 ; li a2,4 ; sd a3,0(a0) next_in ; sd s2,16(a0) total_in *)
          zstep. zstep. zstep. zstep. zstep. zstep.
          (* the total_in cell in ZiSyncLemP's form (the count zero-extended) *)
          (*            was `rewrite <- (land32_small N NR32) in TINX at 1` (2.0 s, setoid rewriting's Proper search);
             the same first occurrence by pattern + eq_rect_r *)
          pattern N at 1 in TINX.
          match type of TINX with ?P _ => apply (fun H : P N => @eq_rect_r Z N P H _ (land32_small N NR32)) in TINX end.
          cbv beta in TINX.
          (* bne a1,a2 *)
          zstep. if_cases KG4; zify_cond KG4.
          - (* got <> 4 (bne taken): li a1,-3 ; j ; mv a0,a1 ; ld ra / s0 .. s4 ; add sp ; ret *)
            zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
            release_frame FRX STX (bv_unsigned sp). zstep. zstep.
            apply evt_done.
            assert (G4 : G <> 4) by (intros E; apply KG4; rewrite E; reflexivity).
            assert (ESm : InflateSync.syncsearch (is_have (pre_sync ist)) inb = (G, N))
              by (unfold InflateSync.syncsearch; rewrite <- (pre_sync_have ist st' SQ), EGX; exact ESS).
            unfold zliftD. apply ZiCopyWalkULem.implM_getD'. cbv beta.
            rewrite (sync14_miss _ (hooksD req_fa G0) ist inb z _ G N CKF NBUF ESm G4).
            cbv beta iota. cbn [zg_log rev replayD zg_tick].
            apply ZiCopyWalkULem.implM_ret_then. apply ZiCopyWalkULem.implM_modify_ret'. apply evt_done.
            cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
            unfold hide in MUXh, WMXh, PREh, SAXh.
            pose proof (sync_munch_pre m mX _ (bv_unsigned sp) S pv MUXh MUB1) as MUT.
            pose proof (wmono_trans psegs m mX _ WMXh WMB1) as WMT.
            destruct (pre_sync_keep ist) as (_ & _ & _ & _ & _ & _ & ESk & EWk).
            eapply ZiSyncPostU.sync_post_nohook with (S := S) (sb := sb) (pb := pb) (errv := errv);
              [exact PREh| exact SBL| exact SB0| exact SB1| exact XS| exact PBin| exact PB0| exact PB1| exact MUT| exact WMT
              | exact MIX| exact STX| exact (proj2 RC)|].
            unfold sync14_s, sync14_z.
            split; [reflexivity|].
            split; [cbn [is_window_blk iset_have]; rewrite EWk; destruct (is_window_blk ist); reflexivity|].
            split; [unfold inf_blks; cbn [is_window_blk is_self_blk iset_have]; rewrite EWk, ESk; apply Permutation_refl|].
            split.
            { exists (iset_have (pre_sync st') G). split; [split; [apply pre_sync_seq; exact SQ| rewrite !pre_sync_rq; exact RQ]|].
              exists S, W, h0.
              eapply srep_at_have_tinU; [exact SAXh| exact MUB1| exact WMB1| exact RGG| exact NR32| exact HVX| exact CNIX| exact CAIX| exact TINX]. }
            split; [exact RNN|].
            split; [| apply pre_sync_carq; exact CQ].
            unfold zi_cursors. split; [|split; [|split]].
            + exact CNIX.
            + eapply rw_C4_recastU; [exact CAIX| exact (avail_sub_mod _ _ RNN INL)| clear - PV0; dlia| clear - PVH; dlia].
            + exact CNOX.
            + exact CAOX.
          - (* got = 4: flags and total_out saved, the call of inflateReset, then the tail *)
            assert (EG4 : G = 4) by exact (got_eq4 G RGG KG4). subst G.
            unfold hide in SAXh.
            pose proof (srep_at_have_tinU mX _ L HA pv z (pre_sync st') S W h0 4 N _ _ SAXh MUB1 WMB1
                          ltac:(vm_compute; split; [discriminate| reflexivity]) NR32 HVX CNIX CAIX TINX) as SA2.
            match type of MUB1 with munch _ _ ?mm => first [rename mm into mS | set (mS := mm) in *] end.
            remember (iset_have (pre_sync st') 4) as ss4 eqn:Ess4.
            pose proof SA2 as (_ & _ & SC2 & _ & _ & RG2 & _ & WR2 & _ & _).
            destruct WR2 as (WRS2 & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS2.
            pose proof (IS6.is6_flags _ _ _ _ SC2) as CFL. cbn [is_flags iset_head] in CFL.
            match type of CFL with MemRel.cell _ ?mm _ _ _ =>
              assert (FLC : rw_cells psegs mm (S + 28) [C4 (Z_to_bv 64 (is_flags ss4))]) by (eapply ZiUpdU.cell_rw_C4; [exact CFL| exact WRS2| dlia| dlia])
            end.
            assert (RFL : -2^31 <= is_flags ss4 < 2^31) by (unfold ZiRepU.isk_ranges in RG2; tauto).
            assert (EFL : is_flags ss4 = is_flags (pre_sync ist)).
            { rewrite Ess4. cbn [is_flags iset_have].
              destruct (pre_sync_keep ist) as (_ & F1 & _). destruct (pre_sync_keep st') as (_ & F2 & _).
              rewrite F1, F2. exact Eflags. }
            clear CFL SC2 RG2 WRS2.
            assert (SA2h : hide (ZiRepU.srep_inf_at mS L HA pv (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) ss4 S W h0))
              by exact SA2. clear SA2.
            assert (MUB1h : hide (munch [(S + 156, S + 160); (pv, pv + 24)] mX mS)) by exact MUB1.
            assert (WMB1h : hide (wmono psegs mX mS)) by exact WMB1. clear MUB1 WMB1.
            (* lw s3,28(s1) flags ; ld s4,40(a0) total_out ; mv s0,a0 ; jal inflateReset *)
            zstep. rewrite (Stdio_pure.sx32_small (is_flags ss4)) by dlia. zstep. zstep. zstep.
            apply evt_done.
            (* ---- the model: the row's run is the hooked reset's run with the tail's answer ---- *)
            unfold hide in RESETh, PREh, MUXh, WMXh, MUB1h, WMB1h, SA2h, CKTIE.
            assert (ESm : InflateSync.syncsearch (is_have (pre_sync ist)) inb = (4, N))
              by (unfold InflateSync.syncsearch; rewrite <- (pre_sync_have ist st' SQ), EGX; exact ESS).
            destruct (pre_sync_keep ist) as (_ & EFk & EWRk & ECk & _ & EWbk & ESk & EWk).
            assert (CK2 : Inflate.inflateStateCheck (sync14_s ist 4) = false) by exact (pre_sync_ck ist).
            assert (WN2 : is_wbits (sync14_s ist 4) = 0 -> is_window_blk (sync14_s ist 4) = None).
            { unfold sync14_s. cbn [is_wbits is_window_blk iset_have]. rewrite EWbk, EWk. intros W0. exact (proj2 (proj2 (WC W0))). }
            destruct (sync14_reset_run (sync14_s ist 4) (sync14_z z N) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) CK2 WN2)
              as (s3m & z3 & g3 & ER & EGS & EGC & WN3).
            assert (EG3 : g3 = mkG (zg_tick g3) (d_sched32 d) (d_cfg d) (zg_log g3)).
            { revert EGS EGC. destruct g3 as [tk sc cf lg]. cbn. intros EGS EGC. rewrite EGS, EGC. reflexivity. }
            pose proof (sync14_hit ist inb z N _ s3m z3 Z_OK g3 CKF NBUF ESm ER WN3) as EH.
            (* ---- the memory at the call ---- *)
            pose proof (sync_munch_pre m mX mS (bv_unsigned sp) S pv MUXh MUB1h) as MUT.
            pose proof (wmono_trans psegs m mX mS WMXh WMB1h) as WMT.
            assert (SQ2 : InflateIeq.SEQ (sync14_s ist 4) ss4) by (rewrite Ess4; apply pre_sync_seq; exact SQ).
            assert (RQ2 : ZiSeqR.rqp ss4 = ZiSeqR.rqp (sync14_s ist 4))
              by (rewrite Ess4; unfold sync14_s; rewrite !pre_sync_rq; exact RQ).
            assert (ECH2 : is_check ss4 = is_check st').
            { rewrite Ess4. cbn [is_check iset_have]. destruct (pre_sync_keep st') as (_ & _ & _ & EC & _). exact EC. }
            assert (USPc : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64).
            { pose proof (bv_unsigned_in_range _ sp) as R. change (bv_modulus 64) with (2^64) in R.
              rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small.
              clear - R ATL LOSP AL. dlia. }
            (* ---- ONE zliftD from two: the reset's own, then the tail's return ---- *)
            eapply (ZcLift.zliftD_seq psegs raw_malloc raw_free req_fa G0
                      (fun hk => InflateSync.inflateResetH_m hk (sync14_s ist 4) (sync14_z z N))
                      (fun _ _ => ZIface.sret (sync14_fin (is_flags (pre_sync ist)) s3m,
                                               ZIface.mkZRet N [] (sync14_zfin (sync14_z z N) z3) Z_OK))
                      (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d
                      (s3m, z3, Z_OK) g3 _ (zg_tick g3) []).
            + exact ER.
            + cbn [app]. rewrite <- EG3. exact EH.
            + reflexivity.
            + (* the call: the hooked reset's strong contract at the searched representation *)
              eapply RESETh with (s' := ss4) (S := S) (W := W) (h := h0).
              * eapply (ZiSyncPostU.sync_pre_call d st LB LBL m mS errv ra sp tp _ fc lo ab pv S sb pb PREh SBL SB0 SB1 PBin PB0 PB1
                          MUT WMT MIX STX).
                vm_compute. reflexivity.
              * exact SQ2.
              * exact RQ2.
              * exact SA2h.
              * unfold sync14_s. apply pre_sync_carq. exact CQ.
              * unfold sync14_s. apply pre_sync_carw. exact CW.
              * unfold ZSTRM_SIZE'. exact PVAB.
              * exists pb. unfold ZSTRM_SIZE'. exact (conj PBin (conj PB0 PB1)).
            + (* the reset returned: its post, then the tail *)
              intros d1 st1 ms1 POST1. cbv beta iota zeta in POST1.
              destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv'
                                 & nb & NL & fr & LBL' & -> & FRM' & RCr & ED1 & TK1 & NBR & ND1 & LBRn & LBR' & FRL & HP3 & SO3 & AEF3
                                 & MI3 & ST3 & ERR3 & AUX3 & PR3 & ENB & EFR & PERM3
                                 & (st3 & W3 & h3 & (SQ3 & RQ3) & SAt3 & ECH3) & CQ3 & CK3).
              rewrite USPc in ST3, PR3.
              apply zliftD_ret_l.
              rewrite (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.MState.ret_pc_even (symaddr ((AddrU.f_inflateSync + 0x28c)%Z)) ltac:(dlia) eq_refl).
              (* the facts of the reset's result the tail and the post need (its representation comes opened at S) *)
              destruct (sync14_reset_facts (sync14_s ist 4) (sync14_z z N) _ s3m z3 Z_OK g3 CK2 ER) as (NX3 & ECK3s).
              assert (ECK3 : is_check s3m = is_check ist)
                by (rewrite ECK3s; unfold sync14_s; cbn [is_check iset_have]; exact ECk).
              pose proof SAt3 as (ZSr3 & _ & _ & _ & _ & RG3 & BLK3 & _ & APt3 & IV3).
              pose proof BLK3 as (GS3 & _).
              assert (IBL3 : forall b blk, In b (inf_blks st3) -> bmap (d_blocks d1) (NL ++ LBL') b = Some blk -> In blk (NL ++ LBL'))
                by (intros b blk _ Lb; exact (bmap_In _ _ _ _ Lb)).
              destruct (ZiUpdU.struct_blk _ (NL ++ LBL') st3 S GS3 IBL3) as (sb3 & SBL3 & SB30 & SB31). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB31.
              assert (WZ3 : is_wbits st3 = 0 -> W3 = 0).
              { intros W0. destruct IV3 as (_ & _ & _ & WE & _). apply WE.
                destruct (ZiUpdU.seq_core3 s3m st3 SQ3) as (_ & _ & EWB3). rewrite EWB3.
                apply WN3. pose proof SQ3 as (CORE3 & _). unfold InflateIeq.icoreq in CORE3.
                injection CORE3 as _ _ _ _ _ _ _ _ Ewb3 _ _ _ _ _ _ _ _ _ _ _ _. rewrite <- Ewb3. exact W0. }
              (* the frame across the call: client memory above the callee's stack, outside its footprint *)
              assert (FR3 : rw_cells psegs m3 (bv_unsigned sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
              { eapply rpres_rw_cells; [exact PR3| exact FRX| left; cbn [cells_size csize]; dlia|].
                cbn [cells_size csize]. intros a Ha [Xa|Xa].
                - unfold fp_strm, DslZlib.SIZEOF_z_stream in Xa. cbn in Xa. clear - Ha Xa PVF. dlia.
                - destruct Xa as (b & blk & Hb & Lb & Hab).
                  pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk
                                (proj1 PREh) (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Lb)))) as (R0 & _ & _ & R4 & _).
                  clear - Ha Hab R0 R4 ATL LOSP AL. dlia. }
              (* the cursors across the call (cur_keep) *)
              pose proof (ZiReset2UProof.cur_keep_cursors mS pv m3 CK3) as CURK.
              assert (CUR2 : zi_cursors mS pv (inp + N) (ZIface.zlength inb - N) no ao).
              { unfold zi_cursors. split; [|split; [|split]].
                - exact CNIX.
                - eapply rw_C4_recastU; [exact CAIX| exact (avail_sub_mod _ _ RNN INL)| clear - PV0; dlia| clear - PVH; dlia].
                - exact CNOX.
                - exact CAOX. }
              pose proof (CURK _ _ _ _ CUR2) as (CNI3 & CAI3 & CNO3 & CAO3).
              (* ---- the tail: ZiSyncTailU, from the reset's return to the ret ---- *)
              eapply (ZiSyncTailU.sync_tail14U _ m3 _ HA pv S W3 h3 lo (is_flags ss4) z3 st3 FR' fc' ra sp gp tp
                        t0' t1' t2' s0 s1 _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' _ _ junkX
                        SAt3 MI3 ST3 FR3 ATL ltac:(clear - LOSP; dlia) ltac:(clear - SF; dlia) ltac:(clear - PVF; dlia) WZ3 RFL).
              intros mF msF -> MUF WMF MIF STF SAF.
              (* the answer's stream: the searched totals put back *)
              assert (ETI : bv_unsigned (Z_to_bv 64 (zs_total_in z + N)) = zs_total_in (sync14_z z N))
                by (pose proof (tin_wrap (zs_total_in z) N NR32) as T; rewrite (land32_small N NR32) in T; rewrite T; reflexivity).
              assert (ETO : bv_unsigned (Z_to_bv 64 (zs_total_out z)) = zs_total_out (sync14_z z N)).
              { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
                rewrite Z.mod_small by exact TOR. reflexivity. }
              rewrite ETI, ETO in SAF.
              (* the twins after the tail: the check's tie is the entry's (CKTIE) *)
              assert (CKT : sync14_w (is_flags ss4) s3m <> 0 -> is_check st3 = is_check s3m).
              { intros WNZ. rewrite ECK3.
                assert (FLN : is_flags ist <> -1).
                { intros E. apply WNZ. unfold sync14_w. rewrite EFL, EFk, E. reflexivity. }
                assert (WRN : is_wrap ist <> 0) by (intros E; exact (FLN (CKTIE E))).
                assert (LCi : InflateIeq.live_check ist = true) by (apply ZSeqSync.live_check_wrap_flags; assumption).
                (* the twin's check: the reset and the search do not write it *)
                pose proof SQ as (_ & CKi & _). specialize (CKi LCi).
                (* the twin's check: the reset's twin keeps the entry twin's (the strong contract), the search's twin
                   keeps st''s *)
                rewrite ECH3, ECH2. exact CKi. }
              assert (SQF : InflateIeq.SEQ (sync14_fin (is_flags ss4) s3m) (sync14_fin (is_flags ss4) st3))
                by (apply sync14_fin_seq; [exact SQ3| exact WN3| exact NX3| exact CKT]).
              rewrite EFL in SQF, SAF.
              assert (SRF : ZiRepU.srep_inf mF (bmap (d_blocks d1) (NL ++ LBL')) HA pv (sync14_zfin (sync14_z z N) z3)
                              (sync14_fin (is_flags (pre_sync ist)) s3m)).
              { exists (sync14_fin (is_flags (pre_sync ist)) st3).
                split; [split; [exact SQF| rewrite !sync14_fin_rq; exact RQ3]|].
                exists S, W3, h3. exact SAF. }
              (* the cursors at the end: the tail's stores miss them *)
              assert (CURF : zi_cursors mF pv (inp + N) (ZIface.zlength inb - N) no ao).
              { unfold zi_cursors. split; [|split; [|split]];
                  (eapply rw_cells_transport; [eassumption| exact MUF| exact WMF| cbn [disjoint_from]; simpl_sizes; dlia]). }
              cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
              eapply (ZiSyncPostU.sync_post_hit d d1 st st1 LB LBL LBL' NL m mS m3 mF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        FR' fc fc' lo ab pv S (bv_unsigned sp + -64) errv errv' ist (sync14_s ist 4) nb fr sb3 pb _
                        t0' t1' t2' (Z_to_bv 64 0) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                        PREh PBin PB0 PB1 XS MUT WMT);
                [ unfold sync14_s, inf_blks; cbn [is_window_blk is_self_blk iset_have]; rewrite EWk, ESk; reflexivity
                | clear; dlia | exact FRM' | exact ED1 | exact TK1 | exact NBR | exact ND1 | exact LBRn | exact LBR' | exact FRL
                | exact HP3 | exact SO3 | exact AEF3 | exact ERR3 | exact AUX3 | exact PR3
                | exact SBL3 | exact SB30 | exact SB31 | exact MUF | exact WMF | exact MIF | exact STF | ].
              split; [exact ENB|].
              split.
              { rewrite EFR. unfold sync14_s, sync14_fin. cbn [is_window_blk iset_have iset_mode iset_wbits iset_wrap iset_flags].
                rewrite EWk. reflexivity. }
              split.
              { unfold sync14_s, sync14_fin, inf_blks in PERM3 |- *.
                cbn [is_window_blk is_self_blk iset_have iset_mode iset_wbits iset_wrap iset_flags] in PERM3 |- *.
                rewrite EWk, ESk in PERM3. exact PERM3. }
              split; [exact SRF|].
              split; [exact RNN|].
              split; [exact CURF|].
              apply sync14_fin_carq. exact CQ3. }
        (* beqz a5 (no input) *)
        zstep. if_cases KA2; zify_cond KA2.
        - (* no input: li a3,0 ; syncsearch of [] *)
          apply (proj1 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))) in KA2.
          assert (IN0 : inb = []) by (apply length_zero_iff_nil; unfold ZIface.zlength in KA2; dlia).
          zstep.
          eapply (BODY3 g 0); [rewrite IN0; reflexivity| exact RGX| dlia].
        - (* li a3,4 ; bgeu a1,a3 (got >= 4) *)
          assert (NZ : ZIface.zlength inb <> 0)
            by (intros E; apply KA2; apply (proj2 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))); exact E).
          zstep. zstep. if_cases KG3; zify_cond KG3.
          + (* got >= 4: syncsearch stops at once ; li a3,0 *)
            apply (proj1 (sx32_ge4 g RGX)) in KG3.
            destruct inb as [|b0 rest0] eqn:EIN; [exfalso; apply NZ; reflexivity|].
            zstep.
            eapply (BODY3 g 0); [cbn [InflateSync.syncsearch_loop]; rewrite (proj2 (Z.ltb_ge g 4)) by dlia; reflexivity| exact RGX| dlia].
          + (* got <= 3: beqz a2 (next_in null: UBSan's trap, not taken) ; li a3,0 ; li a4,0 ; sll a6,a5,32 ; not a5,a2 ;
               srl a6,a6,32 ; li a7,4 ; the loop *)
            assert (G3 : g <= 3) by (destruct (Z_lt_le_dec g 4) as [Hl|Hl]; [dlia| exfalso; apply (proj2 (sx32_ge4 g RGX)) in Hl; dlia]).
            zstep. br_f_by B10 ltac:(rewrite ?land64_id in B10 by dlia; dlia).
            zstep. zstep. zstep. zstep. rewrite (ZBridge.zb_lxor_ones inp) by dlia. zstep. zstep.
            rewrite (zext_sx32 (ZIface.zlength inb)) by dlia. rewrite (Stdio_pure.sx32_small g) by dlia.
            eapply isearch_loopU with (m := mX) (input := inb) (j := 0) (g := g);
              try first [exact INBX| exact INR| exact INL| reflexivity| dlia].
            intros G N y6 y7 ESS. destruct (ss_loop_range _ _ _ _ _ ESS ltac:(dlia)) as (RG4 & RN4).
            rewrite <- (Stdio_pure.sx32_small G) by dlia.
            eapply (BODY3 G N); [exact ESS| dlia| unfold ZIface.zlength in *; rewrite length_skipn in RN4; cbn in RN4; dlia]. }
      destruct (Z.eq_dec (is_mode ist) 16211) as [MSY|MNS].
      - (* already in SYNC: beq taken, on to +0x1b0 *)
        bt B8.
        assert (PSY : pre_sync st' = st') by (unfold pre_sync; rewrite EMD, MSY; reflexivity).
        eapply (BODY2 _ (is_have st')).
        + eapply munch_weaken; [| exact MU]. subfp.
        + exact WM.
        + exact MI.
        + exact ST.
        + exact FR.
        + rewrite PSY. apply (SAT_FR _ st' MU eq_refl SAt).
        + rewrite PSY. reflexivity.
        + clear - HVR. dlia.
        + exact CNI.
        + exact CAI.
        + exact CNO.
        + exact CAO.
        + unfold hide in INBh. apply (bytes_at_agree psegs m _ inp (to_bytes inb) INBh). intros x Hx.
          apply MU. rewrite wa_unsigned by (unfold to_bytes in Hx; rewrite length_map in Hx; unfold ZIface.zlength in *; dlia).
          cbn [outside]. split; [unfold to_bytes in Hx; rewrite length_map in Hx; unfold ZIface.zlength in *; dlia| exact I].
      - (* outside SYNC: the drain and its search *)
        bf B8.
        (* the hold cell; the munch widened to the drain's struct stores (mode, hold / bits, have); the frame's pad split
           so the 4-byte buffer at sp - 52 is four byte cells *)
        pose proof (SAT_FR _ st' MU eq_refl SAt) as SAt0. pose proof SAt0 as (_ & _ & SC0 & _).
        pose proof (IS6.is6_hold _ _ _ _ SC0) as CHOLD. cbn [is_hold iset_head] in CHOLD. rewrite Ehold in CHOLD.
        match type of CHOLD with MemRel.cell _ ?mm _ _ _ =>
          assert (HLC : rw_cells psegs mm (S + 96) [C8 (Z_to_bv 64 (is_hold ist))])
        end.
        { pose proof SAt0 as (_ & _ & _ & _ & _ & _ & _ & (WRS0 & _) & _ & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS0.
          eapply ZiUpdU.cell_rw_C8; [exact CHOLD| exact WRS0| dlia| dlia]. }
        clear CHOLD SC0.
        apply (munch_add_syncU m _ _ _ S) in MU.
        destruct (frame_split12U _ _ _ _ FR) as (p & b4 & b5 & b6 & b7 & LP & FR4). clear FR.
        (* add a1,a1,-193 ; ld a2,96(s1) hold ; lwu a3,104(s1) bits ; li a4,7 ; add a1,a1,20 ; sw a1,8(s1) SYNC ;
           and a1,a3,7 ; srl a2,a2,a1 ; and a1,a3,-8 ; sd a2,96(s1) hold ; sw a1,104(s1) bits *)
        do 6 zstep. do 5 zstep.   (*            was `do 11 zstep` (one sentence, 2.2 s u under LiaFastL) *)
        (* the bit count's whole bytes: n = bits / 8 (0 .. 4, bits < 40), k = bits mod 8; hk = hold >> k, drained to 0 *)
        rewrite (bits_u (is_bits ist)) in * by dlia. rewrite (land_m8 (is_bits ist)) in * by dlia.
        assert (NC : is_bits ist / 8 = 0 \/ is_bits ist / 8 = 1 \/ is_bits ist / 8 = 2 \/ is_bits ist / 8 = 3 \/ is_bits ist / 8 = 4)
          by (Z.div_mod_to_equations; dlia).
        pose proof RG as RG'. unfold ZiRepU.isk_ranges in RG'.
        destruct RG' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & _ & _ & _ & _ & _ & _ & RHB). rewrite Ehold in RH. rewrite Ehold, Ebits in RHB.
        assert (HKE : Z.land (is_hold ist) 18446744073709551615 ≫ Z.land (Z.land (is_bits ist) 7) 63
                      = Z.shiftr (is_hold ist) (is_bits ist mod 8)).
        { rewrite land64_id by dlia. f_equal. change 7 with (Z.ones 3). rewrite Z.land_ones by dlia.
          change 63 with (Z.ones 6). rewrite Z.land_ones by dlia. apply Z.mod_small.
          pose proof (Z.mod_pos_bound (is_bits ist) (2^3) ltac:(dlia)). change (2^6) with 64. change (2^3) with 8 in *. dlia. }
        rewrite HKE in *.
        pose proof (hold_drain0 (is_hold ist) (is_bits ist) (conj (proj1 RH) RHB) (proj1 BRG)) as HK0.
        pose proof (shr_range (is_hold ist) (is_bits ist mod 8) ltac:(dlia) ltac:(pose proof (Z.mod_pos_bound (is_bits ist) 8 ltac:(dlia)); dlia)) as HKR.
        remember (Z.shiftr (is_hold ist) (is_bits ist mod 8)) as hk eqn:Ehk.
        (* what both drained exits (n = 0, n >= 1 through the buffer search) hand to BODY2 *)
        assert (EPS : forall G, fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))) = G ->
                       pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G).
        { intros G EG. rewrite (pre_sync_drain st') by (unfold SYNC; rewrite ?Emode, ?Ebits, ?Ehold; dlia).
          replace (Z.shiftr (is_hold st') (is_bits st')) with 0
            by (rewrite Ehold, Ebits, Z.shiftr_div_pow2 by dlia; symmetry; apply Z.div_small; dlia).
          rewrite Ehold, Ebits, <- Ehk, EG. reflexivity. }
        assert (INBm : forall mD : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD ->
                         bytes_at psegs mD inp (to_bytes inb)).
        { intros mD MUD. unfold hide in INBh. apply (bytes_at_agree psegs m mD inp (to_bytes inb) INBh). intros x Hx.
          unfold to_bytes in Hx. rewrite length_map in Hx.
          assert (NS : ~ (S <= x < S + 7176)).
          { intros Hs. apply (proj2 (INAP x ltac:(clear - Hx; unfold ZIface.zlength; dlia))). apply XS. exact Hs. }
          apply MUD. rewrite wa_unsigned by (clear - Hx INBB; dlia). cbn [outside].
          unfold ZIface.zlength in INF. repeat split; try exact I; clear - Hx INF NS; dlia. }
        assert (WAP : W <> 0 -> forall x, W <= x < W + arr_len (is_window st') -> ~ (bv_unsigned sp + -64 <= x < bv_unsigned sp)).
        { intros WNZ x Hx. pose proof BLK as (_ & GW). unfold ZRepU.ogrant_at, ZRepU.ogrant_at_hz in GW.
          destruct (is_window_blk st') as [wb|] eqn:EWB'; [|exfalso; exact (WNZ GW)].
          apply (proj2 (FPB x (or_intror (ZdLawsU.grant_in L wb W (arr_len (is_window st')) x (inf_blks st') GW
                                            (ZiLawsU.in_inf_win _ _ EWB') Hx)))). }
        (* the rest of the drain needs none of the entry's other facts; every one left in sight costs the stepper's
           side conditions (lia) at each step *)
        tclear SR; tclear HP; tclear AUX; tclear IBL; tclear INAP; tclear INRR; tclear ZST; tclear ZZA; tclear ZZF; tclear ZOP;
        tclear ISTRM; tclear SLO; tclear MR; tclear EMD; tclear ESB; tclear EWB; tclear SC; tclear SA; tclear RG; tclear BLK; tclear APt;
        tclear IV; tclear BR0; tclear BR1; tclear BR2; tclear BR3; tclear INF; tclear IBLE; tclear FPB;
        tclear Elast; tclear Ehd; tclear Edmax; tclear Etotal; tclear Ehead; tclear Ewsize; tclear Ewhave; tclear Ewnext;
        tclear Elc; tclear Edc; tclear Enext; tclear Esane; tclear Eback; tclear Eself; tclear CBITS; tclear CHAVE; tclear HVR;
        tclear SAT_FR; tclear INBB; tclear INBh; tclear SAt0; tclear HKE; tclear MNS; tclear PV8; tclear S8.
        (* the drained paths meet at +0x150 with the n bytes in the buffer, hold and bits drained to 0; a3 = n *)
        match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv _ ?ro) =>
          assert (BODYD : forall (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a4v : word),
            1 <= nn <= 4 -> nn = is_bits ist / 8 ->
            munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD ->
            wmono psegs m mD -> mem_inv psegs mD -> stk psegs mD lo (bv_unsigned sp + -64) ->
            rw_cells psegs mD (bv_unsigned sp + -64) [CB 12 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
            bytes_at psegs mD (bv_unsigned sp + -52) (to_bytes (drain_bytes hk (Z.to_nat nn))) ->
            rw_cells psegs mD (S + 8) [C4 (Z_to_bv 64 16211)] -> rw_cells psegs mD (S + 96) [C8 (Z_to_bv 64 0)] ->
            rw_cells psegs mD (S + 104) [C4 (Z_to_bv 64 0)] -> rw_cells psegs mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] ->
            rw_cells psegs mD (pv + 0) [C8 (Z_to_bv 64 inp)] -> rw_cells psegs mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] ->
            rw_cells psegs mD (pv + 24) [C8 (Z_to_bv 64 no)] -> rw_cells psegs mD (pv + 32) [C4 (Z_to_bv 64 ao)] ->
            evt sg Q (MS (bvmap_set (14%bv : reg) a4v (bvmap_set (13%bv : reg) (Z_to_bv 64 nn) (bvmap_set (12%bv : reg) a2v
                           (bvmap_set (11%bv : reg) a1v R)))) FF (Z_to_bv 64 (addr! (AddrU.f_inflateSync + 0x150))) fcc rv mD ro))
        end.
        { intros mD nn c4 c5 c6 c7 a1v a2v a4v NN NNb MUD WMD MID STD FRD BUFD IMD HLD BTD HVD CNID CAID CNOD CAOD.
          tclear MU; tclear WM; tclear MI; tclear ST; tclear FR4; tclear IMODE; tclear HLC; tclear BTC; tclear HVC;
          tclear CNI; tclear CAI; tclear CNO; tclear CAO.
          (* li a4,0 ; li a1,0 ; add a2,s1,156 ; sw zero,156(s1) have ; add a5,sp,12 ; li a6,4 *)
          zstep. zstep. zstep. zstep. zstep. zstep.
          (* the buffer's search, +0x168 .. +0x1a4, then +0x1a8 *)
          set (bl := drain_bytes hk (Z.to_nat nn)) in *.
          assert (BLL : ZIface.zlength bl = nn) by (unfold bl; rewrite drain_bytes_len; apply Z2Nat.id; dlia).
          rewrite <- BLL.
          eapply bsearch_loopU with (B := bv_unsigned sp + -52) (bl := bl) (j := 0) (g := 0);
            try first [exact MID| exact BUFD| (unfold bl; apply drain_bytes_range)| reflexivity| dlia].
          intros G N y5 y6 ESS. change (skipn (Z.to_nat 0) bl) with bl in ESS.
          destruct (ss_loop_range _ _ _ _ _ ESS ltac:(dlia)) as (RG4 & _).
          (* sw a1,0(a2) have ; lw a5,8(a0) *)
          zstep. zstep.
          assert (EG : fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))) = G)
            by (rewrite <- NNb; fold bl; unfold InflateSync.syncsearch; rewrite ESS; reflexivity).
          eapply (BODY2 _ G).
          + exact MUD.
          + exact WMD.
          + exact MID.
          + exact STD.
          + exact (frame_join12U _ _ _ _ _ _ _ _ LP FRD).
          + rewrite (EPS G EG). eapply (srep_at_drainU m _ L HA pv z st' S W h0 (bv_unsigned sp) G SAt MUD WMD SF PVF WAP); first [dlia| eassumption].
          + rewrite (EPS G EG). reflexivity.
          + dlia.
          + exact CNID.
          + exact CAID.
          + exact CNOD.
          + exact CAOD.
          + exact (INBm _ MUD). }
        (* bgeu a4,a3 (no whole byte: bits < 8) *)
        zstep.
        destruct NC as [N0|[N1|[N2|[N3|N4]]]].
        + (* n = 0: li a1,0 ; add a2,s1,156 ; sw zero,156(s1) have ; j ; sw a1,0(a2) have ; lw a5,8(a0) *)
          rewrite N0 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [| exfalso; clear - KD N0 BRG; Z.div_mod_to_equations; dlia].
          zstep. zstep. zstep. zstep. zstep. zstep.
          change (8 * 0) with 0 in HK0. rewrite Z.shiftr_0_r in HK0. rewrite HK0 in HLC.
          assert (EG : fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat 0))) = 0) by reflexivity.
          eapply (BODY2 _ 0).
          * exact MU.
          * exact WM.
          * eassumption.
          * eassumption.
          * exact (frame_join12U _ _ _ _ _ _ _ _ LP FR4).
          * rewrite (EPS 0 EG). eapply (srep_at_drainU m _ L HA pv z st' S W h0 (bv_unsigned sp) 0 SAt MU WM SF PVF WAP); first [dlia| eassumption].
          * rewrite (EPS 0 EG). reflexivity.
          * dlia.
          * eassumption.
          * eassumption.
          * eassumption.
          * eassumption.
          * exact (INBm _ MU).
        + (* n = 1 *)
          rewrite N1 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N1 BRG; Z.div_mod_to_equations; dlia|].
          (* sb a2,12(sp) *)
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          (* srl a3,a2,8 ; addw a4,a1,-8 ; sd a3,96(s1) hold ; sw a4,104(s1) bits ; beqz a4 (taken) *)
          zstep. zstep. zstep. zstep. zstep. if_cases KL; [| exfalso; vm_compute in KL; discriminate KL].
          (* li a3,1 ; j *)
          zstep. zstep.
          change (8 * 1) with 8 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 1 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 1); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 1) with 1%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). exact BUF.
        + (* n = 2 *)
          rewrite N2 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N2 BRG; Z.div_mod_to_equations; dlia|].
          (* round 1: sb a2,12(sp) ; srl a3,a2,8 ; addw a4,a1,-8 ; sd a3,96(s1) ; sw a4,104(s1) ; beqz a4 (not taken) *)
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL; [exfalso; vm_compute in KL; discriminate KL|].
          (* round 2: sb a3,13(sp) ; srl a3,a2,16 ; addw a4,a1,-16 ; sd a3,96(s1) ; sw a4,104(s1) ; beqz a4 (taken) *)
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL2; [| exfalso; vm_compute in KL2; discriminate KL2].
          (* li a3,2 ; j *)
          zstep. zstep.
          change (8 * 2) with 16 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 2 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 2); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 2) with 2%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia. exact BUF.
        + (* n = 3 *)
          rewrite N3 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N3 BRG; Z.div_mod_to_equations; dlia|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL; [exfalso; vm_compute in KL; discriminate KL|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL2; [exfalso; vm_compute in KL2; discriminate KL2|].
          (* round 3: sb a3,14(sp) ; srl a3,a2,24 ; addw a4,a1,-24 ; sd a3,96(s1) ; sw a4,104(s1) ; beqz a4 (taken) *)
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL3; [| exfalso; vm_compute in KL3; discriminate KL3].
          (* li a3,3 *)
          zstep.
          change (8 * 3) with 24 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 3 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 3); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 3) with 3%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia. exact BUF.
        + (* n = 4 *)
          rewrite N4 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N4 BRG; Z.div_mod_to_equations; dlia|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL; [exfalso; vm_compute in KL; discriminate KL|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL2; [exfalso; vm_compute in KL2; discriminate KL2|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL3; [exfalso; vm_compute in KL3; discriminate KL3|].
          (* round 4: sb a3,15(sp) ; srl a2,a2,32 ; addw a1,a1,-32 ; sd a2,96(s1) ; sw a1,104(s1) ; bnez a1 (UBSan's
             bound on the 4-byte buffer: not taken) *)
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL4; [exfalso; vm_compute in KL4; discriminate KL4|].
          (* li a3,4 ; j *)
          zstep. zstep.
          change (8 * 4) with 32 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 4 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 4); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 4) with 4%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia. exact BUF. }
    if_cases KA; zify_cond KA.
    - (* avail_in <> 0 *)
      eapply BODY. apply andb_false_iff. left. apply Z.eqb_neq. intros E. apply KA. apply (proj2 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))). exact E.
    - (* avail_in = 0: lw a1,104(s1) bits ; li a3,8 ; bgeu a1,a3 *)
      assert (NL0 : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).
      apply (proj1 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))) in KA.
      zstep. rewrite (Stdio_pure.sx32_small (is_bits ist)) by dlia. zstep. zstep.
      destruct (Z_lt_le_dec (is_bits ist) 8) as [B8|B8].
      + bf B9.
        (* li a1,-5 ; j ; mv a0,a1 ; ld ra / s0 .. s4 ; add sp ; ret *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST (bv_unsigned sp). zstep. zstep.
        apply evt_done.
        assert (BUFT : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = true)
          by (rewrite KA, (proj2 (Z.ltb_lt _ _) B8); reflexivity).
        unfold zliftD. apply ZiCopyWalkULem.implM_getD'. cbv beta.
        rewrite (sync14_buf _ (hooksD req_fa G0) ist inb z _ CKF BUFT).
        cbv beta iota. cbn [zg_log rev replayD zg_tick].
        apply ZiCopyWalkULem.implM_ret_then. apply ZiCopyWalkULem.implM_modify_ret'. apply evt_done.
        cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
        unfold hide in PREh.
        eapply ZiSyncPostU.sync_post_nohook with (S := S) (sb := sb) (pb := pb) (errv := errv);
          [exact PREh| exact SBL| exact SB0| exact SB1| exact XS| exact PBin| exact PB0| exact PB1
          | eapply munch_weaken; [| exact MU]; subfp| exact WM| exact MI| exact ST| unfold Z_BUF_ERROR; dlia|].
        split; [reflexivity|].
        split; [destruct (is_window_blk ist); reflexivity|].
        split; [apply Permutation_refl|].
        split.
        { exists st'. split; [exact (conj SQ RQ)|]. exists S, W, h0. exact (SAT_FR _ st' MU eq_refl SAt). }
        split; [dlia|].
        split; [rewrite Z.add_0_r, Z.sub_0_r; exact (conj CNI (conj CAI (conj CNO CAO)))| exact CQ].
      + bt B9. eapply BODY. apply andb_false_iff. right. apply Z.ltb_ge. dlia.
  Qed.

  (** the reset's strong contract discharged from the raw free's statement *)
  Theorem zi_sync_U_ck_ok : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_iface.rfree_stmt -> inflateSync_stmtU_ck.
  Proof. intros FREE. exact (zi_sync_U_ck (ZiReset2UProof.zi_resetH_cur_ok FREE)). Qed.

  (**                   (the CARw package, TEAM BOARD       ): with CARw's third conjunct
      (`Z.land (is_wrap s) 3 = 0 -> is_flags s = -1`) the named premise is the carrier's, and the statement is the
      lead's ZiStmt2DU.inflateSync_stmtU itself *)
  Theorem zi_sync_U : ZiReset2UProof.inflateReset_stmtU_cur -> ZiStmt2DU.inflateSync_stmtU ZiRepU.srep_inf.
  Proof.
    intros RESET. pose proof (zi_sync_U_ck RESET) as K. unfold inflateSync_stmtU_ck in K.
    unfold ZiStmt2DU.inflateSync_stmtU. intros. eapply K; try eassumption.
    intros W0.
    match goal with H : InflateCarReq.CARw _ |- _ => apply (proj2 (proj2 H)) end. rewrite W0. reflexivity.
  Qed.

  Theorem zi_sync_U_ok : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_iface.rfree_stmt ->
    ZiStmt2DU.inflateSync_stmtU ZiRepU.srep_inf.
  Proof. intros FREE. exact (zi_sync_U (ZiReset2UProof.zi_resetH_cur_ok FREE)). Qed.
End SyncU.

(* TRIAL RE-CUT,        (seat of             , on loan to             ),             the OLD-to-NEW change of                 in       's package               (TABS as CARw's fourth conjunct) applied to this original-world twin                      (         in             's trial tree tv1) and nothing else. TRIAL BYTES: the moving tool's output is of record when it exists. UNREAD. *)
(*                  , zlib 1.4: ZI_SYNC_P, the plain image's inflateSync against the HOOKED row
   InflateSync.V14.inflateSync_m (ZiStmt2DP.inflateSync_stmtP). The 1.3.1 text (mmap-port           ) walked 181
   instructions against the pure row with the reset inlined; at 1.4 the function is 163 instructions (              
   P inflateSync, inflate+0x1c0c), keeps seven registers in a 64-byte frame, and CALLS inflateReset on a found sync point.
   The walk: the checks; Z_BUF_ERROR on no input and bits < 8; outside SYNC the bit buffer's whole bytes drained
   into the 4-byte stack buffer and searched; the input searched; then Z_DATA_ERROR, or the call (taken by the
   hooked reset's strong contract ZiReset2PProof.inflateReset_stmtP_cur under ZcLift.zliftD_seq) and the tail
   (DP/Zi/ZiSyncTailP). The model's cut is DP/Zi/ZiSync14P's, the twins' and the representation's lemmas
   DP/Zi/ZiSyncFinP's, the heap side of the posts DP/Zi/ZiSyncPostP's.
   STATEMENT PROVED: [inflateSync_stmtP_ck] = ZiStmt2DP.inflateSync_stmtP ZiRepP.srep_inf with ONE more premise,
   `is_wrap ist = 0 -> is_flags ist = -1` (the     's                it becomes a conjunct of InflateCarReq.CARw
   in a deep round; until then it is named here). Without it the statement is false on the found path (the
   check's tie of the twins, see ZiSyncFinP.sync14_fin_seq). *)
(*                      (      G10, r2): decimal addresses: 5 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 5 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols). *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* bf / bt, apart_of_pointwise, rclient_range_statics *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiReset2RepP ZiReset2KitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog InflateCarReq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift.            (* zliftD_seq: the call under the row's zliftD *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawPProof ZiReset2PProof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiSyncLemP ZiSyncFinP ZiSync14P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncTailP ZiSyncPostP.

(** hide a hypothesis from the stepper's disjointness checks (lia splits on every disjunction and mod in context) *)
Local Ltac hidec H := let T := type of H in change (hide T) in H.
Local Ltac tclear H := try clear H.

(*                      (           ,            ; FOR G10: speed only, statements / Requires unchanged; the method of
            's DU twins,                                         ): step 1, and dlia = lia without the context's
   disjunctions / iffs / implications first, lia itself as the fallback; flia = the pruned lia alone for `try` side goals.
   The file's Section has no hypotheses (only Context rc), so no closed arity can change. *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac clear_disj := repeat match goal with
  | H : _ \/ _ |- _ => clear H | H : _ <-> _ |- _ => clear H
  | H : ?A -> ?B |- _ => lazymatch B with False => fail | _ => idtac end;
      lazymatch type of A with Prop => idtac | _ => fail end; lazymatch type of B with Prop => idtac | _ => fail end;
      clear H end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].
Local Ltac flia := solve [ clear_disj; lia ].
(* end of the           speed block *)

Section SyncP.
  Context {rc : runConstT}.

  (** ZiStmt2DP.inflateSync_stmtP ZiRepP.srep_inf, its text, with the premise the lead ruled into CARw (the last
      premise, CKTIE) *)
  Definition inflateSync_stmtP_ck : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv inp no ao : Z) (errv : word) (inb : list Z) (z : zstrm)
           (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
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
      (is_wrap ist = 0 -> is_flags ist = -1) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ 0 <= zr_consumed zr <= ZIface.zlength inb
                /\ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao
                /\ InflateCarReq.CARq ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATESYNC) fc None m (seg_rom psegs)).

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

    (**           speed (    , FOR G10): a region of the proof below from its B3 cut, as a Section lemma with its own Qed *)
    Lemma zsync_after_search :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (SR : ZiRepP.srep_inf m L HA pv z ist),
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (CNI : rw_cells psegs m0 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (INAP : ∀ a : Z, inp <= a < inp + ZIface.zlength inb → ¬ DslSpec.LibRepP.fp_strm pv a ∧ ¬ DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (INRR : rclient_range LB (bv_unsigned sp) inp (ZIface.zlength inb)),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m0),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (S W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (ZST : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)]),
      forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)]),
      forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (ISTRM : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv)]),
      forall (IMODE : rw_cells psegs m0 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))]),
      forall (WRS : wr_at psegs m0 S 7176),
      forall (S8 : S mod 8 = 0),
      forall (SLO : 0 < S ∧ (S + 7176 <= AddrP.img_lo ∨ AddrP.img_hi <= S)),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PV8 : pv mod 8 = 0),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (MR : 16180 <= is_mode ist <= 16211),
      forall (EMD : is_mode st' = is_mode ist),
      forall (ESB : is_self_blk st' = is_self_blk ist),
      forall (EWB : is_window_blk st' = is_window_blk ist),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (SC : IS6P.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h0)),
      forall (SA : IS6P.is6_arrays m S st'),
      forall (RG : ZiRepP.isk_ranges st'),
      forall (BLK : ZiRepP.isk_blocks_hz ZRepP.HOOK_HDR L st' S W),
      forall (APt : ZiRepP.isk_apart pv S W st'),
      forall (IV : ZiRepP.isk_inv st' S W),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (IBL : ∀ (b : N) (blk : block), In b (inf_blks ist) → L b = Some blk → In blk LBL),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (BR0 : 0 < blk_addr sb),
      forall (BR1 : blk_addr sb mod 16 = 0),
      forall (BR2 : 0 <= blk_size sb),
      forall (BR3 : blk_addr sb + blk_size sb <= ATOP),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (INF : inp + ZIface.zlength inb <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= inp),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (IBLE : inf_blks st' = inf_blks ist),
      forall (FPB : ∀ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks st') a → 0 <= a < 2 ^ 64 ∧ ¬ bv_unsigned sp + -64 <= a < bv_unsigned sp),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Elast : is_last st' = is_last ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Ehd : is_havedict st' = is_havedict ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Edmax : is_dmax st' = is_dmax ist),
      forall (Etotal : is_total st' = is_total ist),
      forall (Ehead : is_head st' = is_head ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewsize : is_wsize st' = is_wsize ist),
      forall (Ewhave : is_whave st' = is_whave ist),
      forall (Ewnext : is_wnext st' = is_wnext ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (Elc : is_lencode st' = is_lencode ist),
      forall (Edc : is_distcode st' = is_distcode ist),
      forall (Enext : is_next st' = is_next ist),
      forall (Esane : is_sane st' = is_sane ist),
      forall (Eback : is_back st' = is_back ist),
      forall (Eself : is_self_blk st' = is_self_blk ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (CBITS : MemRel.cell psegs m (S + 104) 4 (is_bits ist)),
      forall (BTC : rw_cells psegs m0 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (CHAVE : MemRel.cell psegs m (S + 156) 4 (is_have st')),
      forall (HVC : rw_cells psegs m0 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (HVR : 0 <= is_have st' < 2 ^ 32),
      forall (SAT_FR : ∀ (m' : mem) (s : inflate_state), munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' → inf_blks s = inf_blks st' → ZiRepP.srep_inf_at m L HA pv z s S W h0 → ZiRepP.srep_inf_at m' L HA pv z s S W h0),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (INBB : 0 <= inp ∧ inp + Z.of_nat (length inb) <= 2 ^ 64),
      forall (INBh : hide (bytes_at psegs m inp (to_bytes inb))),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0),
      forall (WM : wmono psegs m m0),
      forall (ST : stk psegs m0 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (FR : rw_cells psegs m0 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      forall (mX : mem),
      forall (g : Z),
      forall (w2 w3 w4 w6 w7 : word),
      forall (junkX : list byte),
      forall (MUX : munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX),
      forall (WMX : wmono psegs m mX),
      forall (MIX : mem_inv psegs mX),
      forall (STX : stk psegs mX lo (bv_unsigned sp + -64)),
      forall (FRX : rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (SAX : ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0),
      forall (EGX : is_have (pre_sync st') = g),
      forall (RGX : 0 <= g < 2 ^ 32),
      forall (CNIX : rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAIX : rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNOX : rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAOX : rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INBX : bytes_at psegs mX inp (to_bytes inb)),
      forall (NL0 : 0 <= ZIface.zlength inb),
      ∀ (G N : Z) (u4 u5 u6 u7 ut0 : word), InflateSync.syncsearch_loop inb g 0 = (G, N) → 0 <= G < 2 ^ 32 → 0 <= N <= ZIface.zlength inb → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : BinNums.N → option block) (nb : list (BinNums.N * (bptr * Z))) (fr : list BinNums.N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set 5 ut0 (bvmap_set 17 u7 (bvmap_set 16 u6 (bvmap_set 15 u5 (bvmap_set 14 u4 (bvmap_set 13 (Z_to_bv 64 N) (bvmap_set 11 (sx32 (Z_to_bv 64 G)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (sx32 (Z_to_bv 64 g))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some w7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some w6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 inp)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some w4) (TNode TEmpty (Some t5) TEmpty)))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x1bc)%Z))) fc None mX (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L SR CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 CNI CAI CNO CAO INR INL INAP INRR CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZZA ZZF ZOP ISTRM IMODE WRS S8 SLO SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV GS IBL sb SBL SB0 SB1 SBin BR0 BR1 BR2 BR3 PR4 PVF INF SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh RESETh INBB INBh MU WM ST junk FR B0 B1 x1 x3 NBUF mX g w2 w3 w4 w6 w7 junkX MUX WMX MIX STX FRX SAX EGX RGX CNIX CAIX CNOX CAOX INBX NL0.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
        { intros G N u4 u5 u6 u7 ut0 ESS RGG RNN.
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
          destruct WRX as (WRSX & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in WRSX.
          pose proof (IS6P.is6_have _ _ _ _ SCX) as CHX. cbn [is_have iset_head] in CHX. rewrite EGX in CHX.
          assert (HVX : rw_cells psegs mX (S + 156) [C4 (Z_to_bv 64 g)]) by (eapply ZiKillP.cell_rw_C4; [exact CHX| exact WRSX| dlia| dlia]).
          pose proof ZSX as (_ & _ & _ & _ & TINX & TOUTX & _).
          assert (TOR : 0 <= zs_total_out z < 2^64).
          { pose proof ZSX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTO & _). exact RTO. }
          clear CHX SCX RGX2 WRSX ZSX.
          assert (MUXh : hide (munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX)) by exact MUX.
          assert (WMXh : hide (wmono psegs m mX)) by exact WMX. clear MUX WMX.
          assert (SAXh : hide (ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0)) by exact SAX. clear SAX.
          pose proof (munch_refl [(S + 156, S + 160); (pv, pv + 24)] mX) as MUB1. pose proof (wmono_refl psegs mX) as WMB1.
          (* sw a1,156(s1) have ; lw a4,8(a0) ; sext.w a1,a1 ; ld s3,16(a0) total_in *)
          zstep. zstep. zstep. zstep.
          (* subw a4,a4,a3 ; sll / srl a3 ; add a2,a2,a3 next_in ; add s3,s3,a3 total_in ; li a3,4 ; sd a2,0(a0) ;
             sw a4,8(a0) ; sd s3,16(a0) *)
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          (* bne a1,a3 *)
          zstep. if_cases KG4; zify_cond KG4.
          - (* got <> 4 (bne taken): li a1,-3 ; j ; ld ra / s0 .. s5 ; add sp ; mv a0,a1 ; ret *)
            zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
            release_frame FRX STX (bv_unsigned sp). zstep. zstep. zstep.
            apply evt_done.
            assert (G4 : G <> 4) by (intros E; apply KG4; rewrite E; reflexivity).
            assert (ESm : InflateSync.syncsearch (is_have (pre_sync ist)) inb = (G, N))
              by (unfold InflateSync.syncsearch; rewrite <- (pre_sync_have ist st' SQ), EGX; exact ESS).
            unfold zliftD. apply ZiReset2PProof.implM_getD'. cbv beta.
            rewrite (sync14_miss _ (hooksD req_fa G0) ist inb z _ G N CKF NBUF ESm G4).
            cbv beta iota. cbn [zg_log rev replayD zg_tick].
            apply ZiReset2PProof.implM_ret_then. apply ZiReset2PProof.implM_modify_ret'. apply evt_done.
            cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
            unfold hide in MUXh, WMXh, PREh, SAXh.
            pose proof (sync_munch_pre m mX _ (bv_unsigned sp) S pv MUXh MUB1) as MUT.
            pose proof (wmono_trans psegs m mX _ WMXh WMB1) as WMT.
            destruct (pre_sync_keep ist) as (_ & _ & _ & _ & _ & _ & ESk & EWk).
            eapply ZiSyncPostP.sync_post_nohook with (S := S) (sb := sb) (pb := pb) (errv := errv);
              [exact PREh| exact SBL| exact SB0| exact SB1| exact XS| exact PBin| exact PB0| exact PB1| exact MUT| exact WMT
              | exact MIX| exact STX| exact (proj2 RC)|].
            unfold sync14_s, sync14_z.
            split; [reflexivity|].
            split; [cbn [is_window_blk iset_have]; rewrite EWk; destruct (is_window_blk ist); reflexivity|].
            split; [unfold inf_blks; cbn [is_window_blk is_self_blk iset_have]; rewrite EWk, ESk; apply Permutation_refl|].
            split.
            { exists (iset_have (pre_sync st') G). split; [split; [apply pre_sync_seq; exact SQ| rewrite !pre_sync_rq; exact RQ]|].
              exists S, W, h0.
              eapply srep_at_have_tin; [exact SAXh| exact MUB1| exact WMB1| exact RGG| exact NR32| exact HVX| exact CNIX| exact CAIX| exact TINX]. }
            split; [exact RNN|].
            split; [| apply pre_sync_carq; exact CQ].
            unfold zi_cursors. split; [|split; [|split]].
            + rewrite (land32_small N NR32) in CNIX. exact CNIX.
            + eapply rw_C4_recast; [exact CAIX| exact (avail_sub_mod _ _ RNN INL)| clear - PV0; dlia| clear - PVH; dlia].
            + exact CNOX.
            + exact CAOX.
          - (* got = 4: flags and total_out saved, the call of inflateReset, then the tail *)
            assert (EG4 : G = 4) by exact (got_eq4 G RGG KG4). subst G.
            unfold hide in SAXh.
            pose proof (srep_at_have_tin mX _ L HA pv z (pre_sync st') S W h0 4 N _ _ SAXh MUB1 WMB1
                          ltac:(vm_compute; split; [discriminate| reflexivity]) NR32 HVX CNIX CAIX TINX) as SA2.
            match type of MUB1 with munch _ _ ?mm => first [rename mm into mS | set (mS := mm) in *] end.
            remember (iset_have (pre_sync st') 4) as ss4 eqn:Ess4.
            pose proof SA2 as (_ & _ & SC2 & _ & _ & RG2 & _ & WR2 & _ & _).
            destruct WR2 as (WRS2 & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in WRS2.
            pose proof (IS6P.is6_flags _ _ _ _ SC2) as CFL. cbn [is_flags iset_head] in CFL.
            match type of CFL with MemRel.cell _ ?mm _ _ _ =>
              assert (FLC : rw_cells psegs mm (S + 28) [C4 (Z_to_bv 64 (is_flags ss4))]) by (eapply ZiKillP.cell_rw_C4; [exact CFL| exact WRS2| dlia| dlia])
            end.
            assert (RFL : -2^31 <= is_flags ss4 < 2^31) by (unfold ZiRepP.isk_ranges in RG2; tauto).
            assert (EFL : is_flags ss4 = is_flags (pre_sync ist)).
            { rewrite Ess4. cbn [is_flags iset_have].
              destruct (pre_sync_keep ist) as (_ & F1 & _). destruct (pre_sync_keep st') as (_ & F2 & _).
              rewrite F1, F2. exact Eflags. }
            clear CFL SC2 RG2 WRS2.
            assert (SA2h : hide (ZiRepP.srep_inf_at mS L HA pv (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) ss4 S W h0))
              by exact SA2. clear SA2.
            assert (MUB1h : hide (munch [(S + 156, S + 160); (pv, pv + 24)] mX mS)) by exact MUB1.
            assert (WMB1h : hide (wmono psegs mX mS)) by exact WMB1. clear MUB1 WMB1.
            (* lw s4,28(s1) flags ; ld s5,40(a0) total_out ; mv s0,a0 ; jal inflateReset *)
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
              * eapply (ZiSyncPostP.sync_pre_call d st LB LBL m mS errv ra sp tp _ fc lo ab pv S sb pb PREh SBL SB0 SB1 PBin PB0 PB1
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
              rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even (symaddr ((SymR2P.s_inflateSync + 0x204)%Z)) ltac:(dlia) eq_refl).
              (* the facts of the reset's result the tail and the post need (its representation comes opened at S) *)
              destruct (sync14_reset_facts (sync14_s ist 4) (sync14_z z N) _ s3m z3 Z_OK g3 CK2 ER) as (NX3 & ECK3s).
              assert (ECK3 : is_check s3m = is_check ist)
                by (rewrite ECK3s; unfold sync14_s; cbn [is_check iset_have]; exact ECk).
              pose proof SAt3 as (ZSr3 & _ & _ & _ & _ & RG3 & BLK3 & _ & APt3 & IV3).
              pose proof BLK3 as (GS3 & _).
              assert (IBL3 : forall b blk, In b (inf_blks st3) -> bmap (d_blocks d1) (NL ++ LBL') b = Some blk -> In blk (NL ++ LBL'))
                by (intros b blk _ Lb; exact (bmap_In _ _ _ _ Lb)).
              destruct (struct_blkP _ (NL ++ LBL') st3 S GS3 IBL3) as (sb3 & SBL3 & SB30 & SB31). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SB31.
              assert (WZ3 : is_wbits st3 = 0 -> W3 = 0).
              { intros W0. destruct IV3 as (_ & _ & _ & WE & _). apply WE.
                destruct (ZiKillP.seq_core3 s3m st3 SQ3) as (_ & _ & EWB3). rewrite EWB3.
                apply WN3. pose proof SQ3 as (CORE3 & _). unfold InflateIeq.icoreq in CORE3.
                injection CORE3 as _ _ _ _ _ _ _ _ Ewb3 _ _ _ _ _ _ _ _ _ _ _ _. rewrite <- Ewb3. exact W0. }
              (* the frame across the call: client memory above the callee's stack, outside its footprint *)
              assert (FR3 : rw_cells psegs m3 (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
              { eapply rpres_rw_cells; [exact PR3| exact FRX| left; cbn [cells_size csize]; dlia|].
                cbn [cells_size csize]. intros a Ha [Xa|Xa].
                - unfold fp_strm, DslZlib.SIZEOF_z_stream in Xa. cbn in Xa. clear - Ha Xa PVF. dlia.
                - destruct Xa as (b & blk & Hb & Lb & Hab).
                  pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk
                                (proj1 PREh) (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Lb)))) as (R0 & _ & _ & R4 & _).
                  clear - Ha Hab R0 R4 ATL LOSP AL. dlia. }
              (* the cursors across the call (cur_keep) *)
              pose proof (ZiReset2PProof.cur_keep_cursors mS pv m3 CK3) as CURK.
              assert (CUR2 : zi_cursors mS pv (inp + N) (ZIface.zlength inb - N) no ao).
              { unfold zi_cursors. split; [|split; [|split]].
                - rewrite (land32_small N NR32) in CNIX. exact CNIX.
                - eapply rw_C4_recast; [exact CAIX| exact (avail_sub_mod _ _ RNN INL)| clear - PV0; dlia| clear - PVH; dlia].
                - exact CNOX.
                - exact CAOX. }
              pose proof (CURK _ _ _ _ CUR2) as (CNI3 & CAI3 & CNO3 & CAO3).
              (* ---- the tail: ZiSyncTailP, from the reset's return to the ret ---- *)
              eapply (ZiSyncTailP.sync_tail14 _ m3 _ HA pv S W3 h3 lo (is_flags ss4) z3 st3 FR' fc' ra sp gp tp
                        t0' t1' t2' s0 s1 _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' _ _ junkX
                        SAt3 MI3 ST3 FR3 ATL ltac:(clear - LOSP; dlia) ltac:(clear - SF; dlia) ltac:(clear - PVF; dlia) WZ3 RFL).
              intros mF msF -> MUF WMF MIF STF SAF.
              (* the answer's stream: the searched totals put back *)
              assert (ETI : bv_unsigned (Z_to_bv 64 (zs_total_in z + Z.land N 4294967295)) = zs_total_in (sync14_z z N))
                by (rewrite (tin_wrap (zs_total_in z) N NR32); reflexivity).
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
              assert (SRF : ZiRepP.srep_inf mF (bmap (d_blocks d1) (NL ++ LBL')) HA pv (sync14_zfin (sync14_z z N) z3)
                              (sync14_fin (is_flags (pre_sync ist)) s3m)).
              { exists (sync14_fin (is_flags (pre_sync ist)) st3).
                split; [split; [exact SQF| rewrite !sync14_fin_rq; exact RQ3]|].
                exists S, W3, h3. exact SAF. }
              (* the cursors at the end: the tail's stores miss them *)
              assert (CURF : zi_cursors mF pv (inp + N) (ZIface.zlength inb - N) no ao).
              { unfold zi_cursors. split; [|split; [|split]];
                  (eapply rw_cells_transport; [eassumption| exact MUF| exact WMF| cbn [disjoint_from]; simpl_sizes; dlia]). }
              cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
              eapply (ZiSyncPostP.sync_post_hit d d1 st st1 LB LBL LBL' NL m mS m3 mF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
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
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its BD cut, as a Section lemma with its own Qed *)
    Lemma zsync_drain_buf :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (S : Z),
      forall (m2 : mem),
      forall (CNI : rw_cells psegs m2 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m2 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m2 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m2 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (MI : mem_inv psegs m2),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (WRS : wr_at psegs m2 S 7176),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (BTC : rw_cells psegs m2 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (HVC : rw_cells psegs m2 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
      forall (WM : wmono psegs m m2),
      forall (ST : stk psegs m2 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      forall (BODY2 : ∀ (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte), munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegs m mX → mem_inv psegs mX → stk psegs mX lo (bv_unsigned sp + -64) → rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegs mX inp (to_bytes inb) → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4 (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 g)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fc None mX (seg_rom psegs))),
      forall (p : list byte),
      forall (b4 b5 b6 b7 : byte),
      forall (LP : length p = 4%nat),
      forall (FR4 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 4 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (IMODE : rw_cells psegs m2 (S + 8) [C4 (Z_to_bv 64 16211)]),
      forall (hk : Z),
      forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
      forall (HLC : rw_cells psegs m2 (S + 96) [C8 (Z_to_bv 64 hk)]),
      forall (NC : is_bits ist / 8 = 0 ∨ is_bits ist / 8 = 1 ∨ is_bits ist / 8 = 2 ∨ is_bits ist / 8 = 3 ∨ is_bits ist / 8 = 4),
      forall (RH : 0 <= is_hold ist < 2 ^ 64),
      forall (RHB : is_hold ist < 2 ^ is_bits ist),
      forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
      forall (HKR : 0 <= hk < 2 ^ 64),
      forall (EPS : ∀ G : Z, (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))).1 = G → pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G),
      forall (INBm : ∀ mD : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → bytes_at psegs mD inp (to_bytes inb)),
      forall (WAP : W ≠ 0 → ∀ x : Z, W <= x < W + arr_len (is_window st') → ¬ bv_unsigned sp + -64 <= x < bv_unsigned sp),
      ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a3v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → a2v = Z_to_bv 64 nn → a4v = Z_to_bv 64 0 → munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegs m mD → mem_inv psegs mD → stk psegs mD lo (bv_unsigned sp + -64) → rw_cells psegs mD (bv_unsigned sp + -64) [CB 4 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegs mD (bv_unsigned sp + -60) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegs mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegs mD (S + 96) [C8 (Z_to_bv 64 hk)] → rw_cells psegs mD (S + 104) [C4 (Z_to_bv 64 (is_bits ist))] → rw_cells psegs mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegs mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk0 : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set 14 a4v (bvmap_set 13 a3v (bvmap_set 12 a2v (bvmap_set 11 a1v (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xe4)%Z))) fc None mD (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC NC RH RHB HK0 HKR EPS INBm WAP.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
        { intros mD nn c4 c5 c6 c7 a1v a2v a3v a4v NN NNb A2 A4 MUD WMD MID STD FRD BUFD IMD HLD BTD HVD CNID CAID CNOD CAOD.
          subst a2v a4v.
          tclear MU; tclear WM; tclear MI; tclear ST; tclear FR4; tclear IMODE; tclear HLC; tclear BTC; tclear HVC;
          tclear CNI; tclear CAI; tclear CNO; tclear CAO.
          (* li a3,0 ; li a1,0 ; sd a4,96(s1) hold ; sw zero,104(s1) bits ; add a4,sp,4 ; li a5,4 *)
          zstep. zstep. zstep. zstep. zstep. zstep.
          (* the buffer's search, +0xfc .. +0x138, then +0x144 *)
          set (bl := drain_bytes hk (Z.to_nat nn)) in *.
          assert (BLL : ZIface.zlength bl = nn) by (unfold bl; rewrite drain_bytes_len; apply Z2Nat.id; dlia).
          rewrite <- BLL.
          eapply bsearch_loop with (B := bv_unsigned sp + -60) (bl := bl) (j := 0) (g := 0);
            try first [exact MID| exact BUFD| (unfold bl; apply drain_bytes_range)| reflexivity| dlia].
          intros G N y5 y17 ESS. change (skipn (Z.to_nat 0) bl) with bl in ESS.
          destruct (ss_loop_range _ _ _ _ _ ESS ltac:(dlia)) as (RG4 & _).
          (* sw a1,156(s1) have ; lw a5,8(a0) *)
          zstep. zstep.
          rewrite <- (Stdio_pure.sx32_small G) by dlia.
          assert (EG : fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))) = G)
            by (rewrite <- NNb; fold bl; unfold InflateSync.syncsearch; rewrite ESS; reflexivity).
          eapply (BODY2 _ G).
          + exact MUD.
          + exact WMD.
          + exact MID.
          + exact STD.
          + exact (frame_join4 _ _ _ _ _ _ _ _ LP FRD).
          + rewrite (EPS G EG). eapply (srep_at_drain m _ L HA pv z st' S W h0 (bv_unsigned sp) G SAt MUD WMD SF PVF WAP); first [dlia| eassumption].
          + rewrite (EPS G EG). reflexivity.
          + dlia.
          + exact CNID.
          + exact CAID.
          + exact CNOD.
          + exact CAOD.
          + exact (INBm _ MUD). }
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its N1 cut, as a Section lemma with its own Qed *)
    Lemma zsync_drain_n1 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (S : Z),
      forall (m2 : mem),
      forall (CNI : rw_cells psegs m2 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m2 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m2 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m2 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (MI : mem_inv psegs m2),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (WRS : wr_at psegs m2 S 7176),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (BTC : rw_cells psegs m2 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (HVC : rw_cells psegs m2 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
      forall (WM : wmono psegs m m2),
      forall (ST : stk psegs m2 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      forall (BODY2 : ∀ (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte), munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegs m mX → mem_inv psegs mX → stk psegs mX lo (bv_unsigned sp + -64) → rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegs mX inp (to_bytes inb) → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4 (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 g)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fc None mX (seg_rom psegs))),
      forall (p : list byte),
      forall (b4 b5 b6 b7 : byte),
      forall (LP : length p = 4%nat),
      forall (FR4 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 4 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (IMODE : rw_cells psegs m2 (S + 8) [C4 (Z_to_bv 64 16211)]),
      forall (hk : Z),
      forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
      forall (HLC : rw_cells psegs m2 (S + 96) [C8 (Z_to_bv 64 hk)]),
      forall (N1 : is_bits ist / 8 = 1),
      forall (RH : 0 <= is_hold ist < 2 ^ 64),
      forall (RHB : is_hold ist < 2 ^ is_bits ist),
      forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
      forall (HKR : 0 <= hk < 2 ^ 64),
      forall (EPS : ∀ G : Z, (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))).1 = G → pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G),
      forall (INBm : ∀ mD : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → bytes_at psegs mD inp (to_bytes inb)),
      forall (WAP : W ≠ 0 → ∀ x : Z, W <= x < W + arr_len (is_window st') → ¬ bv_unsigned sp + -64 <= x < bv_unsigned sp),
      forall (BODYD : ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a3v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → a2v = Z_to_bv 64 nn → a4v = Z_to_bv 64 0 → munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegs m mD → mem_inv psegs mD → stk psegs mD lo (bv_unsigned sp + -64) → rw_cells psegs mD (bv_unsigned sp + -64) [CB 4 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegs mD (bv_unsigned sp + -60) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegs mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegs mD (S + 96) [C8 (Z_to_bv 64 hk)] → rw_cells psegs mD (S + 104) [C4 (Z_to_bv 64 (is_bits ist))] → rw_cells psegs mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegs mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (14%bv : reg) a4v (bvmap_set (13%bv : reg) a3v (bvmap_set (12%bv : reg) a2v (bvmap_set (11%bv : reg) a1v (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xe4)%Z))) fc None mD (seg_rom psegs))),
      evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk0 : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xb4)%Z))) fc None m2 (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N1 RH RHB HK0 HKR EPS INBm WAP BODYD.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
          rewrite N1 in *. zstep. if_cases KD; [exfalso; vm_compute in KD; discriminate KD|].
          zstep. zstep. zstep. zstep. zstep. zstep.
            (* add a2,a2,1 ; sb a4,0(a1) *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            (* add a1,a1,1 ; srl a4,a4,8 ; bne a1,a3 *)
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [exfalso; clear - KL; dlia|].
            pose proof (bytes_at_firstn _ _ _ 1 (frame_buf _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
            replace (bv_unsigned sp + -64 + 4) with (bv_unsigned sp + -60) in BUF by dlia.
            eapply (BODYD _ 1); [dlia| dlia| reflexivity| change (8 * 1) with 8 in HK0; rewrite HK0; reflexivity
                                 | eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
            unfold to_bytes. change (Z.to_nat 1) with 1%nat. cbn [drain_bytes map]. rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by dlia. exact BUF.
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its N2 cut, as a Section lemma with its own Qed *)
    Lemma zsync_drain_n2 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (S : Z),
      forall (m2 : mem),
      forall (CNI : rw_cells psegs m2 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m2 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m2 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m2 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (MI : mem_inv psegs m2),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (WRS : wr_at psegs m2 S 7176),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (BTC : rw_cells psegs m2 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (HVC : rw_cells psegs m2 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
      forall (WM : wmono psegs m m2),
      forall (ST : stk psegs m2 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      forall (BODY2 : ∀ (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte), munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegs m mX → mem_inv psegs mX → stk psegs mX lo (bv_unsigned sp + -64) → rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegs mX inp (to_bytes inb) → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4 (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 g)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fc None mX (seg_rom psegs))),
      forall (p : list byte),
      forall (b4 b5 b6 b7 : byte),
      forall (LP : length p = 4%nat),
      forall (FR4 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 4 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (IMODE : rw_cells psegs m2 (S + 8) [C4 (Z_to_bv 64 16211)]),
      forall (hk : Z),
      forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
      forall (HLC : rw_cells psegs m2 (S + 96) [C8 (Z_to_bv 64 hk)]),
      forall (N2 : is_bits ist / 8 = 2),
      forall (RH : 0 <= is_hold ist < 2 ^ 64),
      forall (RHB : is_hold ist < 2 ^ is_bits ist),
      forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
      forall (HKR : 0 <= hk < 2 ^ 64),
      forall (EPS : ∀ G : Z, (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))).1 = G → pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G),
      forall (INBm : ∀ mD : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → bytes_at psegs mD inp (to_bytes inb)),
      forall (WAP : W ≠ 0 → ∀ x : Z, W <= x < W + arr_len (is_window st') → ¬ bv_unsigned sp + -64 <= x < bv_unsigned sp),
      forall (BODYD : ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a3v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → a2v = Z_to_bv 64 nn → a4v = Z_to_bv 64 0 → munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegs m mD → mem_inv psegs mD → stk psegs mD lo (bv_unsigned sp + -64) → rw_cells psegs mD (bv_unsigned sp + -64) [CB 4 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegs mD (bv_unsigned sp + -60) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegs mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegs mD (S + 96) [C8 (Z_to_bv 64 hk)] → rw_cells psegs mD (S + 104) [C4 (Z_to_bv 64 (is_bits ist))] → rw_cells psegs mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegs mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (14%bv : reg) a4v (bvmap_set (13%bv : reg) a3v (bvmap_set (12%bv : reg) a2v (bvmap_set (11%bv : reg) a1v (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xe4)%Z))) fc None mD (seg_rom psegs))),
      evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk0 : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xb4)%Z))) fc None m2 (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N2 RH RHB HK0 HKR EPS INBm WAP BODYD.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
          rewrite N2 in *. zstep. if_cases KD; [exfalso; vm_compute in KD; discriminate KD|].
          zstep. zstep. zstep. zstep. zstep. zstep.
            (* round 1: add a2,a2,1 ; sb a4,0(a1) ; add a1,a1,1 ; srl a4,a4,8 ; bne a1,a3 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [| exfalso; clear - KL; dlia]. clear KL.
            (* round 2 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [exfalso; clear - KL; dlia|].
            pose proof (bytes_at_firstn _ _ _ 2 (frame_buf _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
            replace (bv_unsigned sp + -64 + 4) with (bv_unsigned sp + -60) in BUF by dlia.
            rewrite ?land64_id in BUF by (repeat (apply shr_range; [|dlia]); dlia).
            eapply (BODYD _ 2); [dlia| dlia| reflexivity| | eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
            -- rewrite ?land64_id by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia.
               match goal with |- Z_to_bv 64 (Z.shiftr hk ?k) = _ => replace k with (8 * 2) by dlia end. rewrite HK0. reflexivity.
            -- unfold to_bytes. change (Z.to_nat 2) with 2%nat. cbn [drain_bytes map].
               rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). exact BUF.
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its N3 cut, as a Section lemma with its own Qed *)
    Lemma zsync_drain_n3 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (S : Z),
      forall (m2 : mem),
      forall (CNI : rw_cells psegs m2 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m2 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m2 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m2 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (MI : mem_inv psegs m2),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (WRS : wr_at psegs m2 S 7176),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (BTC : rw_cells psegs m2 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (HVC : rw_cells psegs m2 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
      forall (WM : wmono psegs m m2),
      forall (ST : stk psegs m2 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      forall (BODY2 : ∀ (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte), munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegs m mX → mem_inv psegs mX → stk psegs mX lo (bv_unsigned sp + -64) → rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegs mX inp (to_bytes inb) → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4 (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 g)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fc None mX (seg_rom psegs))),
      forall (p : list byte),
      forall (b4 b5 b6 b7 : byte),
      forall (LP : length p = 4%nat),
      forall (FR4 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 4 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (IMODE : rw_cells psegs m2 (S + 8) [C4 (Z_to_bv 64 16211)]),
      forall (hk : Z),
      forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
      forall (HLC : rw_cells psegs m2 (S + 96) [C8 (Z_to_bv 64 hk)]),
      forall (N3 : is_bits ist / 8 = 3),
      forall (RH : 0 <= is_hold ist < 2 ^ 64),
      forall (RHB : is_hold ist < 2 ^ is_bits ist),
      forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
      forall (HKR : 0 <= hk < 2 ^ 64),
      forall (EPS : ∀ G : Z, (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))).1 = G → pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G),
      forall (INBm : ∀ mD : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → bytes_at psegs mD inp (to_bytes inb)),
      forall (WAP : W ≠ 0 → ∀ x : Z, W <= x < W + arr_len (is_window st') → ¬ bv_unsigned sp + -64 <= x < bv_unsigned sp),
      forall (BODYD : ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a3v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → a2v = Z_to_bv 64 nn → a4v = Z_to_bv 64 0 → munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegs m mD → mem_inv psegs mD → stk psegs mD lo (bv_unsigned sp + -64) → rw_cells psegs mD (bv_unsigned sp + -64) [CB 4 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegs mD (bv_unsigned sp + -60) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegs mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegs mD (S + 96) [C8 (Z_to_bv 64 hk)] → rw_cells psegs mD (S + 104) [C4 (Z_to_bv 64 (is_bits ist))] → rw_cells psegs mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegs mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (14%bv : reg) a4v (bvmap_set (13%bv : reg) a3v (bvmap_set (12%bv : reg) a2v (bvmap_set (11%bv : reg) a1v (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xe4)%Z))) fc None mD (seg_rom psegs))),
      evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk0 : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xb4)%Z))) fc None m2 (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N3 RH RHB HK0 HKR EPS INBm WAP BODYD.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
          rewrite N3 in *. zstep. if_cases KD; [exfalso; vm_compute in KD; discriminate KD|].
          zstep. zstep. zstep. zstep. zstep. zstep.
            (* round 1 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [| exfalso; clear - KL; dlia]. clear KL.
            (* round 2 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [| exfalso; clear - KL; dlia]. clear KL.
            (* round 3 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [exfalso; clear - KL; dlia|].
            pose proof (bytes_at_firstn _ _ _ 3 (frame_buf _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
            replace (bv_unsigned sp + -64 + 4) with (bv_unsigned sp + -60) in BUF by dlia.
            rewrite ?land64_id in BUF by (repeat (apply shr_range; [|dlia]); dlia).
            eapply (BODYD _ 3); [dlia| dlia| reflexivity| | eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
            -- rewrite ?land64_id by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia.
               match goal with |- Z_to_bv 64 (Z.shiftr hk ?k) = _ => replace k with (8 * 3) by dlia end. rewrite HK0. reflexivity.
            -- unfold to_bytes. change (Z.to_nat 3) with 3%nat. cbn [drain_bytes map].
               rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). exact BUF.
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its N4 cut, as a Section lemma with its own Qed *)
    Lemma zsync_drain_n4 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (S : Z),
      forall (m2 : mem),
      forall (CNI : rw_cells psegs m2 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m2 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m2 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m2 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (MI : mem_inv psegs m2),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (WRS : wr_at psegs m2 S 7176),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (BTC : rw_cells psegs m2 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (HVC : rw_cells psegs m2 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
      forall (WM : wmono psegs m m2),
      forall (ST : stk psegs m2 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      forall (BODY2 : ∀ (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte), munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegs m mX → mem_inv psegs mX → stk psegs mX lo (bv_unsigned sp + -64) → rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegs mX inp (to_bytes inb) → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4 (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 g)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fc None mX (seg_rom psegs))),
      forall (p : list byte),
      forall (b4 b5 b6 b7 : byte),
      forall (LP : length p = 4%nat),
      forall (FR4 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 4 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (IMODE : rw_cells psegs m2 (S + 8) [C4 (Z_to_bv 64 16211)]),
      forall (hk : Z),
      forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
      forall (HLC : rw_cells psegs m2 (S + 96) [C8 (Z_to_bv 64 hk)]),
      forall (N4 : is_bits ist / 8 = 4),
      forall (RH : 0 <= is_hold ist < 2 ^ 64),
      forall (RHB : is_hold ist < 2 ^ is_bits ist),
      forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
      forall (HKR : 0 <= hk < 2 ^ 64),
      forall (EPS : ∀ G : Z, (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))).1 = G → pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G),
      forall (INBm : ∀ mD : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → bytes_at psegs mD inp (to_bytes inb)),
      forall (WAP : W ≠ 0 → ∀ x : Z, W <= x < W + arr_len (is_window st') → ¬ bv_unsigned sp + -64 <= x < bv_unsigned sp),
      forall (BODYD : ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a3v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → a2v = Z_to_bv 64 nn → a4v = Z_to_bv 64 0 → munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegs m mD → mem_inv psegs mD → stk psegs mD lo (bv_unsigned sp + -64) → rw_cells psegs mD (bv_unsigned sp + -64) [CB 4 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegs mD (bv_unsigned sp + -60) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegs mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegs mD (S + 96) [C8 (Z_to_bv 64 hk)] → rw_cells psegs mD (S + 104) [C4 (Z_to_bv 64 (is_bits ist))] → rw_cells psegs mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegs mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (14%bv : reg) a4v (bvmap_set (13%bv : reg) a3v (bvmap_set (12%bv : reg) a2v (bvmap_set (11%bv : reg) a1v (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xe4)%Z))) fc None mD (seg_rom psegs))),
      evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk0 : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (8 * (is_bits ist / 8)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.land (is_bits ist) 7))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_hold ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 hk)) (TNode TEmpty (Some t5) TEmpty))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xb4)%Z))) fc None m2 (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N4 RH RHB HK0 HKR EPS INBm WAP BODYD.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
          rewrite N4 in *. zstep. if_cases KD; [exfalso; vm_compute in KD; discriminate KD|].
          zstep. zstep. zstep. zstep. zstep. zstep.
            (* round 1 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [| exfalso; clear - KL; dlia]. clear KL.
            (* round 2 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [| exfalso; clear - KL; dlia]. clear KL.
            (* round 3 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [| exfalso; clear - KL; dlia]. clear KL.
            (* round 4 *)
            zstep. zstep.
            match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
            zstep. zstep. zstep. if_cases KL; zify_cond KL; [exfalso; clear - KL; dlia|].
            pose proof (bytes_at_firstn _ _ _ 4 (frame_buf _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
            replace (bv_unsigned sp + -64 + 4) with (bv_unsigned sp + -60) in BUF by dlia.
            rewrite ?land64_id in BUF by (repeat (apply shr_range; [|dlia]); dlia).
            eapply (BODYD _ 4); [dlia| dlia| reflexivity| | eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
            -- rewrite ?land64_id by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia.
               match goal with |- Z_to_bv 64 (Z.shiftr hk ?k) = _ => replace k with (8 * 4) by dlia end. rewrite HK0. reflexivity.
            -- unfold to_bytes. change (Z.to_nat 4) with 4%nat. cbn [drain_bytes map].
               rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). exact BUF.
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its C1 cut, as a Section lemma with its own Qed *)
    Lemma zsync_body2 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (SR : ZiRepP.srep_inf m L HA pv z ist),
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (CNI : rw_cells psegs m0 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (INAP : ∀ a : Z, inp <= a < inp + ZIface.zlength inb → ¬ DslSpec.LibRepP.fp_strm pv a ∧ ¬ DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (INRR : rclient_range LB (bv_unsigned sp) inp (ZIface.zlength inb)),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m0),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (S W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (ZST : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)]),
      forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)]),
      forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (ISTRM : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv)]),
      forall (IMODE : rw_cells psegs m0 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))]),
      forall (WRS : wr_at psegs m0 S 7176),
      forall (S8 : S mod 8 = 0),
      forall (SLO : 0 < S ∧ (S + 7176 <= AddrP.img_lo ∨ AddrP.img_hi <= S)),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PV8 : pv mod 8 = 0),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (MR : 16180 <= is_mode ist <= 16211),
      forall (EMD : is_mode st' = is_mode ist),
      forall (ESB : is_self_blk st' = is_self_blk ist),
      forall (EWB : is_window_blk st' = is_window_blk ist),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (SC : IS6P.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h0)),
      forall (SA : IS6P.is6_arrays m S st'),
      forall (RG : ZiRepP.isk_ranges st'),
      forall (BLK : ZiRepP.isk_blocks_hz ZRepP.HOOK_HDR L st' S W),
      forall (APt : ZiRepP.isk_apart pv S W st'),
      forall (IV : ZiRepP.isk_inv st' S W),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (IBL : ∀ (b : N) (blk : block), In b (inf_blks ist) → L b = Some blk → In blk LBL),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (BR0 : 0 < blk_addr sb),
      forall (BR1 : blk_addr sb mod 16 = 0),
      forall (BR2 : 0 <= blk_size sb),
      forall (BR3 : blk_addr sb + blk_size sb <= ATOP),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (INF : inp + ZIface.zlength inb <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= inp),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (IBLE : inf_blks st' = inf_blks ist),
      forall (FPB : ∀ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks st') a → 0 <= a < 2 ^ 64 ∧ ¬ bv_unsigned sp + -64 <= a < bv_unsigned sp),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Elast : is_last st' = is_last ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Ehd : is_havedict st' = is_havedict ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Edmax : is_dmax st' = is_dmax ist),
      forall (Etotal : is_total st' = is_total ist),
      forall (Ehead : is_head st' = is_head ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewsize : is_wsize st' = is_wsize ist),
      forall (Ewhave : is_whave st' = is_whave ist),
      forall (Ewnext : is_wnext st' = is_wnext ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (Elc : is_lencode st' = is_lencode ist),
      forall (Edc : is_distcode st' = is_distcode ist),
      forall (Enext : is_next st' = is_next ist),
      forall (Esane : is_sane st' = is_sane ist),
      forall (Eback : is_back st' = is_back ist),
      forall (Eself : is_self_blk st' = is_self_blk ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (CBITS : MemRel.cell psegs m (S + 104) 4 (is_bits ist)),
      forall (BTC : rw_cells psegs m0 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (CHAVE : MemRel.cell psegs m (S + 156) 4 (is_have st')),
      forall (HVC : rw_cells psegs m0 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (HVR : 0 <= is_have st' < 2 ^ 32),
      forall (SAT_FR : ∀ (m' : mem) (s : inflate_state), munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' → inf_blks s = inf_blks st' → ZiRepP.srep_inf_at m L HA pv z s S W h0 → ZiRepP.srep_inf_at m' L HA pv z s S W h0),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (INBB : 0 <= inp ∧ inp + Z.of_nat (length inb) <= 2 ^ 64),
      forall (INBh : hide (bytes_at psegs m inp (to_bytes inb))),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0),
      forall (WM : wmono psegs m m0),
      forall (ST : stk psegs m0 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (FR : rw_cells psegs m0 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      ∀ (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte), munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegs m mX → mem_inv psegs mX → stk psegs mX lo (bv_unsigned sp + -64) → rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegs mX inp (to_bytes inb) → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set 17 y7 (bvmap_set 16 y6 (bvmap_set 14 y4 (bvmap_set 13 y3 (bvmap_set 12 y2 (bvmap_set 11 (sx32 (Z_to_bv 64 g)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fc None mX (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L SR CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 CNI CAI CNO CAO INR INL INAP INRR CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZZA ZZF ZOP ISTRM IMODE WRS S8 SLO SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV GS IBL sb SBL SB0 SB1 SBin BR0 BR1 BR2 BR3 PR4 PVF INF SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh RESETh INBB INBh MU WM ST junk FR B0 B1 x1 x3 NBUF.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
      { intros mX g w2 w3 w4 w6 w7 junkX MUX WMX MIX STX FRX SAX EGX RGX CNIX CAIX CNOX CAOX INBX.
        (* ld a2,0(a0) next_in ; li a3,0 *)
        zstep. zstep.
        assert (NL0 : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).
        (* +0x1bc, after the search: (G, N) = the input search from g; a1 = got, a2 = next_in, a3 = the count *)
        match goal with |- evt ?sg ?Q (MS ?R2 ?FF _ ?fcc ?rv _ ?ro) =>
          assert (BODY3 : forall G N (u4 u5 u6 u7 ut0 : word), InflateSync.syncsearch_loop inb g 0 = (G, N) ->
                    0 <= G < 2^32 -> 0 <= N <= ZIface.zlength inb ->
                    evt sg Q (MS (bvmap_set (5%bv : reg) ut0 (bvmap_set (17%bv : reg) u7 (bvmap_set (16%bv : reg) u6
                                 (bvmap_set (15%bv : reg) u5 (bvmap_set (14%bv : reg) u4 (bvmap_set (13%bv : reg) (Z_to_bv 64 N)
                                 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 G)) R2)))))))
                               FF (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x1bc)%Z))) fcc rv mX ro))
        end.
        { exact (zsync_after_search d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist SR CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 CNI CAI CNO CAO INR INL INAP INRR CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZZA ZZF ZOP ISTRM IMODE WRS S8 SLO SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV GS IBL sb SBL SB0 SB1 SBin BR0 BR1 BR2 BR3 PR4 PVF INF SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh RESETh INBB INBh MU WM ST junk FR B0 B1 x1 x3 NBUF mX g w2 w3 w4 w6 w7 junkX MUX WMX MIX STX FRX SAX EGX RGX CNIX CAIX CNOX CAOX INBX NL0). }
        (* beqz a5 *)
        zstep. if_cases KA2; zify_cond KA2.
        - (* no input: syncsearch of [] *)
          apply (proj1 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))) in KA2.
          assert (IN0 : inb = []) by (apply length_zero_iff_nil; unfold ZIface.zlength in KA2; dlia).
          eapply (BODY3 g 0); [rewrite IN0; reflexivity| exact RGX| dlia].
        - (* sext.w a4,a1 ; li a6,3 ; bltu a6,a4 *)
          assert (NZ : ZIface.zlength inb <> 0) by (intros E; apply KA2; apply (proj2 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))); exact E).
          zstep. zstep. zstep. if_cases KG3; zify_cond KG3.
          + (* got > 3: syncsearch stops at once *)
            assert (G4 : 4 <= g) by (destruct (Z_le_gt_dec g 3) as [Hl|Hl]; [apply (proj2 (got_le3 g RGX)) in Hl; dlia| dlia]).
            destruct inb as [|b0 rest0] eqn:EIN; [exfalso; apply KA2; reflexivity|].
            eapply (BODY3 g 0); [cbn [InflateSync.syncsearch_loop]; rewrite (proj2 (Z.ltb_ge g 4)) by dlia; reflexivity| exact RGX| dlia].
          + (* got <= 3: li a3,0 ; li a4,0 ; sll / srl a5 (avail_in zero-extended) ; li a6,4 ; the loop *)
            assert (G3 : g <= 3) by (apply (proj1 (got_le3 g RGX)); dlia).
            zstep. zstep. zstep. zstep. zstep.
            rewrite (zext_sx32 (ZIface.zlength inb)) by dlia. rewrite (Stdio_pure.sx32_small g) by dlia.
            assert (INH0 : inp + ZIface.zlength inb <= 2^64) by (unfold ZIface.zlength; dlia).
            eapply isearch_loop with (m := mX) (input := inb) (j := 0) (g := g); try first [exact INBX| exact INR| exact INL| exact INH0| reflexivity| dlia].
            intros G N y5 y6 ESS. destruct (ss_loop_range _ _ _ _ _ ESS ltac:(dlia)) as (RG4 & RN4).
            rewrite <- (Stdio_pure.sx32_small G) by dlia.
            eapply (BODY3 G N); [exact ESS| dlia| unfold ZIface.zlength in *; rewrite length_skipn in RN4; cbn in RN4; dlia]. }
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its C2 cut, as a Section lemma with its own Qed *)
    Lemma zsync_outside_sync :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FRf : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv inp no ao : Z),
      forall (errv : word),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      let L : N → option block := DslSpec.LibRepP.bmap (d_blocks d) LBL in
      forall (SR : ZiRepP.srep_inf m L HA pv z ist),
      forall (CQ : InflateCarReq.CARq ist),
      forall (CW : InflateCarReq.CARw ist),
      forall (WC : InflateInvW.WCL ist),
      forall (BITS : is_bits ist < 40),
      forall (PVAB : pv + 112 <= ab),
      forall (pb : block),
      forall (PBin : In pb LB),
      forall (PB0 : blk_addr pb <= pv),
      forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
      forall (m0 : mem),
      forall (CNI : rw_cells psegs m0 (pv + 0) [C8 (Z_to_bv 64 inp)]),
      forall (CAI : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))]),
      forall (CNO : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 no)]),
      forall (CAO : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 ao)]),
      forall (INR : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (INL : ZIface.zlength inb < 2 ^ 32),
      forall (INAP : ∀ a : Z, inp <= a < inp + ZIface.zlength inb → ¬ DslSpec.LibRepP.fp_strm pv a ∧ ¬ DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (INRR : rclient_range LB (bv_unsigned sp) inp (ZIface.zlength inb)),
      forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
      forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m0),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (st' : inflate_state),
      forall (S W h0 : Z),
      forall (SQ : InflateIeq.SEQ ist st'),
      forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
      forall (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h0),
      forall (ZST : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook)]),
      forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)]),
      forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (ISTRM : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv)]),
      forall (IMODE : rw_cells psegs m0 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))]),
      forall (WRS : wr_at psegs m0 S 7176),
      forall (S8 : S mod 8 = 0),
      forall (SLO : 0 < S ∧ (S + 7176 <= AddrP.img_lo ∨ AddrP.img_hi <= S)),
      forall (SHI : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PV8 : pv mod 8 = 0),
      forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
      forall (MR : 16180 <= is_mode ist <= 16211),
      forall (EMD : is_mode st' = is_mode ist),
      forall (ESB : is_self_blk st' = is_self_blk ist),
      forall (EWB : is_window_blk st' = is_window_blk ist),
      forall (NLT : 0 <= ZIface.zlength inb),
      forall (SC : IS6P.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h0)),
      forall (SA : IS6P.is6_arrays m S st'),
      forall (RG : ZiRepP.isk_ranges st'),
      forall (BLK : ZiRepP.isk_blocks_hz ZRepP.HOOK_HDR L st' S W),
      forall (APt : ZiRepP.isk_apart pv S W st'),
      forall (IV : ZiRepP.isk_inv st' S W),
      forall (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE),
      forall (IBL : ∀ (b : N) (blk : block), In b (inf_blks ist) → L b = Some blk → In blk LBL),
      forall (sb : block),
      forall (SBL : In sb LBL),
      forall (SB0 : blk_addr sb <= S),
      forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
      forall (SBin : In sb (LB ++ LBL)),
      forall (BR0 : 0 < blk_addr sb),
      forall (BR1 : blk_addr sb mod 16 = 0),
      forall (BR2 : 0 <= blk_size sb),
      forall (BR3 : blk_addr sb + blk_size sb <= ATOP),
      forall (PR4 : blk_addr pb + blk_size pb <= ATOP),
      forall (PVF : pv + 112 <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= pv),
      forall (INF : inp + ZIface.zlength inb <= bv_unsigned sp + -64 ∨ bv_unsigned sp <= inp),
      forall (SF : S + 7176 <= bv_unsigned sp + -64),
      forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
      forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
      forall (IBLE : inf_blks st' = inf_blks ist),
      forall (FPB : ∀ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks st') a → 0 <= a < 2 ^ 64 ∧ ¬ bv_unsigned sp + -64 <= a < bv_unsigned sp),
      forall (Emode : is_mode st' = is_mode ist),
      forall (Elast : is_last st' = is_last ist),
      forall (Ewrap : is_wrap st' = is_wrap ist),
      forall (Ehd : is_havedict st' = is_havedict ist),
      forall (Eflags : is_flags st' = is_flags ist),
      forall (Edmax : is_dmax st' = is_dmax ist),
      forall (Etotal : is_total st' = is_total ist),
      forall (Ehead : is_head st' = is_head ist),
      forall (Ewbits : is_wbits st' = is_wbits ist),
      forall (Ewsize : is_wsize st' = is_wsize ist),
      forall (Ewhave : is_whave st' = is_whave ist),
      forall (Ewnext : is_wnext st' = is_wnext ist),
      forall (Ewblk : is_window_blk st' = is_window_blk ist),
      forall (Ehold : is_hold st' = is_hold ist),
      forall (Ebits : is_bits st' = is_bits ist),
      forall (Elc : is_lencode st' = is_lencode ist),
      forall (Edc : is_distcode st' = is_distcode ist),
      forall (Enext : is_next st' = is_next ist),
      forall (Esane : is_sane st' = is_sane ist),
      forall (Eback : is_back st' = is_back ist),
      forall (Eself : is_self_blk st' = is_self_blk ist),
      forall (BRG : 0 <= is_bits ist < 2 ^ 32),
      forall (CKF : Inflate.inflateStateCheck ist = false),
      forall (CBITS : MemRel.cell psegs m (S + 104) 4 (is_bits ist)),
      forall (BTC : rw_cells psegs m0 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
      forall (CHAVE : MemRel.cell psegs m (S + 156) 4 (is_have st')),
      forall (HVC : rw_cells psegs m0 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
      forall (HVR : 0 <= is_have st' < 2 ^ 32),
      forall (SAT_FR : ∀ (m' : mem) (s : inflate_state), munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' → inf_blks s = inf_blks st' → ZiRepP.srep_inf_at m L HA pv z s S W h0 → ZiRepP.srep_inf_at m' L HA pv z s S W h0),
      forall (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)),
      forall (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur),
      forall (INBB : 0 <= inp ∧ inp + Z.of_nat (length inb) <= 2 ^ 64),
      forall (INBh : hide (bytes_at psegs m inp (to_bytes inb))),
      forall (MU : munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0),
      forall (WM : wmono psegs m m0),
      forall (ST : stk psegs m0 lo (bv_unsigned sp + -64)),
      forall (junk : list byte),
      forall (FR : rw_cells psegs m0 (bv_unsigned sp + -64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (B0 : 16180 <= is_mode ist),
      forall (B1 : is_mode ist <= 16211),
      forall (x1 x3 : word),
      forall (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false),
      forall (BODY2 : ∀ (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte), munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegs m mX → mem_inv psegs mX → stk psegs mX lo (bv_unsigned sp + -64) → rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] → rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegs mX inp (to_bytes inb) → evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4 (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 g)) (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))))))))) FRf (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fc None mX (seg_rom psegs))),
      forall (MNS : is_mode ist ≠ 16211),
      evt psegs (λ ms' : machine_state, implM psegs (zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | Some bw => match is_window_blk ist' with | Some _ => [] | None => [bw] end | None => [] end ∧ Permutation (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepP.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= ZIface.zlength inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (sx32 (Z_to_bv 64 (ZIface.zlength inb)))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 16384)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 16211)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (is_mode ist))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -64))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 16191)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 31)) (TNode TEmpty (Some t5) TEmpty))))) FRf (if negb (bv_eqb (Z_to_bv 64 (is_mode ist)) (Z_to_bv 64 16211)) then Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x94)%Z)) else Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x8c)%Z))) fc None m0 (seg_rom psegs)).
    Proof.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L SR CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 CNI CAI CNO CAO INR INL INAP INRR CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZZA ZZF ZOP ISTRM IMODE WRS S8 SLO SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV GS IBL sb SBL SB0 SB1 SBin BR0 BR1 BR2 BR3 PR4 PVF INF SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh RESETh INBB INBh MU WM ST junk FR B0 B1 x1 x3 NBUF BODY2 MNS.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
        bt B7.
        (* the hold cell; the munch widened to the drain's struct stores (mode, hold / bits, have); the frame's pad split
           so the 4-byte buffer at sp - 60 is four byte cells *)
        pose proof (SAT_FR _ st' MU eq_refl SAt) as SAt0. pose proof SAt0 as (_ & _ & SC0 & _).
        pose proof (IS6P.is6_hold _ _ _ _ SC0) as CHOLD. cbn [is_hold iset_head] in CHOLD. rewrite Ehold in CHOLD.
        match type of CHOLD with MemRel.cell _ ?mm _ _ _ =>
          assert (HLC : rw_cells psegs mm (S + 96) [C8 (Z_to_bv 64 (is_hold ist))])
        end.
        { pose proof SAt0 as (_ & _ & _ & _ & _ & _ & _ & (WRS0 & _) & _ & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in WRS0.
          eapply ZiKillP.cell_rw_C8; [exact CHOLD| exact WRS0| dlia| dlia]. }
        clear CHOLD SC0.
        apply (munch_add_sync m _ _ _ S) in MU.
        destruct (frame_split4 _ _ _ _ FR) as (p & b4 & b5 & b6 & b7 & LP & FR4). clear FR.
        (* lwu a1,104(s1) bits ; ld a2,96(s1) hold ; add a3,s2,20 ; sw a3,8(s1) SYNC ; and a3,a1,7 ; srl a4,a2,a3 ;
           and a1,a1,-8 ; sd a4,96(s1) hold *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        (* the bit count's whole bytes: n = bits / 8 (0 .. 4, bits < 40), k = bits mod 8; hk = hold >> k, drained to 0 *)
        rewrite (bits_u (is_bits ist)) in * by dlia. rewrite (land_m8 (is_bits ist)) in * by dlia.
        assert (NC : is_bits ist / 8 = 0 \/ is_bits ist / 8 = 1 \/ is_bits ist / 8 = 2 \/ is_bits ist / 8 = 3 \/ is_bits ist / 8 = 4)
          by (Z.div_mod_to_equations; dlia).
        pose proof RG as RG'. unfold ZiRepP.isk_ranges in RG'.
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
        (* what both drained exits (n = 0 at +0x140, n >= 1 through the buffer search) hand to BODY2 *)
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
        { intros WNZ x Hx. pose proof BLK as (_ & GW). unfold ZRepP.ogrant_at, ZRepP.ogrant_at_hz in GW.
          destruct (is_window_blk st') as [wb|] eqn:EWB'; [|exfalso; exact (WNZ GW)].
          apply (proj2 (FPB x (or_intror (ZRepLawsP.grant_in L wb W (arr_len (is_window st')) x (inf_blks st') GW
                                            (ZiLawsP.in_inf_win _ _ EWB') Hx)))). }
        (* the rest of the drain needs none of the entry's other facts; every one left in sight costs the stepper's
           side conditions (lia) at each step *)
        tclear SR; tclear HP; tclear AUX; tclear IBL; tclear INAP; tclear INRR; tclear ZST; tclear ZZA; tclear ZZF; tclear ZOP;
        tclear ISTRM; tclear SLO; tclear MR; tclear EMD; tclear ESB; tclear EWB; tclear SC; tclear SA; tclear RG; tclear BLK; tclear APt;
        tclear IV; tclear BR0; tclear BR1; tclear BR2; tclear BR3; tclear INF; tclear IBLE; tclear FPB;
        tclear Elast; tclear Ehd; tclear Edmax; tclear Etotal; tclear Ehead; tclear Ewsize; tclear Ewhave; tclear Ewnext;
        tclear Elc; tclear Edc; tclear Enext; tclear Esane; tclear Eback; tclear Eself; tclear CBITS; tclear CHAVE; tclear HVR;
        tclear SAT_FR; tclear INBB; tclear INBh; tclear SAt0; tclear HKE; tclear MNS; tclear PV8; tclear S8.
        (* the drained paths meet at +0xe4 with the n bytes in the buffer and the hold drained to 0 *)
        match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv _ ?ro) =>
          assert (BODYD : forall (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a3v a4v : word),
            1 <= nn <= 4 -> nn = is_bits ist / 8 -> a2v = Z_to_bv 64 nn -> a4v = Z_to_bv 64 0 ->
            munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD ->
            wmono psegs m mD -> mem_inv psegs mD -> stk psegs mD lo (bv_unsigned sp + -64) ->
            rw_cells psegs mD (bv_unsigned sp + -64) [CB 4 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
            bytes_at psegs mD (bv_unsigned sp + -60) (to_bytes (drain_bytes hk (Z.to_nat nn))) ->
            rw_cells psegs mD (S + 8) [C4 (Z_to_bv 64 16211)] -> rw_cells psegs mD (S + 96) [C8 (Z_to_bv 64 hk)] ->
            rw_cells psegs mD (S + 104) [C4 (Z_to_bv 64 (is_bits ist))] -> rw_cells psegs mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] ->
            rw_cells psegs mD (pv + 0) [C8 (Z_to_bv 64 inp)] -> rw_cells psegs mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] ->
            rw_cells psegs mD (pv + 24) [C8 (Z_to_bv 64 no)] -> rw_cells psegs mD (pv + 32) [C4 (Z_to_bv 64 ao)] ->
            evt sg Q (MS (bvmap_set (14%bv : reg) a4v (bvmap_set (13%bv : reg) a3v (bvmap_set (12%bv : reg) a2v
                           (bvmap_set (11%bv : reg) a1v R)))) FF (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0xe4)%Z))) fcc rv mD ro))
        end.
        { exact (zsync_drain_buf d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC NC RH RHB HK0 HKR EPS INBm WAP). }
        (* beqz a1 *)
        destruct NC as [N0|[N1|[N2|[N3|N4]]]].
        + (* n = 0: sw zero,104(s1) bits ; sw a1,156(s1) have 0 ; lw a5,8(a0) *)
          rewrite N0 in *. zstep. if_cases KD; [| exfalso; vm_compute in KD; discriminate KD].
          change (8 * 0) with 0 in HK0. rewrite Z.shiftr_0_r in HK0. rewrite HK0 in HLC.
          zstep. zstep. zstep.
          change (Z_to_bv 64 (8 * 0)) with (Z_to_bv 64 0) in HVC.
          replace (Z_to_bv 64 (8 * 0)) with (sx32 (Z_to_bv 64 0)) by (rewrite Stdio_pure.sx32_small by dlia; reflexivity).
          assert (EG : fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat 0))) = 0) by reflexivity.
          eapply (BODY2 _ 0).
          * exact MU.
          * exact WM.
          * eassumption.
          * eassumption.
          * exact (frame_join4 _ _ _ _ _ _ _ _ LP FR4).
          * rewrite (EPS 0 EG). eapply (srep_at_drain m _ L HA pv z st' S W h0 (bv_unsigned sp) 0 SAt MU WM SF PVF WAP); first [dlia| eassumption].
          * rewrite (EPS 0 EG). reflexivity.
          * dlia.
          * eassumption.
          * eassumption.
          * eassumption.
          * eassumption.
          * exact (INBm _ MU).
        + (* n = 1: beqz a1 (not taken) ; li a2,0 ; add a1,a1,-8 ; srlw a3,a1,3 ; add a1,sp,4 ; add a3,a3,a1 ; add a3,a3,1 *)
          exact (zsync_drain_n1 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N1 RH RHB HK0 HKR EPS INBm WAP BODYD).
        + (* n = 2 *)
          exact (zsync_drain_n2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N2 RH RHB HK0 HKR EPS INBm WAP BODYD).
        + (* n = 3 *)
          exact (zsync_drain_n3 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N3 RH RHB HK0 HKR EPS INBm WAP BODYD).
        + (* n = 4 *)
          exact (zsync_drain_n4 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 S m2 CNI CAI CNO CAO INR INL CKTIE RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 SQ RQ SAt WRS SHI PV0 PVH NLT GS sb SBL SB0 SB1 SBin PR4 PVF SF PVSa XS Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF BTC HVC PREh RESETh MU WM ST junk B0 B1 x1 x3 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC N4 RH RHB HK0 HKR EPS INBm WAP BODYD).
    Qed.

  Theorem zi_sync_P_ck : ZiReset2PProof.inflateReset_stmtP_cur -> inflateSync_stmtP_ck.
  Proof.
    intros RESET. unfold inflateSync_stmtP_ck.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FRf fc lo ab pv inp no ao errv inb z ist PRE SR CQ CW WC BITS PVAB PVB CUR INB INR INL INAP INRR CKTIE.
    set (L := bmap (d_blocks d) LBL) in *.
    assert (RC : -2^31 <= Z_OK < 2^31 /\ -2^31 <= Z_DATA_ERROR < 2^31) by (unfold Z_OK, Z_DATA_ERROR; dlia).
    pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    destruct (srep_inf_openP_r _ _ _ _ _ _ SR)
      as (st' & S & W & h0 & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    destruct (ZiKillP.seq_core3 ist st' SQ) as (EMD & ESB & EWB).
    apply ZiEndWalkPProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkPProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR. unfold ZI_STACK_P in LOSP. unfold ZSTRM_SIZE' in PVAB.
    destruct CUR as (CNI & CAI & CNO & CAO).
    assert (NLT : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).
    (* placement: the z_stream (a block of LB), the state struct (a library block) and the input lie off the frame *)
    pose proof SAt as (_ & _ & SC & SA & _ & RG & BLK & _ & APt & IV).
    pose proof BLK as (GS & _). rewrite ESB in GS.
    assert (IBL : forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LBL)
      by (intros b blk _ Lb; exact (bmap_In _ _ _ _ Lb)).
    destruct (struct_blkP L LBL ist S GS IBL) as (sb & SBL & SB0 & SB1). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SB1.
    assert (SBin : In sb (LB ++ LBL)) by (apply in_or_app; right; exact SBL).
    pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & _).
    destruct PVB as (pb & PBin & PB0 & PB1). unfold ZSTRM_SIZE' in PB1.
    pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP (in_or_app _ _ _ (or_introl PBin))) as (_ & _ & _ & PR4 & _).
    assert (PVF : pv + 112 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= pv) by (left; clear - PB1 PR4 ATL LOSP; dlia).
    assert (INF : inp + ZIface.zlength inb <= bv_unsigned sp - 64 \/ bv_unsigned sp <= inp).
    { destruct INRR as [H|[H|(b & Hb & H1 & H2)]]; [right; dlia| left; clear - H ATL LOSP AL; dlia|].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      left; clear - H2 R4 ATL LOSP; dlia. }
    assert (SF : S + 7176 <= bv_unsigned sp - 64) by (clear - SB1 BR3 ATL LOSP; dlia).
    assert (PVSa : pv + 112 <= S \/ S + 7176 <= pv) by (destruct APt as (APa & _); unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APa; exact APa).
    assert (XS : forall a, S <= a < S + 7176 -> fp_blks L (inf_blks ist) a).
    { intros a Ha. apply (ZRepLawsP.grant_in L (is_self_blk ist) S ZiRepP.IS_SIZE a);
        [exact GS| apply ZiLawsP.in_inf_self| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; dlia]. }
    (* the representation's footprint (the z_stream and the twin's blocks) is a set of real addresses off the frame *)
    pose proof (@ATOP_hi rc) as AH.
    assert (IBLE : inf_blks st' = inf_blks ist) by (unfold inf_blks; rewrite ESB, EWB; reflexivity).
    assert (FPB : forall a, fp_strm pv a \/ fp_blks L (inf_blks st') a ->
                  0 <= a < 2^64 /\ ~ (bv_unsigned sp - 64 <= a < bv_unsigned sp)).
    { intros a [Ha|(b & blk & Hb & Lb & Ha)].
      - unfold fp_strm, DslZlib.SIZEOF_z_stream in Ha. cbn in Ha. clear - Ha PVF PV0 PVH. dlia.
      - pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP
                      (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Lb)))) as (R0 & _ & _ & R4 & _).
        clear - Ha R0 R4 ATL LOSP AL AH. dlia. }
    (* the twin's core scalars are the model's *)
    pose proof SQ as (CORE & _). unfold InflateIeq.icoreq in CORE.
    injection CORE as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
      Enext Esane Eback Eself.
    assert (BRG : 0 <= is_bits st' < 2^32) by (unfold ZiRepP.isk_ranges in RG; tauto). rewrite Ebits in BRG.
    assert (CKF : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; dlia. }
    (* the cells the early paths read: bits *)
    pose proof (IS6P.is6_bits _ _ _ _ SC) as CBITS. cbn [is_bits iset_head] in CBITS. rewrite Ebits in CBITS.
    assert (BTC : rw_cells psegs m (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]) by (eapply ZiKillP.cell_rw_C4; [exact CBITS| exact WRS| dlia| dlia]).
    pose proof (IS6P.is6_have _ _ _ _ SC) as CHAVE. cbn [is_have iset_head] in CHAVE.
    assert (HVC : rw_cells psegs m (S + 156) [C4 (Z_to_bv 64 (is_have st'))]) by (eapply ZiKillP.cell_rw_C4; [exact CHAVE| exact WRS| dlia| dlia]).
    assert (HVR : 0 <= is_have st' < 2^32) by (unfold ZiRepP.isk_ranges in RG; tauto).
    (* the representation across a frame-only change: its blocks and the z_stream are off the frame *)
    assert (SAT_FR : forall (m' : mem) s, munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' ->
              inf_blks s = inf_blks st' -> ZiRepP.srep_inf_at m L HA pv z s S W h0 -> ZiRepP.srep_inf_at m' L HA pv z s S W h0).
    { intros m' s MU' EIB SAs. apply (ZiLawsP.srep_inf_at_frame_gen m m' L HA pv z s S W h0 SAs).
      - intros a Ha. rewrite EIB in Ha. destruct (FPB a (or_intror Ha)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64.
        cbn [outside]. split; [dlia| exact I].
      - pose proof SAs as (ZSs & _). apply (ZRepLawsP.zsrep_agree m m' pv S z ZSs). intros x Hx.
        assert (FS : fp_strm pv x) by (unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; dlia).
        destruct (FPB x (or_introl FS)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64. cbn [outside]. split; [dlia| exact I].
      - pose proof SAs as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & WZs) & _).
        eapply ZRepLawsP.wr_at_agree; [exact WZs|]. intros x Hx.
        assert (FS : fp_strm pv x) by (unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; dlia).
        destruct (FPB x (or_introl FS)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64. cbn [outside]. split; [dlia| exact I]. }
    (* what the leaves need of the entry, out of the stepper's sight *)
    assert (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)) by exact PRE. clear PRE.
    assert (RESETh : hide ZiReset2PProof.inflateReset_stmtP_cur) by exact RESET. clear RESET.
    hidec CKTIE.
    clear AEF LBR SCH AN0 AN1 CFG IDS ERR.
    pose proof (bytes_at_bound psegs m inp (to_bytes inb) INB) as INBB. unfold to_bytes in INBB. rewrite length_map in INBB.
    assert (INBh : hide (bytes_at psegs m inp (to_bytes inb))) by exact INB. clear INB.
    (* the frame (with the 4-byte search buffer); the state's and z_stream's stores get their own munch later *)
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    apply ZiReset2PProof.implM_prefix'.
    (* li a1,-2 ; beqz a0 ; ld a2,64(a0) zalloc ; beqz ; ld a2,72(a0) zfree ; beqz *)
    zstep. zstep. bf B0. zstep. zstep. bf B1. zstep. zstep. bf B2.
    (* add sp,sp,-64 ; sd ra,56(sp) ; sd s0,48(sp) ; sd s1,40(sp) ; sd s2,32(sp) ; sd s3,24(sp) ; sd s4,16(sp) ; sd s5,8(sp) *)
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* ld s1,56(a0) state ; beqz s1 ; ld a2,0(s1) strm ; bne a2,a0 *)
    zstep. zstep. bf B3. zstep. zstep. bf B4.
    (* lw a2,8(s1) mode ; lui ; add ; addw ; li a4,31 ; bltu a4,a3 (not taken) *)
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by dlia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkPProof.swrap_mode_e (is_mode ist)) by dlia. rewrite (ZiEndWalkPProof.mode_ltu_e (is_mode ist)) by dlia. bf B5.
    (* lw a5,8(a0) avail_in ; bnez a5 *)
    zstep. zstep.
    (* both paths that get past the Z_BUF_ERROR test meet at +0x7c, differing only in the dead a1 / a3 *)
    match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (BODY : forall x1 x3 : word, (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false ->
                 evt sg Q (MS (bvmap_set (13%bv : reg) x3 (bvmap_set (11%bv : reg) x1 R)) FF (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x7c)%Z))) fcc rv mm ro))
    end.
    { intros x1 x3 NBUF.
      (* lui a1,4 ; addw a3,a1,-173 (SYNC) ; add s2,a1,-193 (TYPE) ; bne a2,a3 *)
      zstep. zstep. zstep. zstep.
      (* phase B, at +0x14c: the input search and what follows; memory then represents pre_sync st' (both arms meet
         here; a1 = have, a5 = avail_in as loaded) *)
      match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv _ ?ro) =>
        assert (BODY2 : forall (mX : mem) (g : Z) (y2 y3 y4 y6 y7 : word) (junkX : list byte),
          munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
          wmono psegs m mX -> mem_inv psegs mX -> stk psegs mX lo (bv_unsigned sp + -64) ->
          rw_cells psegs mX (bv_unsigned sp + -64) [CB 8 junkX; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
          ZiRepP.srep_inf_at mX L HA pv z (pre_sync st') S W h0 -> is_have (pre_sync st') = g -> 0 <= g < 2^32 ->
          rw_cells psegs mX (pv + 0) [C8 (Z_to_bv 64 inp)] -> rw_cells psegs mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] ->
          rw_cells psegs mX (pv + 24) [C8 (Z_to_bv 64 no)] -> rw_cells psegs mX (pv + 32) [C4 (Z_to_bv 64 ao)] ->
          bytes_at psegs mX inp (to_bytes inb) ->
          evt sg Q (MS (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4
                         (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 g)) R))))))
                       FF (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x14c)%Z))) fcc rv mX ro))
      end.
      { exact (zsync_body2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist SR CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 CNI CAI CNO CAO INR INL INAP INRR CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZZA ZZF ZOP ISTRM IMODE WRS S8 SLO SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV GS IBL sb SBL SB0 SB1 SBin BR0 BR1 BR2 BR3 PR4 PVF INF SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh RESETh INBB INBh MU WM ST junk FR B0 B1 x1 x3 NBUF). }
      destruct (Z.eq_dec (is_mode ist) 16211) as [MSY|MNS].
      - (* already in SYNC: lw a1,156(s1) have ; j +0x14c *)
        bf B7. zstep. zstep.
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
        exact (zsync_outside_sync d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist SR CQ CW WC BITS PVAB pb PBin PB0 PB1 m0 CNI CAI CNO CAO INR INL INAP INRR CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZZA ZZF ZOP ISTRM IMODE WRS S8 SLO SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV GS IBL sb SBL SB0 SB1 SBin BR0 BR1 BR2 BR3 PR4 PVF INF SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh RESETh INBB INBh MU WM ST junk FR B0 B1 x1 x3 NBUF BODY2 MNS). }
    if_cases KA; zify_cond KA.
    - (* avail_in <> 0 *)
      eapply BODY. apply andb_false_iff. left. apply Z.eqb_neq. intros E. apply KA. apply (proj2 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))). exact E.
    - (* avail_in = 0: lw a1,104(s1) bits ; li a3,8 ; bgeu a1,a3 *)
      assert (NL0 : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).
      apply (proj1 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))) in KA.
      zstep. rewrite (Stdio_pure.sx32_small (is_bits ist)) by dlia. zstep. zstep.
      destruct (Z_lt_le_dec (is_bits ist) 8) as [B8|B8].
      + bf B6.
        (* li a1,-5 ; j ; ld ra / s0 .. s5 ; add sp ; mv a0,a1 ; ret *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST (bv_unsigned sp). zstep. zstep. zstep.
        apply evt_done.
        assert (BUFT : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = true)
          by (rewrite KA, (proj2 (Z.ltb_lt _ _) B8); reflexivity).
        unfold zliftD. apply ZiReset2PProof.implM_getD'. cbv beta.
        rewrite (sync14_buf _ (hooksD req_fa G0) ist inb z _ CKF BUFT).
        cbv beta iota. cbn [zg_log rev replayD zg_tick].
        apply ZiReset2PProof.implM_ret_then. apply ZiReset2PProof.implM_modify_ret'. apply evt_done.
        cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
        unfold hide in PREh.
        eapply ZiSyncPostP.sync_post_nohook with (S := S) (sb := sb) (pb := pb) (errv := errv);
          [exact PREh| exact SBL| exact SB0| exact SB1| exact XS| exact PBin| exact PB0| exact PB1
          | eapply munch_weaken; [| exact MU]; subfp| exact WM| exact MI| exact ST| unfold Z_BUF_ERROR; dlia|].
        split; [reflexivity|].
        split; [destruct (is_window_blk ist); reflexivity|].
        split; [apply Permutation_refl|].
        split.
        { exists st'. split; [exact (conj SQ RQ)|]. exists S, W, h0. exact (SAT_FR _ st' MU eq_refl SAt). }
        split; [dlia|].
        split; [rewrite Z.add_0_r, Z.sub_0_r; exact (conj CNI (conj CAI (conj CNO CAO)))| exact CQ].
      + bt B6. eapply BODY. apply andb_false_iff. right. apply Z.ltb_ge. dlia.
  Qed.

  (** the reset's strong contract discharged from the raw free's statement *)
  Theorem zi_sync_P_ck_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_iface.rfree_stmt -> inflateSync_stmtP_ck.
  Proof. intros FREE. exact (zi_sync_P_ck (ZiReset2PProof.zi_resetH_cur_ok FREE)). Qed.

  (**                   (the CARw package, TEAM BOARD       ): with CARw's third conjunct
      (`Z.land (is_wrap s) 3 = 0 -> is_flags s = -1`) the named premise is the carrier's, and the statement is the
      lead's ZiStmt2DP.inflateSync_stmtP itself *)
  Theorem zi_sync_P : ZiReset2PProof.inflateReset_stmtP_cur -> ZiStmt2DP.inflateSync_stmtP ZiRepP.srep_inf.
  Proof.
    intros RESET. pose proof (zi_sync_P_ck RESET) as K. unfold inflateSync_stmtP_ck in K.
    unfold ZiStmt2DP.inflateSync_stmtP. intros. eapply K; try eassumption.
    intros W0.
    match goal with H : InflateCarReq.CARw _ |- _ => apply (proj1 (proj2 (proj2 H))) end. rewrite W0. reflexivity.
  Qed.

  Theorem zi_sync_P_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_iface.rfree_stmt ->
    ZiStmt2DP.inflateSync_stmtP ZiRepP.srep_inf.
  Proof. intros FREE. exact (zi_sync_P (ZiReset2PProof.zi_resetH_cur_ok FREE)). Qed.
End SyncP.

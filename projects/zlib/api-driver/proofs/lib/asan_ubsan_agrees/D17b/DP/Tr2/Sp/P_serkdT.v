(*         (Part D,           ): the plain K_DEF serializer's normal tail on the set-15 PLAIN image (H_serkdT's twin): from patch
   13's check falling through (+ 0x904, dslp_win13 false) to dsl_serialize's return. deflateGetDictionary(strm, ser_win, &dict_len)
   (ZdStmt2DP), then the window as DslZlib.ser_window: the length word and the bytes (the inlined copy P_serwin.pwin_D), or
   0xFFFFFFFF when the call fails or the length passes 32768. dict_len is 4(sp) here.
                         (edition sr6): RE-WALKED on the             plain image, where the public-only serializer reads
   nothing behind strm->state: the tail starts at + 0x31c (after dsl_ser_str, P_serkd1.pkd_s1's end) and makes three
   library calls: deflatePending(strm, &pending = 12(sp), &bits = 8(sp)) (ZdStmtDP), its rc / pending / bits through
   dsl_ser_u32 (i64, u32, i64); deflateBound(strm, 0) (ZdStmtDP), as u64; deflateGetDictionary(strm, ser_win, &dict_len
   = 4(sp)) (ZdStmt2DP), the window (P_serwin.pwin_D from + 0x3d0) or the -1 word (+ 0x430); the epilogue + 0x448.
   The frame is 48 bytes: CB 4 ; dict_len ; bits ; pending ; s2 s1 s0 ra. pkd_post is unchanged. *)
(*                     (helper of           inside its claim                    ; base =          's Tr2 draft         ):
        /      SPLIT of pkd_tail (one 2.50 s Qed) at dsl_serialize+0x398 (after deflateBound's two words) into the named
   continuation lemma pkd_win: deflateGetDictionary, the window or the -1 word, and the epilogue, over an ABSTRACT prefix
   [pre] of S's new words (pkd_tail instantiates it with ser_pending (deflatePending14_m ds) ++ the bound's u64). The Section
   PKDT parameters (srep_def, srep_def_frame, trep, tfp, trep_frame, GDP, PND, BND, in this order), pkd_X, pkd_post and the
   statement of pkd_tail are unchanged; pkd_win does not use trep / tfp / trep_frame / PND / BND. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.   (*            deflateStateCheck's home (pdpend_err) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.   (*            hd_lookup / zt_heads unqualified, as Tr2/Sp/ZdStmtDP imports it *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtHrepP.   (*                /      re-point *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZdStmtDP ZdStmt2DP.   (*                re-point *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes H_serstr H_serkit.   (*           DRAFT: H_sergz H_serkinfB (red on r2) dropped *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres P_zmisc P_serraw P_seru32 P_serwin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_serkKT.   (*                     's shared kit in place of P_serkK / P_serkinfB (DU-red on r2) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepLawsP.   (*                 re-point *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.                       
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST;                re-point of ArmStmtP / LibRepP *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the intervals of a stream's blocks lie below [lo] when every mapped block does (H_serkdT.blk_ivls_below_kd over ZdStmt2DP) *)
Lemma pblk_ivls_below_kd : forall L ids lo, (forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= lo) ->
  Forall (fun iv : Z * Z => snd iv <= lo) (blk_ivls L ids).
Proof.
  intros L ids lo H. induction ids as [|b ids IH]; cbn [blk_ivls flat_map]; [constructor|].
  destruct (L b) as [blk|] eqn:E; cbn [app]; [constructor; [cbn; exact (H b blk E)| exact IH]| exact IH].
Qed.

(** two byte cells as one (H_serkdT.rw_cells_CB2_cat over the plain image) *)
Lemma prw_cells_CB2_cat : forall m X n1 n2 bs1 bs2 N, rw_cells psegs m X [CB n1 bs1; CB n2 bs2] -> (n1 + n2)%nat = N ->
  rw_cells psegs m X [CB N (bs1 ++ bs2)].
Proof.
  intros m X n1 n2 bs1 bs2 N H E. pose proof H as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (W1 & W2 & _).
  eapply rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. split; [rewrite length_app; lia| exact I].
  - cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

(** deflatePending's outputs on Z_STREAM_ERROR are the 0s the driver stored first (DeflateApi2.deflatePending14_m) *)
Lemma pdpend_err : forall ds rc p b, deflatePending14_m ds = (rc, p, b) -> rc = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rc p b E R. unfold deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  destruct (negb _); injection E as <- <- <-; subst; cbv in R; discriminate R.
Qed.

(** what the walk's calls may write: the stack below dsl_serialize's caller, S's 20 bytes, dsl.c's ser_win *)
Definition pkd_X (SPF lo A : Z) (a : Z) : Prop := (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWINP <= a < SERWINP + 32768).

Section PKDT.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  (**           (Tr2 port): the header table as LibRepP's Variables trep / tfp with its frame law (the DU twin SerKindsU's
      form; at ZtRepP.trep / tfp it is ZtRepLawsP.trep_frame_ok). deflateBound_stmtP reads trep, so it takes it (the sr6
      text omitted it); deflatePending / deflateGetDictionary do not use trep, so they take srep_def only *)
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis GDP : deflateGetDictionary_stmtP srep_def.
  (**            sr6: the r2 serializer's two other deflate queries (ZdStmtDP) *)
  Hypothesis PND : deflatePending_stmtP srep_def.
  Hypothesis BND : deflateBound_stmtP srep_def trep.

  (** dsl_serialize's post on the K_DEF path (H_serkdT.kd_post's twin; the plain build also restores s5) *)
  Definition pkd_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (ra : word)
      (SPF lo ab A : Z) (LB : list block) (st : PState) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
      (ds : deflate_state) (s out : list Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc' : bv 32) (m' : mem) (errv' : word),
      ms' = MS (mkR ra (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ rpres LB SPF (pkd_X SPF lo A) m m'
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
      /\ srep_def m' L HA pv z ds
      /\ pscells m' A (s ++ out).

  (** after a call that writes the stack and S only: drop what its post gives again, carry the rest (sr6: also the header
      table [trep], whose footprint lies below [lo]) *)
  Ltac pxd mo mn MU WM :=
    repeat match goal with
    | H : mem_inv psegs mo |- _ => clear H
    | H : pscells mo _ _ |- _ => clear H
    | H : rw_cells psegs mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
    | H : stk psegs mo ?l ?hh |- _ =>
        first [ let T := fresh "STx" in
                assert (T : stk psegs mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; lia]); clear H
              | clear H ]
    | H : rw_cells psegs mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegs mn X cs)
                  by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold RERRNO, SERWINP in *; lia]); clear H
              | clear H ]
    | H : srep_def mo ?L ?HA ?pv ?z ?ds |- _ =>
        first [ let T := fresh "SR" in
                assert (T : srep_def mn L HA pv z ds)
                  by (eapply srep_def_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with FP : forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < ?l0 |- _ =>
                        pose proof (FP a Ha) as Hal; rewrite wa_unsigned by lia; cbn; lia end); clear H
              | clear H ]
    | H : trep mo ?t ?LA ?HA |- _ =>
        first [ let T := fresh "TRx" in
                assert (T : trep mn t LA HA)
                  by (eapply trep_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with TF : forall a, tfp t LA HA a -> 0 <= a < ?l0 |- _ =>
                        pose proof (TF a Ha) as Hal; rewrite wa_unsigned by lia; cbn; lia end); clear H
              | clear H ]
    | H : RHEAP ?s0 ?LB mo |- _ =>
        first [ let T := fresh "HPx" in
                assert (T : RHEAP s0 LB mn)
                  by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact H| exact MU| exact WM| apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; lia|]); destruct Hiv]); clear H
              | clear H ]
    | H : rauxv_ok mo ?B |- _ =>
        first [ let T := fresh "AUx" in
                assert (T : rauxv_ok mn B)
                  by (eapply rauxv_ok_frame; [exact H| exact MU| exact WM| apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL in *; lia|]); destruct Hiv]); clear H
              | clear H ]
    end.

  (** a munching call's step folds into the walk's client preservation *)
  Ltac pprd MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with PRA : rpres ?LB ?SP ?X ?m0 mo |- _ =>
      let T := fresh "PRA" in
      assert (T : rpres LB SP X m0 mn)
        by (eapply rpres_trans; [exact PRA| eapply prpres_of_munch_k; [exact MU| exact WM|]];
            intros a Ha NX; unfold pkd_X in NX; cbv beta in NX; cbn [outside]; repeat split; try exact I; intros HH; apply NX; lia);
      clear PRA MU WM
    end end.

  (** one dsl_ser_u32(S, v) call at sp = SP returning to dsl_serialize + off *)
  Ltac pu32t SP off :=
    eapply evt_cut;
    [ eapply (p_dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| psc_exactd] |];
    let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
    let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
    intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
    unfold pscells in SCn;
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + off))) by (cbn; lia);
    match type of MUn with munch _ ?mo _ => pxd mo mN MUn WMn end;
    pprd MUn WMn.

  (** the r2 epilogue from + 0x448: li a0,0 ; ld ra s0 s1 s2 ; addi sp,48 ; ret
      (the frame as its first 4 bytes, dict_len's, bits' and pending's C4, the rest) *)
  Ltac pkepi_d SPF :=
    zstep; zstep; zstep; zstep; zstep;
    match goal with D : rw_cells psegs ?mm (SPF + -48) [CB 4 _], ST : stk psegs ?mm ?lo (SPF + -48) |- _ =>
      release_frame D ST (SPF + -44) end;
    match goal with D : rw_cells psegs ?mm (SPF + -44) [C4 _], ST : stk psegs ?mm ?lo (SPF + -44) |- _ =>
      release_frame D ST (SPF + -40) end;
    match goal with D : rw_cells psegs ?mm (SPF + -40) [C4 _], ST : stk psegs ?mm ?lo (SPF + -40) |- _ =>
      release_frame D ST (SPF + -36) end;
    match goal with D : rw_cells psegs ?mm (SPF + -36) [C4 _], ST : stk psegs ?mm ?lo (SPF + -36) |- _ =>
      release_frame D ST (SPF + -32) end;
    match goal with D : rw_cells psegs ?mm (SPF + -32) _, ST : stk psegs ?mm ?lo (SPF + -32) |- _ =>
      release_frame D ST SPF end;
    zstep; zstep; apply evt_done.

  Ltac pkd_fin :=
    unfold pkd_post; do 17 eexists; split; [reflexivity|];
    split; [eassumption|]; split; [unfold pkd_X; eassumption|];
    do 6 (split; [eassumption|]); unfold pscells.

  (**          cut (dsl_serialize + 0x398 .. return): deflateGetDictionary(strm, ser_win, &dict_len = 4(sp)), the window or the
      -1 word, the epilogue; S already holds [s ++ pre] (pkd_tail: [pre] = ser_pending (deflatePending14_m ds) ++ the bound's u64);
      the frame as its five pieces (dict_len's cell still the driver's zero; bits' and pending's cells any words) *)
  Lemma pkd_win : forall (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ds : deflate_state) (s pre : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (j4 : list byte) (wb wp r1 r8 r9 r18 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= ab ->
    ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 ->
    rw_cells psegs m (SPF + -48) [CB 4 j4] -> rw_cells psegs m (SPF + -44) [C4 z64] -> rw_cells psegs m (SPF + -40) [C4 wb] ->
    rw_cells psegs m (SPF + -36) [C4 wp] -> rw_cells psegs m (SPF + -32) [C8 r18; C8 r9; C8 r8; C8 r1] ->
    pscells m A (s ++ pre) ->
    srep_def m L HA pv z ds -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    pv + 112 <= lo -> (forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= lo) ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo) ->
    rw_cells psegs m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (def_blks ds) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    rpres LB SPF (pkd_X SPF lo A) m0 m ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    evt psegs (pkd_post x3 x4 r8 r9 r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st L HA pv z ds s
                 (pre ++ DslZlib.ser_window (deflateGetDictionary_m ds)) m0)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x398))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB FRM R1E A8 ASP AV F0 FD FB FP FRr SC SREP HP ERR AUX PVLO BLKLO FPLO SW PSW STW PRA W13F.
    unfold pscells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).
    (* ==== auipc a0 ; addi s2,a0 (ser_win) ; addi a2,sp,4 ; mv a0,s1 ; mv a1,s2 ; jal deflateGetDictionary ==== *)
    destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
    zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with MIc : mem_inv psegs ?mc, SRc : srep_def ?mc _ _ _ _ _, STc : stk psegs ?mc lo (SPF + -48),
                    SWc : rw_cells psegs ?mc SERWINP [CB _ ?jk], FDc : rw_cells psegs ?mc (SPF + -44) [C4 _] |- _ =>
      eapply evt_cut;
      [ eapply (GDP L HA mc F) with (lo := lo) (pv := pv) (z := z) (ds := ds) (dp := SERWINP) (dcap := 32768) (lp := SPF + -44)
          (jl := z64) (junk := jk);
        [ exact SRc
        | unfold zd_pre, ZD_STACK_P; rewrite !unsigned_lit by lia; split; [exact MIc|]; split; [exact STc|]; split; [lia|];
          split; [exact AL48|]; split; [vm_compute; reflexivity| eassumption]
        | unfold stk_apart, strm_ivls; rewrite unsigned_lit by lia; constructor; [right; cbn [fst snd]; unfold ZSTRM_SIZE; lia|];
          eapply Forall_impl; [| apply (pblk_ivls_below_kd _ _ lo); exact BLKLO]; intros iv X; right; exact X
        | exact SWc
        | lia
        | unfold SERWINP; lia
        | exact FDc
        | clear - A16; Z.div_mod_to_equations; lia
        | right; lia
        | rewrite unsigned_lit by lia; lia
        | intros a [Ha|Ha]; split; intros X;
            [ destruct PSW; unfold fp_strm in X; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112 in X; lia
            | exact (STW a X Ha)
            | pose proof (FPLO a (or_introl X)); lia
            | pose proof (FPLO a (or_intror X)); lia ]
        | right; lia
        | clear - W13F; lia ] | ] end.
    cbv beta. intros ms4 PO4. rewrite EGD in PO4.
    destruct PO4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc4 & m4 & -> & FRM4 & RCR & MU4 & WM4 & MI4 & ST4
                     & SREP4 & LP4 & DLEN & DBYTES & junk' & DP4).
    rewrite !unsigned_lit in MU4, ST4 by lia. cbn [app] in MU4.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + 0x3b0))) by (cbn; lia).
    (* the heap picture, errno and auxv across the call (ser_win is a dsl.c static) *)
    match goal with HPc : RHEAP st LB ?mc |- _ =>
      assert (HP4 : RHEAP st LB m4)
        by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HPc| exact MU4| exact WM4|];
            constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, SERWINP; cbn; lia|];
            constructor; [left; cbn; lia|]; constructor; [left; cbn; lia| constructor]); clear HPc end.
    match goal with ERc : rw_cells psegs ?mc RERRNO [C4 errv] |- _ =>
      assert (ERR4 : rw_cells psegs m4 RERRNO [C4 errv])
        by (eapply rw_cells_transport; [exact ERc| exact MU4| exact WM4| cbn; unfold RERRNO, SERWINP in *; lia]); clear ERc end.
    match goal with AUc : rauxv_ok ?mc ab |- _ =>
      assert (AUX4 : rauxv_ok m4 ab)
        by (eapply rauxv_ok_frame; [exact AUc| exact MU4| exact WM4|];
            constructor; [cbn; unfold RAUXV_CELL, SERWINP in *; lia|]; constructor; [cbn; unfold RAUXV_CELL in *; lia|];
            constructor; [cbn; unfold RAUXV_CELL in *; lia| constructor]); clear AUc end.
    (* ser_win as one cell: the dictionary, then junk *)
    assert (DP4m : rw_cells psegs m4 SERWINP [CB (Z.to_nat 32768) (to_bytes dd ++ junk')])
      by (eapply prw_cells_CB2_cat; [exact DP4| unfold Prelim.zlength, ZIface.zlength in *; lia]).
    clear DP4.
    (* S's cells: outside GetDictionary's footprint (pxd drops them: the dsl_ser_* posts re-give them) *)
    match goal with H : rw_cells psegs ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC4 : rw_cells psegs m4 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; unfold SERWINP; lia]); clear H end.
    match type of MU4 with munch _ ?mo _ => pxd mo m4 MU4 WM4 end.
    pprd MU4 WM4.
    change Z_OK with 0 in LP4.
    (* bnez a0 -> the -1 word *)
    zstep.
    destruct (Z.eqb_spec rcv 0) as [R0|R0].
    - subst rcv. br_f K0. clear K0. cbn [Z.eqb] in LP4.
      (* lw s1,4(sp) ; lui a0,8 ; bltu a0,s1 -> the -1 word (dict_len <= 32768 here) *)
      zstep. zstep. zstep.
      assert (ZL0 : 0 <= zlength dd) by exact (Zle_0_nat _).
      rewrite (sx32_small (zlength dd)) by lia. br_f K1. clear K1.
      (* mv a0,s0 ; mv a1,s1 ; jal dsl_ser_u32 (dict_len) *)
      zstep. zstep. zstep. pu32t (SPF + -48) 0x3cc. pu32gd (zlength dd).
      (* beqz s1 *)
      zstep.
      destruct (Z.eq_dec (zlength dd) 0) as [DZ|DN].
      + (* no window bytes: the epilogue *)
        br_t K2. clear K2.
        assert (DD0 : dd = []) by (destruct dd; [reflexivity| unfold Prelim.zlength, ZIface.zlength in DZ; cbn [length] in DZ; lia]).
        subst dd.
        pkepi_d SPF. pkd_fin.
        cbn [DslZlib.ser_window ZSerPub.ser_pending]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; cbn; lia]).
        rewrite app_nil_r. rewrite <- ?app_assoc in *. psc_exactd.
      + br_f K2. clear K2.
        (* the window bytes: P_serwin.pwin_D from + 0x3d0 *)
        match goal with H : rw_cells psegs ?mm SERWINP [CB _ (to_bytes dd ++ ?jr)] |- _ =>
          pose proof H as [[_ BYW] _]; cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in BYW; rewrite app_nil_r in BYW;
          apply bytes_at_app in BYW; destruct BYW as [BYW _] end.
        assert (LTB : Z.of_nat (length (to_bytes dd)) = zlength dd) by (unfold to_bytes; rewrite length_map; reflexivity).
        rewrite <- LTB.
        eapply evt_cut; [ eapply (pwin_D A SERWINP _ (to_bytes dd) _ F _ lo) |].
        1: exact A8.
        1: exact A0.
        1: exact AB64.
        1: lia.
        1: unfold SERWINP; lia.
        1: rewrite LTB; unfold SERWINP in *; unfold Prelim.zlength, ZIface.zlength in *; lia.
        1: rewrite LTB; unfold Prelim.zlength, ZIface.zlength in *; lia.
        1: eassumption.
        1: unfold pscells; psc_exactd.
        1: exact BYW.
        (*            [mwin], not [mk6] (pu32t's fresh "mk" names already took mk6) *)
        intros ms6 PO6. destruct PO6 as (? & ? & ? & ? & ? & ? & ? & mwin & -> & MU6 & WM6 & MI6 & SC6). unfold pscells in SC6.
        match type of MU6 with munch _ ?mo _ => pxd mo mwin MU6 WM6 end. pprd MU6 WM6.
        rewrite (pto_bytes_unsigned dd DBYTES) in SC6.
        pkepi_d SPF. pkd_fin.
        cbn [DslZlib.ser_window ZSerPub.ser_pending]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; lia]).
        rewrite <- !app_assoc in SC6. exact SC6.
    - assert (KE : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. apply Z.eqb_neq. replace (bv_unsigned z64) with 0 by reflexivity.
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        Z.div_mod_to_equations; lia. }
      rewrite KE. cbn [negb].
      (* + 0x430: li a1,-1 ; mv a0,s0 ; jal dsl_ser_u32 ; j + 0x448 *)
      zstep. zstep. zstep. pu32t (SPF + -48) 0x43c. pu32gd 4294967295.
      zstep.
      pkepi_d SPF. pkd_fin.
      cbn [DslZlib.ser_window ZSerPub.ser_pending]. change Z_OK with 0. replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact R0).
      cbn [andb].
      match goal with H : rw_cells psegs _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- ?app_assoc in H; exact H end.
  Qed.

  Lemma pkd_tail : forall (d : DS) (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (t : DslZlib.zt) (LA : list block)
      (z : zstrm) (ds : deflate_state) (s : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (j4 : list byte) (r1 r8 r9 r18 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= ab ->
    ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 ->
    rw_cells psegs m (SPF + -48) [CB 4 j4; C4 z64; C4 z64; C4 z64; C8 r18; C8 r9; C8 r8; C8 r1] ->
    pscells m A s ->
    srep_def m L HA pv z ds -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    (* deflateBound's header table: its representation, its footprint below the stack floor, NUL-terminated strings *)
    trep m t LA HA -> (forall a, tfp t LA HA a -> 0 <= a < lo) ->
    (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                          /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    pv + 112 <= lo -> (forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= lo) ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo) ->
    rw_cells psegs m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (def_blks ds) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    rpres LB SPF (pkd_X SPF lo A) m0 m ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->   (* deflateGetDictionary's guard premise (the NOWIN13 law) *)
    evt psegs (pkd_post x3 x4 r8 r9 r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st L HA pv z ds s
                 (ZSerPub.ser_pending (deflatePending14_m ds)
                  ++ DslState.ser_u64 (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0)
                  ++ DslZlib.ser_window (deflateGetDictionary_m ds)) m0)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x31c))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB FRM R1E A8 ASP AV FR SC SREP HP ERR AUX TR TRL GZN PVLO BLKLO FPLO SW PSW STW PRA W13F.
    unfold pscells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).
    (* the frame as its first 4 bytes, dict_len's, bits' and pending's cells, the rest *)
    pose proof (proj1 (rw_cells_app psegs m (SPF + -48) [CB 4 j4] _) FR) as [F0 FRa]; clear FR.
    cbn [cells_size csize Nat.add] in FRa. replace (SPF + -48 + Z.of_nat 4) with (SPF + -44) in FRa by lia.
    pose proof (proj1 (rw_cells_app psegs m (SPF + -44) [C4 z64] _) FRa) as [FD FRb]; clear FRa.
    cbn [cells_size csize Nat.add] in FRb. replace (SPF + -44 + Z.of_nat 4) with (SPF + -40) in FRb by lia.
    pose proof (proj1 (rw_cells_app psegs m (SPF + -40) [C4 z64] _) FRb) as [FB FRc]; clear FRb.
    cbn [cells_size csize Nat.add] in FRc. replace (SPF + -40 + Z.of_nat 4) with (SPF + -36) in FRc by lia.
    pose proof (proj1 (rw_cells_app psegs m (SPF + -36) [C4 z64] _) FRc) as [FP FRr]; clear FRc.
    cbn [cells_size csize Nat.add] in FRr. replace (SPF + -36 + Z.of_nat 4) with (SPF + -32) in FRr by lia.
    (* ==== addi a1,sp,12 ; addi a2,sp,8 ; mv a0,s1 ; jal deflatePending ==== *)
    destruct (deflatePending14_m ds) as [[prc pend] bits] eqn:EPD.
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (PND d L HA m F fc) with (lo := lo) (pv := pv) (pendc := SPF + -36) (bitsc := SPF + -40) (z := z) (ds := ds) (jp := z64) (jb := z64);
        [ exact SREP | exact MI | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold ZD_STACK_P; lia
        | rewrite unsigned_lit by lia; exact AL48 | vm_compute; reflexivity | exact FRM | exact FP | exact FB
        | clear - A16; Z.div_mod_to_equations; lia | clear - A16; Z.div_mod_to_equations; lia
        | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; lia | right; lia
        | intros a Ha; split; intros X;
            [ unfold fp_strm in X; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112 in X; lia
            | pose proof (FPLO a (or_intror X)); lia ] ]. }
    cbv beta. intros ms1 PO1. rewrite EPD in PO1.
    destruct PO1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc1 & m1 & -> & FRM1 & PR1 & PB1 & BR1 & MU1 & WM1 & MI1 & ST1 & PC1 & BC1).
    rewrite !unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + 0x32c))) by (cbn; lia).
    (* the two outputs: on Z_STREAM_ERROR the zeroes the driver stored, which are the model's values there *)
    assert (PC1' : rw_cells psegs m1 (SPF + -36) [C4 (Z_to_bv 64 pend)]).
    { destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [E|E]; [| exact PC1].
      destruct (pdpend_err ds prc pend bits EPD E) as [-> _]. exact PC1. }
    assert (BC1' : rw_cells psegs m1 (SPF + -40) [C4 (Z_to_bv 64 bits)]).
    { destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [E|E]; [| exact BC1].
      destruct (pdpend_err ds prc pend bits EPD E) as [_ ->]. exact BC1. }
    clear PC1 BC1 FP FB.
    match goal with H : rw_cells psegs ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC1 : rw_cells psegs m1 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]); clear H end.
    pxd m m1 MU1 WM1. pprd MU1 WM1.
    (* rc: mv s2,a0 ; mv a0,s0 ; mv a1,s2 ; jal ; srai a1,s2,31 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. pu32t (SPF + -48) 0x33c. zstep. zstep. zstep. pu32t (SPF + -48) 0x348.
    pi64d prc.
    (* pending: lw a1,12(sp) ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. pu32t (SPF + -48) 0x354. pu32gd pend.
    (* bits: lw s2,8(sp) ; mv a0,s0 ; mv a1,s2 ; jal ; srai a1,s2,31 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. pu32t (SPF + -48) 0x364. zstep. zstep. zstep. pu32t (SPF + -48) 0x370.
    pi64d bits.
    (* ==== mv a0,s1 ; li a1,0 ; jal deflateBound ==== *)
    zstep. zstep. zstep.
    match goal with MIc : mem_inv psegs ?mc, SRc : srep_def ?mc _ _ _ _ _, TRc : trep ?mc _ _ _, STc : stk psegs ?mc lo (SPF + -48) |- _ =>
      eapply evt_cut;
      [ eapply (BND d L HA LA t mc F) with (lo := lo) (pv := pv) (slen := 0) (z := z) (ds := ds);
          [ exact SRc | exact TRc | exact GZN | exact MIc | rewrite unsigned_lit by lia; exact STc
          | rewrite unsigned_lit by lia; unfold ZD_STACK_P; lia | rewrite unsigned_lit by lia; exact AL48 | vm_compute; reflexivity
          | eassumption | lia ] | ] end.
    cbv beta. intros ms2 PO2.
    destruct PO2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m2 & -> & FRM2 & BRG2 & MU2 & WM2 & MI2 & ST2).
    rewrite !unsigned_lit in MU2, ST2 by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + 0x37c))) by (cbn; lia).
    match goal with H : rw_cells psegs ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC2 : rw_cells psegs m2 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
    match type of MU2 with munch _ ?mo _ => pxd mo m2 MU2 WM2 end. pprd MU2 WM2.
    (* bound: mv s2,a0 ; sext.w a1,a0 ; mv a0,s0 ; jal ; srai a1,s2,32 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. pu32t (SPF + -48) 0x38c. zstep. zstep. zstep. pu32t (SPF + -48) 0x398.
    pu64d (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0).
    (*           the rest (deflateGetDictionary, the window, the epilogue) is pkd_win, with
       [pre] = ser_pending (prc, pend, bits) ++ the bound's u64 *)
    rewrite (app_assoc (ZSerPub.ser_pending (prc, pend, bits))).
    (* the cell premises by address, never by eassumption: unifying [CB 4 ?j4] with ser_win's [CB (Z.to_nat 32768) _] builds the
       unary 32768 (51 s;          's /          's tip); the pscells premise by re-association *)
    eapply pkd_win;
      first [ (lazymatch goal with
               | |- pscells _ _ _ => fail
               | |- rw_cells psegs _ ?X _ => match goal with H : rw_cells psegs _ X _ |- _ => exact H end
               | _ => eassumption end)
            | (unfold pscells;
               change (ZSerPub.ser_pending (prc, pend, bits)) with (DslState.ser_i64 prc ++ DslState.ser_u32 pend ++ DslState.ser_i64 bits);
               rewrite <- ?app_assoc;
               match goal with H : rw_cells psegs _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- ?app_assoc in H; exact H end) ].
  Qed.
End PKDT.

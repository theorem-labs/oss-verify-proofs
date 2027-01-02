(*                      (                          ; api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_serkinfBT.v =           's
   r2 walk D17b/DP/Sp/P_serkinfB.v sr3/sr5          (published, never built) with its imports re-pointed to r2. The walk is
   unchanged:
   -      the inflate library record from its one r2 copy D17b/DP/Tr2/Sp/ZiStmtDP (was the 11-15 D17b/DP/Zi/ZiStmtDP; zi_mark /
     zi_getdict / zi_pure_pre keep their shapes); ArmStmtP / LibRepP from D17b/DP/Tr2 (was the 11-15 D17b/DslSpec);
   - the DU helpers H_sergz / H_serkinfB and the plain P_serkK dropped (red on r2); the shared kit D17b/DP/Tr2/Sp/P_serkKT added,
     which now holds SERWINP and prpres_of_munch_k (moved there word for word) and ser_i64_long (H_serkinfB's, restated);
     pi64long cites P_serkKT.ser_i64_long.
   Symbol plus offset as in the base (AddrP.f_dsl_serialize + ..). (T suffix: kept apart from the D17b/DP/Sp base name.)
   ---- the base's header: ----
           (Part D,           ): the plain K_INF serializer's TAIL (dsl_serialize kind 4 on the set-15 PLAIN image, after
   ser_gzhead; H_serkinfB's twin): the machine post [pkinf_post], and [pkinf_tail]: inflateMark / inflateCodesUsed /
   inflateSyncPoint / inflateGetDictionary (the laid ZiStmtDP record's statements), their values through dsl_ser_u32, the window
   from dsl.c's static ser_win buffer by the inlined copy (P_serwin), the epilogue.
                         (edition sr3): RE-WALKED on the             plain image, where the public-only serializer calls
   inflateMark and inflateGetDictionary only (no inflateCodesUsed / inflateSyncPoint, no state reads): the tail starts at
   + 0x1b4, right after dsl_ser_str (P_serki1.pki_s1's end); the frame is 48 bytes (CB 12 ; dict_len's C4 at 12(sp) ; s2 s1 s0
   ra); the -1 word at + 0x430 ; the epilogue at + 0x448 (li a0,0) / + 0x44c. pkinf_post is unchanged. sr5: no premise on
   the current ra (the tail's first jal sets it). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtHrepP.   (*                       (   ): the Tr2/Sp twins, not the 11-15 D17b/DP ones *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes H_serstr H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres P_zmisc P_serraw P_seru32 P_serwin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_serkKT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* SERWINP and prpres_of_munch_k: in P_serkKT (moved, word for word) *)

Section PKInfB.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis ZI : zi_libDP srep_inf.

  (** after a munching call: drop what its post gives again, carry the rest across its footprint *)
  Ltac pxk mo mn MU WM :=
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
                assert (T : rw_cells psegs mn X cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]); clear H
              | clear H ]
    | H : ro_cells psegs mo ?X ?cs |- _ =>
        first [ let T := fresh "RO" in
                assert (T : ro_cells psegs mn X cs) by (eapply pro_cells_xport; [exact H| exact MU| cbn; lia]); clear H
              | clear H ]
    | H : srep_inf mo ?L ?HA ?pv ?z ?st |- _ =>
        first [ let T := fresh "SR" in
                assert (T : srep_inf mn L HA pv z st)
                  by (eapply srep_inf_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with FP : forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> 0 <= a < ?l0 |- _ =>
                        pose proof (FP a Ha) as Hal; rewrite wa_unsigned by lia; cbn; lia end); clear H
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

  (** the rpres phase (after the first library call): a munching call's step folds into the walk's client preservation *)
  Ltac ppra MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with PRA : rpres ?LB ?SP ?X ?m0 mo |- _ =>
      let T := fresh "PRA" in
      assert (T : rpres LB SP X m0 mn)
        by (eapply rpres_trans; [exact PRA| eapply prpres_of_munch_k; [exact MU| exact WM|]];
            intros a Ha NX; cbv beta in NX; cbn [outside]; repeat split; try exact I; intros HH; apply NX; lia);
      clear PRA MU WM
    end end.

  Ltac pu32r SP off :=
    eapply evt_cut;
    [ eapply (p_dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| psc_exactd] |];
    let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
    let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
    intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
    unfold pscells in SCn;
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + off))) by (cbn; lia);
    match type of MUn with munch _ ?mo _ => pxk mo mN MUn WMn end;
    ppra MUn WMn.

  (** after a library call (client preservation [PR] from [mo] to [mn]): carry the client cells, drop the rest (its post gives them) *)
  Ltac pxr mo mn PR :=
    repeat match goal with
    | H : mem_inv psegs mo |- _ => clear H
    | H : stk psegs mo _ _ |- _ => clear H
    | H : RHEAP _ _ mo |- _ => clear H
    | H : rauxv_ok mo _ |- _ => clear H
    | H : srep_inf mo _ _ _ _ _ |- _ => clear H
    | H : rw_cells psegs mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegs mn X cs)
                  by (eapply rpres_rw_cells; [exact PR| exact H| cbn [cells_size csize Nat.add];
                        first [left; lia| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWINP in *; cbn; lia] |
                        intros ? ? [] ]); clear H
              | clear H ]
    end.

  (** a long as two words (inflateMark's result) *)
  Ltac pi64long v := let H := fresh "SCx" in pschd H;
    match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
      rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
      replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 v) in H
        by (rewrite P_serkKT.ser_i64_long; f_equal; pm32d) end.

  (** what the walk's calls may write: the stack below dsl_serialize's caller, S's 20 bytes, dsl.c's ser_win *)
  Definition pkinf_X (SPF lo A : Z) (a : Z) : Prop := (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWINP <= a < SERWINP + 32768).

  (** dsl_serialize's post on the K_INF path (H_serkinfB.kinf_post's twin) *)
  Definition pkinf_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (ra : word)
      (SPF lo ab A : Z) (LB : list block) (st : PState) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
      (ist : inflate_state) (s out : list Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc' : bv 32) (m' : mem) (errv' : word) (junk' : list byte),
      ms' = MS (mkR ra (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ rpres LB SPF (pkinf_X SPF lo A) m m'
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
      /\ srep_inf m' L HA pv z ist
      /\ rw_cells psegs m' SERWINP [CB (Z.to_nat 32768) junk']
      /\ pscells m' A (s ++ out).

  (** the zi_pure_pre of a call at dsl_serialize's sp, from named facts *)
  Ltac pzpre_k SREP HP ERR AUX MI ST CE LOSP AB ABB A16 FRM P0 P8 PCR PBL :=
    unfold zi_pure_pre; rewrite !unsigned_lit by lia;
    split; [exact SREP|]; split; [exact HP|]; split; [exact ERR|]; split; [exact AUX|]; split; [exact MI|];
    split; [exact ST|]; split; [exact CE|]; split; [unfold ZI_STACK_P; lia|]; split; [lia|]; split; [exact ABB|];
    split; [exact A16|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact FRM|];
    split; [exact P0|]; split; [exact P8|]; split; [exact PCR| exact PBL].

  Ltac pzpre_g := unfold zi_pure_pre; rewrite !unsigned_lit by lia;
    do 17 (split; [first [eassumption| reflexivity| unfold ZI_STACK_P; lia| lia]|]); first [eassumption| reflexivity| lia].

  (** the r2 epilogue from + 0x448: li a0,0 ; ld ra s0 s1 s2 ; addi sp,48 ; ret (the frame as CB 12, dict_len's C4, the rest) *)
  Ltac pkepi SPF :=
    zstep; zstep; zstep; zstep; zstep;
    match goal with D : rw_cells psegs ?mm (SPF + -48) [CB 12 _], ST : stk psegs ?mm ?lo (SPF + -48) |- _ =>
      release_frame D ST (SPF + -36) end;
    match goal with D : rw_cells psegs ?mm (SPF + -36) [C4 _], ST : stk psegs ?mm ?lo (SPF + -36) |- _ =>
      release_frame D ST (SPF + -32) end;
    match goal with D : rw_cells psegs ?mm (SPF + -32) _, ST : stk psegs ?mm ?lo (SPF + -32) |- _ =>
      release_frame D ST SPF end;
    zstep; zstep; apply evt_done.

  (** pkinf_post at the return: everything but S's cells from the context *)
  (*           (    speed): the cell conjuncts by a syntactic match on their address, not eassumption (eassumption tried the
     frame's [CB 12 _] cells against [CB (Z.to_nat 32768) _], building the unary 32768: 40 s per use) *)
  Ltac pkfin :=
    unfold pkinf_post; do 18 eexists; split; [reflexivity|];
    split; [eassumption|]; split; [unfold pkinf_X; eassumption|];
    split; [match goal with H : mem_inv psegs _ |- _ => exact H end|];
    split; [match goal with H : stk psegs _ _ _ |- _ => exact H end|];
    split; [match goal with H : RHEAP _ _ _ |- _ => exact H end|];
    split; [match goal with H : rw_cells psegs _ RERRNO [C4 _] |- _ => exact H end|];
    split; [match goal with H : rauxv_ok _ _ |- _ => exact H end|];
    split; [match goal with H : srep_inf _ _ _ _ _ _ |- _ => exact H end|];
    split; [match goal with H : rw_cells psegs _ SERWINP [CB _ _] |- _ => exact H end|];
    unfold pscells.

  (** THE TAIL: from dsl_ser_str's return (dsl_serialize + 0x1b4) to dsl_serialize's return *)
  Lemma pkinf_tail : forall (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ist : inflate_state) (s : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (w0 : word) (j12 : list byte) (r1 r8 r9 r18 : word)
      (x1 x3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= ab ->
    ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 ->
    rw_cells psegs m (SPF + -48) [CB 12 j12; C4 w0; C8 r18; C8 r9; C8 r8; C8 r1] ->
    pscells m A s ->
    srep_inf m L HA pv z ist -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    0 < pv -> pv mod 8 = 0 -> rclient_range LB (SPF + -48) pv ZSTRM_SIZE' -> (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < lo) ->
    rw_cells psegs m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (inf_blks ist) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    is_whave ist <= 32768 ->   (* GD_WHAVE32 (       ): inflateGetDictionary's new premise, for ser_win *)
    rpres LB SPF (pkinf_X SPF lo A) m0 m ->
    evt psegs (pkinf_post x3 (Z_to_bv 64 RATP) r8 r9 r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st L HA pv z ist s
                 (DslState.ser_i64 (InflateApi2.inflateMark_m ist) ++ DslZlib.ser_window (InflateApi2.inflateGetDictionary_m ist)) m0)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x1b4))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB FRM R1E A8 ASP AV FR SC SREP HP ERR AUX P0 P8 PCR PBL FPLO SW PSW STW WH32 PRA.
    unfold pscells in SC. unfold pkinf_X in PRA. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).
    (* ==== mv a0,s1 ; jal inflateMark ==== *)
    zstep. zstep.
    eapply evt_cut.
    { eapply ((zi_mark _ ZI) st LB L HA m F fc errv) with (lo := lo) (ab := ab) (z := z) (ist := ist).
      pzpre_k SREP HP ERR AUX MI ST CE LOSP AB ABB AL64 FRM P0 P8 PCR PBL. }
    cbv beta. intros ms1 [MK1 (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc1 & m1 & errv1 & -> & FRM1 & HP1 & ERR1 & AUX1 & MI1 & ST1 & PR1 & SREP1)].
    rewrite unsigned_lit in ST1, PR1 by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + 0x1bc))) by (cbn; lia).
    pxr m m1 PR1.
    assert (PRA1 : rpres LB SPF (fun a => (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWINP <= a < SERWINP + 32768)) m0 m1)
      by (eapply rpres_trans; [exact PRA| eapply rpres_weaken; [exact PR1| lia| intros ? X; exact X| intros ? []]]).
    clear PRA PR1.
    (* mark: mv s2,a0 ; sext.w a1,a0 ; mv a0,s0 ; jal ; srai a1,s2,32 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. pu32r (SPF + -48) 0x1cc. zstep. zstep. zstep. pu32r (SPF + -48) 0x1d8.
    pi64long (InflateApi2.inflateMark_m ist).
    (* ==== auipc a0 ; addi s2,a0 (ser_win) ; addi a2,sp,12 ; mv a0,s1 ; mv a1,s2 ; jal inflateGetDictionary ==== *)
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
    zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with H : rw_cells psegs ?mc (SPF + -48) (CB 12 ?jj :: ?rest) |- _ =>
      pose proof (proj1 (rw_cells_app psegs mc (SPF + -48) [CB 12 jj] rest) H) as [F0 FRa]; clear H end.
    cbn [cells_size csize Nat.add] in FRa. replace (SPF + -48 + Z.of_nat 12) with (SPF + -36) in FRa by lia.
    match goal with H : rw_cells psegs ?mc (SPF + -36) (C4 ?w :: ?rest) |- _ =>
      pose proof (proj1 (rw_cells_app psegs mc (SPF + -36) [C4 w] rest) H) as [FD FRr]; clear H end.
    cbn [cells_size csize Nat.add] in FRr. replace (SPF + -36 + Z.of_nat 4) with (SPF + -32) in FRr by lia.
    assert (DL4 : (SPF + -36) mod 4 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    match goal with MIc : mem_inv psegs ?mc, SWc : rw_cells psegs ?mc SERWINP [CB _ ?jk] |- _ =>
      eapply evt_cut; [ eapply ((zi_getdict _ ZI) st LB L HA mc F fc1) with (lo := lo) (ab := ab) (z := z) (ist := ist) (dict := SERWINP) (dlp := SPF + -36) (junk := jk) |] end.
    1: pzpre_g. 1: match goal with H : rw_cells psegs _ SERWINP [CB _ _] |- _ => exact H end. 1: unfold SERWINP; lia. 1: unfold SERWINP, RERRNO; lia. 1: unfold SERWINP, RAUXV_CELL; lia. 1: exact SWLO.
    1: exact FD. 1: exact DL4. 1: lia. 1: rewrite unsigned_lit by lia; lia. 1: right; unfold SERWINP; lia.
    1: destruct PSW; [right| left]; unfold ZSTRM_SIZE'; lia.
    1: right; pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia)); unfold ZSTRM_SIZE'; lia.
    1: exact STW.
    1: exact WH32.
    cbv beta. intros ms4 PO4. rewrite EGD in PO4.
    destruct PO4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc4 & m4 & -> & FRM4 & RCR & DDB & DDL & MU4 & WM4 & MI4 & ST4
                     & ERR4 & AUX4 & DC4 & DLc4 & SREP4).
    rewrite unsigned_lit in MU4, ST4 by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + 0x1f0))) by (cbn; lia).
    match goal with HPc : RHEAP st LB ?mc |- _ =>
      assert (HP4 : RHEAP st LB m4)
        by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HPc| exact MU4| exact WM4|];
            constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, SERWINP; cbn; lia|];
            constructor; [left; cbn; lia|]; constructor; [left; cbn; lia| constructor]); clear HPc end.
    (* S's cells: outside GetDictionary's footprint (pxk drops them: the dsl_ser_* posts re-give them) *)
    match goal with H : rw_cells psegs ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC4 : rw_cells psegs m4 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; lia]); clear H end.
    match type of MU4 with munch _ ?mo _ => pxk mo m4 MU4 WM4 end.
    ppra MU4 WM4.
    change Z_OK with 0 in DLc4.
    (* bnez a0 -> the -1 word *)
    zstep.
    destruct (Z.eqb_spec rcv 0) as [R0|R0].
    - subst rcv. br_f K0. clear K0. cbn [Z.eqb] in DLc4.
      (* lw s1,12(sp) ; lui a0,8 ; bltu a0,s1 -> the -1 word (dict_len <= 32768 here) *)
      zstep. zstep. zstep.
      assert (ZL0 : 0 <= zlength dd) by exact (Zle_0_nat _).
      rewrite (sx32_small (zlength dd)) by lia. br_f K1. clear K1.
      (* mv a0,s0 ; mv a1,s1 ; jal dsl_ser_u32 (dict_len) *)
      zstep. zstep. zstep. pu32r (SPF + -48) 0x20c. pu32gd (zlength dd).
      (* beqz s1 *)
      zstep.
      destruct (Z.eq_dec (zlength dd) 0) as [DZ|DN].
      + (* no window bytes: the epilogue *)
        br_t K2. clear K2.
        assert (DD0 : dd = []) by (destruct dd; [reflexivity| unfold Prelim.zlength, ZIface.zlength in DZ; cbn [length] in DZ; lia]).
        subst dd.
        pkepi SPF. pkfin.
        cbn [DslZlib.ser_window]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; cbn; lia]).
        rewrite app_nil_r. rewrite <- !app_assoc in *. psc_exactd.
      + br_f K2. clear K2.
        (* the window bytes: P_serwin.pwin_I from + 0x210 *)
        match goal with H : rw_cells psegs ?mm SERWINP [CB _ (to_bytes dd ++ ?jr)] |- _ =>
          pose proof H as [[_ BYW] _]; cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in BYW; rewrite app_nil_r in BYW;
          apply bytes_at_app in BYW; destruct BYW as [BYW _] end.
        assert (LTB : Z.of_nat (length (to_bytes dd)) = zlength dd) by (unfold to_bytes; rewrite length_map; reflexivity).
        rewrite <- LTB.
        eapply evt_cut; [ eapply (pwin_I A SERWINP _ (to_bytes dd) _ F _ lo) |].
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
        intros ms6 PO6. destruct PO6 as (? & ? & ? & ? & ? & ? & ? & mk6 & -> & MU6 & WM6 & MI6 & SC6). unfold pscells in SC6.
        match type of MU6 with munch _ ?mo _ => pxk mo mk6 MU6 WM6 end. ppra MU6 WM6.
        rewrite (pto_bytes_unsigned dd DDB) in SC6.
        pkepi SPF. pkfin.
        cbn [DslZlib.ser_window]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; lia]).
        rewrite <- !app_assoc in SC6. exact SC6.
    - assert (KE : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. apply Z.eqb_neq. replace (bv_unsigned z64) with 0 by reflexivity.
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        Z.div_mod_to_equations; lia. }
      rewrite KE. cbn [negb].
      replace (rcv =? 0) with false in DLc4 by (symmetry; apply Z.eqb_neq; exact R0).
      (* + 0x430: li a1,-1 ; mv a0,s0 ; jal dsl_ser_u32 ; j + 0x448 *)
      zstep. zstep. zstep. pu32r (SPF + -48) 0x43c. pu32gd 4294967295.
      zstep.
      pkepi SPF. pkfin.
      cbn [DslZlib.ser_window]. change Z_OK with 0. replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact R0).
      cbn [andb].
      match goal with H : rw_cells psegs _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- !app_assoc in H; exact H end.
  Qed.
End PKInfB.

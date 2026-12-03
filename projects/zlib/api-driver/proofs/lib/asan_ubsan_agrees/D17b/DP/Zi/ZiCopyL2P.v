(** * DP/Zi/ZiCopyL2P: ZI_COPY_P layer 2 (mmap-port,           ): inflateCopy's contract at ZiRepP.srep_inf, from the walk
    (ZiCopyWalkPProof.copy_walkP23) and the byte view (ZiCopyViewP). [inflateCopy_stmtP_A] is ZiStmt2DP.inflateCopy_stmtP at
    ZiRepP.srep_inf with the two statement gaps carried as named premises in the (A) form, until the rulings lay:
    - G1 (      ; ruled (C) + (B) at       ): the source's code pointers inside codes[0 .. ENOUGH-1] ([ZiCopyP.cp_ok]); under
      (B) it follows from the twin's isk_ranges;
    - G3 (      ): dest outside the image, as inflate_stmtP's outp (dsl.c's statics lie in the image).
    The source keeps its representation over the grown block map; the copy's representation is the source's bytes moved
    by the walk with the patched fields, its twin the source's twin with the two block ids set.
    [zi_copy_P] is the laid statement (ZiStmt2DP r9, G3 in it) from the A form, under [RANGES_LT] (G1 in the (B) form:
    isk_ranges's code pointers below 1444), which pc-inflate's carrier batch makes one projection. NEW. *)
(*        (seat of             , on loan to             )             A LABELLED TRIAL EDITION: NOT THE ROW OWNER's
   EDITION (the Orig row is           's), UNREAD. FOR THE ORIGINAL (issued zlib 1.4, no patch 02) inflateCopy AT THE
   PLAIN BUILD, over my ZiCopyWalkPProof edition (its [copy_walkP23] has one new premise, in bytes: `in_codes S lc <->
   in_codes S dc`).             original-program tree's                        b9626fa1 (the moved text). The plain
   twin of       's ZiCopyL2U edition         ; the differences, each marked `      `:
   (1) [in_codes_cpa] (new, pure): on a state block outside the image a code pointer's address lies in the block's own
       codes[] exactly when the pointer is a dynamic one (InflateTabSame.cdyn); the PLACEMENT form (isk_inv's
       `S + 7176 <= img_lo \/ img_hi <= S`).
   (2) the A form [inflateCopy_stmtP_A] has ONE new named premise, G1b, after G1: InflateTabSame.tab_same ist (the
       source's lencode is a dynamic pointer exactly when its distcode is). [zi_copy_PA] gives the walk its new premise
       from G1b and (1). [zi_copy_PA_ok] has NO open hypothesis.
   (3) the laid statement ZiStmt2DP.inflateCopy_stmtP has ONE premise more by             's ruling (A),
       `InflateCarReq.CARw ist` (my one-line edition of                                ): [zi_copy_P] takes it and
       reads G1b from it: the carrier's fourth conjunct is the table invariant (spec/zmodel/InflateCarTabs.carw_tabs:
       `CARw s -> InflateTabSame.TABS s`; TABS' first conjunct is tab_same).
   EDITION 2 (          , over the carrier package laid in this tree: InflateCarReq         , InflateCarTabs         ):
   edition 1 (        ) carried ONE marked open hypothesis, [lendist_own] (LENDIST_OWN in Section Laid and Section
   Discharge), because the tree's CARw had no table conjunct then. IT IS GONE: no open hypothesis is left; the
   exported types of [zi_copy_P] and [zi_copy_P_ok] are the standing text's again (over the new statement). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateTabSame.   (*         cdyn, tab_same *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarTabs.   (*       , edition 2: carw_tabs *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (*      ZdStmtDP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawP ZiRepP ZiLawsP ZiCopyP ZiCopyWalkP ZiCopyWalkPLem ZiCopyViewP ZiCopyWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSetdictKitP.   (* win_cells_of_rw, bytes1_of_cell *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation CPA := (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix).

(** a block the map finds is filed under its id *)
Lemma bmap_some_fst : forall bl LBL b blk, bmap bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[i x] bl IH]; intros [|blk' LBL] b blk H; cbn in H |- *; try discriminate.
  destruct (N.eqb_spec i b) as [<-|NE]; [left; reflexivity| right; eapply IH; exact H].
Qed.

(** the twin's core fields (SEQ's first conjunct) that the copy reads *)
Lemma seq_copy_facts : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_wbits s' = is_wbits s /\ is_window_blk s' = is_window_blk s /\ is_lencode s' = is_lencode s
  /\ is_distcode s' = is_distcode s /\ is_self_blk s' = is_self_blk s /\ is_head s' = is_head s /\ is_whave s' = is_whave s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

(** the window bytes' range, one projection of isk_ranges *)
Lemma ranges_window : forall s, ZiRepP.isk_ranges s ->
  forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256.
Proof.
  intros s R.
  destruct R as (_ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & _ & _ & _ & _ & _ & _
                 & RW & _).
  exact RW.
Qed.

Lemma nth_firstn_lt : forall (T : Type) (n i : nat) (l : list T) (d : T), (i < n)%nat -> nth i (firstn n l) d = nth i l d.
Proof.
  induction n as [|n IH]; intros i l d H; [lia|].
  destruct l as [|x l]; [destruct i; reflexivity|]. destruct i as [|i]; [reflexivity|]. cbn [firstn nth]. apply IH. lia.
Qed.

(** the copy's twin. zlib 1.4 (                 ): the model's copy has a window array A (the grant's G0 bytes with the
    source's first whave over them), the memory's copy another one, A' (what the new block holds): the twin is the
    source's twin with the copy's two block ids and A'. SEQ asks the two arrays for one length and agreement on
    [0, whave) only; WDW of the model's copy needs A's length *)
Lemma seq_copy : forall s s' b ow A A', InflateIeq.SEQ s s' -> (ow = None <-> is_window_blk s = None) ->
  arr_len A' = arr_len A -> (forall i, 0 <= i < is_whave s -> arr_get A' i = arr_get A i) ->
  arr_len A = match ow with Some _ => 2 ^ is_wbits s | None => arr_len (is_window s) end ->
  InflateIeq.SEQ (iset_window (iset_window_blk (iset_self_blk s b) ow) A)
                 (iset_window (iset_window_blk (iset_self_blk s' b) ow) A').
Proof.
  intros s s' b ow A A' (CE & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & WD & C19)
    HO HL HAG HA.
  unfold InflateIeq.SEQ, InflateIeq.SEQX.
  split.
  { unfold InflateIeq.icoreq in *.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
         is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk is_reqwrap is_reqbits
         iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
    injection CE. intros. congruence. }
  split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|]. split; [exact C6|]. split; [exact C7|].
  split; [exact C8|]. split; [exact C9|]. split; [exact C10|]. split; [exact C11|]. split; [exact C12|].
  split; [exact HL|]. split; [exact C14|]. split; [exact C15|]. split; [exact C16|]. split; [exact HAG|].
  split; [| exact C19].
  unfold InflateIeq.WDW in *.
  cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
  destruct WD as (W1 & W2 & W3 & W4 & W5 & W6).
  split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W5|].
  destruct ow as [w|]; destruct (is_window_blk s) as [w0|].
  - destruct W6 as (_ & W6b). split; [exact HA| exact W6b].
  - exfalso. assert (E : @None N = None) by reflexivity. apply (proj2 HO) in E. discriminate.
  - exfalso. assert (E : @None N = None) by reflexivity. apply (proj1 HO) in E. discriminate.
  - destruct W6 as (W6a & W6b). split; [exact W6a| rewrite HA; exact W6b].
Qed.

(**                   (1), the plain twin of       's: on a state block outside the image, a code pointer's address lies
    in the block's own codes[] exactly when the pointer is a dynamic one (the two fixed tables are in the image) *)
Lemma in_codes_cpa : forall S c, ZiCopyP.cp_ok c -> 0 < S -> (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  (ZiCopyP.in_codes S (CPA S c) <-> InflateTabSame.cdyn c = true).
Proof.
  intros S c OK S0 SO. destruct c as [o| |]; cbn [ISLayout.codeptr_addr InflateTabSame.cdyn].
  - split; [intros _; reflexivity| intros _].
    unfold ZiCopyP.cp_ok, ZiCopyP.in_codes, ZiCopyP.codes_lo, ZiCopyP.codes_last, ZiCopyP.IS_CODES, ZiCopyP.CODE_SIZE,
      ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS in *. cbn in *. lia.
  - assert (N : ~ ZiCopyP.in_codes S AddrP.d_inflate__fixedtables__lenfix).
    { unfold ZiCopyP.in_codes, ZiCopyP.codes_lo, ZiCopyP.codes_last, ZiCopyP.IS_CODES,
        ZiCopyP.CODE_SIZE, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS. cbn. lia. }
    split; [intros H; exfalso; exact (N H)| intros E; discriminate E].
  - assert (N : ~ ZiCopyP.in_codes S AddrP.d_inflate__fixedtables__distfix).
    { unfold ZiCopyP.in_codes, ZiCopyP.codes_lo, ZiCopyP.codes_last, ZiCopyP.IS_CODES,
        ZiCopyP.CODE_SIZE, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS. cbn. lia. }
    split; [intros H; exfalso; exact (N H)| intros E; discriminate E].
Qed.

Section C.
  Context {rc : runConstT}.
  Hypothesis WALK : ZiCopyWalkPProof.copy_walkP23.

  (** two one-byte cells at one address hold one value *)
  Lemma cell1_det : forall (m : mem) a v1 v2, MemRel.cell psegs m a 1 v1 -> MemRel.cell psegs m a 1 v2 -> 0 <= a < 2^64 ->
    0 <= v1 < 256 -> 0 <= v2 < 256 -> v1 = v2.
  Proof.
    intros m a v1 v2 C1 C2 A R1 R2.
    apply ZiSetdictKitP.bytes1_of_cell in C1; [| exact A]. apply ZiSetdictKitP.bytes1_of_cell in C2; [| exact A].
    destruct C1 as (_ & _ & C1). destruct C2 as (_ & _ & C2).
    specialize (C1 0%nat ltac:(cbn; lia)). specialize (C2 0%nat ltac:(cbn; lia)).
    rewrite C1 in C2. cbn [nth_error] in C2.
    assert (E : Z_to_bv 8 v1 = Z_to_bv 8 v2) by (apply (f_equal (fun o => match o with Some x => x | None => Z_to_bv 8 v1 end)) in C2; exact C2).
    apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
    change (2 ^ Z.of_N 8) with 256 in E. rewrite !Z.mod_small in E by lia. exact E.
  Qed.

  (** ZiStmt2DP.inflateCopy_stmtU at ZiRepP.srep_inf, with G1 and G3 as named premises *)
  Definition inflateCopy_stmtP_A : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv pd : Z) (errv : word) (z : zstrm) (ist : inflate_state) (pdj : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      (* G1 *) ZiCopyP.cp_ok (is_lencode ist) /\ ZiCopyP.cp_ok (is_distcode ist) ->
      (* G1b,                   (2): lencode is a dynamic pointer exactly when distcode is (InflateTabSame.tab_same) *)
      InflateTabSame.tab_same ist ->
      rw_cells psegs m pd [CB (Z.to_nat ZSTRM_SIZE') pdj] -> pd mod 8 = 0 -> 0 < pd -> rclient_range (LB ++ LBL) (bv_unsigned sp) pd ZSTRM_SIZE' ->
      (* G3 *) pd + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pd ->
      pd + ZSTRM_SIZE' <= ab ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      (forall a, pd <= a < pd + ZSTRM_SIZE' -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      (* zlib 1.4 (                 ): the row is Api14.inflateCopy14_m; a failed copy stores dest->state = NULL *)
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk ist) d) st
        (fun r st' ms' => let '(res, d') := r in let '(od, rcv) := res in
           zi_hook_post (fun a => (pd <= a < pd + ZSTRM_SIZE') \/ ZdStmtDP.hook_XP a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => fr = []
                /\ ZiRepP.srep_inf m' L' HA pv z ist
                /\ match od with
                   | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks dd) /\ ZiRepP.srep_inf m' L' HA pd z dd
                                /\ is_head dd = is_head ist
                   | None => rcv <> Z_OK /\ nb = [] /\ exists pdj', rw_cells psegs m' pd [CB (Z.to_nat ZSTRM_SIZE') pdj']
                   end)
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATECOPY) fc None m (seg_rom psegs)).

  Local Ltac hidec H := match type of H with ?T => change (ZiCopyWalkPLem.hide T) in H end.
  Local Ltac unh H := unfold ZiCopyWalkPLem.hide in H.

  Theorem zi_copy_PA : inflateCopy_stmtP_A.
  Proof.
    unfold inflateCopy_stmtP_A.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo ab pv pd errv z ist pdj PRE SR (LOK & DOK) LDM PDC PD8 PD0 PDR PDO PDAB (bP & INP & PV1 & PV2) PDAP.
    destruct PRE as (HP & LBL0 & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1
                     & CFG & IDS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ZSTRM_SIZE' in *. change (Z.to_nat 112) with 112%nat in PDC.
    pose proof SR as (s' & (SQ & RQ) & S & W & h & SAt).
    destruct (seq_copy_facts ist s' SQ) as (EMD & EWB & EWN & ELC & EDC & ESF & EHD & EWH).
    (* zlib 1.4: SEQ's window clauses and WDW of the model's state (whave <= 2^wbits with a window) *)
    pose proof SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CWL & _ & _ & _ & CWA & WDI & _).
    pose proof SAt as (ZSR & _ & _ & _ & WN & RG & (GS & GW) & _ & _ & IV).
    pose proof (ranges_window s' RG) as RWIN.
    pose proof ZSR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _). clear ZSR.
    destruct IV as (S8 & (S0 & SO) & SH & WEQ & WPr & _).
    unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SH, SO.
    destruct RG as (RM1 & _ & _ & _ & _ & _ & _ & _ & RWB & _ & _ & _ & _ & _ & _ & _ & _ & RLC & RDC & _ & _ & _ & _ & _ & _
                    & RNX & _).
    unfold HEAD, SYNC in RM1.
    rewrite <- ELC in LOK. rewrite <- EDC in DOK.
    unfold InflateTabSame.tab_same in LDM. rewrite <- ELC, <- EDC in LDM.                   
    (* every disjunction, implication and structured fact hidden from lia (it splits them); unfolded where read *)
    hidec LDM. hidec SR. hidec SAt. hidec SO. hidec WEQ. hidec WPr. hidec PDR. hidec PDO. hidec PDAP. hidec WN.
    (* zlib 1.4: with a window, whave is inside it (WDW of the model's state; the twin has the same core fields) *)
    assert (WHB : W <> 0 -> 0 <= is_whave s' <= 2^(is_wbits s')).
    { intros WNZ. rewrite EWH, EWB. unh WEQ.
      unfold InflateIeq.WDW in WDI. destruct WDI as (WBI & _ & (WH0 & WH1) & _ & _ & WM).
      assert (0 < 2^(is_wbits ist)) by (apply Z.pow_pos_nonneg; lia).
      destruct (is_window_blk ist) as [bw|] eqn:EBI.
      - destruct WM as (_ & [WS0|WS0]); lia.
      - exfalso. apply WNZ. apply WEQ. first [exact EWN | rewrite EWN; first [reflexivity | exact EBI]]. }
    hidec WHB.
    (* the source's blocks: the state's, the z_stream's, the window's *)
    destruct GS as (bS & LS & ES & RS). unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in ES. unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in RS.
    pose proof (bmap_In _ _ _ _ LS) as INS.
    assert (INS' : In bS (LB ++ LBL)) by (apply in_or_app; right; exact INS).
    pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bS HP INS') as (BS1 & BS2 & BS3 & BS4 & BS5).
    pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bP HP INP) as (BP1 & BP2 & BP3 & BP4 & BP5).
    hidec BS5. hidec BP5.
    assert (WB : W <> 0 -> exists bW, In bW (LB ++ LBL) /\ blk_addr bW <= W /\ W + 2^(is_wbits s') <= blk_addr bW + blk_size bW).
    { intros WNZ. unh WPr. destruct (WPr WNZ) as (WB0 & WLEN & _). unfold ZRepP.ogrant_at_hz in GW.
      destruct (is_window_blk s') as [bw|] eqn:EBW; [| exfalso; exact (WNZ GW)].
      destruct GW as (bW & LW & EW & RW). exists bW. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in EW. rewrite WLEN in RW.
      split; [apply in_or_app; right; exact (bmap_In _ _ _ _ LW)| split; lia]. }
    destruct (ZiCopyViewP.copy_open st (LB ++ LBL) _ HA m pv z s' S W h bS bP HP SAt INS' ltac:(lia) ltac:(lia) INP PV1 PV2 WB)
      as (z0 & z1 & b1 & b2 & b2' & b3 & b4 & b5 & wb & ZSC & ISC & WCC).
    hidec WB. hidec WCC.
    (* the source's ranges apart from dest's (pointwise in the premise) *)
    assert (APV : pd + 112 <= pv \/ pv + 112 <= pd).
    { apply ZiCopyWalkPLem.apart_of_pointwise; [lia| lia|]. intros a Ha Hb. unh PDAP. apply (proj1 (PDAP a Ha)).
      unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia. }
    assert (APS : pd + 112 <= S \/ S + 7176 <= pd).
    { apply ZiCopyWalkPLem.apart_of_pointwise; [lia| lia|]. intros a Ha Hb. unh PDAP. apply (proj2 (PDAP a Ha)).
      apply (ZRepLawsP.grant_in _ (is_self_blk ist) S 7176 a); [| apply ZiLawsP.in_inf_self| exact Hb].
      rewrite <- ESF. exists bS. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. split; [exact LS| split; lia]. }
    assert (APW : W <> 0 -> pd + 112 <= W \/ W + 2^(is_wbits s') <= pd).
    { intros WNZ. unh WPr. destruct (WPr WNZ) as (WB0 & WLEN & _). assert (0 < 2^(is_wbits s')) by (apply Z.pow_pos_nonneg; lia).
      apply ZiCopyWalkPLem.apart_of_pointwise; [lia| lia|]. intros a Ha Hb. unh PDAP. apply (proj2 (PDAP a Ha)).
      unfold ZRepP.ogrant_at_hz in GW. destruct (is_window_blk s') as [bw|] eqn:EBW; [| exfalso; exact (WNZ GW)].
      apply (ZRepLawsP.grant_in _ bw W (arr_len (is_window s')) a); [exact GW| | rewrite WLEN; exact Hb].
      apply ZiLawsP.in_inf_win. congruence. }
    hidec APV. hidec APS. hidec APW.
    eapply implM_mono.
    { apply (WALK d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc lo ab errv ist pv pd S W z0 z1 pdj b1 b2 b2' b3 b4 b5 wb 0 (is_mode s') (is_wbits s') (is_whave s')
                (CPA S (is_lencode s')) (CPA S (is_distcode s')) (S + 1384 + 4 * is_next s')).
      - exact HP.
      - exact LBL0.
      - exact AEF.
      - exact ERR.
      - exact AUX.
      - exact MI.
      - exact ST.
      - exact ATL.
      - unfold ZiCopyWalkP.ZC_STACK_P. unfold ZI_STACK_P in LOSP. exact LOSP.
      - exact SPAB.
      - exact AB.
      - exact SP16.
      - exact TP.
      - exact RAE.
      - exact FRM.
      - exact SCH.
      - exact AN0.
      - unfold ZI2_TICKS in AN1. exact AN1.
      - exact CFG.
      - exact IDS.
      - exact ZSC.
      - exact PV0.
      - unfold ZiCopyWalkP.ZS_SIZE. lia.
      - exact PV8.
      - unfold ZiCopyWalkP.ZS_SIZE. right; right. exists bP. split; [exact INP| lia].
      - unh BP5. unfold ZiCopyWalkP.no_hookX, ZiCopyWalkP.ZS_SIZE, HookP.hook_X, PAEF_BLOCK. intros a Ha HX. lia.
      - exact ISC.
      - exact S0.
      - unfold ZiCopyWalkP.IST_SIZE. lia.
      - exact S8.
      - unfold ZiCopyWalkP.IST_SIZE. right; right. exists bS. split; [exact INS'| lia].
      - unh SO. unfold ZiCopyWalkP.no_hookX, ZiCopyWalkP.IST_SIZE, HookP.hook_X, PAEF_BLOCK. intros a Ha HX. lia.
      - lia.
      - lia.
      - unfold ZiCopyP.codes_lo, ZiCopyP.CODE_SIZE, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS, ZiCopyP.IS_CODES. cbn. lia.
      - destruct (is_lencode s') as [o| |]; cbn [ISLayout.codeptr_addr];
          unfold ZiCopyP.cp_ok, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS in LOK; cbn in LOK; lia.
      - destruct (is_distcode s') as [o| |]; cbn [ISLayout.codeptr_addr];
          unfold ZiCopyP.cp_ok, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS in DOK; cbn in DOK; lia.
      - (*        (2): the walk's new premise (lencode in codes[] iff distcode), from G1b and in_codes_cpa *)
        unh LDM. unh SO.
        pose proof (in_codes_cpa S _ LOK S0 SO) as IL. pose proof (in_codes_cpa S _ DOK S0 SO) as ID.
        split; intros H.
        + apply (proj2 ID). rewrite <- LDM. apply (proj1 IL). exact H.
        + apply (proj2 IL). rewrite LDM. apply (proj1 ID). exact H.
      - unh WPr. destruct (Z.eq_dec W 0) as [E|E]; [lia| destruct (WPr E) as (_ & _ & (Q1 & _) & _); lia].
      - intros WNZ. unh WPr. unh WB. unh WCC.
        destruct (WPr WNZ) as (WB0 & WLEN & (Q1 & Q2) & Q3). destruct (WB WNZ) as (bW & INW & BW1 & BW2).
        rewrite WLEN in Q2, Q3.
        split; [exact WB0|]. split; [exact Q3|]. split; [exact (WCC WNZ)|].
        split; [right; right; exists bW; split; [exact INW| lia]|].
        split; [unfold ZiCopyWalkP.no_hookX, HookP.hook_X, PAEF_BLOCK; intros a Ha HX; lia|].
        unh WHB. exact (WHB WNZ).
      - exact PDC.
      - exact PD0.
      - unfold ZiCopyWalkP.ZS_SIZE. lia.
      - exact PD8.
      - unfold ZiCopyWalkP.ZS_SIZE. exact PDR.
      - unh PDO. unfold ZiCopyWalkP.no_libX, ZiCopyWalkP.lib_X, ZiCopyWalkP.ZS_SIZE, HookP.hook_X, PAEF_BLOCK, PAEF_EXT.
        intros a Ha HX. lia.
      - unfold ZiCopyWalkP.ZS_SIZE. exact PDAB.
      - unfold ZiCopyWalkP.ZS_SIZE. exact APV.
      - unfold ZiCopyWalkP.ZS_SIZE, ZiCopyWalkP.IST_SIZE. exact APS.
      - unfold ZiCopyWalkP.ZS_SIZE. exact APW.
      - symmetry. exact EMD.
      - symmetry. exact EWB.
      - symmetry. exact EWH.
      - rewrite <- EWN. exact WEQ. }
    (* ---- the post ---- *)
    intros [[os rcv] d'] st' ms' H.
    destruct H as (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & errv'
                   & nb & NL & EMS & FRM' & ED & AN' & NBR & NBD & LNL & HP' & SO' & AEF' & MI' & ST' & ERR' & AUX' & RCV & HM).
    (* what the walk may write: dest's 112 bytes and hook_X *)
    assert (RPX : rpres (LB ++ LBL) (bv_unsigned sp) (fun a => (pd <= a < pd + 112) \/ HookP.hook_X a) m m').
    { destruct os as [dd|].
      - destruct HM as (_ & RP & _). eapply rpres_weaken; [exact RP| lia| auto|].
        intros a Ha. unfold ZiCopyWalkP.ccX, ZiCopyWalkP.ZS_SIZE in Ha. exact Ha.
      - (* zlib 1.4: a failure writes dest too (dest->state = NULL) *)
        destruct HM as (_ & _ & _ & RP & _). eapply rpres_weaken; [exact RP| lia| auto|].
        intros a Ha. unfold ZiCopyWalkP.ccX, ZiCopyWalkP.ZS_SIZE in Ha. exact Ha. }
    assert (EB : d_blocks d' = nb ++ d_blocks d) by (rewrite ED; reflexivity).
    (* the source keeps its representation: its bytes are not written, its ids are not the grants' *)
    assert (SRC' : ZiRepP.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv z ist).
    { apply (ZiLawsP.srep_inf_map_ok m' (bmap (d_blocks d) LBL) _ HA pv z ist).
      - apply (ZiLawsP.srep_inf_frame_ok m m' _ HA pv z ist SR).
        unh PDAP. unh BP5.
        intros a [FA|(b0 & blk0 & IN0 & L0 & R0)].
        + unfold fp_strm, DslZlib.SIZEOF_z_stream in FA. cbn in FA.
          apply RPX; [lia| apply (rclient_range_addr (LB ++ LBL) (bv_unsigned sp) pv 112 a); [right; right; exists bP; split; [exact INP| lia]| lia]|].
          intros [XP|XH]; [apply (proj1 (PDAP a XP)); unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; lia|].
          unfold HookP.hook_X, PAEF_BLOCK in XH. lia.
        + pose proof (bmap_In _ _ _ _ L0) as INB.
          assert (INB' : In blk0 (LB ++ LBL)) by (apply in_or_app; right; exact INB).
          pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk0 HP INB') as (K1 & K2 & K3 & K4 & K5).
          apply RPX; [lia| apply (rclient_range_addr (LB ++ LBL) (bv_unsigned sp) (blk_addr blk0) (blk_size blk0) a);
                           [right; right; exists blk0; split; [exact INB'| lia]| lia]|].
          intros [XP|XH]; [apply (proj2 (PDAP a XP)); exists b0, blk0; split; [exact IN0|]; split; [exact L0| exact R0]|].
          unfold HookP.hook_X, PAEF_BLOCK in XH. lia.
      - intros b0 IN0. apply bmap_app_new; [exact LNL|]. intros INN. apply NBR in INN.
        assert (INF : In b0 (map fst (d_blocks d))).
        { unfold inf_blks in IN0. destruct IN0 as [E|IN0].
          - subst b0. rewrite <- ESF. exact (bmap_some_fst _ _ _ _ LS).
          - rewrite <- EWN in IN0. unfold ZRepP.ogrant_at_hz in GW. destruct (is_window_blk s') as [bw|]; cbn [oblk In] in IN0;
              [destruct IN0 as [<-|[]]; destruct GW as (bW & LW & _); exact (bmap_some_fst _ _ _ _ LW)| destruct IN0]. }
        destruct IDS as (IDF & _). rewrite Forall_forall in IDF. apply in_map_iff in INF. destruct INF as ([b1' x] & E1 & IN1).
        cbn in E1. subst b1'. pose proof (IDF _ IN1) as IB. cbn in IB. lia. }
    unfold zi_hook_post.
    exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', errv', nb, NL, [], LBL.
    split; [exact EMS|]. split; [exact FRM'|]. split; [exact RCV|].
    split; [cbn [fold_right]; exact ED|].
    split; [unfold ZI2_TICKS; exact AN'|].
    split; [exact NBR|]. split; [exact NBD|]. split; [exact LNL|].
    split; [cbn [fold_right]; exact LBL0|].
    split; [reflexivity|].
    split; [exact HP'|]. split; [exact SO'|]. split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|].
    split; [exact ERR'|]. split; [exact AUX'|].
    split; [eapply rpres_weaken; [exact RPX| lia| auto| intros a [Ha|Ha]; [left; exact Ha| right; exact Ha]]|].
    rewrite EB.
    split; [reflexivity|]. split; [exact SRC'|].
    destruct os as [dd|].
    - (* Z_OK: the copy *)
      destruct HM as (RC & _ & PERM & (b & ow & A & EDD & ALEN & AAG) & blkS & NS & W' & BS & ENS & INNS & SZS & MW & WEQ' & APN
                      & APW' & NIS & NZS & NWC).
      subst dd.
      cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits] in BS, MW.
      unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in ENS. unfold ZiCopyWalkP.IST_SIZE, ZiCopyWalkP.ZS_SIZE in SZS, APN, APW'.
      assert (INNS' : In blkS (LB ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INNS).
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP' INNS') as (N1 & N2 & N3 & N4 & N5).
      hidec WEQ'. hidec APN. hidec APW'. hidec N5. hidec PERM. hidec NIS. hidec NZS. hidec NWC.
      (* the copy's window: present iff the source's *)
      assert (WO : W' = 0 <-> ow = None).
      { destruct ow as [bw|]; [| split; [intros _; reflexivity| intros _; exact MW]].
        destruct MW as (blkW & BW & EW & INW & SZW). unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in EW.
        assert (INW' : In blkW (LB ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INW).
        pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP' INW') as (M1 & _).
        split; [intros E; exfalso; lia| intros E; discriminate E]. }
      split; [exact RC|]. split; [exact PERM|]. split; [| reflexivity].
      (* zlib 1.4: the array the copy's window block holds: the source twin's own array without a window; with one, the
         new block's bytes, whose first whave are the source's (the memcpy of whave bytes) *)
      assert (TW : exists A' : arr, arr_len A' = arr_len (is_window s')
                 /\ (W' <> 0 -> MemRel.cells psegs m' W' 1 1 (arr_len A') (arr_get A') /\ wr_at psegs m' W' (arr_len A'))
                 /\ (forall i, 0 <= i < arr_len A' -> 0 <= arr_get A' i < 256)
                 /\ (forall i, 0 <= i < is_whave ist -> arr_get A' i = arr_get A i)).
      { destruct (Z.eq_dec W' 0) as [WZ'|WNZ'].
        - exists (is_window s'). split; [reflexivity|]. split; [intros H; exfalso; exact (H WZ')|]. split; [exact RWIN|].
          intros i Hi. rewrite (CWA i Hi). symmetry. apply AAG. rewrite EWH. exact Hi.
        - assert (WNZ : W <> 0) by (unh WEQ'; intros E; apply WNZ'; apply WEQ'; exact E).
          unh WPr. destruct (WPr WNZ) as (WB0 & WLEN & (Q1 & Q2) & Q3).
          unh NWC. destruct (NWC WNZ') as (wb' & RWB' & FEQ).
          unh WHB. pose proof (WHB WNZ) as (WH0 & WH1).
          assert (PW : 0 < 2^(is_wbits s')) by (apply Z.pow_pos_nonneg; lia).
          exists (arr_init (2^(is_wbits s')) (fun i => bv_unsigned (nth (Z.to_nat i) wb' (Z_to_bv 8 0)))).
          split; [rewrite arr_len_init; symmetry; exact WLEN|].
          split.
          { intros _. rewrite arr_len_init. split.
            - intros i Hi. rewrite arr_get_init. cbv beta.
              assert (IB : 0 <= i < Z.of_nat (Z.to_nat (2^(is_wbits s')))) by (rewrite Z2Nat.id by lia; exact Hi).
              pose proof (ZiSetdictKitP.win_cells_of_rw m' W' _ wb' RWB' i IB) as CW. cbv beta in CW. exact CW.
            - eapply rw_cells_wr_at; [exact RWB'| rewrite ZiCopyWalkPLem.cb_size; lia]. }
          split.
          { intros i Hi. rewrite arr_get_init. cbv beta.
            pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) wb' (Z_to_bv 8 0))) as RB. unfold bv_modulus in RB.
            change (2 ^ Z.of_N 8) with 256 in RB. exact RB. }
          intros i Hi. rewrite arr_get_init. cbv beta.
          assert (IW : 0 <= i < is_whave s') by (rewrite EWH; exact Hi).
          (* the byte at i: the copy's = the source's (the first whave bytes are copied) = the source twin's array's *)
          replace (nth (Z.to_nat i) wb' (Z_to_bv 8 0)) with (nth (Z.to_nat i) wb (Z_to_bv 8 0)).
          2:{ rewrite <- (nth_firstn_lt _ (Z.to_nat (is_whave s')) (Z.to_nat i) wb) by lia.
              rewrite <- (nth_firstn_lt _ (Z.to_nat (is_whave s')) (Z.to_nat i) wb') by lia. rewrite FEQ. reflexivity. }
          unh WCC. unh WN.
          assert (IB : 0 <= i < Z.of_nat (Z.to_nat (2^(is_wbits s')))) by (rewrite Z2Nat.id by lia; lia).
          pose proof (ZiSetdictKitP.win_cells_of_rw m W _ wb (WCC WNZ) i IB) as C1. cbv beta in C1.
          assert (IB2 : 0 <= i < arr_len (is_window s')) by (rewrite WLEN; lia).
          pose proof (WN WNZ i IB2) as C2.
          assert (EV : bv_unsigned (nth (Z.to_nat i) wb (Z_to_bv 8 0)) = arr_get (is_window s') i).
          { apply (cell1_det m (W + 1 * i) _ _ C1 C2); [lia| | apply RWIN; exact IB2].
            pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) wb (Z_to_bv 8 0))) as RB. unfold bv_modulus in RB.
            change (2 ^ Z.of_N 8) with 256 in RB. exact RB. }
          rewrite EV. rewrite (CWA i Hi). symmetry. apply AAG. exact IW. }
      destruct TW as (A' & TLEN & TCELL & TBY & TAG).
      unfold ZiRepP.srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x, ZiRepP.srep_inf_x_hz.
      exists (iset_window (iset_window_blk (iset_self_blk s' b) ow) A'). split.
      { split; [| exact RQ].   (* the copy's twin holds the source's requested pair (zlib's memcpy of the state) *)
        apply seq_copy; [exact SQ| | | exact TAG|].
        - rewrite <- EWN. unh WEQ. unh WEQ'.
          split; intros E; [apply WEQ; apply WEQ'; apply WO; exact E| apply WO; apply WEQ'; apply WEQ; exact E].
        - rewrite TLEN, ALEN. destruct ow as [bw|]; [| exact CWL].
          assert (WNZ' : W' <> 0) by (intros E; apply (proj1 WO) in E; discriminate).
          assert (WNZ : W <> 0) by (unh WEQ'; intros E; apply WNZ'; apply WEQ'; exact E).
          unh WPr. destruct (WPr WNZ) as (_ & WLEN & _). exact WLEN.
        - rewrite <- EWB. exact ALEN. }
      exists NS, W', h.
      eapply (ZiCopyViewP.copy_close m m' _ _ HA pv pd z s' S W h NS W' b ow A' z0 z1 b1 b2 b2' b3 b4 b5 SAt ZSC ISC NIS NZS
                TLEN TCELL TBY WEQ' WO LOK DOK).
      + exists blkS. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR, ZiRepP.IS_SIZE, ISLayout.isl_SIZE. split; [exact BS| split; lia].
      + unfold ZRepP.ogrant_at, ZRepP.ogrant_at_hz. destruct ow as [bw|]; [| exact MW].
        destruct MW as (blkW & BW & EW & INW & SZW). unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in EW.
        assert (WNZ' : W' <> 0) by (intros E; apply (proj1 WO) in E; discriminate).
        assert (WNZ : W <> 0) by (unh WEQ'; intros E; apply WNZ'; apply WEQ'; exact E).
        unh WPr. destruct (WPr WNZ) as (WB0 & WLEN & _).
        exists blkW. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. rewrite WLEN. split; [exact BW| split; lia].
      + exact PD0.
      + exact PD8.
      + lia.
      + rewrite ENS. clear - N2. Z.div_mod_to_equations. lia.
      + lia.
      + unh N5. destruct N5 as [N5|N5]; [left| right]; lia.
      + lia.
      + intros WNZ'. assert (WNZ : W <> 0) by (unh WEQ'; intros E; apply WNZ'; apply WEQ'; exact E).
        unh WPr. destruct (WPr WNZ) as (WB0 & WLEN & _). rewrite WLEN.
        destruct ow as [bw|]; [| exfalso; apply WNZ'; exact MW].
        destruct MW as (blkW & BW & EW & INW & SZW). unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in EW.
        assert (INW' : In blkW (LB ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INW).
        pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP' INW') as (M1 & M2 & M3 & M4 & M5).
        split; [lia| split; [destruct M5 as [M5|M5]; [left| right]; lia| lia]].
      + exact APN.
      + intros WNZ'. assert (WNZ : W <> 0) by (unh WEQ'; intros E; apply WNZ'; apply WEQ'; exact E).
        unh WPr. unh APW'. destruct (WPr WNZ) as (WB0 & WLEN & _). rewrite WLEN. exact (APW' WNZ').
    - (* refused: zlib 1.4 stored dest->state = NULL; dest keeps 112 writable bytes *)
      destruct HM as (RC & NB0 & NL0 & RP & DJ'). split; [exact RC|]. split; [exact NB0|]. exact DJ'.
  Qed.
End C.

(** ** The laid statement (ZiStmt2DP r9, which has G3) from the A form, given G1 in its ruled (B) form: isk_ranges keeps
    both code pointers inside codes[0 .. ENOUGH-1]. Until pc-inflate's carrier batch lays (B), [RANGES_LT] is a named
    premise; after it, one projection of ZiRepP.isk_ranges discharges it. *)
Section Laid.
  Context {rc : runConstT}.
  Hypothesis WALK : ZiCopyWalkPProof.copy_walkP23.
  Hypothesis RANGES_LT : forall s, ZiRepP.isk_ranges s -> ZiCopyP.cp_ok (is_lencode s) /\ ZiCopyP.cp_ok (is_distcode s).

  Theorem zi_copy_P : ZiStmt2DP.inflateCopy_stmtP ZiRepP.srep_inf.
  Proof.
    unfold ZiStmt2DP.inflateCopy_stmtP.
    (*        (3): CW is the laid statement's new premise `InflateCarReq.CARw ist` (ruling (A)); edition 2: G1b
       (InflateTabSame.tab_same ist) is read from it by InflateCarTabs.carw_tabs *)
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo ab pv pd errv z ist pdj PRE SR CW PDC PD8 PD0 PDR PDO PDAB PVB PDAP.
    assert (CP : ZiCopyP.cp_ok (is_lencode ist) /\ ZiCopyP.cp_ok (is_distcode ist)).
    { pose proof SR as (s' & (SQ & _) & S & W & h & SAt). destruct (seq_copy_facts ist s' SQ) as (_ & _ & _ & ELC & EDC & _).
      pose proof SAt as (_ & _ & _ & _ & _ & RG & _). destruct (RANGES_LT s' RG) as (L1 & L2).
      rewrite ELC in L1. rewrite EDC in L2. exact (conj L1 L2). }
    exact (zi_copy_PA WALK d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             FR fc lo ab pv pd errv z ist pdj PRE SR CP (proj1 (InflateCarTabs.carw_tabs ist CW)) PDC PD8 PD0 PDR PDO PDAB PVB PDAP).
  Qed.
End Laid.

(** ** Layer 2 from malloc's and free's contracts *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  Theorem zi_copy_PA_ok : inflateCopy_stmtP_A.
  Proof. apply zi_copy_PA. exact (ZiCopyWalkPProof.copy_walkP23_ok MALLOC FREE). Qed.

  Theorem zi_copy_P_ok :
    (forall s, ZiRepP.isk_ranges s -> ZiCopyP.cp_ok (is_lencode s) /\ ZiCopyP.cp_ok (is_distcode s)) ->
    ZiStmt2DP.inflateCopy_stmtP ZiRepP.srep_inf.
  Proof. intros RL. exact (zi_copy_P (ZiCopyWalkPProof.copy_walkP23_ok MALLOC FREE) RL). Qed.
End Discharge.

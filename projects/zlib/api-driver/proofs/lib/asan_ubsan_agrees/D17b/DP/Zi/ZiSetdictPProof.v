(*         (Part D, ZI_SD_P,           ): ZI_SD_P, inflateSetDictionary on the mmap-port's concrete srep_inf (ZiRepP)
   on the PLAIN build: the twin of                       (the same five cases and the same proof over DPImg / AddrP /
   ZRepP / ZiRepP / IS6P / PSpPres / DP RMalloc_ifaceP; the plain machine is H_isdRunP's runs, from the new plain walks
   H_isdP / H_updwinP / H_uwrunP; the hook steps are pc-inflate's plain HookRawP (        ); adler32 is CkCallDP under
   the checksum record CK; the kit is ZiSetdictKitP / ZiSetdictRepP / ZiReset2KitP / ZiPLem). The model side
   (ZiSetdictU, ZSeqSD) and the image-free definitions (H_updwinU.uw_cells, H_isdU.isd_cells, H_uwrunU.uw_out,
   ZiSetdictKit's byte-list lemmas) are cited from DU.
   The statement proved is [inflateSetDictionary_stmtP9]: ZiStmt2DP's inflateSetDictionary_stmtP with the U twin's
   r9 premise (the z_stream lies IN A BLOCK of the lists) in place of the client-range one. On E1 the old interim
   SEQ_DICT_CHECK is InflateIeq.SEQ_dict_check, so the discharge has no interim. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateIeqApi ModelRel Prog.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_updwinU H_isdU H_uwrunU.   (* image-free: uw_cells, isd_cells, ISD_DICT, pow2_wbits *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit ZiSetdictRep ZiSetdictU.   (* image-free, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.   (* zlib 1.4: the twin's requested pair *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZSeqSD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require Import CkStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflAdlerCk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (*      ZdStmtDP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import HookRawP ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawPProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import H_updwinP H_isdP H_uwrunP H_isdRunP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiReset2KitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSetdictKitP ZiSetdictRepP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(*                      (           ,            ; FOR G10: speed only, statements / Section hypotheses / Requires unchanged;
   the method of          's DU twin ZiSetdictUProof,                                         ): step 1, and dlia = lia
   without the context's disjunctions / iffs / implications first, lia itself as the fallback (no goal lia proved is lost);
   flia = the pruned lia alone, for `try` side goals where a failing full lia was the cost. No Section hypothesis of this
   file is a disjunction / iff / non-dependent implication (checked), so clear_disj never changes a closed arity. *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac clear_disj := repeat match goal with
  | H : _ \/ _ |- _ => clear H | H : _ <-> _ |- _ => clear H
  | H : ?A -> ?B |- _ => lazymatch B with False => fail | _ => idtac end;
      lazymatch type of A with Prop => idtac | _ => fail end; lazymatch type of B with Prop => idtac | _ => fail end;
      clear H end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].
(* keep the named hypotheses (disjunctions just unfolded from hide) while the others are cleared (         's dlia1..3) *)
Local Ltac dlia1 H := first [ solve [ revert H; clear_disj; intros H; lia ] | lia ].
Local Ltac dlia2 H1 H2 := first [ solve [ revert H1 H2; clear_disj; intros H1 H2; lia ] | lia ].
Local Ltac dlia3 H1 H2 H3 := first [ solve [ revert H1 H2 H3; clear_disj; intros H1 H2 H3; lia ] | lia ].
Local Ltac flia := solve [ clear_disj; lia ].
(*           speed, edition 2 (FOR G10,              the 2.0 s sentence gate): hlia H = lia over H alone, dlia as the
   fallback; the slow sentences below name their facts (`clear - ..`) with the old tactic as the fallback. *)
Local Ltac hlia H := first [ solve [ clear - H; lia ] | dlia ].
Local Ltac hlia2 H1 H2 := first [ solve [ clear - H1 H2; lia ] | dlia ].
Local Ltac hlia3 H1 H2 H3 := first [ solve [ clear - H1 H2 H3; lia ] | dlia ].
Local Ltac nlia1 H N := first [ solve [ clear - H; unfold N in *; lia ] | dlia ].
Local Ltac nlia2 H1 H2 N := first [ solve [ clear - H1 H2; unfold N in *; lia ] | dlia ].
(* end of the           speed block *)

(** the C4 cell of a value and of its low 32 bits are the same bytes *)
Lemma isd_cells_mod32 : forall (m : mem) S pv mode last wrap rqw hd flags dmax ipad check,
  rw_cells psegs m S (isd_cells pv mode last wrap rqw hd flags dmax ipad check) ->
  rw_cells psegs m S (isd_cells pv mode (last mod 2^32) wrap rqw (hd mod 2^32) (flags mod 2^32) dmax ipad check).
Proof.
  intros m S pv mode last wrap rqw hd flags dmax ipad check H.
  assert (E : forall x, le4 (Z_to_bv 64 (x mod 2^32)) = le4 (Z_to_bv 64 x)).
  { intros x. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.le4_Z_to_bv.
    apply (Z_to_le_bytes_mod 4 x 32). cbn. dlia. }
  destruct H as [[WF B] WR]. split; [split|].
  - exact WF.
  - unfold isd_cells in *. cbn [cells_bytes cbytes] in *. rewrite !E. exact B.
  - exact WR.
Qed.

Lemma bmap_some_in : forall (bl : list (N * (bptr * Z))) LBL b blk, bmap bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[b' x] bl IH]; intros [|blk' LBL] b blk H; cbn in H; try discriminate.
  destruct (N.eqb_spec b' b) as [->|NE]; [left; reflexivity| right; exact (IH _ _ _ H)].
Qed.

Lemma to_bytes_unsigned' : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]. inversion H as [|? ? Hx Hl]; subst.
  cbn [to_bytes map]. f_equal; [| exact (IH Hl)].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. dlia.
Qed.

Lemma seq_blks : forall a b, InflateIeq.SEQ a b -> is_self_blk b = is_self_blk a /\ is_window_blk b = is_window_blk a.
Proof. intros a b (E & _). unfold InflateIeq.icoreq in E. injection E. intros. split; assumption. Qed.

(*           speed, edition 2 (FOR G10): the grant's block list over ABSTRACT states, for isd_case_grant's post (its inline
   proof made the kernel compare uwk_res-built states: 3.2 s of that Qed). *)
Lemma inf_blks_grant_perm : forall (ist M T : inflate_state) (N0 : N) (p : bptr * Z),
  is_window_blk ist = None -> is_self_blk T = is_self_blk M -> is_window_blk T = is_window_blk M ->
  is_self_blk T = is_self_blk ist -> is_window_blk T = Some N0 ->
  Permutation (map fst [(N0, p)] ++ inf_blks ist) (inf_blks M).
Proof.
  intros ist M T N0 p WI SM WM ST WT. unfold inf_blks. rewrite <- SM, <- WM, ST, WT, WI. cbn. apply perm_swap.
Qed.

Section ZiSd.
  Context {rc : runConstT}.
  (** the twelve checksum entry points (RELOCATED walks discharge the record), as the arms take it *)
  Hypothesis CK : forall fx, @ck_libDP fx.
  (** dsl.c's zalloc hook, raw (pc-inflate's HookRawPProof discharges both from malloc's contract) *)
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.
  (** INTERIM (ledger SEQ_DICT_CHECK,                    ): until the SEQ respec batch adds DICT to live_check *)
  Hypothesis SEQ_DICT_CHECK : forall s1 s2, InflateIeq.SEQ s1 s2 -> is_mode s1 = DICT -> is_check s2 = is_check s1.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv dp : Z) (errv : word) (dc : list Z) (z : zstrm) (ist : inflate_state)
              (s' : inflate_state) (S W h : Z).
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist s'.
    Hypothesis RQ : ZiSeqR.rqp s' = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z s' S W h.
    Hypothesis BY : bytes_at psegs m dp (to_bytes dc).
    Hypothesis BR : Forall (fun b => 0 <= b < 256) dc.
    Hypothesis DL : zlength dc < 2^31.
    Hypothesis PVB : exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b.
    Hypothesis DBLK : exists b, In b (LB ++ LBL) /\ blk_addr b <= dp /\ dp + zlength dc <= blk_addr b + blk_size b.
    Hypothesis DX : forall a, dp <= a < dp + zlength dc -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a.

    Let L := bmap (d_blocks d) LBL.
    Let X := fun a => fp_strm pv a \/ fp_blks L (inf_blks ist) a \/ ZdStmtDP.hook_XP a.

    (** the statement's implM goal *)
    Definition isd_goal : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a \/ ZdStmtDP.hook_XP a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength dc)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATESETDICTIONARY) fc None m (seg_rom psegs)).

    (* ------------------------------------------------------------------ *)
    (** the facts every case uses *)
    (* ------------------------------------------------------------------ *)
    Lemma F_core : is_mode s' = is_mode ist /\ is_wrap s' = is_wrap ist /\ is_window_blk s' = is_window_blk ist
                   /\ is_self_blk s' = is_self_blk ist /\ is_wbits s' = is_wbits ist /\ is_wsize s' = is_wsize ist
                   /\ is_whave s' = is_whave ist /\ is_wnext s' = is_wnext ist /\ is_havedict s' = is_havedict ist.
    Proof. destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

    Lemma F_wdw : InflateIeq.WDW ist.
    Proof. destruct SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WD & _). exact WD. Qed.

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

    Lemma F_S : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= ATOP /\ (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) /\ S + 7176 <= 2^47.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blk & LB0 & ES & EN) & _).
      pose proof (bmap_In _ _ _ _ LB0) as IN.
      open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror IN))) as (R1 & R2 & R3 & R4 & R5).
      destruct IV as (S8 & SLO & SHI & _).
      unfold IS_SIZE, ISLayout.isl_SIZE, HookP.HOOK_HDR, ZRepP.HOOK_HDR in *. repeat split; dlia.
    Qed.

    Lemma F_pv : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64 /\ (bv_unsigned sp <= pv \/ pv + 112 <= ATOP)
                 /\ (pv + 112 <= S \/ S + 7176 <= pv).
    Proof.
      pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & APt & _).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
      open_pre.
      pose proof (rclient_below_or_above st (LB ++ LBL) m (bv_unsigned sp) pv ZSTRM_SIZE' HP (or_intror (or_intror PVB))) as PB. unfold ZSTRM_SIZE' in PB.
      destruct APt as (AP1 & _). unfold IS_SIZE, ISLayout.isl_SIZE in AP1.
      repeat split; dlia.
    Qed.

    (** the z_stream's block keeps it off the image statics, so off the zalloc hook's two cells *)
    Lemma F_pvb : pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv)
                  /\ (forall a, pv <= a < pv + 112 -> ~ ZdStmtDP.hook_XP a).
    Proof.
      destruct PVB as (b & INb & B1 & B2). open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP INb) as (R1 & R2 & R3 & R4 & R5).
      unfold ZSTRM_SIZE' in B2.
      split; [dlia|]. split; [dlia|].
      intros a Ha HX. unfold ZdStmtDP.hook_XP, HookP.hook_X, PAEF_BLOCK in HX. dlia.
    Qed.

    Lemma F_W : W <> 0 ->
      0 < W /\ 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W + 2 ^ is_wbits s' <= ATOP
      /\ (pv + 112 <= W \/ W + 2 ^ is_wbits s' <= pv) /\ (S + 7176 <= W \/ W + 2 ^ is_wbits s' <= S)
      /\ (exists b blk, is_window_blk s' = Some b /\ L b = Some blk /\ blk_addr blk <= W
                        /\ W + 2 ^ is_wbits s' <= blk_addr blk + blk_size blk).
    Proof.
      intros WNZ.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & APt & IV).
      pose proof IV as (S8 & SLO & SHI & WE & WP & _).
      destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
      destruct APt as (_ & AP2). destruct (AP2 WNZ) as (AP3 & AP4).
      destruct BLK as (_ & OG).
      destruct (is_window_blk s') as [b|] eqn:EB; [| exfalso; apply WNZ; apply WE; reflexivity].
      destruct OG as (blk & LBb & EW & EN).
      pose proof (bmap_In _ _ _ _ LBb) as IN.
      open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror IN))) as (R1 & R2 & R3 & R4 & R5).
      pose proof F_wdw as (WD1 & _).
      pose proof F_core as (_ & _ & _ & _ & EWB & _).
      rewrite WLEN in *. unfold IS_SIZE, ISLayout.isl_SIZE, HookP.HOOK_HDR, ZRepP.HOOK_HDR in *.
      split; [dlia|]. split; [rewrite EWB; exact WD1|]. split; [reflexivity|]. split; [dlia|]. split; [dlia|]. split; [dlia|].
      exists b, blk. split; [reflexivity|]. split; [exact LBb|]. split; dlia.
    Qed.

    Lemma F_dict : 1 <= dp /\ dp + zlength dc <= ATOP /\ 0 <= zlength dc
      /\ (zlength dc = 0 \/ dp + zlength dc <= S \/ S + 7176 <= dp)
      /\ (zlength dc = 0 \/ dp + zlength dc <= pv \/ pv + 112 <= dp)
      /\ (W <> 0 -> zlength dc = 0 \/ W + 2 ^ is_wbits s' <= dp \/ dp + zlength dc <= W).
    Proof.
      destruct DBLK as (b & INb & B1 & B2).
      open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP INb) as (R1 & R2 & R3 & R4 & R5).
      assert (ZN : 0 <= zlength dc) by (unfold zlength; dlia).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
      pose proof F_core as (_ & _ & EWBK & ESB & _).
      assert (APS : zlength dc = 0 \/ dp + zlength dc <= S \/ S + 7176 <= dp).
      { destruct (Z.eq_dec (zlength dc) 0) as [Z0|ZP]; [left; exact Z0| right].
        destruct BLK as ((blk & LB0 & ES & EN) & _).
        apply apart_of_pointwise; [dlia| dlia|]. intros a Ha Hs. apply (proj2 (DX a Ha)).
        exists (is_self_blk ist), blk. split; [left; reflexivity|]. split; [rewrite <- ESB; exact LB0|].
        unfold IS_SIZE, ISLayout.isl_SIZE, HookP.HOOK_HDR, ZRepP.HOOK_HDR in *. dlia. }
      assert (APP : zlength dc = 0 \/ dp + zlength dc <= pv \/ pv + 112 <= dp).
      { destruct (Z.eq_dec (zlength dc) 0) as [Z0|ZP]; [left; exact Z0| right].
        apply apart_of_pointwise; [dlia| dlia|]. intros a Ha Hs. apply (proj1 (DX a Ha)).
        unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. dlia. }
      assert (APW : W <> 0 -> zlength dc = 0 \/ W + 2 ^ is_wbits s' <= dp \/ dp + zlength dc <= W).
      { intros WNZ. destruct (Z.eq_dec (zlength dc) 0) as [Z0|ZP]; [left; exact Z0| right].
        destruct (F_W WNZ) as (_ & WB8 & _ & _ & _ & _ & (b' & blk' & EB' & LB' & W1 & W2)).
        assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
        assert (PW : forall a, dp <= a < dp + zlength dc -> ~ (W <= a < W + 2 ^ is_wbits s')).
        { intros a Ha Hw. apply (proj2 (DX a Ha)).
          exists b', blk'. split; [unfold inf_blks; rewrite <- EWBK, EB'; cbn; tauto|]. split; [exact LB'|]. dlia. }
        destruct (apart_of_pointwise dp (zlength dc) W (2 ^ is_wbits s') ltac:(dlia) P2 PW) as [A|A]; [right; exact A| left; exact A]. }
      repeat split; try dlia; assumption.
    Qed.

    (** the state's head at S as H_isdU reads it (last / havedict / flags as their low 32 bits) *)
    (* zlib 1.4 (                 ): the head carries reqwrap and 4 padding bytes; the padding's bytes come from the
       block (ZiSetdictKitP.isd_cells_of's existential), so the fact is `exists ipad, ..` *)
    Lemma F_ipre : exists ipad,
                   isd_preP (bv_unsigned sp) lo pv S m AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook
                     (is_mode s') (is_last s' mod 2^32) (is_wrap s') (is_reqwrap s') (is_havedict s' mod 2^32)
                     (is_flags s' mod 2^32) (is_dmax s') ipad (is_check s').
    Proof.
      pose proof SAt as (ZS & _ & SC & _ & _ & RG & _ & WRb & _ & _).
      pose proof ZS as (C56 & C64 & C72 & _).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      destruct WRb as (WS & _).
      destruct (ZiSetdictKitP.isd_cells_of m S pv W (iset_head s' h) SC ltac:(dlia) ltac:(dlia) WS SIMG) as (ipad & IC).
      exists ipad.
      apply isd_cells_mod32 in IC.
      cbn [is_mode is_last is_wrap is_reqwrap is_havedict is_flags is_dmax is_check iset_head] in IC.
      open_pre.
      unfold isk_ranges, HEAD, SYNC in RG. destruct RG as (MR & LR & WR & HR & FLR & DR & CR & _).
      unfold isd_preP. repeat match goal with |- _ /\ _ => split end; try assumption;
        try (apply Z.mod_pos_bound; dlia); dlia.
    Qed.

    (** the post when the state is untouched (the stream / data error): only the frames below sp moved *)
    Lemma post_frame : forall (m' : mem) (rv : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      stk psegs m' lo (bv_unsigned sp) -> -2^31 <= rv < 2^31 ->
      zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a \/ ZdStmtDP.hook_XP a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rv (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist) /\ srep_inf m' L' HA pv z ist)
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros m' rv t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST' RV.
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVA & PVS).
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      assert (AGx : forall x, 0 <= x < 2^64 -> (x < bv_unsigned sp - 176 \/ bv_unsigned sp <= x) -> m' (wa x) = m (wa x)).
      { intros x Hx Ho. apply MU. rewrite wa_unsigned by dlia. cbn [outside]. split; [dlia| exact I]. }
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact RV|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split; [cbn [app]; eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; dlia| constructor]]|].
      split; [reflexivity|].
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
      split; [exact MI'|]. split; [exact ST'|].
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]|].
      split; [eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]|].
      split; [reflexivity|]. split; [apply Permutation_refl|].
      exists s'. split; [exact (conj SQ RQ)|]. exists S, W, h.
      cbn [d_blocks sd_alloc_n app].
      eapply ZiReset2KitP.srep_inf_at_agreeP; [exact SAt| | |].
      - intros x Hx. apply AGx; dlia.
      - intros x Hx. apply AGx; unfold IS_SIZE, ISLayout.isl_SIZE in Hx; dlia.
      - intros WNZ x Hx. destruct (F_W WNZ) as (W0 & _ & WLEN & WAT & _). rewrite WLEN in Hx. apply AGx; dlia.
    Qed.

    Lemma isd_case_se : is_wrap ist <> 0 -> is_mode ist <> DICT -> isd_goal.
    Proof.
      intros WNZ MND. unfold isd_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVA & PVS).
      destruct F_ipre as (ipad & IPRE). pose proof F_dict as (DP1 & DPA & ZN & _).
      pose proof SAt as (_ & _ & _ & _ & _ & RG & _).
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      assert (CHK : Inflate.inflateStateCheck ist = false).
      { unfold Inflate.inflateStateCheck. destruct RG as (MR & _). rewrite <- EM.
        apply orb_false_iff. split; apply Z.ltb_ge; dlia. }
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiSetdictU.isd_run_se req_fa G0 ist (mkZCall [] 0 z) dc _ CHK WNZ MND).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATESETDICTIONARY. change AddrP.f_inflateSetDictionary with P_ISD.
      eapply (isd_se_runP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia)
                ltac:(dlia) ltac:(dlia) CK); [exact IPRE| dlia| dlia| rewrite EW; exact WNZ| unfold ISD_DICT; rewrite EM; exact MND|].
      intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST' CP'.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      apply post_frame; [exact MU| exact WM| exact MI'| exact ST'| unfold Z_STREAM_ERROR; dlia].
    Qed.

    (** the dictionary's adler32 as the machine computes it (CkModel) and as the model does (ZChecksum) *)
    Local Transparent iadler32_upd.
    Lemma F_adler : CkModel.adler32_z_model 1 (map bv_unsigned (to_bytes dc)) = iadler32_upd iadler32_init dc.
    Proof.
      rewrite (to_bytes_unsigned' dc BR). unfold iadler32_init.
      apply InflAdlerCk.adler32_z_model_exact; [dlia| exact BR].
    Qed.

    Lemma F_len : Z.of_nat (length (to_bytes dc)) = zlength dc.
    Proof. rewrite length_to_bytes. reflexivity. Qed.

    Lemma isd_case_data : is_mode ist = DICT -> iadler32_upd iadler32_init dc <> is_check ist -> isd_goal.
    Proof.
      intros MD NE. unfold isd_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVA & PVS).
      destruct F_ipre as (ipad & IPRE). pose proof F_dict as (DP1 & DPA & ZN & _).
      pose proof F_len as LEQ.
      pose proof SAt as (_ & _ & _ & _ & _ & RG & _).
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      assert (CHK : Inflate.inflateStateCheck ist = false).
      { unfold Inflate.inflateStateCheck. destruct RG as (MR & _). rewrite <- EM.
        apply orb_false_iff. split; apply Z.ltb_ge; dlia. }
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiSetdictU.isd_run_bad req_fa G0 ist (mkZCall [] 0 z) dc _ CHK MD NE).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      rewrite <- LEQ.
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATESETDICTIONARY. change AddrP.f_inflateSetDictionary with P_ISD.
      eapply (isd_data_runP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia)
                ltac:(dlia) ltac:(dlia) CK);
        [exact IPRE| unfold ISD_DICT; rewrite EM; exact MD| exact BY| dlia| dlia| dlia
        | rewrite F_adler, (SEQ_DICT_CHECK _ _ SQ MD); exact NE|].
      intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST' CP'.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      apply post_frame; [exact MU| exact WM| exact MI'| exact ST'| unfold Z_DATA_ERROR; dlia].
    Qed.

    (** the twin passes the checks exactly when the model's state does *)
    Lemma F_pass' : ZiSetdictU.isd_pass ist dc -> ZiSetdictU.isd_pass s' dc.
    Proof.
      intros (C & WDI & CKI). pose proof F_core as (EM & EW & _).
      split; [unfold Inflate.inflateStateCheck in *; rewrite EM; exact C|].
      split; [rewrite EW, EM; exact WDI|].
      intros MD'. rewrite EM in MD'. rewrite (SEQ_DICT_CHECK _ _ SQ MD'). exact (CKI MD').
    Qed.

    (** updatewindow's first-use normalisation of a state [x] with the window of 2^wbits bytes, as record updates *)
    Lemma F_norm : forall x : inflate_state, 0 <= is_wbits x <= 23 ->
      (is_wsize x = 0 \/ is_wsize x = 2 ^ is_wbits x) ->
      (if is_wsize x =? 0 then InflateIeqApi.UWnorm x else x)
      = iset_whave (iset_wnext (iset_wsize x (2 ^ is_wbits x)) (if is_wsize x =? 0 then 0 else is_wnext x))
                   (if is_wsize x =? 0 then 0 else is_whave x).
    Proof.
      intros x WB WS. destruct (Z.eqb_spec (is_wsize x) 0) as [E|E].
      - unfold InflateIeqApi.UWnorm. rewrite (InflateIeqApi.shl32_wbits23 (is_wbits x)) by dlia. reflexivity.
      - destruct WS as [WS|WS]; [contradiction|]. destruct x; cbn in *. subst. reflexivity.
    Qed.

    (** the twin's run of updatewindow's copy, against the machine's bytes (H_uwrunU.uw_out) *)
    Lemma F_corr : forall (x : inflate_state) (wh' wn' : Z) (bs' : list byte),
      0 <= is_wbits x <= 23 -> (is_wsize x = 0 \/ is_wsize x = 2 ^ is_wbits x) -> arr_len (is_window x) = 2 ^ is_wbits x ->
      0 <= is_whave x <= is_wsize x -> 0 <= is_wnext x <= is_wsize x ->
      (is_wsize x <> 0 -> is_whave x < is_wsize x -> is_wnext x = is_whave x) ->
      (forall i, 0 <= i < arr_len (is_window x) -> 0 <= arr_get (is_window x) i < 256) ->
      uw_out (is_wbits x) (is_wsize x) (is_whave x) (is_wnext x) (Z.of_nat (length (to_bytes dc)))
             (ZiSetdictKit.win_bytes (2 ^ is_wbits x) (arr_get (is_window x))) (to_bytes dc) = (wh', wn', bs') ->
      exists A', ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) x
                 = iset_window (iset_whave (iset_wnext (iset_wsize x (2 ^ is_wbits x)) wn') wh') A'
                 /\ arr_len A' = 2 ^ is_wbits x /\ length bs' = Z.to_nat (2 ^ is_wbits x)
                 /\ (forall i, 0 <= i < 2 ^ is_wbits x -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0)))
                 /\ 0 <= wh' <= 2 ^ is_wbits x /\ 0 <= wn' <= 2 ^ is_wbits x /\ (wh' < 2 ^ is_wbits x -> wn' = wh').
    Proof.
      intros x wh' wn' bs' WB WS WL WH WN WI WR UO.
      pose proof (pow2_wbits (is_wbits x) ltac:(dlia)) as P2.
      rewrite ZiSetdictKit.uw_out_eq, F_len in UO.
      unfold ZiSetdictKit.uwk_res. rewrite (F_norm x ltac:(dlia) WS).
      set (wh0 := if is_wsize x =? 0 then 0 else is_whave x) in *.
      set (wn0 := if is_wsize x =? 0 then 0 else is_wnext x) in *.
      assert (H0 : 0 <= wh0 <= 2 ^ is_wbits x /\ 0 <= wn0 <= 2 ^ is_wbits x /\ (wh0 < 2 ^ is_wbits x -> wn0 = wh0)).
      { subst wh0 wn0. destruct (Z.eqb_spec (is_wsize x) 0) as [E|E]; [dlia|].
        destruct WS as [WS|WS]; [contradiction|]. rewrite WS in *. repeat split; try dlia; try (intros L; apply WI; dlia). }
      destruct (ZiSetdictKit.uw_corr_body (iset_whave (iset_wnext (iset_wsize x (2 ^ is_wbits x)) wn0) wh0) dc
                  (2 ^ is_wbits x) wh' wn' bs') as (A' & EB & AL & BL & AG);
        [reflexivity| dlia| exact WL| cbn; dlia| cbn; dlia| exact DL| exact BR| intros i Hi; apply WR; dlia| exact UO|].
      assert (ZN0 : 0 <= zlength dc) by (unfold zlength; dlia).
      destruct (ZiSetdictRep.uw_out'_inv _ _ _ _ _ _ _ _ _ UO ltac:(dlia) ltac:(dlia) ltac:(dlia) (proj2 (proj2 H0)) ZN0) as (R1 & R2 & R3).
      exists A'. rewrite EB. split; [| split; [exact AL| split; [exact BL| split; [exact AG| split; [exact R1| split; [exact R2| exact R3]]]]]].
      destruct x; reflexivity.
    Qed.

    (** hide a hypothesis from lia (its disjunctions make lia exponential), as ZiCopyWalkUProof does *)
    Local Ltac hidec H := let T := type of H in change (hide T) in H.

    (** the post when updatewindow copied into the PRESENT window (W <> 0): no grant, the twin's window rewritten *)
    Lemma post_win : forall (m' : mem) (wh' wn' : Z) (bs' ipad upad : list byte) (A' : arr) (ist' : inflate_state)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      W <> 0 ->
      munch [(bv_unsigned sp - 176, bv_unsigned sp); (S + 24, S + 28); (S + 68, S + 96); (W, W + 2 ^ is_wbits s')] m m' ->
      wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
      isd_cellsP pv S (is_reqwrap s') ipad m' AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2^32) (is_wrap s') 1
        (is_flags s' mod 2^32) (is_dmax s') (is_check s') ->
      rw_cells psegs m' (S + 68) (uw_cells (is_wbits s') (2 ^ is_wbits s') wh' wn' upad W) ->
      rw_cells psegs m' W [CB (Z.to_nat (2 ^ is_wbits s')) bs'] ->
      arr_len A' = 2 ^ is_wbits s' ->
      (forall i, 0 <= i < 2 ^ is_wbits s' -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0))) ->
      0 <= wh' <= 2 ^ is_wbits s' -> 0 <= wn' <= 2 ^ is_wbits s' -> (wh' < 2 ^ is_wbits s' -> wn' = wh') ->
      InflateIeq.SEQ ist' (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize s' (2 ^ is_wbits s')) wn') wh') A') 1) ->
      ZiSeqR.rqp ist' = ZiSeqR.rqp ist ->   (* zlib 1.4: the model's row keeps the requested pair *)
      zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a \/ ZdStmtDP.hook_XP a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab 0 (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist') /\ srep_inf m' L' HA pv z ist')
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros m' wh' wn' bs' ipad upad A' ist' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' WNZ MU WM MI' ST' CP2 CUW2 WC2 AL AG
        R1 R2 R3 SQ' RQM.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVA & PVS).
      destruct (F_W WNZ) as (W0 & WB8 & WLEN & WAT & WPV & WSA & (bw & blkW & EBW & LBW & BW1 & BW2)).
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      pose proof IV as (_ & _ & _ & _ & WP & _). destruct (WP WNZ) as (_ & _ & WLO & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS. pose proof (bmap_In _ _ _ _ LBW) as INW.
      open_pre.
      pose proof (@ATOP_lo rc) as ATL'. unfold ZI_STACK_P in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror INW))) as (RW1 & RW2 & RW3 & RW4 & RW5).
      pose proof (pow2_wbits (is_wbits s') ltac:(dlia)) as P2.
      unfold IS_SIZE, ISLayout.isl_SIZE, HookP.HOOK_HDR, ZRepP.HOOK_HDR in *.
      set (n := 2 ^ is_wbits s') in *.
      hidec SIMG. hidec PVA. hidec PVS. hidec WPV. hidec WSA. hidec RS5. hidec RW5. hidec WLO. hidec APt. hidec IV. hidec R3.
      assert (AGx : forall x, 0 <= x < 2^64 -> outside [(bv_unsigned sp - 176, bv_unsigned sp); (S + 24, S + 28); (S + 68, S + 96); (W, W + n)] x ->
                      m' (wa x) = m (wa x)).
      { intros x Hx Ho. apply MU. rewrite wa_unsigned by dlia. exact Ho. }
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [dlia|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app]. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
        constructor; [left; cbn [fst]; dlia|].
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]|].
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]|].
        constructor; [right; right; exists blkW; split; [apply in_or_app; right; exact INW| cbn [fst snd]; dlia]|].
        constructor. }
      split; [reflexivity|].
      split.
      { unfold hide in SIMG, WLO. unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
      split; [exact MI'|]. split; [exact ST'|].
      split; [unfold hide in SIMG, WLO; unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [unfold hide in SIMG, WLO; eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL;
                constructor; [cbn [fst snd]; first [ solve [ clear - SPAB SAT SIMG WAT WLO WLEN ATL ATL' LOSP; lia ] | dlia ]| constructor; [cbn [fst snd]; first [ solve [ clear - SPAB SAT SIMG WAT WLO WLEN ATL ATL' LOSP; lia ] | dlia ]| constructor; [cbn [fst snd]; first [ solve [ clear - SPAB SAT SIMG WAT WLO WLEN ATL ATL' LOSP; lia ] | dlia ]| constructor; [cbn [fst snd]; first [ solve [ clear - SPAB SAT SIMG WAT WLO WLEN ATL ATL' LOSP; lia ] | dlia ]| constructor]]]]]|].
      split.
      { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| dlia].
        constructor; [right; cbn [fst snd]; split; dlia|].
        assert (XS : forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
        { intros a Ha. exists (is_self_blk ist), blkS. split; [left; reflexivity|]. split; [rewrite <- ESB; exact LBS| dlia]. }
        constructor; [left; cbn [fst snd]; intros a Ha; right; left; apply XS; dlia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left; apply XS; dlia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left|]; [| constructor].
        exists bw, blkW. split; [unfold inf_blks; rewrite <- EWB, EBW; cbn; tauto|]. split; [exact LBW| dlia]. }
      split; [reflexivity|].
      split.
      { destruct (seq_blks _ _ SQ') as (E1 & E2). cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_havedict iset_window iset_whave iset_wnext iset_wsize] in E1, E2.
        unfold inf_blks. rewrite <- E1, <- E2, ESB, EWB. apply Permutation_refl. }
      exists (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize s' n) wn') wh') A') 1).
      split; [split; [exact SQ'| rewrite RQM; exact RQ]|].
      exists S, W, h. cbn [d_blocks sd_alloc_n app].
      eapply ZiSetdictRepP.srep_inf_at_new with (m := m) (s := s'); [exact SAt| | | | | reflexivity| reflexivity| reflexivity| reflexivity| | | | | |].
      (*           speed: keep the unfolded disjunctions (         's dlia1 / dlia3 / dlia2 at the same sites) *)
      - intros x Hx. unfold hide in PVA, PVS, WPV.
        apply AGx; [first [ solve [ clear - Hx PV0 PVH; lia ] | dlia1 Hx ]| cbn [outside]; repeat split;
                    first [ solve [ clear - Hx PVA PVS WPV ATL LOSP; lia ] | dlia3 PVA PVS WPV ]].
      - intros x Hx. unfold hide in WSA.
        apply AGx; [dlia1 Hx| cbn [outside]; repeat split; first [ solve [ clear - Hx WSA WPV PVT ATL LOSP SPAB; lia ] | dlia2 Hx WSA ]].
      - eapply wr_at_transport; [exact (proj1 WRb)| exact WM].
      - pose proof CP2 as (_ & _ & _ & C4).
        assert (MDR : 0 <= is_mode s' < 2^64) by (destruct RG as (MR & _); unfold HEAD, SYNC in MR; dlia).
        destruct (ZiSetdictRepP.isd_cells_get m' S pv _ _ _ _ _ _ _ _ _ C4 MDR ltac:(dlia)) as (CMD & CHD).
        destruct (ZiSetdictRepP.uw_cells_get m' S _ _ _ _ _ _ CUW2 ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia))
          as (C56 & C60 & C64 & C68 & C72).
        pose proof (ZiSetdictKitP.is6_set m m' S pv W W (iset_head s' h) (is_mode s') 1 n wh' wn' SC) as XS6.
        assert (EV : IS6P.is6_vals (iset_head (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize s' n) wn') wh') A') 1) h)
                       (ISLayout.ISP pv W) S
                     = IS6P.is6_vals (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext (iset_head s' h) wn') wh') n) 1)
                                               (is_mode s')) (ISLayout.ISP pv W) S) by reflexivity.
        unfold IS6P.is6_scalars in XS6 |- *. rewrite EV.
        apply XS6; [| exact CMD| exact CHD| exact C56| exact C60| exact C64| exact C68| exact C72| dlia| dlia].
        intros x Hx N1 N2 N3. unfold hide in WSA.
        apply AGx; [first [ solve [ clear - Hx S0 SH; lia ] | dlia1 Hx ]| cbn [outside]; repeat split; first [ solve [ clear - Hx N2 N3 WSA SAT ATL LOSP; lia ] | dlia2 Hx WSA ]].
      - intros _. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL.
        pose proof (ZiSetdictKitP.win_cells_of_rw m' W _ bs' WC2) as WCC. rewrite Z2Nat.id in WCC by dlia.
        intros i Hi. rewrite AG by dlia. apply WCC. exact Hi.
      - intros _. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL.
        eapply wr_at_transport; [| exact WM]. pose proof (proj1 (proj2 WRb) WNZ) as WW. rewrite WLEN in WW. exact WW.
      - unfold isk_ranges in RG |- *.
        cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext is_hold
             is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have
             is_next is_sane is_back is_was is_lens is_work is_codes is_window
             iset_havedict iset_window iset_whave iset_wnext iset_wsize].
        repeat match goal with H : _ /\ _ |- _ => destruct H end.
        (*           speed: the window-bytes goal (forall i : Z, ..) is the next line's; no lia attempt on it *)
        repeat match goal with |- _ /\ _ => split end; try assumption; try (lazymatch goal with |- forall _ : Z, _ => fail | _ => dlia end).
        intros i Hi. rewrite AL in Hi. rewrite AG by dlia.
        pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) bs' (Z_to_bv 8 0))) as BU. unfold bv_modulus in BU.
        change (2 ^ Z.of_N 8) with 256 in BU. dlia.
      - unfold isk_blocks, isk_blocks_hz in *. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize].
        rewrite AL. rewrite WLEN in BLK. exact BLK.
      - unfold isk_apart in *. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL.
        unfold hide in APt. rewrite WLEN in APt. exact APt.
      - unfold isk_inv in *. cbn [is_window_blk is_wbits is_wsize is_whave is_wnext is_window
                                  iset_havedict iset_window iset_whave iset_wnext iset_wsize].
        rewrite AL. unfold hide in IV. destruct IV as (I1 & I2 & I3 & I4 & I5 & _).
        split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
        split; [intros WNZ'; destruct (I5 WNZ') as (J1 & J2 & J3 & J4); rewrite J2 in J4; repeat split; try assumption; dlia|].
        split; [right; split; [exact WNZ| reflexivity]|].
        split; [intros _; dlia|]. intros _ LT. exact (R3 LT).
    Qed.

    (** the window present: Z_OK, havedict = 1, the window rewritten in place *)
    Lemma isd_case_win : ZiSetdictU.isd_pass ist dc -> forall wb, is_window_blk ist = Some wb -> isd_goal.
    Proof.
      intros P wb WBI. unfold isd_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVA & PVS).
      destruct F_ipre as (ipad & IPRE). pose proof F_dict as (DP1 & DPA & ZN & DSA & DPV & DWA).
      pose proof F_len as LEQ. pose proof F_wdw as WDW.
      pose proof (F_pass' P) as P'.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WBI in W0. discriminate. }
      destruct (F_W WNZ) as (W0 & WB8 & WLEN & WAT & WPV & WSA & _).
      specialize (DWA WNZ).
      assert (WSZ : is_wsize s' = 0 \/ is_wsize s' = 2 ^ is_wbits s').
      { pose proof IV as (_ & _ & _ & _ & _ & WS & _). destruct WS as [E|(_ & E)]; [left; exact E| right; rewrite E; exact WLEN]. }
      assert (WHN : 0 <= is_whave s' <= is_wsize s' /\ 0 <= is_wnext s' <= is_wsize s').
      { destruct WDW as (_ & _ & H1 & H2 & _). rewrite EWH, EWN, EWS. split; assumption. }
      assert (WI : is_wsize s' <> 0 -> is_whave s' < is_wsize s' -> is_wnext s' = is_whave s')
        by (pose proof IV as (_ & _ & _ & _ & _ & _ & _ & I8); exact I8).
      assert (WR : forall i, 0 <= i < arr_len (is_window s') -> 0 <= arr_get (is_window s') i < 256).
      { unfold isk_ranges in RG. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      hidec SIMG. hidec PVA. hidec PVS. hidec DSA. hidec DPV. hidec DWA. hidec WPV. hidec WSA. hidec IV. hidec APt.
      hidec WSZ. hidec WI. hidec P. hidec P'. hidec WDW. hidec RG.
      pose proof (pow2_wbits (is_wbits s') ltac:(dlia)) as P2.
      assert (PVA' : hide (bv_unsigned sp + 0 <= pv \/ pv + 112 <= lo)) by (unfold hide in PVA |- *; dlia).
      (* the model's run and the twin's, related by SEQ *)
      unfold zliftD. apply implM_getD'. cbv beta.
      pose proof (ZSeqSD.SEQ_inflateSetDictionary req_fa G0 G0 ist s' (mkZCall [] 0 z) dc SQ (SEQ_DICT_CHECK _ _ SQ)
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as SR.
      rewrite (ZiSetdictU.isd_run_win req_fa G0 ist (mkZCall [] 0 z) dc _ wb P WBI) in SR |- *.
      rewrite (ZiSetdictU.isd_run_win req_fa G0 s' (mkZCall [] 0 z) dc _ wb P' ltac:(rewrite EWB; exact WBI)) in SR.
      cbn [ModelRel.mrel ModelRel.st_rel fst snd] in SR. destruct SR as ((_ & SQ') & _).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      replace (Z_to_bv 64 (zlength dc)) with (Z_to_bv 64 (Z.of_nat (length (to_bytes dc)))) by (rewrite LEQ; reflexivity).
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATESETDICTIONARY. change AddrP.f_inflateSetDictionary with P_ISD.
      assert (PVA2 : hide (pv + 112 <= lo \/ SP <= pv)) by (unfold hide in PVA' |- *; dlia).
      eapply (isd_to_uwP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) PVA2 ltac:(dlia) ltac:(dlia) SIMG PVS CK);
        [exact IPRE| exact BY| dlia| dlia| dlia| | |].
      { unfold hide in P. destruct P as (_ & WDI & _). rewrite EW, EM. exact WDI. }
      { intros MD. rewrite F_adler. unfold hide in P. destruct P as (_ & _ & CKI). rewrite EM in MD.
        rewrite (CKI MD). symmetry. exact (SEQ_DICT_CHECK _ _ SQ MD). }
      intros m1 junk y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 MU1 WM1 MI1 ST1 FRM1 CP1 BY1.
      destruct (ZiSetdictKitP.uw_cells_of m S pv W (iset_head s' h) SC ltac:(dlia) ltac:(dlia) (proj1 WRb)
                  ltac:(pose proof F_S as (_ & _ & _ & SIMGq & _); exact SIMGq)) as (upad & CUW0).
      assert (CUW1 : rw_cells psegs m1 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad W)).
      { eapply rw_cells_transport;
          [exact CUW0| exact MU1| exact WM1|].
        unfold uw_cells. cbn [disjoint_from cells_size csize Nat.add]. dlia. }
      assert (WC1 : rw_cells psegs m1 W [CB (Z.to_nat (2 ^ is_wbits s')) (ZiSetdictKit.win_bytes (2 ^ is_wbits s') (arr_get (is_window s')))]).
      { pose proof (WN WNZ) as WC. rewrite WLEN in WC.
        pose proof (proj1 (proj2 WRb) WNZ) as WW. rewrite WLEN in WW.
        eapply rw_cells_transport; [eapply ZiSetdictKitP.win_rw_of; [exact WC| exact WW| dlia| dlia| dlia]| exact MU1| exact WM1|].
        cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by dlia. dlia. }
      eapply (isd_uw_win_runP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) PVA2 ltac:(dlia) ltac:(dlia) SIMG PVS CK)
        with (dcb := to_bytes dc) (W := W) (bs := ZiSetdictKit.win_bytes (2 ^ is_wbits s') (arr_get (is_window s')));
        [exact ST1| exact MI1| exact FRM1| exact CP1| exact CUW1| exact WC1| exact BY1| dlia| dlia| exact WSZ
        | dlia| dlia| rewrite LEQ; dlia| rewrite LEQ; dlia| dlia| dlia
        | rewrite LEQ; unfold hide in DWA; dlia| unfold hide in WSA; dlia| rewrite LEQ; unfold hide in DSA; dlia
        | unfold hide in WPV; dlia|].
      intros m' wh' wn' bs' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' UO MU2 WM2 MI2 ST2 CP2 CUW2 WC2.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      unfold hide in WSZ, WI, RG.
      destruct (F_corr s' wh' wn' bs' WB8 WSZ WLEN ltac:(dlia) ltac:(dlia) WI ltac:(intros i Hi; apply WR; exact Hi) UO)
        as (A' & EUW & AL' & BL' & AG' & R1 & R2 & R3).
      rewrite EUW in SQ'.
      eapply (post_win m' wh' wn' bs' _ _ A' _ t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' WNZ);
        [| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| exact CP2| exact CUW2| exact WC2| exact AL'| exact AG'
        | exact R1| exact R2| exact R3| exact SQ'
        | exact (ZiKeepRq.isetdict_rqp _ _ _ _ _ _ _ _ _
                   (ZiSetdictU.isd_run_win req_fa G0 ist (mkZCall [] 0 z) dc (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) wb P WBI))].
      eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2].
      intros x Hx. cbn [outside] in *. tauto.
    Qed.

    (** the hook's pre at updatewindow's zalloc call (sp - 112, ra = +0x70), after frames below sp only *)
    Lemma F_hookpre : forall m2 : mem,
      munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m2 -> wmono psegs m m2 -> mem_inv psegs m2 ->
      stk psegs m2 lo (bv_unsigned sp + -48 + -48) ->
      hook_preR d st (LB ++ LBL) m2 errv (Z_to_bv 64 P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp + -48 + -48)) tp fc lo ab.
    Proof.
      intros m2 MU WM MI2 ST2.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      unfold hook_preR. rewrite unsigned_lit by dlia.
      split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; dlia| constructor]]|].
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT.
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]|].
      split; [exact MI2|]. split; [exact ST2|]. split; [exact ATL|]. split; [unfold HookP.HOOK_STACK_P; dlia|]. split; [dlia|].
      split; [exact AB|].
      split; [replace (bv_unsigned sp + -48 + -48) with (bv_unsigned sp + (-6) * 16) by dlia; rewrite Z.mod_add by dlia; exact SP16|].
      split; [exact TP|]. split; [rewrite unsigned_lit by (unfold P_UW_RA_ZA; dlia); reflexivity|].
      split; [exact FRM|]. split; [exact SCH|]. split; [exact AN0|]. split; [unfold ZI2_TICKS in AN1; dlia|]. exact CFG.
    Qed.

    (** the window's zalloc refused: Z_MEM_ERROR, mode = MEM, the tick spent *)
    Lemma isd_case_den : ZiSetdictU.isd_pass ist dc -> is_window_blk ist = None ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true -> isd_goal.
    Proof.
      intros P WBI AEB. unfold isd_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVA & PVS).
      pose proof F_pvb as (PVT & PVI & PVX).
      destruct F_ipre as (ipad & IPRE). pose proof F_dict as (DP1 & DPA & ZN & DSA & DPV & _).
      pose proof F_len as LEQ. pose proof F_wdw as WDW.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (W0 : W = 0).
      { pose proof IV as (_ & _ & _ & WE & _). apply WE. rewrite EWB. exact WBI. }
      pose proof ZS as (_ & _ & _ & OPQ & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      assert (RGW : 0 <= is_wbits s' < 2^32 /\ 0 <= is_wsize s' < 2^32 /\ 0 <= is_whave s' < 2^32 /\ 0 <= is_wnext s' < 2^32
                    /\ HEAD <= is_mode s' <= SYNC /\ -2^31 <= is_havedict s' < 2^31).
      { unfold isk_ranges in RG. repeat match goal with H : _ /\ _ |- _ => destruct H end. repeat split; assumption. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      unfold IS_SIZE, ISLayout.isl_SIZE, HookP.HOOK_HDR, ZRepP.HOOK_HDR in ENS, ES.
      hidec SIMG. hidec PVA. hidec PVS. hidec PVI. hidec DSA. hidec DPV. hidec IV. hidec APt. hidec P. hidec WDW. hidec RG. hidec RS5.
      assert (PVA2 : hide (pv + 112 <= lo \/ bv_unsigned sp <= pv)) by (unfold hide; dlia).
      assert (P' : hide (ZiSetdictU.isd_pass s' dc)) by (unfold hide in P |- *; exact (F_pass' P)).
      (* the model *)
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiSetdictU.isd_run_den req_fa G0 ist (mkZCall [] 0 z) dc (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) P WBI AEB).
      cbv beta iota. cbn [zg_log rev app replayD zg_tick].
      apply implM_prefix'.
      replace (Z_to_bv 64 (zlength dc)) with (Z_to_bv 64 (Z.of_nat (length (to_bytes dc)))) by (rewrite LEQ; reflexivity).
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATESETDICTIONARY. change AddrP.f_inflateSetDictionary with P_ISD.
      eapply (isd_to_uwP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) PVA2 ltac:(dlia) ltac:(dlia) SIMG PVS CK);
        [exact IPRE| exact BY| dlia| dlia| dlia| | |].
      { unfold hide in P. destruct P as (_ & WDI & _). rewrite EW, EM. exact WDI. }
      { intros MD. rewrite F_adler. unfold hide in P. destruct P as (_ & _ & CKI). rewrite EM in MD.
        rewrite (CKI MD). symmetry. exact (SEQ_DICT_CHECK _ _ SQ MD). }
      intros m1 junk y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 MU1 WM1 MI1 ST1 FRM1 CP1 BY1.
      destruct (ZiSetdictKitP.uw_cells_of m S pv W (iset_head s' h) SC ltac:(dlia) ltac:(dlia) (proj1 WRb)
                  ltac:(pose proof F_S as (_ & _ & _ & SIMGq & _); exact SIMGq)) as (upad & CUW0).
      assert (CUW1 : rw_cells psegs m1 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)).
      { rewrite <- W0. eapply rw_cells_transport;
          [exact CUW0| exact MU1| exact WM1|].
        unfold uw_cells. cbn [disjoint_from cells_size csize Nat.add]. dlia. }
      assert (OPQ1 : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [exact OPQ| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; dlia]. }
      eapply (isd_uw_hookP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) PVA2 ltac:(dlia) ltac:(dlia) SIMG PVS CK);
        [exact ST1| exact MI1| exact FRM1| exact CP1| exact OPQ1| exact CUW1| dlia| dlia| dlia| unfold hide, InflateIeq.WDW in WDW; dlia|].
      intros m2 MU2 WM2 MI2 ST2 FRM2 UF2 CP2 OPQ2 CUW2.
      assert (MU12 : munch [(SP - 176, SP)] m m2).
      { eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]]. intros x Hx. cbn [outside] in *. dlia. }
      (* the hook refuses *)
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 2 ^ is_wbits s') (size := 1);
          [exact (F_hookpre m2 MU12 (wmono_trans _ _ _ _ WM1 WM2) MI2 ST2)| | dlia| | exact AEB].
        - pose proof (pow2_wbits (is_wbits s') ltac:(unfold hide, InflateIeq.WDW in WDW; dlia)). dlia.
        - pose proof (pow2_wbits (is_wbits s') ltac:(unfold hide, InflateIeq.WDW in WDW; dlia)). unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR. dlia. }
      cbv beta. intros ms3 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3
                            & E3 & FRM3 & HP3 & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3. rewrite unsigned_lit in RP3, ST3 by dlia.
      rewrite (ret_pc_even P_UW_RA_ZA) by (unfold P_UW_RA_ZA; first [reflexivity| dlia]).
      (* the client cells across the hook *)
      assert (RPC : forall a, 0 <= a < 2^64 -> rclient_addr (LB ++ LBL) (SP + -48 + -48) a -> ~ ZdStmtDP.hook_XP a -> m3 (wa a) = m2 (wa a))
        by (intros a Ha HC HX; exact (proj1 (RP3 a Ha HC HX))).
      assert (SNX : forall a, S <= a < S + 7176 -> ~ ZdStmtDP.hook_XP a).
      { intros a Ha HX. unfold ZdStmtDP.hook_XP, HookP.hook_X, PAEF_BLOCK in HX. unfold hide in SIMG. dlia. }
      assert (SCL : forall A n, S <= A -> A + n <= S + 7176 -> 0 <= n -> rclient_range (LB ++ LBL) (SP + -48 + -48) A n).
      { intros A n H1 H2 H3. right; right. exists blkS. split; [apply in_or_app; right; exact INS| dlia]. }
      assert (PCL : forall A n, pv <= A -> A + n <= pv + 112 -> 0 <= n -> rclient_range (LB ++ LBL) (SP + -48 + -48) A n).
      { intros A n H1 H2 H3. destruct PVB as (b & INb & B1 & B2). unfold ZSTRM_SIZE' in B2.
        right; right. exists b. split; [exact INb| dlia]. }
      assert (STC : forall A n, SP + -48 + -48 <= A -> 0 <= n -> rclient_range (LB ++ LBL) (SP + -48 + -48) A n) by (intros; left; dlia).
      assert (HXST : forall a, SP + -48 + -48 <= a -> ~ ZdStmtDP.hook_XP a) by (intros a Ha HX; unfold ZdStmtDP.hook_XP, HookP.hook_X, PAEF_BLOCK in HX; dlia).
      pose proof CP2 as (C1 & C2 & C3 & C4).
      assert (CP3 : isd_cellsP pv S (is_reqwrap s') ipad m3 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2^32) (is_wrap s')
                      (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s')).
      { split; [| split; [| split]].
        - eapply rpres_rw_cells; [exact RP3| exact C1| apply PCL; cbn; dlia| cbn; intros a Ha; apply PVX; dlia].
        - eapply rpres_rw_cells; [exact RP3| exact C2| apply PCL; cbn; dlia| cbn; intros a Ha; apply PVX; dlia].
        - eapply rpres_rw_cells; [exact RP3| exact C3| apply PCL; cbn; dlia| cbn; intros a Ha; apply PVX; dlia].
        - eapply rpres_rw_cells; [exact RP3| exact C4| apply SCL; unfold isd_cells; cbn; dlia| unfold isd_cells; cbn; intros a Ha; apply SNX; dlia]. }
      assert (CUW3 : rw_cells psegs m3 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)).
      { eapply rpres_rw_cells; [exact RP3| exact CUW2| apply SCL; unfold uw_cells; cbn; dlia| unfold uw_cells; cbn; intros a Ha; apply SNX; dlia]. }
      assert (FRM3' : isd_frameP SP m3 junk ra s0 s1 s2 s3).
      { unfold isd_frameP in *. eapply rpres_rw_cells; [exact RP3| exact FRM2| apply STC; dlia| cbn; intros a Ha; apply HXST; dlia]. }
      assert (UF3 : uw_frameP (SP + -48) m3 (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) s4).
      { unfold uw_frameP in *. eapply rpres_rw_cells; [exact RP3| exact UF2| apply STC; dlia| cbn; intros a Ha; apply HXST; dlia]. }
      (* updatewindow returns 1; mode = MEM; Z_MEM_ERROR *)
      eapply (isd_hook_den_runP FR' fc' SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) PVA2 ltac:(dlia) ltac:(dlia) SIMG PVS CK);
        [exact ST3| exact MI3| exact FRM3'| exact UF3| exact CP3| exact CUW3|].
      intros m4 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' MU4 WM4 MI4 ST4 CP4 CUW4.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      (* agreement, step by step *)
      assert (AG4 : forall x, 0 <= x < 2^64 -> outside [(S + 8, S + 12); (S + 88, S + 96)] x -> m4 (wa x) = m3 (wa x)).
      { intros x Hx Ho. apply MU4. rewrite wa_unsigned by dlia. exact Ho. }
      assert (AG12 : forall x, 0 <= x < 2^64 -> outside [(bv_unsigned sp - 176, bv_unsigned sp)] x -> m2 (wa x) = m (wa x)).
      { intros x Hx Ho. apply MU12. rewrite wa_unsigned by dlia. exact Ho. }
      assert (AGS : forall x, S <= x < S + 7176 -> ~ (S + 8 <= x < S + 12) -> ~ (S + 88 <= x < S + 96) -> m4 (wa x) = m (wa x)).
      { intros x Hx N1 N2. rewrite (AG4 x) by (try dlia; cbn [outside]; repeat split; dlia).
        rewrite (RPC x) by (try dlia; first [eapply rclient_range_addr; [apply (SCL S 7176); dlia| dlia]| apply SNX; dlia]).
        apply AG12; [dlia| cbn [outside]; split; [dlia| exact I]]. }
      assert (AGP : forall x, pv <= x < pv + 112 -> m4 (wa x) = m (wa x)).
      { intros x Hx. unfold hide in PVS. rewrite (AG4 x) by (try dlia; cbn [outside]; repeat split; dlia).
        rewrite (RPC x) by (try dlia; first [eapply rclient_range_addr; [apply (PCL pv 112); dlia| dlia]| apply PVX; dlia]).
        apply AG12; [dlia| cbn [outside]; split; [dlia| exact I]]. }
      destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
      unfold PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3. unfold RERRNO in ERR3.
      assert (DSI : forall A n, (A + n <= S \/ S + 7176 <= A) -> disjoint_from [(S + 8, S + 12); (S + 88, S + 96)] A n)
        by (intros A n H; cbn; dlia).
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM3|]. split; [unfold zret0, Z_MEM_ERROR; cbn; dlia|].
      split; [cbn [fold_right zg_tick]; apply sd_alloc_n_selfx|].
      split; [cbn [zg_tick]; unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by dlia; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app]. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4| exact WM4|].
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]|].
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]|].
        constructor. }
      split; [reflexivity|].
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. unfold dd_tick. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n zg_tick].
        unfold hide in SIMG.
        split; [eapply rw_cells_transport; [exact AR3| exact MU4| exact WM4| apply DSI; cbn; dlia]|].
        split; [eapply rw_cells_transport; [exact NC3| exact MU4| exact WM4| apply DSI; cbn; dlia]|].
        split; [eapply rw_cells_transport; [exact EL3| exact MU4| exact WM4| apply DSI; cbn; dlia]|].
        exists rest3. split; [exact RL3|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4| exact WM4| apply DSI; dlia]. }
      split; [exact MI4|]. split; [exact ST4|].
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4| exact WM4| apply DSI; unfold hide in SIMG; cbn; dlia]|].
      split; [unfold hide in SIMG; eapply rauxv_ok_frame; [exact AUX3| exact MU4| exact WM4| unfold RAUXV_CELL;
                constructor; [cbn [fst snd]; dlia| constructor; [cbn [fst snd]; dlia| constructor]]]|].
      split.
      { assert (XS : forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
        { intros a Ha. exists (is_self_blk ist), blkS. split; [left; reflexivity|]. split; [rewrite <- ESB; exact LBS| dlia]. }
        eapply rpres_trans.
        { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
            [exact HP| exact MU12| eapply wmono_trans; [exact WM1| exact WM2]| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3| dlia| auto| intros a Ha; right; right; exact Ha]. }
        eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP3| exact MU4| exact WM4| | exact ATL| dlia].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left; apply XS; dlia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left; apply XS; dlia| constructor]. }
      split; [reflexivity|]. split; [cbn; apply Permutation_refl|].
      exists (iset_mode s' MEM). split; [exact (conj (ZSeqSD.SEQ_mode_MEM _ _ SQ) RQ)|].
      exists S, W, h. cbn [d_blocks sd_alloc_n app].
      eapply ZiSetdictRepP.srep_inf_at_new with (m := m) (s := s'); [exact SAt| | | | | reflexivity| reflexivity| reflexivity| reflexivity| | | | | |].
      - exact AGP.
      - intros x Hx. apply AGS; dlia.
      - unfold IS_SIZE, ISLayout.isl_SIZE. eapply wr_at_transport; [| exact WM4].
        eapply rpres_wr_at; [exact RP3| | apply (SCL S 7176); dlia| intros a Ha; apply SNX; dlia].
        eapply wr_at_transport; [exact (proj1 WRb)| eapply wmono_trans; [exact WM1| exact WM2]].
      - pose proof CP4 as (_ & _ & _ & C44).
        destruct (ZiSetdictRepP.isd_cells_get m4 S pv _ _ _ _ _ _ _ _ _ C44 ltac:(unfold ISD_MEM; dlia) ltac:(pose proof (Z.mod_pos_bound (is_havedict s') (2^32) ltac:(dlia)); dlia))
          as (CMD & CHD).
        destruct (ZiSetdictRepP.uw_cells_get m4 S _ _ _ _ _ _ CUW4 ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia))
          as (C56 & C60 & C64 & C68 & C72).
        rewrite <- W0 in C72.
        pose proof (ZiSetdictKitP.is6_set m m4 S pv W W (iset_head s' h) ISD_MEM (is_havedict s') (is_wsize s') (is_whave s') (is_wnext s') SC)
          as XS6.
        assert (EV : IS6P.is6_vals (iset_head (iset_mode s' MEM) h) (ISLayout.ISP pv W) S
                     = IS6P.is6_vals (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext (iset_head s' h) (is_wnext s'))
                                                 (is_whave s')) (is_wsize s')) (is_havedict s')) ISD_MEM) (ISLayout.ISP pv W) S)
          by reflexivity.
        unfold IS6P.is6_scalars in XS6 |- *. rewrite EV.
        apply XS6; [| exact CMD| exact (ZiSetdictRepP.cell4_mod _ _ _ CHD)| exact C56| exact C60| exact C64| exact C68| exact C72| dlia| dlia].
        intros x Hx N1 N2 N3. apply AGS; dlia.
      - intros WNZ. contradiction.
      - intros WNZ. contradiction.
      - unfold hide in RG. unfold isk_ranges in RG |- *.
        cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext is_hold
             is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have
             is_next is_sane is_back is_was is_lens is_work is_codes is_window iset_mode].
        destruct RG as (_ & RG'). split; [unfold HEAD, SYNC, MEM; dlia| exact RG'].
      - unfold isk_blocks, isk_blocks_hz in *. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk is_window iset_mode]. exact BLK.
      - unfold hide in APt. unfold isk_apart in *. cbn [is_window iset_mode]. exact APt.
      - unfold hide in IV. unfold isk_inv in *. cbn [is_window_blk is_wbits is_wsize is_whave is_wnext is_window iset_mode]. exact IV.
    Qed.

    (** the window's zalloc granted: the new block at A (window W' = A + 32) joins the table, the copy into it, Z_OK *)
    (**           speed (    , FOR G10): a region of the proof below from its GB cut, as a Section lemma with its own Qed *)
    Lemma isd_grant_post :
      forall (P : ZiSetdictU.isd_pass ist dc),
      forall (WBI : is_window_blk ist = None),
      forall (AEB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (EM : is_mode s' = is_mode ist),
      forall (EW : is_wrap s' = is_wrap ist),
      forall (EWB : is_window_blk s' = is_window_blk ist),
      forall (ESB : is_self_blk s' = is_self_blk ist),
      forall (EWBI : is_wbits s' = is_wbits ist),
      forall (EWS : is_wsize s' = is_wsize ist),
      forall (EWH : is_whave s' = is_whave ist),
      forall (EWN : is_wnext s' = is_wnext ist),
      forall (EHD : is_havedict s' = is_havedict ist),
      forall (S0 : 0 < S),
      forall (S8 : S mod 8 = 0),
      forall (SAT : S + 7176 <= ATOP),
      forall (SIMG : hide (S + 7176 <= AddrP.img_lo ∨ AddrP.img_hi <= S)),
      forall (SH : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PV8 : pv mod 8 = 0),
      forall (PVH : pv + 256 <= 2 ^ 64),
      forall (PVA : hide (bv_unsigned sp <= pv ∨ pv + 112 <= ATOP)),
      forall (PVS : hide (pv + 112 <= S ∨ S + 7176 <= pv)),
      forall (PVT : pv + 112 <= ATOP),
      forall (PVI : hide (pv + 112 <= AddrP.img_lo ∨ AddrP.img_hi <= pv)),
      forall (PVX : ∀ a : Z, pv <= a < pv + 112 → ¬ ZdStmtDP.hook_XP a),
      forall (ipad : list byte),
      forall (IPRE : isd_preP (bv_unsigned sp) lo pv S m AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_reqwrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') ipad (is_check s')),
      forall (DP1 : 1 <= dp),
      forall (DPA : dp + zlength dc <= ATOP),
      forall (ZN : 0 <= zlength dc),
      forall (DSA : hide (zlength dc = 0 ∨ dp + zlength dc <= S ∨ S + 7176 <= dp)),
      forall (DPV : hide (zlength dc = 0 ∨ dp + zlength dc <= pv ∨ pv + 112 <= dp)),
      forall (LEQ : Z.of_nat (length (to_bytes dc)) = zlength dc),
      forall (WDW : hide (InflateIeq.WDW ist)),
      forall (ZS : ZRepP.zsrep_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook m pv S z),
      forall (GZ : ZRepP.gzh_addr HA (is_head s') h),
      forall (SC : IS6P.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h)),
      forall (ARR : IS6P.is6_arrays m S s'),
      forall (WN : W ≠ 0 → MemRel.cells psegs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
      forall (RG : hide (isk_ranges s')),
      forall (BLK : isk_blocks_hz ZRepP.HOOK_HDR (DslSpec.LibRepP.bmap (d_blocks d) LBL) s' S W),
      forall (WRb : isk_wr m s' S W pv),
      forall (APt : hide (isk_apart pv S W s')),
      forall (IV : hide (isk_inv s' S W)),
      forall (W0 : W = 0),
      forall (OPQ : rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (blkS : block),
      forall (LBS : DslSpec.LibRepP.bmap (d_blocks d) LBL (is_self_blk s') = Some blkS),
      forall (ES : S = blk_addr blkS + 32),
      forall (ENS : S + 7176 <= blk_addr blkS + blk_size blkS),
      forall (INS : In blkS LBL),
      forall (WD8 : 0 <= is_wbits s' <= 23 ∧ is_wsize s' = 0 ∧ 0 <= is_whave s' <= 0 ∧ 0 <= is_wnext s' <= 0),
      forall (RGW : 0 <= is_wbits s' < 2 ^ 32 ∧ 0 <= is_wsize s' < 2 ^ 32 ∧ 0 <= is_whave s' < 2 ^ 32 ∧ 0 <= is_wnext s' < 2 ^ 32 ∧ HEAD <= is_mode s' <= SYNC ∧ - 2 ^ 31 <= is_havedict s' < 2 ^ 31),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBR : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL),
      forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (ERR : rw_cells psegs m RERRNO [Cells.C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m),
      forall (ST : stk psegs m lo (bv_unsigned sp)),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + ZI2_TICKS < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (RS1 : 0 < blk_addr blkS),
      forall (RS2 : blk_addr blkS mod 16 = 0),
      forall (RS3 : 0 <= blk_size blkS),
      forall (RS4 : blk_addr blkS + blk_size blkS <= ATOP),
      forall (RS5 : hide (blk_addr blkS + blk_size blkS <= AddrP.img_lo ∨ AddrP.img_hi <= blk_addr blkS)),
      let n : Z := 2 ^ is_wbits s' in
      forall (P2 : 1 <= n <= 8388608),
      forall (PVA2 : hide (pv + 112 <= lo ∨ bv_unsigned sp <= pv)),
      forall (P' : ZiSetdictU.isd_pass s' dc),
      let g0 : zghost := {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} in
      forall (m1 : mem),
      forall (junk : list byte),
      forall (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
      forall (MU1 : munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m1),
      forall (WM1 : wmono psegs m m1),
      forall (MI1 : mem_inv psegs m1),
      forall (ST1 : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (FRM1 : isd_frameP (bv_unsigned sp) m1 junk ra s0 s1 s2 s3),
      forall (CP1 : isd_cellsP pv S (is_reqwrap s') ipad m1 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (BY1 : bytes_at psegs m1 dp (to_bytes dc)),
      forall (upad : list byte),
      forall (CUW0 : rw_cells psegs m (S + 68) (uw_cells (is_wbits (iset_head s' h)) (is_wsize (iset_head s' h)) (is_whave (iset_head s' h)) (is_wnext (iset_head s' h)) upad W)),
      forall (CUW1 : rw_cells psegs m1 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)),
      forall (OPQ1 : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (m2 : mem),
      forall (MU2 : munch [(bv_unsigned sp - 96, bv_unsigned sp - 48)] m1 m2),
      forall (WM2 : wmono psegs m1 m2),
      forall (MI2 : mem_inv psegs m2),
      forall (ST2 : stk psegs m2 lo (bv_unsigned sp + -48 + -48)),
      forall (FRM2 : isd_frameP (bv_unsigned sp) m2 junk ra s0 s1 s2 s3),
      forall (UF2 : uw_frameP (bv_unsigned sp + -48) m2 (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) s4),
      forall (CP2 : isd_cellsP pv S (is_reqwrap s') ipad m2 P_ZALLOC_HOOK AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (OPQ2 : rw_cells psegs m2 (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (CUW2 : rw_cells psegs m2 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)),
      forall (MU12 : munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m2),
      forall (WM12 : wmono psegs m m2),
      forall (q : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp + -48 + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (dp + Z.of_nat (length (to_bytes dc)))) (Z_to_bv 64 (Z.of_nat (length (to_bytes dc)))) (Z_to_bv 64 (A + HOOK_HDR)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 1) (Z_to_bv 64 S) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 P_UW_RA_ZA)) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst3 ((q, A, req_fa n 1) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (n * 1))] ∧ (∃ body : list byte, rw_cells psegs m' (A + HOOK_HDR) [CB (Z.to_nat (n * 1)) body]) ∧ aef_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48 + -48))) ∧ rw_cells psegs m' RERRNO [Cells.C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48 + -48))) hook_X m2 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (errv3 : word),
      forall (A : Z),
      forall (FRM3 : frm0 fc'),
      forall (HP3 : RHEAP pst3 ((q, A, req_fa n 1) :: LB ++ LBL) m3),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR3 : rw_cells psegs m3 A [C8 (Z_to_bv 64 (n * 1))]),
      forall (body : list byte),
      forall (BODY : rw_cells psegs m3 (A + 32) [CB (Z.to_nat n) body]),
      forall (AR3 : rw_cells psegs m3 AddrP.d_aef_armed [Cells.C1 (Z_to_bv 8 1)]),
      forall (NC3 : rw_cells psegs m3 (AddrP.d_aef_armed + 4) [Cells.C4 (Z_to_bv 64 (d_sched32 (sd_alloc_n d (m32 (d_alloc_n d + 1))))); Cells.C4 (Z_to_bv 64 (d_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1)))))]),
      forall (EL3 : rw_cells psegs m3 (AddrP.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg (sd_alloc_n d (m32 (d_alloc_n d + 1)))))))]),
      forall (rest3 : list byte),
      forall (RL3 : length rest3 = (4096 - length (sched_ext (d_cfg (dd_tick d))))%nat),
      forall (EXT3 : rw_cells psegs m3 AddrP.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg (sd_alloc_n d (m32 (d_alloc_n d + 1))))) ++ rest3)]),
      forall (MI3 : mem_inv psegs m3),
      forall (ST3 : stk psegs m3 lo (bv_unsigned sp + -48 + -48)),
      forall (ERR3 : rw_cells psegs m3 (addr! (AddrP.d_builtin_tls + 0x24)) [Cells.C4 errv3]),
      forall (AUX3 : rauxv_ok m3 ab),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp + -48 + -48) hook_X m2 m3),
      forall (RA1 : 0 < A),
      forall (RA2 : A mod 16 = 0),
      forall (RA3 : 0 <= 32 + n * 1),
      forall (RA4 : A + (32 + n * 1) <= ATOP),
      forall (RA5 : hide (A + (32 + n * 1) <= AddrP.img_lo ∨ AddrP.img_hi <= A)),
      forall (BL : length body = Z.to_nat n),
      forall (RPC : ∀ a : Z, 0 <= a < 2 ^ 64 → rclient_addr (LB ++ LBL) (bv_unsigned sp + -48 + -48) a → ¬ ZdStmtDP.hook_XP a → m3 (wa a) = m2 (wa a)),
      forall (SNX : ∀ a : Z, S <= a < S + 7176 → ¬ ZdStmtDP.hook_XP a),
      forall (SCL : ∀ A0 k : Z, S <= A0 → A0 + k <= S + 7176 → 0 <= k → rclient_range (LB ++ LBL) (bv_unsigned sp + -48 + -48) A0 k),
      forall (PCL : ∀ A0 k : Z, pv <= A0 → A0 + k <= pv + 112 → 0 <= k → rclient_range (LB ++ LBL) (bv_unsigned sp + -48 + -48) A0 k),
      forall (STC : ∀ A0 k : Z, bv_unsigned sp + -48 + -48 <= A0 → 0 <= k → rclient_range (LB ++ LBL) (bv_unsigned sp + -48 + -48) A0 k),
      forall (HXST : ∀ a : Z, bv_unsigned sp + -48 + -48 <= a → ¬ ZdStmtDP.hook_XP a),
      forall (FPV : hide (A + (32 + n * 1) <= pv ∨ pv + 112 <= A)),
      forall (FS : hide (A + (32 + n * 1) <= S ∨ S + 7176 <= A)),
      forall (FD : hide (zlength dc = 0 ∨ A + (32 + n * 1) <= dp ∨ dp + zlength dc <= A)),
      forall (C1 : rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S)]),
      forall (C2 : rw_cells psegs m2 (pv + 64) [C8 (Z_to_bv 64 P_ZALLOC_HOOK)]),
      forall (C3 : rw_cells psegs m2 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)]),
      forall (C4 : rw_cells psegs m2 S (isd_cells pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_reqwrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') ipad (is_check s'))),
      forall (CP3 : isd_cellsP pv S (is_reqwrap s') ipad m3 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (CUW3 : rw_cells psegs m3 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)),
      forall (FRM3' : isd_frameP (bv_unsigned sp) m3 junk ra s0 s1 s2 s3),
      forall (UF3 : uw_frameP (bv_unsigned sp + -48) m3 (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) s4),
      forall (BY3 : bytes_at psegs m3 dp (to_bytes dc)),
      forall (m4 : mem),
      forall (wh' wn' : Z),
      forall (bs' : list byte),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (UO : uw_out (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') (Z.of_nat (length (to_bytes dc))) body (to_bytes dc) = (wh', wn', bs')),
      forall (MU4 : munch [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + 2 ^ is_wbits s')] m3 m4),
      forall (WM4 : wmono psegs m3 m4),
      forall (MI4 : mem_inv psegs m4),
      forall (ST4 : stk psegs m4 lo (bv_unsigned sp)),
      forall (CP4 : isd_cellsP pv S (is_reqwrap s') ipad m4 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') 1 (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (CUW4 : rw_cells psegs m4 (S + 68) (uw_cells (is_wbits s') (2 ^ is_wbits s') wh' wn' upad (A + 32))),
      forall (WC4 : rw_cells psegs m4 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs']),
      let gb : Z → Z → Z := ZiSetdictRep.garb_of body in
      let x : inflate_state := iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (gb (d_alloc_n d)) 0 n) in
      forall (A' : arr),
      forall (SQ' : InflateIeq.SEQ (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (ZIface.zlength dc) (ZIface.zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 n))) 1) (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize x (2 ^ is_wbits x)) wn') wh') A') 1)),
      forall (EUW : ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) x = iset_window (iset_whave (iset_wnext (iset_wsize x (2 ^ is_wbits x)) wn') wh') A'),
      forall (AL' : arr_len A' = n),
      forall (BL' : length bs' = Z.to_nat n),
      forall (AG' : ∀ i : Z, 0 <= i < n → arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0))),
      forall (R1 : 0 <= wh' <= n),
      forall (R2 : 0 <= wn' <= n),
      forall (R3 : wh' < n → wn' = wh'),
      forall (AG4 : ∀ x0 : Z, 0 <= x0 < 2 ^ 64 → outside [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + n)] x0 → m4 (wa x0) = m3 (wa x0)),
      forall (AG12 : ∀ x0 : Z, 0 <= x0 < 2 ^ 64 → outside [(bv_unsigned sp - 176, bv_unsigned sp)] x0 → m2 (wa x0) = m (wa x0)),
      forall (AGS : ∀ x0 : Z, S <= x0 < S + 7176 → ¬ S + 24 <= x0 < S + 28 → ¬ S + 68 <= x0 < S + 96 → m4 (wa x0) = m (wa x0)),
      forall (AGP : ∀ x0 : Z, pv <= x0 < pv + 112 → m4 (wa x0) = m (wa x0)),
      forall (OUT4 : ∀ a : Z, 0 <= a < 2 ^ 64 → rclient_addr (LB ++ LBL) (bv_unsigned sp) a → ¬ (λ a0 : Z, DslSpec.LibRepP.fp_strm pv a0 ∨ DslSpec.LibRepP.fp_blks (DslSpec.LibRepP.bmap (d_blocks d) LBL) (inf_blks ist) a0 ∨ ZdStmtDP.hook_XP a0) a → outside [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + n)] a),
      forall (DSI : ∀ A0 k : Z, hide (A0 + k <= S ∨ S + 7176 <= A0) → hide (A0 + k <= A ∨ A + (32 + n * 1) <= A0) → disjoint_from [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + n)] A0 k),
      forall (STA : ∀ A0 k : Z, AddrP.seg2_lo <= A0 → A0 + k <= AddrP.img_hi → 0 <= k → hide (A0 + k <= S ∨ S + 7176 <= A0) ∧ hide (A0 + k <= A ∨ A + (32 + n * 1) <= A0)),
      zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks (DslSpec.LibRepP.bmap (d_blocks d) LBL) (inf_blks ist) a ∨ ZdStmtDP.hook_XP a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc (zret0 (zc_strm {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := z |}) Z_OK)) (sd_alloc_n ((), sd_blocks (Some q, d).2 ((Z.to_N (d_alloc_n d), (q, req_fa n 1)) :: d_blocks (Some q, d).2)).2 (m32 (d_alloc_n d + 1))) pst3 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), fr = [] ∧ Permutation (map fst nb ++ inf_blks ist) (inf_blks (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (ZIface.zlength dc) (ZIface.zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 n))) 1)) ∧ srep_inf m' L' HA pv (zr_strm (zret0 (zc_strm {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := z |}) Z_OK)) (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (ZIface.zlength dc) (ZIface.zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 n))) 1)) (MS (mkR ra sp gp tp t0'' t1'' t2'' s0 s1 (Z_to_bv 64 0) a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'') FR' (ret_pc ra) fc' None m4 (seg_rom psegs)).
    Proof.
      intros P WBI AEB EM EW EWB ESB EWBI EWS EWH EWN EHD S0 S8 SAT SIMG SH PV0 PV8 PVH PVA PVS PVT PVI PVX ipad IPRE DP1 DPA ZN DSA DPV LEQ WDW ZS GZ SC ARR WN RG BLK WRb APt IV W0 OPQ blkS LBS ES ENS INS WD8 RGW HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS RS1 RS2 RS3 RS4 RS5 n P2 PVA2 P' g0 m1 junk y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 MU1 WM1 MI1 ST1 FRM1 CP1 BY1 upad CUW0 CUW1 OPQ1 m2 MU2 WM2 MI2 ST2 FRM2 UF2 CP2 OPQ2 CUW2 MU12 WM12 q pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A FRM3 HP3 SO3 HDR3 body BODY AR3 NC3 EL3 rest3 RL3 EXT3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 BL RPC SNX SCL PCL STC HXST FPV FS FD C1 C2 C3 C4 CP3 CUW3 FRM3' UF3 BY3 m4 wh' wn' bs' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' UO MU4 WM4 MI4 ST4 CP4 CUW4 WC4 gb x A' SQ' EUW AL' BL' AG' R1 R2 R3 AG4 AG12 AGS AGP OUT4 DSI STA.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
      unfold zi_hook_post.
      do 18 eexists. exists [(Z.to_N (d_alloc_n d), (q, req_fa n 1))], [(q, A, req_fa n 1)], (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM3|]. split; [unfold zret0, Z_OK; cbn; dlia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd; reflexivity|].
      split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by dlia; dlia|].
      split; [intros b [E|[]]; cbn [fst] in E; subst b; unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by dlia;
              rewrite Z2N.id by dlia; dlia|].
      split; [constructor; [intros []| constructor]|].
      split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app]. eapply RHEAP_perm; [| apply Permutation_middle].
        eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4| exact WM4|].
        constructor; [right; right; exists blkS; split; [right; apply in_or_app; right; exact INS| cbn [fst snd]; dlia]|].
        constructor; [right; right; exists blkS; split; [right; apply in_or_app; right; exact INS| cbn [fst snd]; dlia]|].
        constructor; [right; right; exists (q, A, req_fa n 1); split; [left; reflexivity| cbn [fst snd blk_addr blk_size]; unfold req_fa; dlia]|].
        constructor. }
      split; [exact SO3|].
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
        split; [eapply rw_cells_transport; [exact AR3| exact MU4| exact WM4| apply DSI; apply STA; cbn; dlia]|].
        split; [eapply rw_cells_transport; [exact NC3| exact MU4| exact WM4| apply DSI; apply STA; cbn; dlia]|].
        split; [eapply rw_cells_transport; [exact EL3| exact MU4| exact WM4| apply DSI; apply STA; cbn; dlia]|].
        exists rest3. split; [exact RL3|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4| exact WM4| apply DSI; apply STA; dlia]. }
      split; [exact MI4|]. split; [exact ST4|].
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4| exact WM4| apply DSI; apply STA; cbn; dlia]|].
      (*           speed: the rauxv_ok_frame Forall ranges with          's keep list (fallback dlia) *)
      split; [unfold hide in SIMG, RA5; eapply rauxv_ok_frame; [exact AUX3| exact MU4| exact WM4| unfold RAUXV_CELL;
                constructor; [cbn [fst snd]; first [ solve [ clear - SIMG RA5 SAT RA4 ATL LOSP SPAB; lia ] | dlia ]
                | constructor; [cbn [fst snd]; first [ solve [ clear - SIMG RA5 SAT RA4 ATL LOSP SPAB; lia ] | dlia ]
                | constructor; [cbn [fst snd]; first [ solve [ clear - SIMG RA5 SAT RA4 ATL LOSP SPAB; lia ] | dlia ]
                | constructor]]]]|].
      split.
      { eapply rpres_trans.
        { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
            [exact HP| exact MU12| exact WM12| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3| dlia| auto| intros a Ha; right; right; exact Ha]. }
        eapply rpres_of_munch'P; [exact MU4| exact WM4| exact OUT4]. }
      split; [reflexivity|].
      split.
      { destruct (seq_blks _ _ SQ') as (E1 & E2).
        (*           speed, edition 2: by inf_blks_grant_perm (abstract states; the setters' projections by reflexivity) *)
        eapply (inf_blks_grant_perm ist _ _ _ _ WBI E1 E2); [transitivity (is_self_blk s'); [reflexivity| exact ESB]| reflexivity]. }
      pose proof (ZiKeepRq.isetdict_rqp _ _ _ _ _ _ _ _ _
                    (ZiSetdictU.isd_run_grant req_fa G0 ist (mkZCall [] 0 z) dc g0 P WBI AEB)) as RQM.
      unfold g0 in RQM. cbn [zg_tick zg_sched32 zg_cfg zg_log] in RQM.
      rewrite <- EWBI, (InflateIeqApi.shl32_wbits23 (is_wbits s')) in RQM by dlia. fold n in RQM.
      eexists.
      split; [split; [exact SQ'
                     | transitivity (ZiSeqR.rqp ist); [exact RQ| symmetry; exact RQM]]|].
      exists S, (A + 32), h. cbn [d_blocks sd_alloc_n sd_blocks app].
      eapply ZiSetdictRepP.srep_inf_at_new with (m := m) (L := bmap (d_blocks d) LBL) (s := s') (W := W);
        [exact SAt| | | | | reflexivity| reflexivity| reflexivity| reflexivity| | | | | |].
      - exact AGP.
      - intros x0 Hx. apply AGS; dlia.
      - unfold IS_SIZE, ISLayout.isl_SIZE. eapply wr_at_transport; [| exact WM4].
        eapply rpres_wr_at; [exact RP3| | apply (SCL S 7176); dlia| intros a Ha; apply SNX; dlia].
        eapply wr_at_transport; [exact (proj1 WRb)| exact WM12].
      - pose proof CP4 as (_ & _ & _ & C44).
        assert (MDR : 0 <= is_mode s' < 2^64) by (unfold HEAD, SYNC in RGW; dlia).
        destruct (ZiSetdictRepP.isd_cells_get m4 S pv _ _ _ _ _ _ _ _ _ C44 MDR ltac:(dlia)) as (CMD & CHD).
        destruct (ZiSetdictRepP.uw_cells_get m4 S _ _ _ _ _ _ CUW4 ltac:(first [ solve [ clear - WD8 RGW P2 R1 R2 RA1 RA4 ATL LOSP SPAB AB; unfold n in *; lia ] | dlia ]) ltac:(first [ solve [ clear - WD8 RGW P2 R1 R2 RA1 RA4 ATL LOSP SPAB AB; unfold n in *; lia ] | dlia ]) ltac:(first [ solve [ clear - WD8 RGW P2 R1 R2 RA1 RA4 ATL LOSP SPAB AB; unfold n in *; lia ] | dlia ]) ltac:(first [ solve [ clear - WD8 RGW P2 R1 R2 RA1 RA4 ATL LOSP SPAB AB; unfold n in *; lia ] | dlia ]) ltac:(first [ solve [ clear - WD8 RGW P2 R1 R2 RA1 RA4 ATL LOSP SPAB AB; unfold n in *; lia ] | dlia ]))
          as (C56 & C60 & C64 & C68 & C72).
        pose proof (ZiSetdictKitP.is6_set m m4 S pv W (A + 32) (iset_head s' h) (is_mode s') 1 n wh' wn' SC) as XS6.
        assert (EV : IS6P.is6_vals (iset_head (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize x n) wn') wh') A') 1) h)
                       (ISLayout.ISP pv (A + 32)) S
                     = IS6P.is6_vals (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext (iset_head s' h) wn') wh') n) 1)
                                               (is_mode s')) (ISLayout.ISP pv (A + 32)) S) by reflexivity.
        unfold IS6P.is6_scalars in XS6 |- *. rewrite EV.
        apply XS6; [| exact CMD| exact CHD| exact C56| exact C60| exact C64| exact C68| exact C72| dlia| dlia].
        intros x0 Hx N1 N2 N3. apply AGS; dlia.
      - intros _. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL'.
        pose proof (ZiSetdictKitP.win_cells_of_rw m4 (A + 32) _ bs' WC4) as WCC. rewrite Z2Nat.id in WCC by dlia.
        intros i Hi. rewrite AG' by dlia. apply WCC. exact Hi.
      - intros _. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL'.
        pose proof WC4 as (_ & WW). cbn [cells_size csize] in WW. rewrite Nat.add_0_r, Z2Nat.id in WW by dlia. exact WW.
      - unfold x. unfold hide in RG. unfold isk_ranges in RG |- *.
        cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext is_hold
             is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have
             is_next is_sane is_back is_was is_lens is_work is_codes is_window
             iset_havedict iset_window iset_whave iset_wnext iset_wsize iset_window_blk x].
        assert (KW : hide (1 <= n <= 2 ^ 23 /\ (0 <= wh' <= n) /\ (0 <= wn' <= n))) by (unfold hide; exact (conj P2 (conj R1 R2))). repeat match goal with H : _ /\ _ |- _ => destruct H end.
        (*           speed: the window-bytes goal (forall i : Z, ..) is the next line's; no lia attempt on it *)
        repeat match goal with |- _ /\ _ => split end; try assumption; try (lazymatch goal with |- forall _ : Z, _ => fail | _ => first [ solve [ clear - KW; unfold hide in KW; unfold n in *; lia ] | dlia ] end).
        intros i Hi. rewrite AL' in Hi. rewrite AG' by dlia.
        pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) bs' (Z_to_bv 8 0))) as BU. unfold bv_modulus in BU.
        change (2 ^ Z.of_N 8) with 256 in BU. dlia.
      - unfold x. unfold isk_blocks, isk_blocks_hz. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize
                                 iset_window_blk x].
        rewrite AL'. split.
        + exists blkS.
          assert (NE : (Z.to_N (d_alloc_n d) =? is_self_blk s')%N = false).
          { apply N.eqb_neq. intros E. pose proof (bmap_some_in _ _ _ _ LBS) as INs. destruct IDS as (IDF & _).
            rewrite Forall_forall in IDF. apply in_map_iff in INs. destruct INs as ([b0 x0] & Eb & INb). cbn [fst] in Eb.
            pose proof (IDF _ INb) as LT. cbn [fst] in LT. subst b0. rewrite <- E in LT. rewrite Z2N.id in LT by dlia. dlia. }
          assert (LBS' : bmap ((Z.to_N (d_alloc_n d), (q, req_fa n 1)) :: d_blocks d) ((q, A, req_fa n 1) :: LBL) (is_self_blk s') = Some blkS)
            by (cbn [bmap]; rewrite NE; exact LBS).
          split; [exact LBS'| unfold IS_SIZE, ISLayout.isl_SIZE, HookP.HOOK_HDR, ZRepP.HOOK_HDR; dlia].
        + exists (q, A, req_fa n 1).
          assert (LBW' : bmap ((Z.to_N (d_alloc_n d), (q, req_fa n 1)) :: d_blocks d) ((q, A, req_fa n 1) :: LBL) (Z.to_N (d_alloc_n d))
                          = Some (q, A, req_fa n 1)) by (cbn [bmap]; rewrite N.eqb_refl; reflexivity).
          split; [exact LBW'|].
          cbn [blk_addr blk_size fst snd]. unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR, req_fa. dlia.
      - unfold x. unfold hide in APt, FPV, FS. unfold isk_apart in *. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize].
        rewrite AL'. destruct APt as (AP1 & _). split; [exact AP1|]. intros _. unfold IS_SIZE, ISLayout.isl_SIZE. dlia.
      - unfold x. unfold hide in IV, RA5. unfold isk_inv in *. cbn [is_window_blk is_wbits is_wsize is_whave is_wnext is_window
                                                       iset_havedict iset_window iset_whave iset_wnext iset_wsize iset_window_blk x].
        rewrite AL'. destruct IV as (I1 & I2 & I3 & _).
        split; [exact I1|]. split; [exact I2|]. split; [exact I3|].
        split; [split; [intros E; dlia| discriminate]|].
        (*           speed:          's R1 / R2 keep list (n is a let; fallback dlia) *)
        split; [intros _; repeat split; first [ solve [ clear - R1 R2; unfold n in R1, R2; lia ] | solve [ clear - R1 R2 P2 WD8 RGW RA1 RA4 RA5 ATL LOSP SPAB AB; unfold n in *; lia ] | dlia ]|].
        split; [right; split; [dlia| reflexivity]|].
        split; [intros _; first [ solve [ clear - R1 R2 P2; unfold n in *; lia ] | dlia ]|]. intros _ LT. exact (R3 LT).
    Qed.

    (**           speed (    , FOR G10): a region of the proof below from its GA cut, as a Section lemma with its own Qed *)
    Lemma isd_grant_twin :
      forall (P : hide (ZiSetdictU.isd_pass ist dc)),
      forall (WBI : is_window_blk ist = None),
      forall (AEB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (EM : is_mode s' = is_mode ist),
      forall (EW : is_wrap s' = is_wrap ist),
      forall (EWB : is_window_blk s' = is_window_blk ist),
      forall (ESB : is_self_blk s' = is_self_blk ist),
      forall (EWBI : is_wbits s' = is_wbits ist),
      forall (EWS : is_wsize s' = is_wsize ist),
      forall (EWH : is_whave s' = is_whave ist),
      forall (EWN : is_wnext s' = is_wnext ist),
      forall (EHD : is_havedict s' = is_havedict ist),
      forall (S0 : 0 < S),
      forall (S8 : S mod 8 = 0),
      forall (SAT : S + 7176 <= ATOP),
      forall (SIMG : hide (S + 7176 <= AddrP.img_lo ∨ AddrP.img_hi <= S)),
      forall (SH : S + 7176 <= 2 ^ 47),
      forall (PV0 : 0 < pv),
      forall (PV8 : pv mod 8 = 0),
      forall (PVH : pv + 256 <= 2 ^ 64),
      forall (PVA : hide (bv_unsigned sp <= pv ∨ pv + 112 <= ATOP)),
      forall (PVS : hide (pv + 112 <= S ∨ S + 7176 <= pv)),
      forall (PVT : pv + 112 <= ATOP),
      forall (PVI : hide (pv + 112 <= AddrP.img_lo ∨ AddrP.img_hi <= pv)),
      forall (PVX : ∀ a : Z, pv <= a < pv + 112 → ¬ ZdStmtDP.hook_XP a),
      forall (ipad : list byte),
      forall (IPRE : isd_preP (bv_unsigned sp) lo pv S m AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_reqwrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') ipad (is_check s')),
      forall (DP1 : 1 <= dp),
      forall (DPA : dp + zlength dc <= ATOP),
      forall (ZN : 0 <= zlength dc),
      forall (DSA : hide (zlength dc = 0 ∨ dp + zlength dc <= S ∨ S + 7176 <= dp)),
      forall (DPV : hide (zlength dc = 0 ∨ dp + zlength dc <= pv ∨ pv + 112 <= dp)),
      forall (LEQ : Z.of_nat (length (to_bytes dc)) = zlength dc),
      forall (WDW : hide (InflateIeq.WDW ist)),
      forall (ZS : ZRepP.zsrep_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook m pv S z),
      forall (GZ : ZRepP.gzh_addr HA (is_head s') h),
      forall (SC : IS6P.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h)),
      forall (ARR : IS6P.is6_arrays m S s'),
      forall (WN : W ≠ 0 → MemRel.cells psegs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
      forall (RG : hide (isk_ranges s')),
      forall (BLK : isk_blocks_hz ZRepP.HOOK_HDR (DslSpec.LibRepP.bmap (d_blocks d) LBL) s' S W),
      forall (WRb : isk_wr m s' S W pv),
      forall (APt : hide (isk_apart pv S W s')),
      forall (IV : hide (isk_inv s' S W)),
      forall (W0 : W = 0),
      forall (OPQ : rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (blkS : block),
      forall (LBS : DslSpec.LibRepP.bmap (d_blocks d) LBL (is_self_blk s') = Some blkS),
      forall (ES : S = blk_addr blkS + 32),
      forall (ENS : S + 7176 <= blk_addr blkS + blk_size blkS),
      forall (INS : In blkS LBL),
      forall (WD8 : 0 <= is_wbits s' <= 23 ∧ is_wsize s' = 0 ∧ 0 <= is_whave s' <= 0 ∧ 0 <= is_wnext s' <= 0),
      forall (RGW : 0 <= is_wbits s' < 2 ^ 32 ∧ 0 <= is_wsize s' < 2 ^ 32 ∧ 0 <= is_whave s' < 2 ^ 32 ∧ 0 <= is_wnext s' < 2 ^ 32 ∧ HEAD <= is_mode s' <= SYNC ∧ - 2 ^ 31 <= is_havedict s' < 2 ^ 31),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBR : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL),
      forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (ERR : rw_cells psegs m RERRNO [Cells.C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m),
      forall (ST : stk psegs m lo (bv_unsigned sp)),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + ZI2_TICKS < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (RS1 : 0 < blk_addr blkS),
      forall (RS2 : blk_addr blkS mod 16 = 0),
      forall (RS3 : 0 <= blk_size blkS),
      forall (RS4 : blk_addr blkS + blk_size blkS <= ATOP),
      forall (RS5 : hide (blk_addr blkS + blk_size blkS <= AddrP.img_lo ∨ AddrP.img_hi <= blk_addr blkS)),
      let n : Z := 2 ^ is_wbits s' in
      forall (P2 : 1 <= n <= 8388608),
      forall (PVA2 : hide (pv + 112 <= lo ∨ bv_unsigned sp <= pv)),
      forall (P' : hide (ZiSetdictU.isd_pass s' dc)),
      let g0 : zghost := {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} in
      forall (m1 : mem),
      forall (junk : list byte),
      forall (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
      forall (MU1 : munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m1),
      forall (WM1 : wmono psegs m m1),
      forall (MI1 : mem_inv psegs m1),
      forall (ST1 : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (FRM1 : isd_frameP (bv_unsigned sp) m1 junk ra s0 s1 s2 s3),
      forall (CP1 : isd_cellsP pv S (is_reqwrap s') ipad m1 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (BY1 : bytes_at psegs m1 dp (to_bytes dc)),
      forall (upad : list byte),
      forall (CUW0 : rw_cells psegs m (S + 68) (uw_cells (is_wbits (iset_head s' h)) (is_wsize (iset_head s' h)) (is_whave (iset_head s' h)) (is_wnext (iset_head s' h)) upad W)),
      forall (CUW1 : rw_cells psegs m1 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)),
      forall (OPQ1 : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (m2 : mem),
      forall (MU2 : munch [(bv_unsigned sp - 96, bv_unsigned sp - 48)] m1 m2),
      forall (WM2 : wmono psegs m1 m2),
      forall (MI2 : mem_inv psegs m2),
      forall (ST2 : stk psegs m2 lo (bv_unsigned sp + -48 + -48)),
      forall (FRM2 : isd_frameP (bv_unsigned sp) m2 junk ra s0 s1 s2 s3),
      forall (UF2 : uw_frameP (bv_unsigned sp + -48) m2 (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) s4),
      forall (CP2 : isd_cellsP pv S (is_reqwrap s') ipad m2 P_ZALLOC_HOOK AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (OPQ2 : rw_cells psegs m2 (pv + 80) [C8 (Z_to_bv 64 0)]),
      forall (CUW2 : rw_cells psegs m2 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)),
      forall (MU12 : munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m2),
      forall (WM12 : wmono psegs m m2),
      forall (q : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp + -48 + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (dp + Z.of_nat (length (to_bytes dc)))) (Z_to_bv 64 (Z.of_nat (length (to_bytes dc)))) (Z_to_bv 64 (A + HOOK_HDR)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 1) (Z_to_bv 64 S) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 P_UW_RA_ZA)) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst3 ((q, A, req_fa n 1) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (n * 1))] ∧ (∃ body : list byte, rw_cells psegs m' (A + HOOK_HDR) [CB (Z.to_nat (n * 1)) body]) ∧ aef_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48 + -48))) ∧ rw_cells psegs m' RERRNO [Cells.C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48 + -48))) hook_X m2 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (errv3 : word),
      forall (A : Z),
      forall (FRM3 : frm0 fc'),
      forall (HP3 : RHEAP pst3 ((q, A, req_fa n 1) :: LB ++ LBL) m3),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR3 : rw_cells psegs m3 A [C8 (Z_to_bv 64 (n * 1))]),
      forall (body : list byte),
      forall (BODY : rw_cells psegs m3 (A + 32) [CB (Z.to_nat n) body]),
      forall (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
      forall (MI3 : mem_inv psegs m3),
      forall (ST3 : stk psegs m3 lo (bv_unsigned sp + -48 + -48)),
      forall (ERR3 : rw_cells psegs m3 RERRNO [Cells.C4 errv3]),
      forall (AUX3 : rauxv_ok m3 ab),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp + -48 + -48) hook_X m2 m3),
      forall (RA1 : 0 < A),
      forall (RA2 : A mod 16 = 0),
      forall (RA3 : 0 <= 32 + n * 1),
      forall (RA4 : A + (32 + n * 1) <= ATOP),
      forall (RA5 : hide (A + (32 + n * 1) <= AddrP.img_lo ∨ AddrP.img_hi <= A)),
      forall (BL : length body = Z.to_nat n),
      forall (RPC : ∀ a : Z, 0 <= a < 2 ^ 64 → rclient_addr (LB ++ LBL) (bv_unsigned sp + -48 + -48) a → ¬ ZdStmtDP.hook_XP a → m3 (wa a) = m2 (wa a)),
      forall (SNX : ∀ a : Z, S <= a < S + 7176 → ¬ ZdStmtDP.hook_XP a),
      forall (SCL : ∀ A0 k : Z, S <= A0 → A0 + k <= S + 7176 → 0 <= k → rclient_range (LB ++ LBL) (bv_unsigned sp + -48 + -48) A0 k),
      forall (PCL : ∀ A0 k : Z, pv <= A0 → A0 + k <= pv + 112 → 0 <= k → rclient_range (LB ++ LBL) (bv_unsigned sp + -48 + -48) A0 k),
      forall (STC : ∀ A0 k : Z, bv_unsigned sp + -48 + -48 <= A0 → 0 <= k → rclient_range (LB ++ LBL) (bv_unsigned sp + -48 + -48) A0 k),
      forall (HXST : ∀ a : Z, bv_unsigned sp + -48 + -48 <= a → ¬ ZdStmtDP.hook_XP a),
      forall (FPV : hide (A + (32 + n * 1) <= pv ∨ pv + 112 <= A)),
      forall (FS : hide (A + (32 + n * 1) <= S ∨ S + 7176 <= A)),
      forall (FD : hide (zlength dc = 0 ∨ A + (32 + n * 1) <= dp ∨ dp + zlength dc <= A)),
      forall (C1 : rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S)]),
      forall (C2 : rw_cells psegs m2 (pv + 64) [C8 (Z_to_bv 64 P_ZALLOC_HOOK)]),
      forall (C3 : rw_cells psegs m2 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook)]),
      forall (C4 : rw_cells psegs m2 S (isd_cells pv (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_reqwrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') ipad (is_check s'))),
      forall (CP3 : isd_cellsP pv S (is_reqwrap s') ipad m3 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') (is_havedict s' mod 2 ^ 32) (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (CUW3 : rw_cells psegs m3 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)),
      forall (FRM3' : isd_frameP (bv_unsigned sp) m3 junk ra s0 s1 s2 s3),
      forall (UF3 : uw_frameP (bv_unsigned sp + -48) m3 (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) s4),
      forall (BY3 : bytes_at psegs m3 dp (to_bytes dc)),
      forall (m4 : mem),
      forall (wh' wn' : Z),
      forall (bs' : list byte),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (UO : uw_out (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') (Z.of_nat (length (to_bytes dc))) body (to_bytes dc) = (wh', wn', bs')),
      forall (MU4 : munch [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + 2 ^ is_wbits s')] m3 m4),
      forall (WM4 : wmono psegs m3 m4),
      forall (MI4 : mem_inv psegs m4),
      forall (ST4 : stk psegs m4 lo (bv_unsigned sp)),
      forall (CP4 : isd_cellsP pv S (is_reqwrap s') ipad m4 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2 ^ 32) (is_wrap s') 1 (is_flags s' mod 2 ^ 32) (is_dmax s') (is_check s')),
      forall (CUW4 : rw_cells psegs m4 (S + 68) (uw_cells (is_wbits s') (2 ^ is_wbits s') wh' wn' upad (A + 32))),
      forall (WC4 : rw_cells psegs m4 (A + 32) [CB (Z.to_nat (2 ^ is_wbits s')) bs']),
      zi_hook_post (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks (DslSpec.LibRepP.bmap (d_blocks d) LBL) (inf_blks ist) a ∨ ZdStmtDP.hook_XP a) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc (zret0 (zc_strm {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := z |}) Z_OK)) (sd_alloc_n ((), sd_blocks (Some q, d).2 ((Z.to_N (d_alloc_n d), (q, req_fa n 1)) :: d_blocks (Some q, d).2)).2 (m32 (d_alloc_n d + 1))) pst3 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), fr = [] ∧ Permutation (map fst nb ++ inf_blks ist) (inf_blks (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (ZIface.zlength dc) (ZIface.zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 n))) 1)) ∧ srep_inf m' L' HA pv (zr_strm (zret0 (zc_strm {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := z |}) Z_OK)) (iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (ZIface.zlength dc) (ZIface.zlength dc) (iset_window (iset_window_blk ist (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (G0 (d_alloc_n d)) 0 n))) 1)) (MS (mkR ra sp gp tp t0'' t1'' t2'' s0 s1 (Z_to_bv 64 0) a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'') FR' (ret_pc ra) fc' None m4 (seg_rom psegs)).
    Proof.
      intros P WBI AEB EM EW EWB ESB EWBI EWS EWH EWN EHD S0 S8 SAT SIMG SH PV0 PV8 PVH PVA PVS PVT PVI PVX ipad IPRE DP1 DPA ZN DSA DPV LEQ WDW ZS GZ SC ARR WN RG BLK WRb APt IV W0 OPQ blkS LBS ES ENS INS WD8 RGW HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS RS1 RS2 RS3 RS4 RS5 n P2 PVA2 P' g0 m1 junk y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 MU1 WM1 MI1 ST1 FRM1 CP1 BY1 upad CUW0 CUW1 OPQ1 m2 MU2 WM2 MI2 ST2 FRM2 UF2 CP2 OPQ2 CUW2 MU12 WM12 q pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A FRM3 HP3 SO3 HDR3 body BODY AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 BL RPC SNX SCL PCL STC HXST FPV FS FD C1 C2 C3 C4 CP3 CUW3 FRM3' UF3 BY3 m4 wh' wn' bs' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' UO MU4 WM4 MI4 ST4 CP4 CUW4 WC4.
      pose proof (@ATOP_lo rc) as AL.
      pose proof (@ATOP_hi rc) as AH.
      set (gb := ZiSetdictRep.garb_of body).
      unfold hide in P, P'.
      pose proof (ZSeqSD.SEQ_inflateSetDictionary req_fa G0 gb ist s' (mkZCall [] 0 z) dc SQ (SEQ_DICT_CHECK _ _ SQ) g0) as SR.
      rewrite (ZiSetdictU.isd_run_grant req_fa G0 ist (mkZCall [] 0 z) dc g0 P WBI AEB) in SR.
      rewrite (ZiSetdictU.isd_run_grant req_fa gb s' (mkZCall [] 0 z) dc g0 P' ltac:(rewrite EWB; exact WBI) AEB) in SR.
      cbn [ModelRel.mrel ModelRel.st_rel fst snd] in SR. destruct SR as ((_ & SQ') & _).
      unfold g0 in SQ'. cbn [zg_tick zg_sched32 zg_cfg zg_log] in SQ'.
      rewrite <- EWBI, (InflateIeqApi.shl32_wbits23 (is_wbits s')) in SQ' by dlia. fold n in SQ'.
      set (x := iset_window (iset_window_blk s' (Some (Z.to_N (d_alloc_n d)))) (iarr_u8_of (gb (d_alloc_n d)) 0 n)) in SQ'.
      destruct (F_corr x wh' wn' bs') as (A' & EUW & AL' & BL' & AG' & R1 & R2 & R3);
        [cbn; dlia| cbn; left; dlia| unfold x; cbn [is_window iset_window]; rewrite arr_len_init; reflexivity| cbn; dlia| cbn; dlia
        | cbn; dlia| unfold x; cbn [is_window iset_window]; rewrite arr_len_init; apply ZiSetdictRep.garb_bytes
        | unfold x; cbn [is_wbits is_wsize is_whave is_wnext is_window iset_window iset_window_blk]; fold n;
          rewrite (ZiSetdictRep.win_bytes_garb body n (d_alloc_n d)) by dlia; exact UO|].
      rewrite EUW in SQ'. cbn [fst snd] in SQ'.
      unfold x in R1, R2, R3, AL', AG', BL'. cbn [is_wbits iset_window iset_window_blk] in R1, R2, R3, AL', AG', BL'.
      fold n in R1, R2, R3, AL', AG', BL'.
      (* agreement, step by step: m4 / m3 (the copy), m3 / m2 (the hook), m2 / m (the frames) *)
      assert (AG4 : forall x0, 0 <= x0 < 2^64 -> outside [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + n)] x0 ->
                      m4 (wa x0) = m3 (wa x0)).
      { intros x0 Hx Ho. apply MU4. rewrite wa_unsigned by dlia. exact Ho. }
      assert (AG12 : forall x0, 0 <= x0 < 2^64 -> outside [(bv_unsigned sp - 176, bv_unsigned sp)] x0 -> m2 (wa x0) = m (wa x0)).
      { intros x0 Hx Ho. apply MU12. rewrite wa_unsigned by dlia. exact Ho. }
      assert (AGS : forall x0, S <= x0 < S + 7176 -> ~ (S + 24 <= x0 < S + 28) -> ~ (S + 68 <= x0 < S + 96) -> m4 (wa x0) = m (wa x0)).
      { intros x0 Hx N1 N2. unfold hide in FS.
        (*           speed: flia at the try position, the keep list of          's AGS (fallback dlia) *)
        rewrite (AG4 x0) by (try (solve [ clear - Hx S0 SH; lia ]); cbn [outside]; repeat split; first [ solve [ clear - Hx N1 N2 FS SH S0; lia ] | dlia ]).
        rewrite (RPC x0) by (try (solve [ clear - Hx S0 SH; lia ]); first [eapply rclient_range_addr; [apply (SCL S 7176); hlia Hx| hlia Hx]| apply SNX; hlia Hx]).
        apply AG12; [first [ solve [ clear - Hx S0 SH; lia ] | dlia ]| cbn [outside]; split; [first [ solve [ clear - Hx SAT ATL LOSP; lia ] | dlia ]| exact I]]. }
      assert (AGP : forall x0, pv <= x0 < pv + 112 -> m4 (wa x0) = m (wa x0)).
      { intros x0 Hx. unfold hide in PVS, FPV.
        (*           speed: flia at the try position, the keep list of          's AGP (fallback dlia) *)
        rewrite (AG4 x0) by (try flia; cbn [outside]; repeat split; first [ solve [ clear - Hx PVS FPV PVH PV0; lia ] | dlia ]).
        rewrite (RPC x0) by (try flia; first [eapply rclient_range_addr; [apply (PCL pv 112); dlia| dlia]| apply PVX; dlia]).
        apply AG12; [dlia| cbn [outside]; split; [dlia| exact I]]. }
      assert (OUT4 : forall a, 0 <= a < 2^64 -> rclient_addr (LB ++ LBL) (bv_unsigned sp) a ->
                       ~ (fun a0 => fp_strm pv a0 \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a0 \/ ZdStmtDP.hook_XP a0) a ->
                       outside [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + n)] a).
      { intros a Ha HC HX.
        assert (XS : ~ (S <= a < S + 7176)).
        { intros Hs. apply HX. right; left. exists (is_self_blk ist), blkS.
          split; [left; reflexivity|]. split; [rewrite <- ESB; exact LBS| dlia]. }
        pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FA. unfold req_fa in FA.
        cbn [outside]. repeat split; dlia. }
      destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
      unfold dd_tick, PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3. unfold RERRNO in ERR3.
      assert (DSI : forall A0 k, hide (A0 + k <= S \/ S + 7176 <= A0) -> hide (A0 + k <= A \/ A + (32 + n * 1) <= A0) ->
                      disjoint_from [(S + 24, S + 28); (S + 68, S + 96); (A + 32, A + 32 + n)] A0 k)
        by (intros A0 k H1 H2; unfold hide in H1, H2; cbn; dlia).
      assert (STA : forall A0 k, AddrP.seg2_lo <= A0 -> A0 + k <= AddrP.img_hi -> 0 <= k ->
                      hide (A0 + k <= S \/ S + 7176 <= A0) /\ hide (A0 + k <= A \/ A + (32 + n * 1) <= A0)).
      { intros A0 k H1 H2 H3. unfold hide in SIMG, RA5 |- *.
        (*           speed:          's STA keep list (fallback dlia) *)
        split; first [ solve [ clear - H1 H2 H3 SIMG RA5; lia ] | dlia ]. }
      exact (isd_grant_post P WBI AEB EM EW EWB ESB EWBI EWS EWH EWN EHD S0 S8 SAT SIMG SH PV0 PV8 PVH PVA PVS PVT PVI PVX ipad IPRE DP1 DPA ZN DSA DPV LEQ WDW ZS GZ SC ARR WN RG BLK WRb APt IV W0 OPQ blkS LBS ES ENS INS WD8 RGW HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS RS1 RS2 RS3 RS4 RS5 P2 PVA2 P' m1 junk y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 MU1 WM1 MI1 ST1 FRM1 CP1 BY1 upad CUW0 CUW1 OPQ1 m2 MU2 WM2 MI2 ST2 FRM2 UF2 CP2 OPQ2 CUW2 MU12 WM12 q pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A FRM3 HP3 SO3 HDR3 body BODY AR3 NC3 EL3 rest3 RL3 EXT3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 BL RPC SNX SCL PCL STC HXST FPV FS FD C1 C2 C3 C4 CP3 CUW3 FRM3' UF3 BY3 m4 wh' wn' bs' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' UO MU4 WM4 MI4 ST4 CP4 CUW4 WC4 A' SQ' EUW AL' BL' AG' R1 R2 R3 AG4 AG12 AGS AGP OUT4 DSI STA).
    Qed.

    Lemma isd_case_grant : ZiSetdictU.isd_pass ist dc -> is_window_blk ist = None ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false -> isd_goal.
    Proof.
      intros P WBI AEB. unfold isd_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVA & PVS).
      pose proof F_pvb as (PVT & PVI & PVX).
      destruct F_ipre as (ipad & IPRE). pose proof F_dict as (DP1 & DPA & ZN & DSA & DPV & _).
      pose proof F_len as LEQ. pose proof F_wdw as WDW.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (W0 : W = 0).
      { pose proof IV as (_ & _ & _ & WE & _). apply WE. rewrite EWB. exact WBI. }
      pose proof ZS as (_ & _ & _ & OPQ & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      assert (WD8 : 0 <= is_wbits s' <= 23 /\ is_wsize s' = 0 /\ 0 <= is_whave s' <= 0 /\ 0 <= is_wnext s' <= 0).
      { destruct WDW as (D1 & _ & D3 & D4 & _ & D6). rewrite WBI in D6. destruct D6 as (D6 & _).
        rewrite EWBI, EWS, EWH, EWN. dlia. }
      assert (RGW : 0 <= is_wbits s' < 2^32 /\ 0 <= is_wsize s' < 2^32 /\ 0 <= is_whave s' < 2^32 /\ 0 <= is_wnext s' < 2^32
                    /\ HEAD <= is_mode s' <= SYNC /\ -2^31 <= is_havedict s' < 2^31).
      { unfold isk_ranges in RG. repeat match goal with H : _ /\ _ |- _ => destruct H end. repeat split; assumption. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ZI_STACK_P in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      unfold IS_SIZE, ISLayout.isl_SIZE, HookP.HOOK_HDR, ZRepP.HOOK_HDR in ENS, ES.
      pose proof (pow2_wbits (is_wbits s') ltac:(dlia)) as P2.
      set (n := 2 ^ is_wbits s') in *.
      hidec SIMG. hidec PVA. hidec PVS. hidec PVI. hidec DSA. hidec DPV. hidec IV. hidec APt. hidec P. hidec WDW. hidec RG. hidec RS5.
      assert (PVA2 : hide (pv + 112 <= lo \/ bv_unsigned sp <= pv)) by (unfold hide; dlia).
      assert (P' : hide (ZiSetdictU.isd_pass s' dc)) by (unfold hide in P |- *; exact (F_pass' P)).
      (* the model *)
      set (g0 := mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []).
      unfold zliftD. apply implM_getD'. cbv beta. fold g0.
      rewrite (ZiSetdictU.isd_run_grant req_fa G0 ist (mkZCall [] 0 z) dc g0 P WBI AEB).
      cbv beta iota. cbn [zg_log rev app replayD zg_tick g0].
      rewrite <- EWBI, (InflateIeqApi.shl32_wbits23 (is_wbits s')) by dlia. fold n.
      apply implM_prefix'.
      replace (Z_to_bv 64 (zlength dc)) with (Z_to_bv 64 (Z.of_nat (length (to_bytes dc)))) by (rewrite LEQ; reflexivity).
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATESETDICTIONARY. change AddrP.f_inflateSetDictionary with P_ISD.
      eapply (isd_to_uwP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) PVA2 ltac:(dlia) ltac:(dlia) SIMG PVS CK);
        [exact IPRE| exact BY| dlia| dlia| dlia| | |].
      { unfold hide in P. destruct P as (_ & WDI & _). rewrite EW, EM. exact WDI. }
      { intros MD. rewrite F_adler. unfold hide in P. destruct P as (_ & _ & CKI). rewrite EM in MD.
        rewrite (CKI MD). symmetry. exact (SEQ_DICT_CHECK _ _ SQ MD). }
      intros m1 junk y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 MU1 WM1 MI1 ST1 FRM1 CP1 BY1.
      destruct (ZiSetdictKitP.uw_cells_of m S pv W (iset_head s' h) SC ltac:(dlia) ltac:(dlia) (proj1 WRb)
                  ltac:(pose proof F_S as (_ & _ & _ & SIMGq & _); exact SIMGq)) as (upad & CUW0).
      assert (CUW1 : rw_cells psegs m1 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)).
      { rewrite <- W0. eapply rw_cells_transport;
          [exact CUW0| exact MU1| exact WM1|].
        unfold uw_cells. cbn [disjoint_from cells_size csize Nat.add]. dlia. }
      assert (OPQ1 : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [exact OPQ| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; dlia]. }
      eapply (isd_uw_hookP FR fc SP lo pv S ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) PVA2 ltac:(dlia) ltac:(dlia) SIMG PVS CK);
        [exact ST1| exact MI1| exact FRM1| exact CP1| exact OPQ1| exact CUW1| dlia| dlia| dlia| dlia|].
      intros m2 MU2 WM2 MI2 ST2 FRM2 UF2 CP2 OPQ2 CUW2.
      assert (MU12 : munch [(SP - 176, SP)] m m2).
      { eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]]. intros x Hx. cbn [outside] in *. dlia. }
      assert (WM12 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      (* the hook grants: one raw malloc *)
      apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := n) (size := 1);
          [exact (F_hookpre m2 MU12 WM12 MI2 ST2)| dlia| dlia| unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR; dlia| exact AEB]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A
                  & E4 & FRM3 & HP3 & SO3 & HDR3 & (body & BODY) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite unsigned_lit in RP3, ST3 by dlia.
      rewrite (ret_pc_even P_UW_RA_ZA) by (unfold P_UW_RA_ZA; first [reflexivity| dlia]).
      unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR in BODY. rewrite Z.mul_1_r in BODY.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa n 1) HP3 (or_introl eq_refl)) as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold req_fa in RA1, RA2, RA3, RA4, RA5. cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5.
      hidec RA5.
      assert (BL : length body = Z.to_nat n) by (destruct BODY as [[[BW _] _] _]; exact BW).
      (* the client cells across the hook *)
      assert (RPC : forall a, 0 <= a < 2^64 -> rclient_addr (LB ++ LBL) (SP + -48 + -48) a -> ~ ZdStmtDP.hook_XP a -> m3 (wa a) = m2 (wa a))
        by (intros a Ha HC HX; exact (proj1 (RP3 a Ha HC HX))).
      assert (SNX : forall a, S <= a < S + 7176 -> ~ ZdStmtDP.hook_XP a).
      { intros a Ha HX. unfold ZdStmtDP.hook_XP, HookP.hook_X, PAEF_BLOCK in HX. unfold hide in SIMG. dlia. }
      assert (SCL : forall A0 k, S <= A0 -> A0 + k <= S + 7176 -> 0 <= k -> rclient_range (LB ++ LBL) (SP + -48 + -48) A0 k).
      { intros A0 k H1 H2 H3. right; right. exists blkS. split; [apply in_or_app; right; exact INS| dlia]. }
      assert (PCL : forall A0 k, pv <= A0 -> A0 + k <= pv + 112 -> 0 <= k -> rclient_range (LB ++ LBL) (SP + -48 + -48) A0 k).
      { intros A0 k H1 H2 H3. destruct PVB as (b & INb & B1 & B2). unfold ZSTRM_SIZE' in B2.
        right; right. exists b. split; [exact INb| dlia]. }
      assert (STC : forall A0 k, SP + -48 + -48 <= A0 -> 0 <= k -> rclient_range (LB ++ LBL) (SP + -48 + -48) A0 k) by (intros; left; dlia).
      assert (HXST : forall a, SP + -48 + -48 <= a -> ~ ZdStmtDP.hook_XP a) by (intros a Ha HX; unfold ZdStmtDP.hook_XP, HookP.hook_X, PAEF_BLOCK in HX; dlia).
      (* the new block apart from the z_stream, the struct and the dictionary *)
      assert (FPV : A + (32 + n * 1) <= pv \/ pv + 112 <= A).
      { eapply (fresh_apart _ _ _ _ _ _ (SP + -48 + -48) pv 112 HP3); [apply PCL; dlia| dlia| dlia]. }
      assert (FS : A + (32 + n * 1) <= S \/ S + 7176 <= A).
      { eapply (fresh_apart _ _ _ _ _ _ (SP + -48 + -48) S 7176 HP3); [apply SCL; dlia| dlia| dlia]. }
      assert (FD : zlength dc = 0 \/ A + (32 + n * 1) <= dp \/ dp + zlength dc <= A).
      { destruct (Z.eq_dec (zlength dc) 0) as [Z0|ZP]; [left; exact Z0| right].
        destruct DBLK as (b & INb & B1 & B2).
        eapply (fresh_apart _ _ _ _ _ _ (SP + -48 + -48) dp (zlength dc) HP3); [| dlia| dlia].
        right; right. exists b. split; [exact INb| dlia]. }
      hidec FPV. hidec FS. hidec FD.
      pose proof CP2 as (C1 & C2 & C3 & C4).
      assert (CP3 : isd_cellsP pv S (is_reqwrap s') ipad m3 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s') (is_last s' mod 2^32) (is_wrap s')
                      (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s')).
      { split; [| split; [| split]].
        - eapply rpres_rw_cells; [exact RP3| exact C1| apply PCL; cbn; dlia| cbn; intros a Ha; apply PVX; dlia].
        - eapply rpres_rw_cells; [exact RP3| exact C2| apply PCL; cbn; dlia| cbn; intros a Ha; apply PVX; dlia].
        - eapply rpres_rw_cells; [exact RP3| exact C3| apply PCL; cbn; dlia| cbn; intros a Ha; apply PVX; dlia].
        - eapply rpres_rw_cells; [exact RP3| exact C4| apply SCL; unfold isd_cells; cbn; dlia| unfold isd_cells; cbn; intros a Ha; apply SNX; dlia]. }
      assert (CUW3 : rw_cells psegs m3 (S + 68) (uw_cells (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') upad 0)).
      { eapply rpres_rw_cells; [exact RP3| exact CUW2| apply SCL; unfold uw_cells; cbn; dlia| unfold uw_cells; cbn; intros a Ha; apply SNX; dlia]. }
      assert (FRM3' : isd_frameP SP m3 junk ra s0 s1 s2 s3).
      { unfold isd_frameP in *. eapply rpres_rw_cells; [exact RP3| exact FRM2| apply STC; dlia| cbn; intros a Ha; apply HXST; dlia]. }
      assert (UF3 : uw_frameP (SP + -48) m3 (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) s4).
      { unfold uw_frameP in *. eapply rpres_rw_cells; [exact RP3| exact UF2| apply STC; dlia| cbn; intros a Ha; apply HXST; dlia]. }
      assert (BY3 : bytes_at psegs m3 dp (to_bytes dc)).
      { destruct DBLK as (b & INb & B1 & B2).
        eapply rpres_bytes_at; [exact RP3| eapply bytes_at_transport; [exact BY| exact MU12| cbn; rewrite LEQ; dlia]| |].
        - right; right. exists b. split; [exact INb| rewrite LEQ; dlia].
        - intros a Ha HX. unfold ZdStmtDP.hook_XP, HookP.hook_X, PAEF_BLOCK in HX. rewrite LEQ in Ha.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP INb) as (_ & _ & _ & _ & B5). dlia. }
      (* the table gains the grant; then updatewindow stores the window and copies *)
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret. cbv beta.
      eapply (isd_hook_grant_runP FR' fc' SP lo pv S ltac:(hlia LOSP) ltac:(hlia2 SPAB AB) ltac:(hlia3 PV0 PV8 PVH) ltac:(hlia3 S0 S8 SH) PVA2 ltac:(hlia2 SAT ATL) ltac:(hlia2 ATL AL) SIMG PVS CK)
        with (dcb := to_bytes dc) (bs := body) (W := A + 32);
        [exact ST3| exact MI3| exact FRM3'| exact UF3| exact CP3| exact CUW3| exact BODY| exact BY3| hlia DP1| hlia WD8
        | left; hlia WD8| hlia WD8| hlia WD8| rewrite LEQ; hlia DL| rewrite LEQ; hlia2 DPA ATL| hlia RA1| nlia2 RA4 ATL n
        | rewrite LEQ; unfold hide in FD; nlia1 FD n| unfold hide in FS; nlia1 FS n| rewrite LEQ; unfold hide in DSA; hlia DSA
        | unfold hide in FPV; nlia1 FPV n|].
      intros m4 wh' wn' bs' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' UO MU4 WM4 MI4 ST4 CP4 CUW4 WC4.
      apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      (* the twin's run of the same call, with the granted block's bytes as the window's initial content *)
      exact (isd_grant_twin P WBI AEB EM EW EWB ESB EWBI EWS EWH EWN EHD S0 S8 SAT SIMG SH PV0 PV8 PVH PVA PVS PVT PVI PVX ipad IPRE DP1 DPA ZN DSA DPV LEQ WDW ZS GZ SC ARR WN RG BLK WRb APt IV W0 OPQ blkS LBS ES ENS INS WD8 RGW HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS RS1 RS2 RS3 RS4 RS5 P2 PVA2 P' m1 junk y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 MU1 WM1 MI1 ST1 FRM1 CP1 BY1 upad CUW0 CUW1 OPQ1 m2 MU2 WM2 MI2 ST2 FRM2 UF2 CP2 OPQ2 CUW2 MU12 WM12 q pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A FRM3 HP3 SO3 HDR3 body BODY AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 BL RPC SNX SCL PCL STC HXST FPV FS FD C1 C2 C3 C4 CP3 CUW3 FRM3' UF3 BY3 m4 wh' wn' bs' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' UO MU4 WM4 MI4 ST4 CP4 CUW4 WC4).
    Qed.
  End Case.

  (** ZiStmt2DU r8's inflateSetDictionary_stmtU with        's r9 ask (                    ): the z_stream lies IN A
      BLOCK of the lists, not only in a client range (a z_stream on the zalloc hook's two image cells breaks the post).
      Everything else is r8's text. *)
  Definition inflateSetDictionary_stmtP9 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv dp : Z) (errv : word) (dc : list Z) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      bytes_at psegs m dp (to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc < 2^31 ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= dp /\ dp + zlength dc <= blk_addr b + blk_size b) ->
      (forall a, dp <= a < dp + zlength dc -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a \/ ZdStmtDP.hook_XP a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength dc)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATESETDICTIONARY) fc None m (seg_rom psegs)).

  (** ZI_SD: by the model's path *)
  Theorem zi_setdictP9 : inflateSetDictionary_stmtP9.
  Proof.
    unfold inflateSetDictionary_stmtP9.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv dp
      errv dc z ist PRE SREP BY BR DL PVB DBLK DX.
    destruct SREP as (s' & (SQ & RQ) & S & W & h & SAt).
    pose proof (F_core ist s' SQ) as (EM & EW & EWB & _).
    assert (CHK : Inflate.inflateStateCheck ist = false).
    { pose proof SAt as (_ & _ & _ & _ & _ & RG & _). unfold Inflate.inflateStateCheck. destruct RG as (MR & _). rewrite <- EM.
      apply orb_false_iff. split; apply Z.ltb_ge; dlia. }
    destruct (Z.eq_dec (is_wrap ist) 0) as [W0|WNZ]; [| destruct (Z.eq_dec (is_mode ist) DICT) as [MD|MND]].
    3: { eapply isd_case_se; eassumption. }
    all: assert (WD : is_wrap ist = 0 \/ is_mode ist = DICT) by tauto.
    all: destruct (Z.eq_dec (is_mode ist) DICT) as [MD'|MND'];
           [destruct (Z.eq_dec (iadler32_upd iadler32_init dc) (is_check ist)) as [CKE|CKN]|].
    all: try (eapply isd_case_data; eassumption).
    all: assert (P : ZiSetdictU.isd_pass ist dc)
           by (split; [exact CHK| split; [exact WD| intros MDx; first [exact CKE| contradiction]]]).
    all: destruct (is_window_blk ist) as [wb|] eqn:WBI; [eapply isd_case_win; eassumption|].
    all: destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:AEB;
           [eapply isd_case_den; eassumption| eapply isd_case_grant; eassumption].
  Qed.
End ZiSd.

(** the hook steps from malloc's contract (pc-inflate's HookRawPProof); SEQ_DICT_CHECK is E1's SEQ_dict_check *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis CK : forall fx, @ck_libDP fx.

  Theorem zi_setdictP9_ok : inflateSetDictionary_stmtP9.
  Proof.
    exact (zi_setdictP9 CK HookRawPProof.zalloc_hook_denied_ok (HookRawPProof.zalloc_hook_granted_ok MALLOC) InflateIeq.SEQ_dict_check).
  Qed.

  (** ZI_SD_P in the top's form: ZiStmt2DP r5's inflateSetDictionary_stmtP at the concrete srep_inf (its text is
      inflateSetDictionary_stmtP9's) *)
  Theorem zi_setdictP_ok : ZiStmt2DP.inflateSetDictionary_stmtP ZiRepP.srep_inf.
  Proof. exact zi_setdictP9_ok. Qed.
End Discharge.


(*         (Part D, ZI_RESET2_P,           ): ZI_RESET2_P, inflateReset2 on the mmap-port's concrete srep_inf (ZiRepP)
   on the PLAIN build: the twin of                      (the same cases and the same proof over DPImg / AddrP / ZRepP /
   ZiRepP / IS6P / PSpPres / DP RMalloc_ifaceP, the P walks H_reset2P / H_ir2RunP, the P kit ZiReset2KitP / ZiReset2RepP,
   pc-inflate's plain zfree hook HookRawP.zfree_hook_raw,         ). The model side (ZiReset2U, ZiReset2Rep) and the image-free helpers
   (H_reset2U's ir2_wb / ir2_ok / ir2_frees / ZiReset2Mem.ir2_set_W, HookUProof's and A_close's list lemmas) are cited from DU.
   SET 16 (inflateReset2 is 1.3.1's).
   The statement proved is [inflateReset2_stmtP10]: ZiStmt2DP's inflateReset2_stmtP plus the two z_stream premises of
   the U twin (pv + ZSTRM_SIZE' <= ab, r9's; the z_stream's block in LB,        's ask), which the P statement lacks today.
   On E1 (WDW: wbits 0..23). No interim.
                    , ZLIB 1.4: the body below is DU/Zi/ZiReset2UProof's 1.4 text carried over by the name map the two
   1.3.1 twins show (                ), on the re-cut P walks (H_reset2P / H_ir2RunP, the U twins' names): the 1.4
   cells (the pair's four stores, then inflateReset's body), the twin's requested pair (ZiSeqR.SEQr), and the hooked
   inflateReset (zi_resetH: ZiStmt2DP.inflateReset_stmtP with CARq / CARw). *)
(*                      A_closeL (                        ,       ;                ): D17b.DU.Sp A_close stays unbuilt (a); its list lemmas lb_remove_inC / lb_remove_subC / lrem_lb_remove are in D17b.DU.Sp A_closeL with the same names (     kitmap). Import and qualified names A_close.x -> A_closeL.x only; nothing else *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq Prog.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiResetU.   (* zrk (image-free); its U lemmas unused *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import HookRawP ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require HookP.   (*      HookP -> Tr2 *)   (* pc-inflate's          *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require HookUProof.   (* image-free list lemmas, by full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require A_closeL.      (* image-free list lemmas, by full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_reset2U.   (* image-free: ir2_wb, ir2_ok, ir2_frees, ZiReset2Mem.ir2_set_W *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import H_reset2P H_ir2RunP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiReset2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiReset2Rep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiReset2Mem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.   (* zlib 1.4: ZiReset2Mem.ir2_set_W; the twin's requested pair *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateSync InflateInvW InflateCarReq.   (* the 1.4 hooked reset *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiReset2KitP ZiReset2RepP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
(*                          /      speed (proof only; FOR G10, author          ;                     ): the method of
            's fix of the DU twin ZiReset2UProof (block verbatim): [dlia] = lia first WITHOUT the context's disjunctions,
   iffs and (non-negation) implications, the case splits that made this file's lias slow; lia itself is the fallback, so
   every goal lia proved is still proved. [dlia1 H] / [dlia2 H1 H2] keep the named disjunctions (reverted around the clear) *)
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
Local Ltac dlia1 H := first [ solve [ revert H; clear_disj; intros H; lia ] | lia ].
Local Ltac dlia2 H1 H2 := first [ solve [ revert H1 H2; clear_disj; intros H1 H2; lia ] | lia ].
Local Ltac dlia3 H1 H2 H3 := first [ solve [ revert H1 H2 H3; clear_disj; intros H1 H2 H3; lia ] | lia ].

#[local] Definition hideP (P : Prop) : Prop := P.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the plain-image twins of ZiCopyWalkULem's implM / DS helpers (its text, over DPImg.psegs) *)
Section LP.
  Context {rc : runConstT}.
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c s Q ms') ms -> implM psegs c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.
  Lemma implM_getD' : forall {A} (f : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj A) d s Q ms,
    implM psegs (f d d) s Q ms -> implM psegs (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.
  Lemma implM_ret_then : forall {B} (X : unit -> MDZ B) d s Q ms,
    implM psegs (X tt d) s Q ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B X d s Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d) /\ s' = s /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
  Lemma implM_modify_ret' : forall {B} (f : DS -> DS) (b : B) d s (Q : B * DS -> PState -> machine_state -> Prop) ms,
    evt psegs (Q (b, f d) s) ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.
  Lemma sd_alloc_n_self0 : forall (d : DS), sd_alloc_n d (d_alloc_n d) = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d (d_alloc_n d))).
  Proof. intros []; reflexivity. Qed.
  Lemma d_alloc_n_sd : forall (d : DS) x, d_alloc_n (sd_alloc_n d x) = x.
  Proof. intros [] x; reflexivity. Qed.
  Lemma rw_cells_transport_n : forall W (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> disjoint_from W A n -> rw_cells psegs m' A cs.
  Proof. intros W m m' A cs n E H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite E. exact D. Qed.
  Lemma implMD_bind_cps : forall {A B} (mm : MDZ A) (k : A -> MDZ B) d s Q ms,
    implM psegs (mm d) s (fun pr s' ms' => implM psegs (k (fst pr) (snd pr)) s' Q ms') ms -> implM psegs (bindD mm k d) s Q ms.
  Proof. intros A B mm k d s Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.
  Lemma implM_modify_seq : forall {B} (f : DS -> DS) (X : unit -> MDZ B) d s Q ms,
    implM psegs (X tt (f d)) s Q ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B f X d s Q ms H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.
End LP.

Lemma seq_blks : forall a b, InflateIeq.SEQ a b -> is_self_blk b = is_self_blk a /\ is_window_blk b = is_window_blk a.
Proof. intros a b (E & _). unfold InflateIeq.icoreq in E. injection E. intros. split; assumption. Qed.

Lemma nodup_map_same : forall {A B} (f : A -> B) (l : list A) x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

Section ZiR2.
  Context {rc : runConstT}.
  (** dsl.c's zfree hook, raw (HookRawPProof discharges it from free's contract) *)
  Hypothesis ZFR : zfree_hook_raw.

  (** the common post is monotone in its last part (the call's own facts): the hooked inflateReset's statement says
      one thing more than inflateReset2's (CARq of the result) over the same machine post *)
  Lemma zi_hook_post_mono : forall (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P P' : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    (forall m' L' nb fr, P m' L' nb fr -> P' m' L' nb fr) ->
    zi_hook_post X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    zi_hook_post X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P' ms'.
  Proof.
    intros X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P P' ms' IMP H.
    unfold zi_hook_post in *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & errv'
                   & nb & NL & fr & LBL' & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', errv', nb, NL, fr, LBL'.
    repeat match type of H with ?A /\ ?B => let H1 := fresh "H1" in destruct H as [H1 H]; split; [exact H1|] end.
    apply IMP. exact H.
  Qed.

  (**                    zi_hook_pre with 128 bytes less stack. The reset needs its 48-byte frame and the hook's
      stack (HookP.HOOK_STACK_P) only; zlib 1.4's inflateSync CALLS inflateReset from under its own 64-byte frame, so
      the call's contract (inflateReset_stmtP_cur) cannot ask the caller's whole ZI_STACK_P again. The cases below
      are proved from this weaker PRE; the public statements keep zi_hook_pre ([zi_hook_pre_c_of]) *)
  Definition zi_hook_pre_c (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv ra sp tp : word) (fc : bv 32)
      (lo ab : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + (ZI_STACK_P - 128) <= bv_unsigned sp /\ bv_unsigned sp <= ab
    /\ ab <= 2^47 /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZI2_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
    /\ ids_ok (d_blocks d) (d_alloc_n d).

  Lemma zi_hook_pre_c_of : forall d st LB LBL m errv ra sp tp fc lo ab,
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab -> zi_hook_pre_c d st LB LBL m errv ra sp tp fc lo ab.
  Proof.
    intros d st LB LBL m errv ra sp tp fc lo ab
      (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG & IDS).
    unfold zi_hook_pre_c. unfold ZI_STACK_P in *.
    repeat (split; [first [assumption | dlia]|]). assumption.
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state)
              (s' : inflate_state) (S W h : Z).
    Hypothesis PRE : zi_hook_pre_c d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist s'.
    Hypothesis RQ : ZiSeqR.rqp s' = ZiSeqR.rqp ist.   (* the twin holds the model's requested pair (ZiSeqR.SEQr) *)
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z s' S W h.
    Hypothesis PAB : pv + ZSTRM_SIZE' <= ab.
    Hypothesis WBR : -2^31 <= wb < 2^31.
    Hypothesis PVB : exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b.

    Let L := bmap (d_blocks d) LBL.

    (**                    the z_stream's four cursors survive the reset (in the z_stream it stores total_in,
        total_out, msg, data_type and adler only). The public statements do not say it (the cursors lie inside the
        call's footprint and srep_inf hides them); zlib 1.4's inflateSync CALLS inflateReset and its post needs the
        cursors after it, so the two posts below carry this one conjunct more, and the hooked reset's strong form
        (zi_resetH_cur) hands it to DP/Zi/ZiSyncP *)
    (* the agreement form: the bytes of next_in / avail_in (0 .. 16), next_out / avail_out (24 .. 40) and of the
       state pointer (56 .. 64) are the entry's; the caller reads the cursors' cells off it ([cur_keep_cursors]) and
       that the state struct is where it was *)
    Definition cur_keep (m' : mem) : Prop :=
      forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x).

    Lemma cur_keep_agree : forall (m' : mem),
      (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x)) -> cur_keep m'.
    Proof. intros m' AG. exact AG. Qed.

    Lemma cur_keep_cursors : forall (m' : mem), cur_keep m' ->
      forall inp n no ao, ZiStmt2DP.zi_cursors m pv inp n no ao -> ZiStmt2DP.zi_cursors m' pv inp n no ao.
    Proof.
      intros m' AG inp n no ao (C0 & C8 & C24 & C32). unfold ZiStmt2DP.zi_cursors.
      split; [eapply ZRepLawsP.rw_cells_agree; [exact C0|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      split; [eapply ZRepLawsP.rw_cells_agree; [exact C8|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      split; [eapply ZRepLawsP.rw_cells_agree; [exact C24|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      eapply ZRepLawsP.rw_cells_agree; [exact C32|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia.
    Qed.

    (**                    the result's representation OPENED at the entry's struct address [S], with the twin's
        check the entry twin's (the reset writes neither the state pointer nor check). srep_inf hides both; zlib
        1.4's inflateSync, which calls the reset, goes on with the struct at S and needs the check's tie of the
        twins after its tail, so the two posts below state this form and the public statements drop to srep_inf
        ([srepS_srep]) *)
    Definition srepS (m' : mem) (L' : N -> option block) (z' : zstrm) (ist' : inflate_state) : Prop :=
      exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ srep_inf_at m' L' HA pv z' st3 S W3 h3 /\ is_check st3 = is_check s'.

    Lemma srepS_srep : forall m' L' z' ist', srepS m' L' z' ist' -> srep_inf m' L' HA pv z' ist'.
    Proof.
      intros m' L' z' ist' (st3 & W3 & h3 & SQR & SA & _). exists st3. split; [exact SQR|]. exists S, W3, h3. exact SA.
    Qed.

    (** the statement's implM goal *)
    Definition ir2_goal : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET2) fc None m (seg_rom psegs)).

    (* ------------------------------------------------------------------ *)
    (** the facts every case uses *)
    (* ------------------------------------------------------------------ *)
    Lemma F_core : is_mode s' = is_mode ist /\ is_wrap s' = is_wrap ist /\ is_window_blk s' = is_window_blk ist
                   /\ is_self_blk s' = is_self_blk ist /\ is_wbits s' = is_wbits ist.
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
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *. repeat split; dlia.
    Qed.

    (** the z_stream: in a block of LB, so under ATOP, off the image, apart from the struct *)
    Lemma F_pv : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64 /\ pv + 112 <= ATOP
                 /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) /\ (pv + 112 <= S \/ S + 7176 <= pv).
    Proof.
      pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & APt & _).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
      destruct PVB as (b & INb & B1 & B2). open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (in_or_app _ _ _ (or_introl INb))) as (R1 & R2 & R3 & R4 & R5).
      destruct APt as (AP1 & _). unfold IS_SIZE, ISLayout.isl_SIZE in AP1. unfold ZSTRM_SIZE' in B2.
      repeat split; dlia.
    Qed.

    Lemma F_W : W <> 0 ->
      0 < W /\ 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W + 2 ^ is_wbits s' <= ATOP
      /\ (pv + 112 <= W \/ W + 2 ^ is_wbits s' <= pv) /\ (S + 7176 <= W \/ W + 2 ^ is_wbits s' <= S)
      /\ (exists b blk, is_window_blk s' = Some b /\ L b = Some blk /\ W = blk_addr blk + ZRepP.HOOK_HDR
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
      pose proof F_core as (_ & _ & _ & _ & EWB).
      rewrite WLEN in *. unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *.
      split; [dlia|]. split; [rewrite EWB; exact WD1|]. split; [reflexivity|]. split; [dlia|]. split; [dlia|]. split; [dlia|].
      exists b, blk. split; [reflexivity|]. split; [exact LBb|]. split; dlia.
    Qed.

    Lemma F_chk : Inflate.inflateStateCheck ist = false.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & RG & _). pose proof F_core as (EM & _).
      unfold Inflate.inflateStateCheck. destruct RG as (MR & _). rewrite <- EM.
      apply orb_false_iff. split; apply Z.ltb_ge; dlia.
    Qed.

    (** the machine's entry facts (H_reset2P.ir2_pre) *)
    Lemma F_ipre : ir2_pre (bv_unsigned sp) lo pv S m AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (is_mode s').
    Proof.
      pose proof SAt as (ZS & _ & SC & _ & _ & RG & _ & WRb & _ & _).
      pose proof ZS as (C56 & C64 & C72 & _).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      destruct WRb as (WS & _).
      pose proof (IS6P.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6P.is6_mode _ _ _ _ SC) as CMODE.
      cbn [ISLayout.q_strm is_mode iset_head] in CSTRM, CMODE.
      unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      unfold isk_ranges, HEAD, SYNC in RG. destruct RG as (MR & _).
      open_pre.
      unfold ir2_pre. split; [exact ST|]. split; [exact MI|].
      split; [exact C56|]. split; [exact C64|]. split; [exact C72|].
      split; [apply strm_mode_splitP; split;
              [eapply cell_rw_C8P; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WS| dlia| dlia]
              | eapply cell_rw_C4P; [exact CMODE| exact WS| dlia| dlia]]|].
      vm_compute AddrP.f_fa_zalloc_hook. vm_compute AddrP.f_fa_zfree_hook. dlia.
    Qed.

    (** the post when the state is untouched (windowBits refused): only the frame below sp moved *)
    Lemma post_bad : forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      stk psegs m' lo (bv_unsigned sp) ->
      zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_STREAM_ERROR (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk ist with Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks ist) /\ srep_inf m' L' HA pv z ist)
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_STREAM_ERROR) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST'.
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      assert (AGx : forall x, 0 <= x < 2^64 -> (x < bv_unsigned sp - 48 \/ bv_unsigned sp <= x) -> m' (wa x) = m (wa x)).
      { intros x Hx Ho. apply MU. rewrite wa_unsigned by dlia. cbn [outside]. split; [dlia| exact I]. }
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; dlia|].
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
      split; [reflexivity|]. split; [destruct (is_window_blk ist); reflexivity|]. split; [apply Permutation_refl|].
      exists s'. split; [exact (conj SQ RQ)|]. exists S, W, h.
      cbn [d_blocks sd_alloc_n app].
      eapply srep_inf_at_agreeP; [exact SAt| | |].
      - intros x Hx. apply AGx; dlia.
      - intros x Hx. apply AGx; unfold IS_SIZE, ISLayout.isl_SIZE in Hx; dlia.
      - intros WNZ x Hx. destruct (F_W WNZ) as (W0 & _ & WLEN & WAT & _). rewrite WLEN in Hx. apply AGx; dlia.
    Qed.

    Lemma ir2_case_bad : ~ ir2_ok wb -> ir2_goal.
    Proof.
      intros NOK. unfold ir2_goal.
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_bad req_fa G0 ist z wb _ F_chk NOK).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET2. change AddrP.f_inflateReset2 with P_IR2.
      eapply (ir2_run_bad FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])); [exact IPRE| exact WBR| exact NOK|].
      intros m' z11 z12 z13 z14 MU WM MI' ST'.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      apply post_bad; [exact MU| exact WM| exact MI'| exact ST'].
    Qed.

    (* ------------------------------------------------------------------ *)
    (** the cells the machine's tail and window test read, out of the exact part *)
    (* ------------------------------------------------------------------ *)
    (* zlib 1.4 (H_ir2RunP.ir_old): mode + last (8), havedict + flags (24), dmax (32), total (48), head (56),
       wsize + whave (72), wnext (80), hold (96), bits (104), lencode (120), distcode (128), next (160), sane + back
       (7160); the z_stream's total_in, total_out, msg, data_type (88), adler. Beside it the cells of the pair the
       call stores: wrap (16), reqwrap (20), reqbits (64), wbits (68) *)
    Lemma F_cells : ir_old pv S m (Z_to_bv 64 (zs_adler z))
      /\ (exists v, rw_cells psegs m (S + 16) [C4 v]) /\ (exists v, rw_cells psegs m (S + 20) [C4 v])
      /\ (exists v, rw_cells psegs m (S + 64) [C4 v])
      /\ rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 (is_wbits s'))] /\ rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)]
      /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)].
    Proof.
      pose proof SAt as (ZS & _ & SC & _ & _ & _ & _ & WRb & _ & _).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      destruct WRb as (WS & _). unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      pose proof ZS as (_ & _ & _ & COP & ZTI & ZTO & ZDT & ZAD & (ma & EMA & ZMS) & _).
      assert (C4of : forall A v, MemRel.cell psegs m A 4 v -> S <= A -> A + 4 <= S + 7176 -> exists x, rw_cells psegs m A [C4 x])
        by (intros A v C A1 A2; eexists; eapply cell_rw_C4P; [exact C| exact WS| dlia| dlia]).
      assert (C8of : forall A v, MemRel.cell psegs m A 8 v -> S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegs m A [C8 x])
        by (intros A v C A1 A2; eexists; eapply cell_rw_C8P; [exact C| exact WS| dlia| dlia]).
      assert (C44of : forall A A' v1 v2, MemRel.cell psegs m A 4 v1 -> MemRel.cell psegs m A' 4 v2 -> A' = A + 4 ->
                        S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegs m A [C8 x]).
      { intros A A' v1 v2 C1 C2 EA A1 A2. subst A'. eexists. apply rw_cells_join44P.
        apply (proj2 (rw_cells_cons2P _ _ _ _ _)). split; [eapply cell_rw_C4P; [exact C1| exact WS| dlia| dlia]|].
        cbn [csize]. replace (A + Z.of_nat 4) with (A + 4) by dlia. eapply cell_rw_C4P; [exact C2| exact WS| dlia| dlia]. }
      pose proof (IS6P.is6_wbits _ _ _ _ SC) as CWB. pose proof (IS6P.is6_window _ _ _ _ SC) as CWN.
      cbn [is_wbits iset_head ISLayout.q_window] in CWB, CWN.
      split.
      { unfold ir_old.
        split; [eapply C44of; [exact (IS6P.is6_mode _ _ _ _ SC)| exact (IS6P.is6_last _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6P.is6_havedict _ _ _ _ SC)| exact (IS6P.is6_flags _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C4of; [exact (is6_dmaxP _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_total _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_head _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6P.is6_wsize _ _ _ _ SC)| exact (IS6P.is6_whave _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C4of; [exact (IS6P.is6_wnext _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_hold _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C4of; [exact (IS6P.is6_bits _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_lencode _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_distcode _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_next _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6P.is6_sane _ _ _ _ SC)| exact (IS6P.is6_back _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eexists; exact ZTI|]. split; [eexists; exact ZTO|]. split; [eexists; exact ZMS|].
        split; [eexists; exact ZDT| exact ZAD]. }
      split; [eapply C4of; [exact (IS6P.is6_wrap _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply C4of; [exact (is6_reqwrap_cellP _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply C4of; [exact (is6_reqbits_cellP _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply cell_rw_C4P; [exact CWB| exact WS| dlia| dlia]|].
      split; [eapply cell_rw_C8P; [exact CWN| exact WS| dlia| dlia]|].
      exact COP.
    Qed.

    Local Ltac hidec H := let T := type of H in change (hideP T) in H.

    (** the z_stream after inflateReset's stores *)
    (* zlib 1.4: the reset stores data_type := 0 (Inflate.inflateResetKeep) *)
    Lemma F_zrk : forall wr w, let z' := zrk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiReset2Rep.ir2_set ist wr w) z in
      zs_total_in z' = 0 /\ zs_total_out z' = 0 /\ zs_msg z' = MSG_NULL /\ zs_data_type z' = 0
      /\ zs_adler z' = (if wr =? 0 then zs_adler z else Z.land wr 1).
    Proof.
      intros wr w z'. subst z'. unfold zrk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiReset2Rep.ir2_set. cbn [is_wrap iset_wbits iset_wrap iset_reqwrap iset_reqbits].
      destruct (wr =? 0); cbn [negb]; repeat split; reflexivity.
    Qed.

    (** the cells inflateReset2 leaves (H_ir2RunP.ir_new), as the struct's scalars of the result: the 8-byte stores
        mode + last (8), havedict + flags (24), wsize + whave (72), sane + back (7160) split into their fields *)
    Ltac ir2_kcells NEW :=
      let N8 := fresh "N8" in let N12 := fresh "N12" in let N16 := fresh "N16" in
      let N24 := fresh "N24" in let N28 := fresh "N28" in let N32 := fresh "N32" in let N48 := fresh "N48" in
      let N56 := fresh "N56" in let N72 := fresh "N72" in let N76 := fresh "N76" in let N80 := fresh "N80" in
      let N96 := fresh "N96" in let N104 := fresh "N104" in let N120 := fresh "N120" in let N128 := fresh "N128" in
      let N160 := fresh "N160" in let N7160 := fresh "N7160" in let N7164 := fresh "N7164" in
      let Q16 := fresh "Q16" in let Q40 := fresh "Q40" in let Q48 := fresh "Q48" in let Q88 := fresh "Q88" in
      let Q96 := fresh "Q96" in
      destruct NEW as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                       & Q16 & Q40 & Q48 & Q88 & Q96);
      apply rw_cells_split8P in N8, N24, N72, N7160;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N8; destruct N8 as (N8 & N12); cbn [csize] in N12;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N24; destruct N24 as (N24 & N28); cbn [csize] in N28;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N72; destruct N72 as (N72 & N76); cbn [csize] in N76;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N7160; destruct N7160 as (N7160 & N7164); cbn [csize] in N7164;
      replace (S + 8 + Z.of_nat 4) with (S + 12) in N12 by dlia; replace (S + 24 + Z.of_nat 4) with (S + 28) in N28 by dlia;
      replace (S + 72 + Z.of_nat 4) with (S + 76) in N76 by dlia; replace (S + 7160 + Z.of_nat 4) with (S + 7164) in N7164 by dlia.

    (** the post when the window was kept (or there was none): Z_OK, the struct and the z_stream reset *)
    Lemma post_keep : forall (wr w : Z) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      0 <= wr <= 7 -> 0 <= w <= 15 -> (W <> 0 -> is_wbits s' = w) -> InflateIeq.WDW (ir2_post ist wr w) ->
      munch ((bv_unsigned sp - 48, bv_unsigned sp) :: ZiReset2Mem.ir2_set_W pv S) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      stk psegs m' lo (bv_unsigned sp) ->
      rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
      rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new pv S m' wr (Z_to_bv 64 (zs_adler z)) ->
      zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk (ir2_post ist wr w) with Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks (ir2_post ist wr w))
           /\ srepS m' L' (zrk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiReset2Rep.ir2_set ist wr w) z) (ir2_post ist wr w)
           /\ cur_keep m')
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros wr w m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' WRR WR KW WD' MU WM MI' ST' P20 P64 P68 NEW.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof (F_zrk wr w) as (ZTI' & ZTO' & ZMS' & ZDT' & ZAD'). cbv zeta in ZTI', ZTO', ZMS', ZDT', ZAD'.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAD0 & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct PVB as (bp & INP & BP1 & BP2).
      open_pre.
      pose proof (@ATOP_lo rc) as ATL'. unfold ZI_STACK_P in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2 & RP3 & RP4 & RP5).
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, ZSTRM_SIZE' in *.
      set (SP := bv_unsigned sp) in *.
      assert (AG : forall x, 0 <= x < 2^64 -> outside ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S) x -> m' (wa x) = m (wa x))
        by (intros x Hx Ho; apply MU; rewrite wa_unsigned by dlia; exact Ho).
      unfold ZiReset2Mem.ir2_set_W, ir_body_W in MU.
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      assert (XS : forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
      { intros a Ha. exists (is_self_blk ist), blkS. split; [left; reflexivity|]. split; [rewrite <- ESB; exact LBS| dlia]. }
      assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a).
      { intros a Ha. unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. dlia. }
      hidec RS5. hidec RP5. hidec APt. hidec IV.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; dlia|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app]. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. unfold ZiReset2Mem.ir2_set_W, ir_body_W.
        (*               , as           r4: the three alternatives first with the pruned lia only (a failing alternative
           cost a full lia), the original alternatives as the fallback *)
        repeat (apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|]).
        apply Forall_nil. }
      split; [reflexivity|].
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n]. unfold ZiReset2Mem.ir2_set_W, ir_body_W.
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
      split; [exact MI'|]. split; [exact ST'|].
      split; [unfold RERRNO, ZiReset2Mem.ir2_set_W, ir_body_W; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL, ZiReset2Mem.ir2_set_W, ir_body_W;
                repeat (apply Forall_cons; [cbn [fst snd]; first [solve [clear - SIMG PIMG SAT PVT ATL ATL' LOSP SPAB; lia] | dlia]|]);
                apply Forall_nil]|].   (*               , as           r4: exact keep list *)
      split.
      { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) SP lo); [exact HP| exact MU| exact WM| | exact ATL| dlia].
        unfold ZiReset2Mem.ir2_set_W, ir_body_W.
        apply Forall_cons; [right; cbn [fst snd]; split; dlia|].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; solve [clear - Ha; lia]| left; apply XP; solve [clear - Ha; lia]| right; apply XS; dlia| left; apply XP; dlia]|]).
        apply Forall_nil. }
      split; [reflexivity|].
      split; [ir2p; destruct (is_window_blk ist); reflexivity|].
      split; [cbn [app]; unfold inf_blks; ir2p; apply Permutation_refl|].
      (* the cursors: the write set misses [pv, pv + 16) and [pv + 24, pv + 40) *)
      split; [| apply cur_keep_agree; intros x Hx;
                apply AG; [first [solve [clear - Hx PV0 PVH; lia] | dlia1 Hx]
                          | unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                            first [solve [clear - Hx PVS PVT ATL LOSP; lia] | dlia2 Hx PVS]]].   (*               , as           r4 *)
      exists (ir2_post s' wr w), W, 0. split; [split; [apply ir2_seq; [exact SQ| exact WD']| reflexivity]|].
      split; [| reflexivity]. cbn [d_blocks sd_alloc_n app].
      ir2_kcells NEW.
      eapply (srep_inf_at_updWP m m' (bmap (d_blocks d) LBL) HA pv z _ s' (ir2_post s' wr w) S W h 0
                ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S));
        [exact SAt| exact AG| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | apply ir2_rangesP; [exact RG| dlia| dlia]| apply ir2_invP; [unfold hideP in IV; exact IV| dlia| exact KW]].
      - intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W. cbn [outside]. dlia2 Hx PVS.   (*               , as           r4 *)
      - intros WNZ x Hx. destruct (F_W WNZ) as (W0 & _ & WLEN & WAT & WPV & WSA & _). rewrite WLEN in Hx.
        unfold ZiReset2Mem.ir2_set_W, ir_body_W. cbn [outside]. first [solve [clear - Hx WPV WSA WAT ATL LOSP; lia] | dlia3 Hx WPV WSA].
      - eapply (zsrep_updP m m' pv S z _ ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S));
          [exact ZS| exact AG| intros x Hx; unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                                 first [solve [clear - Hx PVS PVT ATL LOSP; lia] | dlia2 Hx PVS]
          | rewrite ZTI'; exact Q16| rewrite ZTO'; exact Q40| exists 0; split; [rewrite ZMS'; reflexivity| exact Q48]
          | rewrite ZDT'; exact Q88
          | rewrite ZAD'; destruct (wr =? 0); exact Q96| first [solve [clear - ZTI'; lia] | dlia]| first [solve [clear - ZTO'; lia] | dlia]
          | rewrite ZAD'; destruct (wr =? 0); [exact RAD0| change (Z.land wr 1) with (Z.land wr (Z.ones 1));
              rewrite (Z.land_ones wr 1) by (first [solve [clear - WRR; lia] | dlia]); pose proof (Z.mod_pos_bound wr (2^1) ltac:(first [solve [clear - WRR; lia] | dlia])) as ZMB_;
              change (2^1) with 2 in ZMB_ |- *; first [solve [clear - ZMB_; lia] | dlia]]
          | rewrite ZDT'; dlia].
      - ir2p. unfold ZRepP.gzh_addr. reflexivity.
      - pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N8) as K8. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N12) as K12.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N16) as K16. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ P20) as K20.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N24) as K24. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N28) as K28.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N32) as K32.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N48) as K48. pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N56) as K56.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ P64) as K64. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ P68) as K68.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N72) as K72. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N76) as K76.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N80) as K80.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N96) as K96. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N104) as K104.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N120) as K120. pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N128) as K128.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N160) as K160.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N7160) as K7160. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N7164) as K7164.
        rewrite !unsigned_lit in K8, K12, K16, K20, K24, K28, K32, K48, K56, K64, K68, K72, K76, K80, K96, K104, K120, K128, K160,
          K7160, K7164 by (first [solve [clear - S0 SH; lia]| dlia| (vm_compute; split; first [discriminate| reflexivity])]).
        eapply (is6_set_ir2P m m' S pv W s' h wr w (SP - 48) SP);
          [exact SC| first [solve [clear - S0; lia] | dlia]| unfold IS_SIZE, ISLayout.isl_SIZE; first [solve [clear - SH; lia] | dlia]| first [solve [clear - SAT ATL LOSP; lia] | dlia]| exact PVS| exact AG
          | exact K8| exact K12| exact K16| exact K20
          | eapply cell_eqm32P; [exact K24| reflexivity]| eapply cell_eqm32P; [exact K28| reflexivity]| exact K32
          | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80| exact K96| exact K104
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K120
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K128
          | replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K160
          | eapply cell_eqm32P; [exact K7160| reflexivity]| eapply cell_eqm32P; [exact K7164| reflexivity]].
    Qed.

    (** windowBits accepted, no window or the window kept: Z_OK *)
    Lemma ir2_case_keep : forall wr w, ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
      match is_window_blk ist with Some _ => ZiReset2U.ir2_mfree ist w = false | None => True end -> ir2_goal.
    Proof.
      intros wr w OK WOK NF. unfold ir2_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & O16 & O20 & O64 & C56 & C72 & _).
      pose proof (ir2_wb_wrap wb wr w WBR OK WOK) as WRR.
      assert (KWm : forall b, is_window_blk ist = Some b -> is_wbits ist = w).
      { intros b EB. rewrite EB in NF. exact (ZiReset2U.ir2_mfree_keep ist w NF). }
      assert (KW : W <> 0 -> is_wbits s' = w).
      { intros WNZ. destruct (F_W WNZ) as (_ & _ & _ & _ & _ & _ & (b & blk & EB & _)). rewrite EWBI. apply (KWm b).
        rewrite <- EWB. exact EB. }
      assert (NFm : ~ ir2_frees W w (is_wbits s')).
      { intros (WNZ & NE). exact (NE (KW WNZ)). }
      assert (WD' : InflateIeq.WDW (ir2_post ist wr w)).
      { apply ir2_wdw; [exact WDI| dlia|].
        destruct (is_window_blk ist) as [b|] eqn:EB; [exact (KWm b eq_refl)| exact I]. }
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      pose proof IV as (_ & _ & _ & _ & WP & _).
      assert (WRG : 0 <= W < 2^64).
      { destruct (Z.eq_dec W 0) as [W0|WNZ]; [dlia|]. destruct (F_W WNZ) as (W0 & _ & _ & WAT & _).
        pose proof (@ATOP_lo rc) as AL. open_pre. pose proof (proj1 (WP WNZ)). dlia. }
      assert (WBR' : 0 <= is_wbits s' < 2^31).
      { rewrite EWBI. destruct WDI as (WD1 & _). dlia. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      (* the model *)
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_keep req_fa G0 ist z wb wr w _ F_chk OK WOK NF).
      rewrite (ir2_reset_model ist z wr w F_chk).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      (* the machine *)
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET2. change AddrP.f_inflateReset2 with P_IR2.
      eapply (ir2_run_keep FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia]));
        [exact IPRE| exact WBR| exact OK| exact WOK| exact C56| exact C72| exact WRG| exact WBR'| exact NFm
        | exact O16| exact O20| exact O64| exact OLD|].
      intros m' z11 z12 z13 z14 z15 MU WM MI' ST' P20 P64 P68 NEW.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      eapply zi_hook_post_mono;
        [| apply (post_keep wr w); [exact WRR| dlia| exact KW| exact WD'| exact MU| exact WM| exact MI'| exact ST'
                                   | exact P20| exact P64| exact P68| exact NEW]].
      intros m1 L1 nb1 fr1 (A1 & A2 & A3 & A4 & _).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact (srepS_srep _ _ _ _ A4)].
    Qed.

    (** the post when the window was freed: Z_OK, the window's id and block gone, the struct and the z_stream reset.
        [fs] is the caller's frame at the zfree hook call: 48 for inflateReset2, 32 for the 1.4 inflateReset (the
        hook's rpres holds from sp - fs up) *)
    Lemma post_free : forall (fs wr w : Z) (bw : N) (pW : bptr) (AW nW : Z) (m1 m2 m' : mem) (pst2 : PState)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      0 <= fs <= 48 ->
      0 <= wr <= 7 -> 0 <= w <= 15 -> InflateIeq.WDW (ir2_post (ir2_free_st ist) wr w) ->
      is_window_blk ist = Some bw -> bmap (d_blocks d) LBL bw = Some (pW, AW, nW) -> W = AW + 32 ->
      munch [(bv_unsigned sp - fs, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
      RHEAP pst2 (LB ++ lb_remove pW LBL) m2 -> ps_so pst2 = ps_so st -> rw_cells psegs m2 RERRNO [C4 errv] -> rauxv_ok m2 ab ->
      rpres (LB ++ lb_remove pW LBL) (bv_unsigned sp - fs) (fun _ => False) m1 m2 ->
      munch ((S + 88, S + 96) :: (bv_unsigned sp - fs, bv_unsigned sp) :: ZiReset2Mem.ir2_set_W pv S) m2 m' -> wmono psegs m2 m' ->
      mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
      rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
      rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
      rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new pv S m' wr (Z_to_bv 64 (zs_adler z)) ->
      zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK
        (sd_alloc_n (sd_blocks d (blk_remove bw (d_blocks d))) (d_alloc_n d)) pst2
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk (ir2_post (ir2_free_st ist) wr w) with
                   Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks (ir2_post (ir2_free_st ist) wr w))
           /\ srepS m' L' (zrk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiReset2Rep.ir2_set (ir2_free_st ist) wr w) z) (ir2_post (ir2_free_st ist) wr w)
           /\ cur_keep m')
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros fs wr w bw pW AW nW m1 m2 m' pst2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
        FSR WRR WR WD' WB LBW EWa MU1 WM1 HP2 SO2 ERR2 AUX2 RP2 MU3 WM3 MI3 ST3 C72' P20 P64 P68 NEW.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof (F_zrk wr w) as (ZTI' & ZTO' & ZMS' & ZDT' & ZAD'). cbv zeta in ZTI', ZTO', ZMS', ZDT', ZAD'.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAD0 & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS. pose proof (bmap_In _ _ _ _ LBW) as INW.
      destruct PVB as (bp & INP & BP1 & BP2).
      open_pre.
      pose proof (@ATOP_lo rc) as ATL'. unfold ZI_STACK_P in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2' & RP3 & RP4 & RP5).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
      pose proof (HookUProof.nodup_app_split _ _ NDH) as [NDL DJL].
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      pose proof (F_W WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & _).
      assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
      assert (NSW : blk_id blkS <> pW).
      { intros E. assert (EB : blkS = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INS| exact INW| exact E]).
        subst blkS. cbn [blk_addr fst snd] in ES. unfold ZRepP.HOOK_HDR in ES. first [solve [clear - EWa ES WSA P2; lia] | dlia]. }
      assert (NSB : is_self_blk ist <> bw).
      { intros E. rewrite ESB, E in LBS. rewrite LBW in LBS. injection LBS as <-. apply NSW. reflexivity. }
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, ZSTRM_SIZE' in *.
      set (SP := bv_unsigned sp) in *.
      hidec RS5. hidec RP5. hidec APt. hidec IV. hidec WPV. hidec WSA.   (* off lia's case splits (cost) *)
      (* where m2 agrees with m: the z_stream and the struct (client blocks the free kept; off the frame) *)
      assert (AGm2 : forall x, (pv <= x < pv + 112 \/ S <= x < S + 7176) -> m2 (wa x) = m (wa x)).
      { intros x Hx.
        assert (E1 : m1 (wa x) = m (wa x)) by (apply MU1; rewrite wa_unsigned by (first [solve [clear - Hx PV0 PVH S0 SH; lia] | dlia]); cbn [outside];
                 split; [first [solve [clear - Hx PVT SAT ATL LOSP FSR; lia] | dlia]| exact I]).
        rewrite <- E1. destruct (RP2 x ltac:(first [solve [clear - Hx PV0 PVH S0 SH; lia] | dlia])) as [E2 _]; [| intros []|exact E2].
        right; right. destruct Hx as [Hx|Hx].
        - exists bp. split; [apply in_or_app; left; exact INP| dlia].
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia]. }
      assert (WR2 : wr_at psegs m2 S 7176).
      { eapply ZRepLawsP.wr_at_agree; [exact (proj1 WRb)| intros x Hx; apply AGm2; dlia]. }
      assert (WZ2 : wr_at psegs m2 pv 112).   (* isk_wr r7: the z_stream *)
      { eapply ZRepLawsP.wr_at_agree; [exact (proj2 (proj2 WRb))| intros x Hx; apply AGm2; dlia]. }
      assert (AG3 : forall x, 0 <= x < 2^64 -> outside ((S + 88, S + 96) :: (SP - fs, SP) :: ZiReset2Mem.ir2_set_W pv S) x -> m' (wa x) = m2 (wa x))
        by (intros x Hx Ho; apply MU3; rewrite wa_unsigned by dlia; exact Ho).
      assert (XS : forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
      { intros a Ha. exists (is_self_blk ist), blkS. split; [left; reflexivity|]. split; [rewrite <- ESB; exact LBS| dlia]. }
      assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a).
      { intros a Ha. unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. dlia. }
      assert (LRW : lrem bw (d_blocks d) LBL = lb_remove pW LBL)
        by (exact (A_closeL.lrem_lb_remove bw (d_blocks d) LBL (pW, AW, nW) LBR LBW NDL)).
      destruct IDS as (_ & NDB).
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR, ERR2.
      unfold ZiReset2Mem.ir2_set_W, ir_body_W in MU3.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), [bw], (lb_remove pW LBL).
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; dlia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd; reflexivity|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; rewrite <- LRW; apply lbl_rel_rem; exact LBR|].
      split; [exists (pW, AW, nW); split; [exact LBW| reflexivity]|].
      split.
      { cbn [app]. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|].
        repeat (apply Forall_cons;   (*               , as           r4: pruned-only alternatives first, the originals as fallback *)
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|]).
        apply Forall_nil. }
      split; [exact SO2|].
      (* cells across the three steps: the frame stores, the free (client ranges of the remaining heap), the tail *)
      (*               , as           r4: TRS takes the size n with its equation, so the 4096-byte EXT row passes
         n := 4096 (vm_compute) instead of cbn / zify over Z.of_nat of the unary 4096 *)
      assert (TRS : forall A cs n, Z.of_nat (cells_size cs) = n -> rw_cells psegs m A cs ->
                rclient_range (LB ++ lb_remove pW LBL) (SP - fs) A n ->
                disjoint_from [(SP - fs, SP)] A n ->
                disjoint_from ((S + 88, S + 96) :: (SP - fs, SP) :: (S + 16, S + 24) :: (S + 64, S + 72)
                   :: [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108);
                       (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168);
                       (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)])
                  A n ->
                rw_cells psegs m' A cs).
      { intros A cs n En C RR D1 D3. subst n. eapply rw_cells_transport; [| exact MU3| exact WM3| exact D3].
        eapply rpres_rw_cells; [exact RP2| | exact RR| intros a Ha []].
        eapply rw_cells_transport; [exact C| exact MU1| exact WM1| exact D1]. }
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
        split; [apply (TRS _ _ _ eq_refl); [exact AR| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                           | cbn [disjoint_from cells_size csize Nat.add]; dlia| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [apply (TRS _ _ _ eq_refl); [exact NC| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                           | cbn [disjoint_from cells_size csize Nat.add]; dlia| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [apply (TRS _ _ _ eq_refl); [exact EL| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                           | cbn [disjoint_from cells_size csize Nat.add]; dlia| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        apply (TRS _ _ 4096); [first [vm_compute; reflexivity | reflexivity]| exact EXT
                   | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                   | cbn [disjoint_from]; dlia| cbn [disjoint_from]; dlia]. }
      split; [exact MI3|]. split; [exact ST3|].
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR2| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3| unfold RAUXV_CELL;
                repeat (apply Forall_cons; [cbn [fst snd]; first [solve [clear - SIMG PIMG SAT PVT ATL ATL' LOSP SPAB FSR; lia] | dlia]|]);
                apply Forall_nil]|].   (*               , as           r4: exact keep list *)
      split.
      { eapply rpres_trans.
        { eapply rpres_weaken; [eapply (PSpPres.rpres_of_munch st (LB ++ LBL) SP lo);
                                 [exact HP| exact MU1| exact WM1| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]
                               | dlia| | intros a Xa; exact Xa].
          intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right].
          eapply A_closeL.lb_remove_subC. exact Hb. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP2| dlia| intros b Hb; exact Hb| intros a []]. }
        (* zlib 1.4: the tail writes the frame again (inflateReset's own prologue, below sp) *)
        eapply (PSpPres.rpres_of_munch pst2 (LB ++ lb_remove pW LBL) SP lo); [exact HP2| exact MU3| exact WM3| | exact ATL| dlia].
        apply Forall_cons; [left; cbn [fst snd]; intros a Ha; right; apply XS; dlia|].
        apply Forall_cons; [right; cbn [fst snd]; split; dlia|].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; solve [clear - Ha; lia]| left; apply XP; solve [clear - Ha; lia]| right; apply XS; dlia| left; apply XP; dlia]|]).
        apply Forall_nil. }
      split; [reflexivity|].
      split; [rewrite WB; ir2p; reflexivity|].
      split; [unfold inf_blks; rewrite WB; ir2p; cbn [oblk app]; apply perm_swap|].
      (* the cursors: the free keeps the z_stream (AGm2), the tail's write set misses them (AG3) *)
      split; [| apply cur_keep_agree; intros x Hx; transitivity (m2 (wa x));
                [apply AG3; [first [solve [clear - Hx PV0 PVH; lia] | dlia1 Hx]
                            | unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                              first [solve [clear - Hx PVS PVT ATL LOSP FSR; lia] | dlia2 Hx PVS]]
                | apply AGm2; left; first [solve [clear - Hx; lia] | dlia1 Hx]]].   (*               , as           r4: exact keep lists *)
      exists (ir2_post (ir2_free_st s') wr w), 0, 0. split; [split; [apply ir2_seq_f; [exact SQ| exact WD']| reflexivity]|].
      split; [| reflexivity]. cbn [d_blocks sd_alloc_n sd_blocks app].
      ir2_kcells NEW.
      assert (ZS2 : ZRepP.zsrep m2 pv S z) by (exact (ZRepLawsP.zsrep_agree m m2 pv S z ZS (fun x Hx => AGm2 x (or_introl Hx)))).
      assert (SC2 : IS6P.is6_scalars m2 S (ISLayout.ISP pv W) (iset_head s' h)).
      { unfold IS6P.is6_scalars in *.
        eapply ZRepLawsP.fields_agree_in; [exact SC| exact IS6P.is6_layout_within| | |];
          [intros x Hx; apply AGm2; right; unfold IS6P.is6_SIZE in Hx; cbn in Hx; dlia| dlia| unfold IS6P.is6_SIZE; cbn; dlia]. }
      unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
      - change (zrk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiReset2Rep.ir2_set (ir2_free_st ist) wr w) z) with (zrk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiReset2Rep.ir2_set ist wr w) z).
        eapply (zsrep_updP m2 m' pv S z _ ((S + 88, S + 96) :: (SP - fs, SP) :: ZiReset2Mem.ir2_set_W pv S));
          [exact ZS2| exact AG3| intros x Hx; unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                                  first [solve [clear - Hx PVS PVT ATL LOSP FSR; lia] | dlia2 Hx PVS]   (*               , as           r4 *)
          | rewrite ZTI'; exact Q16| rewrite ZTO'; exact Q40| exists 0; split; [rewrite ZMS'; reflexivity| exact Q48]
          | rewrite ZDT'; exact Q88
          | rewrite ZAD'; destruct (wr =? 0); exact Q96| first [solve [clear - ZTI'; lia] | dlia]| first [solve [clear - ZTO'; lia] | dlia]
          | rewrite ZAD'; destruct (wr =? 0); [exact RAD0| change (Z.land wr 1) with (Z.land wr (Z.ones 1));
              rewrite (Z.land_ones wr 1) by (first [solve [clear - WRR; lia] | dlia]); pose proof (Z.mod_pos_bound wr (2^1) ltac:(first [solve [clear - WRR; lia] | dlia])) as ZMB_;
              change (2^1) with 2 in ZMB_ |- *; first [solve [clear - ZMB_; lia] | dlia]]
          | rewrite ZDT'; dlia].
      - ir2p. unfold ZRepP.gzh_addr. reflexivity.
      - pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N8) as K8. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N12) as K12.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N16) as K16. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ P20) as K20.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N24) as K24. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N28) as K28.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N32) as K32.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N48) as K48. pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N56) as K56.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ P64) as K64. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ P68) as K68.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N72) as K72. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N76) as K76.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N80) as K80.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ C72') as K88.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N96) as K96. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N104) as K104.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N120) as K120. pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N128) as K128.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ N160) as K160.
        pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N7160) as K7160. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ N7164) as K7164.
        rewrite !unsigned_lit in K8, K12, K16, K20, K24, K28, K32, K48, K56, K64, K68, K72, K76, K80, K88, K96, K104, K120, K128,
          K160, K7160, K7164 by (first [solve [clear - S0 SH; lia]| dlia| (vm_compute; split; first [discriminate| reflexivity])]).
        eapply (is6_set_ir2_fP m2 m' S pv W s' h wr w (SP - fs) SP);
          [exact SC2| first [solve [clear - S0; lia] | dlia]| unfold IS_SIZE, ISLayout.isl_SIZE; first [solve [clear - SH; lia] | dlia]| first [solve [clear - SAT ATL LOSP FSR; lia] | dlia]| exact PVS| exact AG3
          | exact K8| exact K12| exact K16| exact K20
          | eapply cell_eqm32P; [exact K24| reflexivity]| eapply cell_eqm32P; [exact K28| reflexivity]| exact K32
          | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80| exact K88| exact K96| exact K104
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K120
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K128
          | replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K160
          | eapply cell_eqm32P; [exact K7160| reflexivity]| eapply cell_eqm32P; [exact K7164| reflexivity]].
      - exact (is6_arrays_agreeP m m' S s' ARR
                 (fun x Hx => eq_trans (AG3 x ltac:(first [solve [clear - Hx S0 SH; lia] | dlia])
                    ltac:(unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside]; first [solve [clear - Hx PVS SAT PVT ATL LOSP FSR; lia] | dlia]))
                    (AGm2 x ltac:(first [solve [clear - Hx; lia] | dlia])))
                 ltac:(first [solve [clear - S0; lia] | dlia]) ltac:(first [solve [clear - SH; lia] | dlia])).   (*                 keep lists *)
      - intros H. exfalso. apply H. reflexivity.
      - apply ir2_rangesP; [apply ir2_ranges_fP; exact RG| dlia| dlia].
      - unfold isk_blocks, isk_blocks_hz. split; [| reflexivity].
        exists blkS. ir2p. rewrite ESB, <- LRW, (bmap_rem bw (d_blocks d) LBL (is_self_blk ist) NDB NSB LBR), <- ESB.
        unfold ZRepP.HOOK_HDR, IS_SIZE, ISLayout.isl_SIZE. split; [exact LBS| dlia].
      - split; [eapply wr_at_transport; [exact WR2| exact WM3]|].
        split; [intros H; exfalso; apply H; reflexivity| eapply wr_at_transport; [exact WZ2| exact WM3]].
      - exact (ir2_apart_fP s' wr w pv S W APt).
      - exact (ir2_inv_fP s' wr w S W IV).
    Qed.

    (** windowBits accepted, the window freed through the zfree hook: Z_OK *)
    Lemma ir2_case_free : forall wr w bw, ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
      is_window_blk ist = Some bw -> ZiReset2U.ir2_mfree ist w = true -> ir2_goal.
    Proof.
      intros wr w bw OK WOK WB MF. unfold ir2_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & (v16 & O16) & (v20 & O20) & (v64 & O64) & C56 & C72 & COP).
      pose proof (ir2_wb_wrap wb wr w WBR OK WOK) as WRR.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      destruct (F_W WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & (bw' & blkW & EBW & LBW & EWa & BW2)).
      rewrite EWB, WB in EBW. injection EBW as <-.
      assert (FRE : ir2_frees W w (is_wbits s')).
      { split; [exact WNZ|].
        rewrite EWBI. exact (ZiReset2U.ir2_mfree_free ist w MF). }
      assert (WD' : InflateIeq.WDW (ir2_post (ir2_free_st ist) wr w)) by (apply ir2_wdw_f; dlia).
      assert (WBR' : 0 <= is_wbits s' < 2^31) by dlia.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBW) as [LKW INW].
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBS) as [LKS INS].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror INW))) as (RW1 & RW2 & RW3 & RW4 & RW5).
      destruct blkW as [[pW AW] nW]. cbn [blk_id blk_size blk_addr fst snd] in LKW, EWa, BW2, RW1, RW2, RW3, RW4, RW5.
      unfold ZRepP.HOOK_HDR in EWa.
      (* the model *)
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_free req_fa G0 ist z wb wr w bw _ F_chk OK WOK WB MF).
      pose proof (ir2_reset_model (ir2_free_st ist) z wr w F_chk) as RM. unfold ir2_free_st in RM. rewrite RM. clear RM.
      cbv beta iota. cbn [zg_log rev app replayD zg_tick].
      apply implM_prefix'.
      (* the machine, to the zfree hook *)
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET2. change AddrP.f_inflateReset2 with P_IR2.
      eapply (ir2_run_to_free FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (W := W) (wbits := is_wbits s') (opq := 0);
        [exact IPRE| exact WBR| exact OK| exact WOK| exact C56| exact C72| first [solve [clear - W0' WAT ATL LOSP SPAB AB; generalize (Z.pow_nonneg 2 (is_wbits s')); lia] | dlia]| exact WBR'| exact FRE| exact COP|].
      intros m1 j0 MU1 WM1 MI1 ST1 FR1.
      apply evt_done.
      (* the replay's ZF (the window's block) is ONE raw_free: the zfree hook *)
      apply implMD_bind_cps. apply implM_getD'. cbv beta. rewrite LKW. cbn beta iota.
      apply implMD_bind_cps.
      assert (USP : bv_unsigned (Z_to_bv 64 (SP + -48)) = SP - 48) by (rewrite unsigned_lit by (first [solve [clear - LOSP SPAB AB; lia] | dlia]); first [solve [clear - LOSP; lia] | dlia]).
      rewrite EWa.
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB ++ LBL) (p := pW) (A := AW) (n := nW) (lo := lo) (ab := ab) (errv := errv).
        - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1| constructor; [left; cbn [fst]; dlia| constructor]].
        - apply in_or_app. right. exact INW.
        - unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; dlia].
        - eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]].
        - exact MI1.
        - rewrite USP. replace (SP - 48) with (SP + -48) by (first [solve [clear - LOSP; lia] | dlia]). exact ST1.
        - exact ATL.
        - rewrite USP. unfold HookP.HOOK_STACK_P. dlia.
        - rewrite USP. dlia.
        - exact AB.
        - exact TP. }
      cbv beta. intros [] pst2 ms2
        (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
         & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      subst ms2. rewrite USP in RP2, ST2.
      apply evt_done. apply implM_modify_seq. apply implMD_ret.
      (* the heap after the free: the window's block left the library's list; the rest of the client memory kept *)
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
      pose proof (HookUProof.nodup_app_split _ _ NDH) as [NDL DJL].
      assert (NIW : ~ In pW (map blk_id LB)).
      { intros H0. apply (DJL pW H0). apply in_map_iff. exists (pW, AW, nW). split; [reflexivity| exact INW]. }
      rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pW LB NIW) in HP2, RP2.
      assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
      assert (NSW : blk_id blkS <> pW).
      { intros E. assert (EB : blkS = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INS| exact INW| exact E]).
        subst blkS. cbn [blk_addr fst snd] in ES. unfold ZRepP.HOOK_HDR in ES. first [solve [clear - EWa ES WSA P2; lia] | dlia]. }
      pose proof PVB as (bp & INP & BP1 & BP2).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2' & RP3 & RP4 & RP5).
      unfold ZRepP.HOOK_HDR, ZSTRM_SIZE' in *. unfold IS_SIZE, ISLayout.isl_SIZE in ENS.
      hidec RW5. hidec RS5. hidec RP5. hidec APt. hidec IV.   (* off lia's case splits *)
      assert (TR2 : forall A cs, rw_cells psegs m A cs ->
         (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
         rw_cells psegs m2 A cs).
      { intros A cs C HR.
        assert (C1 : rw_cells psegs m1 A cs)
          by (eapply rw_cells_transport; [exact C| exact MU1| exact WM1| cbn [disjoint_from];
                first [solve [clear - HR SAT PVT ATL LOSP; lia] | dlia1 HR]]).   (*               , as           r4: keep list *)
        eapply rpres_rw_cells; [exact RP2| exact C1| | intros a Ha []].
        destruct HR as [HR|HR]; right; right.
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia].
        - exists bp. split; [apply in_or_app; left; exact INP| dlia]. }
      pose proof IPRE as (_ & _ & ZS0 & ZA0 & ZF0 & HC0 & ZAR & ZFR' & MR).
      eapply (ir2_run_from_free FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia]));
        [replace (SP + -48) with (SP - 48) by (first [solve [clear - LOSP; lia] | dlia]); exact ST2| exact MI2
        | unfold ir2_frame in FR1 |- *; eapply rpres_rw_cells; [exact RP2| exact FR1| left; first [solve [clear - LOSP; lia] | dlia]| intros a Ha []]
        | apply TR2; [exact ZS0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZA0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZF0| cbn; right; first [solve [clear - PV0; lia] | dlia]]
        | apply TR2; [exact HC0| cbn; left; first [solve [clear - S0; lia] | dlia]]| apply TR2; [exact C72| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | exists v16; apply TR2; [exact O16| cbn; left; first [solve [clear - S0; lia] | dlia]]| exists v20; apply TR2; [exact O20| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | exists v64; apply TR2; [exact O64| cbn; left; first [solve [clear - S0; lia] | dlia]]| eexists; apply TR2; [exact C56| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | eapply ir_old_transport; [intros A cs C HR; apply TR2; [exact C| first [solve [clear - HR; lia] | dlia]]| exact OLD]
        | exact ZAR| exact ZFR'| exact MR| first [solve [clear - WOK WRR; lia] | dlia]| first [solve [clear - WOK WRR; lia] | dlia]|].
      intros m' z11 z12 z13 z14' z15 MU3 WM3 MI3 ST3 C72' P20 P64 P68 NEW.
      apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned. cbn [fst snd].
      eapply zi_hook_post_mono;
        [| eapply (post_free 48 wr w bw pW AW nW m1 m2 m' pst2);
           [first [solve [clear - WRR; lia] | dlia]| exact WRR| first [solve [clear - WOK; lia] | dlia]| exact WD'| exact WB| exact LBW| exact EWa| exact MU1| exact WM1| exact HP2| exact SO2
           | exact ERR2| exact AUX2| exact RP2| exact MU3| exact WM3| exact MI3| exact ST3| exact C72'
           | exact P20| exact P64| exact P68| exact NEW]].
      intros m3 L3 nb3 fr3 (A1 & A2 & A3 & A4 & _).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact (srepS_srep _ _ _ _ A4)].
    Qed.

    (* ================================================================== *)
    (** ** zlib 1.4's inflateReset (the hooked row InflateSync.inflateResetH_m; ZiStmt2DP.inflateReset_stmtP)

        The code frees the window when wbits differs from the requested reqbits, stores wbits := reqbits and wrap :=
        reqwrap, then resets: inflateReset2's result at the stream's own requested pair. So the two posts above
        serve as they are at wr := is_reqwrap ist, w := is_reqbits ist; what this needs beyond them is that the
        memory's pair (the twin's) is the model's ([RQ], ZiSeqR.SEQr) and the pair's ranges ([CQ] / [CW]). *)
    (* ================================================================== *)
    Variable a1 : word.
    Hypothesis CQ : InflateCarReq.CARq ist.
    Hypothesis CW : InflateCarReq.CARw ist.

    Definition irh_goal : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srepS m' L' z' ist'
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m')   (* the strong form: the cursors survive (for inflateSync's call) *)
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegs)).

    (** the pair: the twin's is the model's; its ranges *)
    Lemma F_rq : is_reqwrap s' = is_reqwrap ist /\ is_reqbits s' = is_reqbits ist
                 /\ 0 <= is_reqwrap ist <= 7 /\ (is_reqbits ist = 0 \/ 8 <= is_reqbits ist <= 15).
    Proof.
      pose proof (ZiSeqR.rqp_inv _ _ RQ) as (E1 & E2).
      pose proof CQ as (QB & _ & Q15 & _). pose proof CW as (W8 & _).
      unfold InflateInvW.WBH in QB.
      split; [exact E1|]. split; [exact E2|]. split; dlia.
    Qed.

    (** the cells of the pair, at the model's values *)
    Lemma F_rqcells : rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]
                      /\ rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))].
    Proof.
      pose proof SAt as (_ & _ & SC & _ & _ & _ & _ & WRb & _ & _).
      destruct WRb as (WS & _). unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_rq as (E1 & E2 & _).
      pose proof (is6_reqwrap_cellP _ _ _ _ SC) as C20. pose proof (is6_reqbits_cellP _ _ _ _ SC) as C64.
      cbn [is_reqwrap is_reqbits iset_head] in C20, C64. rewrite E1 in C20. rewrite E2 in C64.
      split; [eapply cell_rw_C4P; [exact C20| exact WS| dlia| dlia]| eapply cell_rw_C4P; [exact C64| exact WS| dlia| dlia]].
    Qed.

    (** the model's result carries the same pair *)
    Lemma F_carq_post : forall s0', InflateCarReq.CARq (ir2_post s0' (is_reqwrap ist) (is_reqbits ist)).
    Proof. intros s0'. exact CQ. Qed.

    (** no window to free: Z_OK *)
    Lemma irh_case_keep : (is_wbits ist = is_reqbits ist \/ is_window_blk ist = None) -> irh_goal.
    Proof.
      intros KEEP. unfold irh_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & O16 & _ & _ & C56 & C72 & _).
      pose proof F_rq as (ERW & ERB & WRR & WOK).
      pose proof F_rqcells as (C20 & C64).
      assert (KWm : forall b, is_window_blk ist = Some b -> is_wbits ist = is_reqbits ist).
      { intros b EB. destruct KEEP as [E|E]; [exact E| rewrite E in EB; discriminate EB]. }
      assert (KW : W <> 0 -> is_wbits s' = is_reqbits ist).
      { intros WNZ. destruct (F_W WNZ) as (_ & _ & _ & _ & _ & _ & (b & blk & EB & _)). rewrite EWBI. apply (KWm b).
        rewrite <- EWB. exact EB. }
      assert (NFm : ~ ir_frees W (is_reqbits ist) (is_wbits s')).
      { intros (NE & WNZ). exact (NE (KW WNZ)). }
      assert (WD' : InflateIeq.WDW (ir2_post ist (is_reqwrap ist) (is_reqbits ist))).
      { apply ir2_wdw; [exact WDI| dlia|].
        destruct (is_window_blk ist) as [b|] eqn:EB; [exact (KWm b eq_refl)| exact I]. }
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      pose proof IV as (_ & _ & _ & _ & WP & _).
      assert (WRG : 0 <= W < 2^64).
      { destruct (Z.eq_dec W 0) as [W0|WNZ]; [dlia|]. destruct (F_W WNZ) as (W0 & _ & _ & WAT & _).
        pose proof (@ATOP_lo rc) as AL. open_pre. pose proof (proj1 (WP WNZ)). dlia. }
      assert (WBR' : 0 <= is_wbits s' < 2^31).
      { rewrite EWBI. destruct WDI as (WD1 & _). dlia. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      (* the model *)
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.irh_run_keep req_fa G0 ist z _ F_chk KEEP).
      rewrite (ir2_reset_model ist z (is_reqwrap ist) (is_reqbits ist) F_chk).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      (* the machine *)
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET. change AddrP.f_inflateReset with P_IR.
      eapply (ir_run_keep FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (W := W) (rb := is_reqbits ist) (wbits := is_wbits s')
                (rqw := is_reqwrap ist);
        [exact IPRE| exact C20| exact C64| exact C56| exact C72| exact WRG| exact WBR'| dlia| dlia| exact NFm| exact O16
        | exact OLD|].
      intros m' z11 z12 z13 z14 z15 MU WM MI' ST' P68 NEW.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      assert (P20 : rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]).
      { eapply rw_cells_transport; [exact C20| exact MU| exact WM|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (P64 : rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))]).
      { eapply rw_cells_transport; [exact C64| exact MU| exact WM|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (MU' : munch ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S) m m').
      { eapply munch_sub; [| exact MU]. intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W in Hx |- *. cbn [outside] in Hx |- *. first [solve [clear - Hx; lia] | dlia]. }
      subst SP. rewrite Z_to_bv_bv_unsigned.
      eapply zi_hook_post_mono;
        [| apply (post_keep (is_reqwrap ist) (is_reqbits ist));
           [exact WRR| dlia| exact KW| exact WD'| exact MU'| exact WM| exact MI'| exact ST'| exact P20| exact P64| exact P68
           | exact NEW]].
      intros m1 L1 nb fr (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [apply F_carq_post| exact A5].
    Qed.

    (** the window freed through the zfree hook (wbits differs from reqbits): Z_OK *)
    Lemma irh_case_free : forall bw, is_wbits ist <> is_reqbits ist -> is_window_blk ist = Some bw -> irh_goal.
    Proof.
      intros bw NEB WB. unfold irh_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & (v16 & O16) & _ & _ & C56 & C72 & COP).
      pose proof F_rq as (ERW & ERB & WRR & WOK).
      pose proof F_rqcells as (C20 & C64).
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      destruct (F_W WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & (bw' & blkW & EBW & LBW & EWa & BW2)).
      rewrite EWB, WB in EBW. injection EBW as <-.
      assert (FRE : ir_frees W (is_reqbits ist) (is_wbits s')).
      { split; [rewrite EWBI; exact NEB| exact WNZ]. }
      assert (WD' : InflateIeq.WDW (ir2_post (ir2_free_st ist) (is_reqwrap ist) (is_reqbits ist))) by (apply ir2_wdw_f; dlia).
      assert (WBR' : 0 <= is_wbits s' < 2^31) by dlia.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBW) as [LKW INW].
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBS) as [LKS INS].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror INW))) as (RW1 & RW2 & RW3 & RW4 & RW5).
      destruct blkW as [[pW AW] nW]. cbn [blk_id blk_size blk_addr fst snd] in LKW, EWa, BW2, RW1, RW2, RW3, RW4, RW5.
      unfold ZRepP.HOOK_HDR in EWa.
      (* the model *)
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.irh_run_free req_fa G0 ist z bw _ F_chk NEB WB).
      pose proof (ir2_reset_model (ir2_free_st ist) z (is_reqwrap ist) (is_reqbits ist) F_chk) as RM.
      unfold ir2_free_st in RM. rewrite RM. clear RM.
      cbv beta iota. cbn [zg_log rev app replayD zg_tick].
      apply implM_prefix'.
      (* the machine, to the zfree hook *)
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET. change AddrP.f_inflateReset with P_IR.
      eapply (ir_run_to_free FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (W := W) (rb := is_reqbits ist) (wbits := is_wbits s') (opq := 0);
        [exact IPRE| exact C64| exact C56| exact C72| first [solve [clear - W0' WAT ATL LOSP SPAB AB; generalize (Z.pow_nonneg 2 (is_wbits s')); lia] | dlia]| exact WBR'| first [solve [clear - WOK; lia] | dlia]| exact FRE| exact COP|].
      intros m1 z13 MU1 WM1 MI1 ST1 FR1.
      apply evt_done.
      (* the replay's ZF (the window's block) is ONE raw_free: the zfree hook *)
      apply implMD_bind_cps. apply implM_getD'. cbv beta. rewrite LKW. cbn beta iota.
      apply implMD_bind_cps.
      assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP - 32) by (rewrite unsigned_lit by (first [solve [clear - LOSP SPAB AB; lia] | dlia]); first [solve [clear - LOSP; lia] | dlia]).
      rewrite EWa.
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB ++ LBL) (p := pW) (A := AW) (n := nW) (lo := lo) (ab := ab) (errv := errv).
        - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1| constructor; [left; cbn [fst]; dlia| constructor]].
        - apply in_or_app. right. exact INW.
        - unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; dlia].
        - eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]].
        - exact MI1.
        - rewrite USP. replace (SP - 32) with (SP + -32) by (first [solve [clear - LOSP; lia] | dlia]). exact ST1.
        - exact ATL.
        - rewrite USP. unfold HookP.HOOK_STACK_P. dlia.
        - rewrite USP. dlia.
        - exact AB.
        - exact TP. }
      cbv beta. intros [] pst2 ms2
        (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
         & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      subst ms2. rewrite USP in RP2, ST2.
      apply evt_done. apply implM_modify_seq. apply implMD_ret.
      (* the heap after the free: the window's block left the library's list; the rest of the client memory kept *)
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
      pose proof (HookUProof.nodup_app_split _ _ NDH) as [NDL DJL].
      assert (NIW : ~ In pW (map blk_id LB)).
      { intros H0. apply (DJL pW H0). apply in_map_iff. exists (pW, AW, nW). split; [reflexivity| exact INW]. }
      rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pW LB NIW) in HP2, RP2.
      assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
      assert (NSW : blk_id blkS <> pW).
      { intros E. assert (EB : blkS = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INS| exact INW| exact E]).
        subst blkS. cbn [blk_addr fst snd] in ES. unfold ZRepP.HOOK_HDR in ES. first [solve [clear - EWa ES WSA P2; lia] | dlia]. }
      pose proof PVB as (bp & INP & BP1 & BP2).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2' & RP3 & RP4 & RP5).
      unfold ZRepP.HOOK_HDR, ZSTRM_SIZE' in *. unfold IS_SIZE, ISLayout.isl_SIZE in ENS.
      hidec RW5. hidec RS5. hidec RP5. hidec APt. hidec IV.   (* off lia's case splits *)
      assert (TR2 : forall A cs, rw_cells psegs m A cs ->
         (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
         rw_cells psegs m2 A cs).
      { intros A cs C HR.
        assert (C1 : rw_cells psegs m1 A cs)
          by (eapply rw_cells_transport; [exact C| exact MU1| exact WM1| cbn [disjoint_from];
                first [solve [clear - HR SAT PVT ATL LOSP; lia] | dlia1 HR]]).   (*               , as           r4: keep list *)
        eapply rpres_rw_cells; [exact RP2| exact C1| | intros a Ha []].
        destruct HR as [HR|HR]; right; right.
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia].
        - exists bp. split; [apply in_or_app; left; exact INP| dlia]. }
      pose proof IPRE as (_ & _ & ZS0 & ZA0 & ZF0 & HC0 & ZAR & ZFR' & MR).
      eapply (ir_run_from_free FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (rb := is_reqbits ist) (rqw := is_reqwrap ist);
        [replace (SP + -32) with (SP - 32) by (first [solve [clear - LOSP; lia] | dlia]); exact ST2| exact MI2
        | unfold ir_frame in FR1 |- *; eapply rpres_rw_cells; [exact RP2| exact FR1| left; first [solve [clear - LOSP; lia] | dlia]| intros a Ha []]
        | apply TR2; [exact ZS0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZA0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZF0| cbn; right; first [solve [clear - PV0; lia] | dlia]]
        | apply TR2; [exact HC0| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | apply TR2; [exact C20| cbn; left; first [solve [clear - S0; lia] | dlia]]| apply TR2; [exact C64| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | apply TR2; [exact C56| cbn; left; first [solve [clear - S0; lia] | dlia]]| apply TR2; [exact C72| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | exists v16; apply TR2; [exact O16| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | eapply ir_old_transport; [intros A cs C HR; apply TR2; [exact C| first [solve [clear - HR; lia] | dlia]]| exact OLD]
        | exact ZAR| exact ZFR'| exact MR| first [solve [clear - WOK WRR; lia] | dlia]| first [solve [clear - WOK WRR; lia] | dlia]|].
      intros m' z11 z12 z13' z14 z15 MU3 WM3 MI3 ST3 P68 C72' NEW.
      apply implM_modify_ret'. apply evt_done.
      assert (P20 : rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]).
      { eapply rw_cells_transport; [apply TR2; [exact C20| cbn; left; first [solve [clear - S0; lia] | dlia]]| exact MU3| exact WM3|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (P64 : rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))]).
      { eapply rw_cells_transport; [apply TR2; [exact C64| cbn; left; first [solve [clear - S0; lia] | dlia]]| exact MU3| exact WM3|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (MU3' : munch ((S + 88, S + 96) :: (SP - 32, SP) :: ZiReset2Mem.ir2_set_W pv S) m2 m').
      { eapply munch_sub; [| exact MU3]. intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W in Hx |- *. cbn [outside] in Hx |- *. first [solve [clear - Hx; lia] | dlia]. }
      subst SP. rewrite Z_to_bv_bv_unsigned. cbn [fst snd].
      eapply zi_hook_post_mono;
        [| eapply (post_free 32 (is_reqwrap ist) (is_reqbits ist) bw pW AW nW m1 m2 m' pst2);
           [first [solve [clear - WRR; lia] | dlia]| exact WRR| first [solve [clear - WOK; lia] | dlia]| exact WD'| exact WB| exact LBW| exact EWa| exact MU1| exact WM1| exact HP2| exact SO2
           | exact ERR2| exact AUX2| exact RP2| exact MU3'| exact WM3| exact MI3| exact ST3| exact C72'
           | exact P20| exact P64| exact P68| exact NEW]].
      intros m3 L3 nb fr (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [apply F_carq_post| exact A5].
    Qed.
  End Case.

  (** the statement proved: ZiStmt2DU r9's inflateReset2_stmtU plus the z_stream's block in LB (       's ask,       ) *)
  Definition inflateReset2_stmtP10 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      -2^31 <= wb < 2^31 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET2) fc None m (seg_rom psegs)).

  (** ZI_RESET2: by the decode and the window decision *)
  Theorem zi_reset2_P10 : inflateReset2_stmtP10.
  Proof.
    unfold inflateReset2_stmtP10.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb
      errv z ist PRE SREP PAB PVB WBR.
    apply zi_hook_pre_c_of in PRE.
    destruct SREP as (s' & (SQ & RQ) & S & W & h & SAt).
    destruct (ir2_wb wb) as [[bad wr] w] eqn:OK.
    destruct bad.
    { eapply ir2_case_bad; try eassumption. unfold ir2_ok. rewrite OK. intros (E & _). discriminate. }
    destruct (Z.eq_dec w 0) as [W0|WN0]; [| destruct (Z_le_gt_dec 8 w) as [W8|W8]; [destruct (Z_le_gt_dec w 15) as [W15|W15]|]].
    all: try (eapply ir2_case_bad; try eassumption; unfold ir2_ok; rewrite OK; intros (_ & [E|E]); dlia).
    all: assert (WOK : w = 0 \/ 8 <= w <= 15) by dlia.
    all: assert (WBx : is_window_blk ist = None \/ exists bw, is_window_blk ist = Some bw) by (destruct (is_window_blk ist); eauto).
    all: destruct WBx as [WB|(bw & WB)].
    all: try (eapply ir2_case_keep; try eassumption; rewrite WB; exact I).
    all: destruct (ZiReset2U.ir2_mfree ist w) eqn:MF.
    all: first [eapply ir2_case_free; eassumption | eapply ir2_case_keep; try eassumption; rewrite WB; exact MF].
  Qed.

  (** zlib 1.4's inflateReset (ZiStmt2DP.inflateReset_stmtP, the hooked row): by the window decision. The twin's
      requested pair is the model's (the representation's ZiSeqR.SEQr), so the code's `wbits != reqbits` test and
      its two stores are the row's *)
  (**                    the hooked reset's STRONG form, for zlib 1.4's inflateSync, which CALLS inflateReset
      (DP/Zi/ZiSyncP takes this contract for the call). Against ZiStmt2DP.inflateReset_stmtP at ZiRepP.srep_inf:
      - the representation comes OPENED (the twin [s'], the struct at [S]) and the result's is opened at the same
        [S], with the twin's check the entry twin's (srep_inf hides the address and the twin; the caller goes on
        with the struct at S and needs the check's tie after its tail);
      - one conjunct more in the post, [cur_keep]: the cursors' and the state pointer's bytes are the entry's;
      - the weaker stack premise [zi_hook_pre_c] (the caller's frame is on the stack) *)
  Definition inflateReset_stmtP_cur : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      zi_hook_pre_c d st LB LBL m errv ra sp tp fc lo ab ->
      InflateIeq.SEQ ist s' -> ZiSeqR.rqp s' = ZiSeqR.rqp ist ->
      srep_inf_at m (bmap (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist -> InflateCarReq.CARw ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ srep_inf_at m' L' HA pv z' st3 S W3 h3
                                      /\ is_check st3 = is_check s')
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m pv m')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegs)).

  Theorem zi_resetH_cur : inflateReset_stmtP_cur.
  Proof.
    unfold inflateReset_stmtP_cur.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist s' S W h PRE SQ RQ SAt CQ CW PAB PVB.
    destruct (Z.eq_dec (is_wbits ist) (is_reqbits ist)) as [EB|NEB].
    { eapply irh_case_keep; try eassumption. left. exact EB. }
    assert (WBx : is_window_blk ist = None \/ exists bw, is_window_blk ist = Some bw) by (destruct (is_window_blk ist); eauto).
    destruct WBx as [WB|(bw & WB)].
    - eapply irh_case_keep; try eassumption. right. exact WB.
    - eapply irh_case_free; eassumption.
  Qed.

  (** the public statement: the strong form at the representation's own twin, its post dropped to srep_inf *)
  Theorem zi_resetH : ZiStmt2DP.inflateReset_stmtP ZiRepP.srep_inf.
  Proof.
    unfold ZiStmt2DP.inflateReset_stmtP.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist PRE SREP CQ CW PAB PVB.
    destruct SREP as (s' & (SQ & RQ) & S & W & h & SAt).
    eapply implM_mono;
      [exact (zi_resetH_cur d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 FR fc lo ab pv errv z ist s' S W h (zi_hook_pre_c_of _ _ _ _ _ _ _ _ _ _ _ _ PRE) SQ RQ SAt CQ CW PAB PVB)|].
    intros [[[ist' z'] rcv] d'] st' ms' H. cbv beta iota zeta in H |- *.
    eapply zi_hook_post_mono; [| exact H].
    intros m' L' nb fr (A1 & A2 & A3 & (st3 & W3 & h3 & SQR & SA & _) & A5 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
    split; [exists st3; split; [exact SQR|]; exists S, W3, h3; exact SA| exact A5].
  Qed.
End ZiR2.

(** the zfree hook from free's contract (HookRawPProof) *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis FREE : rfree_stmt.

  Theorem zi_reset2_P10_ok : inflateReset2_stmtP10.
  Proof. exact (zi_reset2_P10 (HookRawPProof.zfree_hook_raw_ok FREE)). Qed.

  (** ZI_RESET2 in the top's form: ZiStmt2DU r6's inflateReset2_stmtU at the concrete srep_inf (its text is
      inflateReset2_stmtP10's) *)
  Theorem zi_reset2P_ok : ZiStmt2DP.inflateReset2_stmtP ZiRepP.srep_inf.
  Proof. exact zi_reset2_P10_ok. Qed.

  (** the hooked inflateReset in the top's form (zi_lib2DU's zi2_reset) *)
  Theorem zi_resetH_ok : ZiStmt2DP.inflateReset_stmtP ZiRepP.srep_inf.
  Proof. exact (zi_resetH (HookRawPProof.zfree_hook_raw_ok FREE)). Qed.

  (** the strong form (the cursors survive), for inflateSync's call *)
  Theorem zi_resetH_cur_ok : inflateReset_stmtP_cur.
  Proof. exact (zi_resetH_cur (HookRawPProof.zfree_hook_raw_ok FREE)). Qed.
End Discharge.

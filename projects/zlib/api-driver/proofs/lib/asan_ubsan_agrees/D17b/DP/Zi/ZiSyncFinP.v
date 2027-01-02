(* TRIAL RE-CUT,        (seat of             , on loan to             ),             the OLD-to-NEW change of                    in       's package               (TABS as CARw's fourth conjunct) applied to this original-world twin                         (         in             's trial tree tv1) and nothing else. TRIAL BYTES: the moving tool's output is of record when it exists. UNREAD. *)
(*                  , zlib 1.4: what the HOOKED inflateSync row leaves, without its runs: the states and streams of the
   cut (sync14_s / sync14_z after the search; sync14_w / sync14_fin / sync14_zfin after the tail), the twins' SEQ
   across the search (pre_sync_seq) and across the tail (sync14_fin_seq), the requested pair and its carriers, and
   the representation after the tail's six stores (srep_at_fin). The runs of the row are DP/Zi/ZiSync14P's; they
   need the model's carrier texts, these do not, so the walk's tail (DP/Zi/ZiSyncTailP) builds beside them. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateInv InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiReset2RepP ZiReset2KitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
(*                                    speed only (     2.0 s gate,            ): srep_at_fin's window / disjointness lias
   (and fupdWP_go's per-field lia, as the local copy fupdWP_go_n) run nlia = clear the mod facts, LiaFastL.alia (prune
   the non-arithmetic context, then lia), plain lia as the fallback;            before the field walk the context is cut
   to the four new cells and the S / pv bounds (`try clear - ..`). One Require (LiaFastL ed.4 6b766f72,       ed.1-3
   replaced) and the two local Ltacs; statements unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac nlia :=
  first [ solve [ repeat match goal with H : context [Z.modulo _ _] |- _ => clear H end; LiaFastL.alia ] | lia ].
Local Ltac fupdWP_go_n Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; nlia]
            | right; Cs]
  end.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiSyncLemP.

(** the state and the stream the search leaves ([G] = got, [N] = the bytes consumed) *)
Definition sync14_s (s : inflate_state) (G : Z) : inflate_state := iset_have (pre_sync s) G.
Definition sync14_z (z : zstrm) (N : Z) : zstrm := ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z.

(** the tail after the hooked reset answered (s3, z3): the old flags, the masked wrap, wbits 0 -> 15, TYPE; the
    stream keeps the searched totals *)
Definition sync14_w (flags : Z) (s3 : inflate_state) : Z := if flags =? -1 then 0 else Z.land (is_wrap s3) (Z.lnot 4).
Definition sync14_fin (flags : Z) (s3 : inflate_state) : inflate_state :=
  iset_mode (iset_wbits (iset_wrap (iset_flags s3 flags) (sync14_w flags s3)) (w15 (is_wbits s3))) TYPE.
Definition sync14_zfin (z2 z3 : zstrm) : zstrm :=
  ZIface.zs_set_total_in (zs_total_in z2) (ZIface.zs_set_total_out (zs_total_out z2) z3).

(** ** zlib 1.4: the tail after the hooked inflateReset returned. The 1.3.1 inlined reset's lemma (srep_at_reset) is
    gone with its code: at 1.4 the reset is a call, taken by its contract, and the tail is six stores on the
    re-opened representation: total_in / total_out put back (pv + 16, pv + 40), the old flags (S + 28), the masked
    wrap (S + 16), wbits 15 when the reset left 0 (S + 68), mode TYPE (S + 8) *)
(** ** the twins after the tail. The representation's twin [b] of the reset's result [a] gets the same four stores;
    SEQ is kept: every mode-guarded tie is off at TYPE except the codes' (none: next = 0 after the reset), the window
    facts stand (wbits 0 -> 15 only where there is no window), and the check's tie, live at TYPE exactly when the
    new wrap is not 0, is the premise [CKT] (the reset does not write check, so it is the ENTRY's tie) *)
Local Ltac pcbn14 := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
                  is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits
                  is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
                  iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
                  iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra
                  iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens
                  iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits fst snd].
Local Ltac pcbn14_in H := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
                  is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits
                  is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
                  iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
                  iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra
                  iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens
                  iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits fst snd] in H.
Local Ltac lred14 H :=
  cbv beta iota zeta delta [InflateIeq.live_check InflateIeq.live_length InflateIeq.hlen_live InflateIeq.live_offset
       InflateIeq.live_was InflateIeq.live_extra InflateIeq.live_lenbits InflateIeq.live_distbits InflateIeq.live_dyn
       InflateIeq.live_codes InflateInv.codes_live] in H;
  pcbn14_in H;
  cbv beta iota zeta delta [
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
       TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in H;
  cbn [andb orb negb Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Pos.eqb] in H.

Lemma sync14_fin_seq : forall a b fl,
  InflateIeq.SEQ a b -> (is_wbits a = 0 -> is_window_blk a = None) -> is_next a = 0 ->
  (sync14_w fl a <> 0 -> is_check b = is_check a) ->
  InflateIeq.SEQ (sync14_fin fl a) (sync14_fin fl b).
Proof.
  intros a b fl SQ WN NX CKT.
  unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ.
  destruct SQ as (CORE & CK & LEN & OFS & WAS & EXT & LB & DB & DYN & ALl & ALw & ALc & ALn & LL & CL & CO & WIq & WW & HV).
  unfold InflateIeq.icoreq in CORE.
  injection CORE as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
    Enext Esane Eback Eself.
  unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq, sync14_fin. pcbn14.
  unfold sync14_w. pcbn14.
  rewrite ?Elast, ?Ewrap, ?Ehd, ?Edmax, ?Etotal, ?Ehead, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Ehold, ?Ebits, ?Elc, ?Edc,
    ?Enext, ?Esane, ?Eback, ?Eself.
  split; [reflexivity|].
  split.
  { (* the check: live at TYPE only when the new wrap is not 0 *)
    intros LC. apply CKT. intros W0. unfold sync14_w in W0.
    unfold InflateIeq.live_check in LC. cbv zeta in LC. pcbn14_in LC.
    rewrite W0 in LC. rewrite Bool.andb_false_r in LC. vm_compute in LC. discriminate LC. }
  split; [intros X; lred14 X; destruct X as [X|X]; discriminate X|].   (* length *)
  split; [intros X; lred14 X; discriminate X|].   (* offset *)
  split; [intros X; lred14 X; discriminate X|].   (* was *)
  split; [intros X; lred14 X; discriminate X|].   (* extra *)
  split; [intros X; lred14 X; discriminate X|].   (* lenbits *)
  split; [intros X; lred14 X; discriminate X|].   (* distbits *)
  split; [intros X; lred14 X; discriminate X|].   (* the dynamic header's counts *)
  split; [exact ALl|]. split; [exact ALw|]. split; [exact ALc|]. split; [exact ALn|].
  split; [intros X; lred14 X; discriminate X|].   (* LENLENS *)
  split; [intros X; lred14 X; discriminate X|].   (* CODELENS *)
  split; [intros X i Hi; exfalso; rewrite NX in Hi; lia|].   (* the codes: none after the reset *)
  split; [exact WIq|].
  split.
  { unfold InflateIeq.WDW in *. pcbn14. destruct WW as (W1 & W2 & W3 & W4 & W5 & W6).
    unfold w15. destruct (Z.eqb_spec (is_wbits a) 0) as [Z0|NZ0].
    - rewrite (WN Z0) in W6 |- *. cbv iota in W6 |- *. split; [lia|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
      split; [exact W5| exact W6].
    - exact (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 W6))))). }
  intros X; lred14 X; discriminate X.
Qed.

(** the twins after the search, both outcomes: mode SYNC, the same count. ZSeqSync.SEQ_inflateSync's Z_DATA_ERROR
    case, its text, for ANY count (the found path's state before the reset has got = 4; that theorem gives the
    twins only after the pure row's reset) *)
Lemma pre_sync_seq : forall a b G, InflateIeq.SEQ a b ->
  InflateIeq.SEQ (iset_have (pre_sync a) G) (iset_have (pre_sync b) G).
Proof.
  intros a b G SQ.
  unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ.
  destruct SQ as (CORE & CK & LEN & OFS & WAS & EXT & LB & DB & DYN & ALl & ALw & ALc & ALn & LL & CL & CO & WIq & WW & HV).
  unfold InflateIeq.icoreq in CORE.
  injection CORE as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
    Enext Esane Eback Eself.
  unfold pre_sync. rewrite Emode.
  destruct (negb (is_mode a =? SYNC)) eqn:MS.
  - cbv zeta. rewrite !ZSeqSync.sync_drain_sd. pcbn14. rewrite Ehold, Ebits.
    destruct (ZSeqSync.sync_sd _ _ _ _) as [[h b0] buf]. pcbn14.
    destruct (InflateSync.syncsearch 0 buf) as [g0 n0]. pcbn14.
    unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq; pcbn14.
    rewrite ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ehead, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Elc, ?Edc,
      ?Enext, ?Esane, ?Eback, ?Eself.
    split; [reflexivity|].
    repeat match goal with |- _ /\ _ => split end;
      first [ (let X := fresh "X" in intros X; lred14 X; discriminate X)
            | (let X := fresh "X" in intros X; lred14 X; destruct X as [X|X]; discriminate X)
            | exact ALl | exact ALw | exact ALc | exact ALn | exact WIq | exact WW | (intros _; reflexivity)
            | (let X := fresh "X" in intros X; lred14 X; apply andb_prop in X as [XF XW]; apply CK;
               apply ZSeqSync.live_check_wrap_flags; apply Z.eqb_neq; apply Bool.negb_true_iff; assumption) ].
  - assert (MSY : is_mode a = SYNC) by (apply negb_false_iff in MS; apply Z.eqb_eq; exact MS).
    unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq; pcbn14.
    rewrite ?Emode, ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ehead, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Ehold,
      ?Ebits, ?Elc, ?Edc, ?Enext, ?Esane, ?Eback, ?Eself.
    rewrite ?MSY.
    split; [reflexivity|].
    repeat match goal with |- _ /\ _ => split end;
      first [ (let X := fresh "X" in intros X; lred14 X; rewrite ?MSY in X; lred14 X; discriminate X)
            | (let X := fresh "X" in intros X; lred14 X; rewrite ?MSY in X; lred14 X; destruct X as [X|X]; discriminate X)
            | exact ALl | exact ALw | exact ALc | exact ALn | exact WIq | exact WW | (intros _; reflexivity)
            | (let X := fresh "X" in intros X; lred14 X; rewrite ?MSY in X; lred14 X; apply andb_prop in X as [XF XW]; apply CK;
               apply ZSeqSync.live_check_wrap_flags; apply Z.eqb_neq; apply Bool.negb_true_iff; assumption) ].
Qed.

(** the requested pair is not the search's, nor the tail's *)
Lemma pre_sync_rq : forall s G, ZiSeqR.rqp (iset_have (pre_sync s) G) = ZiSeqR.rqp s.
Proof.
  intros s G. unfold ZiSeqR.rqp, pre_sync. destruct (negb (is_mode s =? SYNC)); [| reflexivity].
  cbv zeta. rewrite ZSeqSync.sync_drain_sd. pcbn14.
  destruct (ZSeqSync.sync_sd _ _ _ _) as [[h b0] buf]. pcbn14.
  destruct (InflateSync.syncsearch 0 buf) as [g0 n0]. reflexivity.
Qed.

Lemma sync14_fin_rq : forall fl s, ZiSeqR.rqp (sync14_fin fl s) = ZiSeqR.rqp s.
Proof. intros fl s. reflexivity. Qed.

Lemma pre_sync_carq : forall s G, InflateCarReq.CARq s -> InflateCarReq.CARq (iset_have (pre_sync s) G).
Proof.
  intros s G H. pose proof (ZiSeqR.rqp_inv _ _ (pre_sync_rq s G)) as (E1 & E2).
  unfold InflateCarReq.CARq in *. rewrite E1, E2. exact H.
Qed.

(*                   (       of         CARw's fourth conjunct, the table invariant InflateCarReq.CARt): the search's
   first half keeps the two table pointers and leaves the mode or sets it to SYNC *)
Lemma pre_sync_tq : forall s G, InflateCarReq.ctq s (iset_have (pre_sync s) G).
Proof.
  intros s G. unfold pre_sync. destruct (negb (is_mode s =? SYNC)); [| InflateCarReq.ctq_c].
  cbv zeta. rewrite ZSeqSync.sync_drain_sd. pcbn14.
  destruct (ZSeqSync.sync_sd _ _ _ _) as [[h b0] buf]. pcbn14.
  destruct (InflateSync.syncsearch 0 buf) as [g0 n0]. destruct s. InflateCarReq.ctq_c.
Qed.

Lemma pre_sync_carw : forall s G, InflateCarReq.CARw s -> InflateCarReq.CARw (iset_have (pre_sync s) G).
Proof.
  intros s G H. pose proof (ZiSeqR.rqp_inv _ _ (pre_sync_rq s G)) as (E1 & E2).
  destruct (pre_sync_keep s) as (_ & EF & EW & _).
  destruct H as (H1 & H2 & H3 & H4).
  unfold InflateCarReq.CARw. rewrite E1.
  change (is_wrap (iset_have (pre_sync s) G)) with (is_wrap (pre_sync s)).
  (* the CARw package (          ): the third conjunct reads flags, which the search's first half keeps *)
  change (is_flags (iset_have (pre_sync s) G)) with (is_flags (pre_sync s)). rewrite EW, EF.
  exact (conj H1 (conj H2 (conj H3 (InflateCarReq.cart_ctq _ _ (pre_sync_tq s G) H4)))).
Qed.

Lemma sync14_fin_carq : forall fl s, InflateCarReq.CARq s -> InflateCarReq.CARq (sync14_fin fl s).
Proof. intros fl s H. exact H. Qed.

Lemma isk_ranges_fin : forall s fl, ZiRepP.isk_ranges s -> -2^31 <= fl < 2^31 -> ZiRepP.isk_ranges (sync14_fin fl s).
Proof.
  intros s fl RG FLR. pose proof RG as RG0. unfold ZiRepP.isk_ranges in RG0.
  destruct RG0 as (_ & _ & RW & _ & _ & _ & _ & _ & RB & _).
  assert (WRR : -2^31 <= sync14_w fl s < 2^31).
  { unfold sync14_w. destruct (fl =? -1); [lia|]. apply ZiUpdU.land_signed32; [exact RW| reflexivity]. }
  assert (W15 : 0 <= w15 (is_wbits s) < 2^32) by (unfold w15; destruct (is_wbits s =? 0); lia).
  unfold ZiRepP.isk_ranges in *. unfold sync14_fin. ZiReset2Rep.ir2p.
  unfold HEAD, SYNC, TYPE. ZiResetU.conj_map2 RG.
Qed.

Lemma isk_inv_fin : forall s fl S W, ZiRepP.isk_inv s S W -> (W <> 0 -> is_wbits s <> 0) -> ZiRepP.isk_inv (sync14_fin fl s) S W.
Proof.
  intros s fl S W (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8) KW. unfold ZiRepP.isk_inv, sync14_fin. ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
  split; [intros WNZ; unfold w15; rewrite (proj2 (Z.eqb_neq _ _) (KW WNZ)); exact (I5 WNZ)|].
  split; [exact I6|]. split; [exact I7| exact I8].
Qed.

(** srep_inf_at after the tail's six stores, from the cells as the stepper leaves them *)
Lemma srep_at_fin : forall (m3 mF : mem) L HA pv z3 s S W h (fl tin tout : Z) (a16 : word),
  ZiRepP.srep_inf_at m3 L HA pv z3 s S W h ->
  munch [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3 mF ->
  wmono psegs m3 mF ->
  (W <> 0 -> is_wbits s <> 0) ->
  -2^31 <= fl < 2^31 -> 0 <= tin < 2^64 -> 0 <= tout < 2^64 ->
  bv_unsigned a16 mod 2^32 = sync14_w fl s mod 2^32 ->
  rw_cells psegs mF (S + 8) [C4 (Z_to_bv 64 16191)] -> rw_cells psegs mF (S + 16) [C4 a16] ->
  rw_cells psegs mF (S + 28) [C4 (Z_to_bv 64 fl)] -> rw_cells psegs mF (S + 68) [C4 (Z_to_bv 64 (w15 (is_wbits s)))] ->
  rw_cells psegs mF (pv + 16) [C8 (Z_to_bv 64 tin)] -> rw_cells psegs mF (pv + 40) [C8 (Z_to_bv 64 tout)] ->
  ZiRepP.srep_inf_at mF L HA pv (ZIface.zs_set_total_in tin (ZIface.zs_set_total_out tout z3)) (sync14_fin fl s) S W h.
Proof.
  intros m3 mF L HA pv z3 s S W h fl tin tout a16 SAt MU WM KW FLR TIR TOR EA C8 C16 C28 C68 T16 T40.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & DT3 & AD3 & (ma & EMA & MS3) & _ & _ & _ & RAD & RDT & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agP _ m3 mF MU) as AGm.
  assert (W15R : 0 <= w15 (is_wbits s) < 2^32).
  { pose proof RG as RG0. unfold ZiRepP.isk_ranges in RG0. destruct RG0 as (_ & _ & _ & _ & _ & _ & _ & _ & RB & _).
    unfold w15. destruct (is_wbits s =? 0); lia. }
  (* the struct's new scalars as cells *)
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C8) as K8.
  pose proof (cell4_recast mF _ _ (sync14_w fl s) C16 EA) as K16.
  assert (K28 : MemRel.cell psegs mF (S + 28) 4 fl).
  { apply (cell4_recast mF _ _ fl C28). rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2^32 * 2^32). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia. }
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C68) as K68.
  rewrite !unsigned_lit in K8, K68 by (first [lia| (vm_compute; split; first [discriminate| reflexivity])]).
  (* the z_stream's cells the tail leaves: msg, data_type, adler *)
  assert (TRZ : forall A cs, rw_cells psegs m3 A cs -> pv + 48 <= A -> A + Z.of_nat (cells_size cs) <= pv + 112 ->
                  rw_cells psegs mF A cs).
  { intros A cs C HA1 HA2. eapply rw_cells_transport; [exact C| exact MU| exact WM|]. cbn [disjoint_from]. lia. }
  eapply srep_inf_at_updWP with (Wr := [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72);
                                        (pv + 16, pv + 24); (pv + 40, pv + 48)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| apply isk_ranges_fin; [exact RG| exact FLR]| apply isk_inv_fin; [exact IV| exact KW]].
  - intros x Hx. cbn [outside]. repeat split; nlia.
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). cbn [outside]. repeat split; nlia.
  - eapply (zsrep_updP m3 mF pv S z3 _ _ ZS AGm).
    + intros x Hx. cbn [outside]. repeat split; nlia.
    + exact T16.
    + exact T40.
    + exists ma. split; [exact EMA| apply TRZ; [exact MS3| lia| cbn [cells_size csize Nat.add]; lia]].
    + apply TRZ; [exact AD3| lia| cbn [cells_size csize Nat.add]; lia].
    + reflexivity.
    + exact TIR.
    + exact TOR.
    + exact RAD.
  - exact GZ.
  - unfold sync14_fin.
    eapply is6_fupdWP; [exact SC| lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia| exact AGm|].
    unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWP].
    try clear - K8 K16 K28 K68 S0 SHI APS PV0 PVH.   (* the field goals need only these; `try`: the full context otherwise *)
    fupdWP_go_n ltac:(first [exact K8| exact K16| exact K28| exact K68]).
Qed.

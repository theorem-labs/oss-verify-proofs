(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files):        's recipe (                 with               , md5         ) run on the P fa file ZdInit2P, its
   ranges located by content and its names converted by        's zdp_conv substitutions (                ).
          's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at zlib's own hooks;          ): deflateInit2_ LAYER C at zcalloc / zcfree, the assembly:
   ZcHkStmtP.deflateInit2_zcP (compress2's call: zalloc = zfree = opaque = 0 around junk, the model at req_zc, the
   stream represented by srep_def_h HK_ZC, the zc write set zdcX, the z_stream writable on both branches, no msg cell on
   failure).             's ZdInit2P.init2_ok, step for step, over the layers generic in the hook kind (ZdInitRawHzP,
   ZdInitLibHzP, ZdInitRepHzP, ZdInitRstHzP, ZdInitRsHzP, ZdInitModelHzP at za = zcalloc, zf = zcfree,
   hdr = ZdInitHookZcP.ZC_HDR = 0, X = ZcHookZaP.zc_X, req = req_zc) and the zc instances where the machine path or a
   per-kind walk differs: ZdInitRawZcP / ZdInitBadZcP (the install branch: strm->zalloc / zfree from the GOT),
   ZdInitHookZcP (unit-d: one zcalloc at the replay level; a denial leaves errno existential), ZdInitEndZcP (deflateEnd's
   zc walk), ZdInitFailZcP (its pointer view). Made from ZdInit2U by                  (                     ), then
   edited by hand where the statement differs. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcHookP ZcHookZaP ZcHkStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitModelP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRaw2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRawU.   (* image free: the names ZdInitRawP imports by name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdEndWalk1P ZdEndWalk1ZP ZdInitFailP ZdInitOkP ZdInitRstP ZdInitRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqInitU ZdDeqU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdReset2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdReset2RawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitCellP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawHzP ZdInitRaw2HzP ZdInitLibHzP ZdInitRepHzP ZdInitRstHzP ZdInitRsHzP ZdInitModelHzP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawZcP ZdInitBadZcP ZdInitHookZcP ZdInitEndZcP ZdInitFailZcP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiPostU.   (* r17 rider (       ): rdi_init, the post's dsk_rdi *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U ZdEndWalk1ZU.   (* image free: deflateEnd's replay names and bookkeeping (qualified only) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
(** zcalloc's header: none. The literal, not ZdInitHookZcP.ZC_HDR (= 0): an `unfold ZC_HDR` in one hypothesis must not
    split the atoms [oval_hz HZ o] that lia compares *)
#[local] Abbreviation HZ := 0%Z.

(** the zalloc requests, as products: rewritten by the RQ* equations in context (RQ1 from the start, RQW / RQH / RQB
    once the array sizes are bounded); [rqg] in the goal, [rqa] everywhere (only where the subgoal ends) *)
Ltac rqg := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R end.
Ltac rqa := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R in * end.
Ltac rq_in H := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R in H end.

(** lia after zcalloc's header and the zalloc request sizes are unfolded *)
Ltac hl := rqa; unfold ZdInitHookZcP.ZC_HDR in *; lia.

Lemma req_zc_small : forall i s, 0 <= i -> 0 <= s -> i * s < 2^32 -> req_zc i s = i * s.
Proof.
  intros i s I S L. unfold req_zc, ZIface.mul32, ZIface.wrap32.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. split; [nia| lia].
Qed.

Lemma zc_hdr0 : 0 <= HZ.
Proof. lia. Qed.

Lemma zc_X_img : forall a, ZcHookZaP.zc_X a -> AddrP.img_lo <= a < AddrP.img_hi.
Proof. intros a H. unfold ZcHookZaP.zc_X, PAEF_BLOCK in H. lia. Qed.

Lemma zcalloc_nz : bv_unsigned (Z_to_bv 64 AddrP.f_zcalloc) <> 0.
Proof. rewrite unsigned_lit by lia. lia. Qed.

Lemma zcfree_nz : bv_unsigned (Z_to_bv 64 AddrP.f_zcfree) <> 0.
Proof. rewrite unsigned_lit by lia. lia. Qed.

(** compress2's junk: the cells' lengths *)
Lemma zs_zc_lens : forall (m : mem) pv j0 j1,
  rw_cells psegs m pv [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1] ->
  length j0 = 64%nat /\ length j1 = 24%nat.
Proof.
  intros m pv j0 j1 [[WF _] _]. cbn in WF. tauto.
Qed.

Lemma wr_at_join_zc : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at psegs m a n1 -> wr_at psegs m (a + n1) n2 -> wr_at psegs m a (n1 + n2).
Proof.
  intros m a n1 n2 N1 N2 (A0 & A1 & W1) (B0 & B1 & W2). split; [lia|]. split; [lia|]. intros i Hi.
  destruct (Z_lt_le_dec i n1) as [L|L]; [apply W1; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply W2. lia.
Qed.

Lemma wr_at_sub_zc : forall (m : mem) a n a' n', wr_at psegs m a n -> a <= a' -> a' + n' <= a + n -> wr_at psegs m a' n'.
Proof.
  intros m a n a' n' (A0 & A1 & W) L1 L2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W. lia.
Qed.

(** srep_at with the gzhead pointer 0 holds for any gzhead table (ZdInitOkP.srep_at_HA at a hook kind) *)
Lemma srep_at_HA_hz : forall za zf hdr m L HA HA' pv z ds S p, ds_gzhead ds = 0 ->
  ZdRepP.srep_at_hz za zf hdr m L HA pv z ds S p 0 -> ZdRepP.srep_at_hz za zf hdr m L HA' pv z ds S p 0.
Proof.
  intros za zf hdr m L HA HA' pv z ds S p G (ZS & PS & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj SH (conj _ R)))))). rewrite G. unfold ZRepP.gzh_addr. reflexivity.
Qed.

(** the struct's cell lists cover its 5968 bytes, one lemma per list (ZdInit2U's) *)
(** zlib 1.4 (                 ; ZdInit2P's di_CB_unjoin / di_CB_join, copied: this text does not load ZdInit2P):
    two adjacent byte cells apart and together. P's deflateInit2_ zeroes `memset(S + 8, 0, 5960)`. *)
Lemma zc_CB_unjoin : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1; CB n2 l2] ->
  rw_cells psegs m a [CB n1 l1] /\ rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF & B) & W).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF, B, W.
  rewrite app_nil_r in B. rewrite Nat.add_0_r in W. destruct WF as (L1 & L2 & _).
  apply (proj1 (bytes_at_app psegs m a _ _)) in B. rewrite L1 in B. destruct B as (B1 & B2).
  pose proof W as (A0 & A1 & WA).
  split; (split; [split|]).
  - cbn [cells_wf cell_wf]. split; [exact L1 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B1.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi. apply WA. lia.
  - cbn [cells_wf cell_wf]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B2.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    replace (a + Z.of_nat n1 + i) with (a + (Z.of_nat n1 + i)) by lia. apply WA. lia.
Qed.

Lemma zc_CB_join : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1] -> rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegs m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Lemma di_s1_size : forall b pv wr wb9 ml, Z.of_nat (cells_size (ZdInitRawP.di_s1 b pv wr wb9 ml)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s2_size : forall b pv wr wb9 ml W, Z.of_nat (cells_size (ZdInitRawP.di_s2 b pv wr wb9 ml W)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s3_size : forall b pv wr wb9 ml W P, Z.of_nat (cells_size (ZdInitRawP.di_s3 b pv wr wb9 ml W P)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s4_size : forall b pv wr wb9 ml W P H, Z.of_nat (cells_size (ZdInitRawP.di_s4 b pv wr wb9 ml W P H)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

(*             's (ZdInit2U): the kernel unfolds dd_tick before anything else (the failure branch's Qed). Local. *)
Local Strategy expand [dd_tick].
Section Main.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc).
  Hypothesis ZAD : ZcHookZaP.zc_zalloc_denied.
  Hypothesis ZAG : ZcHookZaP.zc_zalloc_granted.
  Hypothesis ZFR : ZcHookP.zc_zfree_raw.

  (** init2_zc_afterB: a tail of init2_zc_ok's proof below (G08 text 1369884f l.497-1061: from the clear of the context the
      decision does not read, to the end of that block) as a named Section lemma (      Qed in the gate; init2_zc_ok calls it
      at the cut): the hypotheses the tail uses, in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma init2_zc_afterB :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (level : Z)
      (wb : Z)
      (ml : Z)
      (st0 : Z)
      (errv : word)
      (junk0 : list byte)
      (junk1 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (ERR : rw_cells psegs m RERRNO [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m)
      (URO : DP.Tr2.ArmStmtP.prelro_cells0 m)
      (ST : stk psegs m lo (bv_unsigned sp))
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 5 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (ZS : rw_cells psegs m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1])
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PVR : rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112)
      (PVBC : id ((exists b : block, In b LB /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (LR : - 2 ^ 31 <= level < 2 ^ 31)
      (WR : - 2 ^ 31 <= wb < 2 ^ 31)
      (MR : - 2 ^ 31 <= ml < 2 ^ 31)
      (SR : - 2 ^ 31 <= st0 < 2 ^ 31)
      (PVB : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (JL0 : length junk0 = 64%nat)
      (JL1 : length junk1 = 24%nat)
      (RQ1 : req_zc 1 5968 = 1 * 5968)
      (DB : Deflate.di_bad level Z_DEFLATED wb ml st0 = false),
    let Q : () * DS -> PState -> machine_state -> Prop := fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then ZdInitModelP.tk1 (d_alloc_n d) else ZdInitModelP.tk5 (d_alloc_n d)));;; ret (ZdInitModelP.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}) (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) pr.2) s' (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m' /\ wr_at psegs m' pv 112 /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31 /\ match os with | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds) /\ (forall HA : Z -> option Z, ZdRepP.srep_def_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds) /\ ds_gzhead ds = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms' in
    forall (LO0 : 0 <= lo)
      (NHX : forall a : Z, pv <= a < pv + 112 -> ~ ZcHookZaP.zc_X a)
      (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (PVI : pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv)
      (PVAB : pv + 112 <= ab)
      (MLR : 1 <= ml <= 9)
      (STR : 0 <= st0 <= 4)
      (DLR : 0 <= Deflate.di_level level <= 9)
      (DWR : 8 <= Deflate.di_wb wb <= 15)
      (W15 : -15 <= wb)
      (W8 : Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1)
      (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      (m1 : mem)
      (t1' : word)
      (a3' : word)
      (a7' : word)
      (MI1 : mem_inv psegs m1)
      (ST1 : stk psegs m1 lo (bv_unsigned sp + -80))
      (MU1 : munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM1 : wmono psegs m m1)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d)
      (ERR1 : rw_cells psegs m1 RERRNO [C4 errv])
      (AUX1 : rauxv_ok m1 ab)
      (HP1 : RHEAP st (LB ++ LBL) m1)
      (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m1)
      (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (q0 : bptr)
      (st2 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (FRa : bvmap 5 word)
      (fca : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A0 : Z)
      (b0 : byte)
      (b1 : byte)
      (b2 : byte)
      (b3 : byte)
      (b4 : byte)
      (b5 : byte)
      (b6 : byte)
      (b7 : byte)
      (bodyT : list byte)
      (FRM2 : frm0 fca)
      (SO2 : ps_so st2 = ps_so st)
      (S : Z)
      (ES : S = A0 + 0)
      (MI2 : mem_inv psegs m2)
      (ST2 : stk psegs m2 lo (bv_unsigned sp - 80))
      (RA1 : 0 < A0)
      (RA2 : A0 mod 16 = 0)
      (RA3 : 0 <= 1 * 5968)
      (RA4 : A0 + 1 * 5968 <= ATOP)
      (RA5 : id (A0 + 1 * 5968 <= AddrP.img_lo \/ AddrP.img_hi <= A0))
      (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (mz : mem)
      (body0 : list byte)
      (LEN0 : length body0 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D5 (Decimal.D9 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (HZ56 : init_u64 (ZdInitCellP.bor body0) 56 0 = 0)
      (SS0 : init_u32 (ZdInitCellP.bor body0) 172 0 = 0)
      (m3 : mem)
      (a4z' : word)
      (a5z' : word)
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp + -80))
      (FR3 : rw_cells psegs m3 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS3 : rw_cells psegs m3 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S))
      (DS3 : rw_cells psegs m3 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml))
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv2])
      (AUX3 : rauxv_ok m3 ab)
      (HP3 : RHEAP st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m3)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m3),
    let n : Z := d_alloc_n d in
    let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
    let WS : Z := 1 ≪ Deflate.di_wb9 wb in
    let HS : Z := 1 ≪ (ml + 7) in
    let LBS : Z := 1 ≪ (ml + 6) in
    let d1 : DS := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968) in
    let TL : list zev := if ZdInitModelP.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
    forall (WS0 : 0 < WS)
      (WS15 : WS <= 2 ^ 15)
      (HS0 : 0 < HS)
      (HS16 : HS <= 2 ^ 16)
      (LBS0 : 0 < LBS)
      (LBS15 : LBS <= 2 ^ 15)
      (RQW : req_zc WS 2 = WS * 2)
      (RQH : req_zc HS 2 = HS * 2)
      (RQB : req_zc LBS 4 = LBS * 4),
    forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> ps_so st5 = ps_so st -> aef_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) -> mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab -> rw_cells psegs m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegs m5 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) -> rw_cells psegs m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op) (ZdInitLibHzP.oval_hz 0 oh)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 ob (Z.to_nat (LBS * 4)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5 -> implM psegs (replayD raw_malloc raw_free TL (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2)) (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 ob)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB Q LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 n BIT WS HS LBS d1 TL WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        clear LBS15 HS16 WS15 RP3 HP3 AUX3 ERR3 AEF3 DS3 ZS3 FR3 ST3 MI3 RA3 ST2 MI2 SO2 FRM2
          RP1 HP1 AUX1 ERR1 AEF1 WM1 MU1 ST1 MI1 W8 W15 NHX LO0 PVB DB MR WR LR PVR ZS CFG FRM ST MI AUX ERR AEF HP.
        intros ow op oh ob st5 m5 errv5 FR5 fc5 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH BB FRM5 HP5 SO5 AEF5 MI5 ST5 ERR5 AUX5 FRa5 ZS5 DS5 OBW5 OBP5 OBH5 OBB5 RP5.
        (* the ticks; the five new blocks, as the table and the heap list have them *)
        assert (B0n : BIT n = false) by exact B0.
        assert (TK1 : ZdInitModelP.tk1 n = n + 1) by (unfold ZdInitModelP.tk1; apply m32_small; lia).
        assert (TK2 : ZdInitModelP.tk2 n = n + 2) by (unfold ZdInitModelP.tk2; rewrite TK1, m32_small by lia; try lia).
        assert (TK3 : ZdInitModelP.tk3 n = n + 3) by (unfold ZdInitModelP.tk3; rewrite TK2, m32_small by lia; try lia).
        assert (TK4 : ZdInitModelP.tk4 n = n + 4) by (unfold ZdInitModelP.tk4; rewrite TK3, m32_small by lia; try lia).
        assert (TK5 : ZdInitModelP.tk5 n = n + 5) by (unfold ZdInitModelP.tk5; rewrite TK4, m32_small by lia; try lia).
        set (NB := ZdInitFailP.nb5 ow op oh ob n q0 (req_zc WS 2) (req_zc HS 2) (req_zc LBS 4) (req_zc 1 5968)).
        set (NL := ZdInitFailP.nl5 ow op oh ob q0 A0 (req_zc WS 2) (req_zc HS 2) (req_zc LBS 4) (req_zc 1 5968)).
        assert (ED5 : ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
                        (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))
                        (ZdInitModelP.tk4 n) ob (req_zc LBS 4) = sd_blocks d (NB ++ d_blocks d)).
        { unfold d1, ZdInitHookZcP.d_grant. rewrite !ZdInitFailP.dgo_sd, TK1, TK2, TK3, TK4.
          unfold NB, ZdInitFailP.nb5. rewrite <- !app_assoc. reflexivity. }
        rewrite ED5.
        assert (HP5' : RHEAP st5 (NL ++ LB ++ LBL) m5) by (unfold NL, ZdInitFailP.nl5; rewrite <- !app_assoc; exact HP5).
        assert (INS : In (q0, A0, req_zc 1 5968) (NL ++ LB ++ LBL))
          by (apply in_or_app; left; unfold NL; apply ZdInitFailP.nl5_in_s).
        (* each outcome: denied (pointer 0) or a block of the list *)
        assert (COW : (ZdInitLibP.isnone ow = true /\ ZdInitLibHzP.oval_hz HZ ow = 0)
                     \/ (ZdInitLibP.isnone ow = false /\ ZdInitHookZcP.ZC_HDR < ZdInitLibHzP.oval_hz HZ ow
                         /\ ZdInitLibHzP.oval_hz HZ ow - ZdInitHookZcP.ZC_HDR + req_zc WS 2 <= ATOP)).
        { eapply (ZdInitLibHzP.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_w; exact E. }
        assert (COP : (ZdInitLibP.isnone op = true /\ ZdInitLibHzP.oval_hz HZ op = 0)
                     \/ (ZdInitLibP.isnone op = false /\ ZdInitHookZcP.ZC_HDR < ZdInitLibHzP.oval_hz HZ op
                         /\ ZdInitLibHzP.oval_hz HZ op - ZdInitHookZcP.ZC_HDR + req_zc WS 2 <= ATOP)).
        { eapply (ZdInitLibHzP.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_p; exact E. }
        assert (COH : (ZdInitLibP.isnone oh = true /\ ZdInitLibHzP.oval_hz HZ oh = 0)
                     \/ (ZdInitLibP.isnone oh = false /\ ZdInitHookZcP.ZC_HDR < ZdInitLibHzP.oval_hz HZ oh
                         /\ ZdInitLibHzP.oval_hz HZ oh - ZdInitHookZcP.ZC_HDR + req_zc HS 2 <= ATOP)).
        { eapply (ZdInitLibHzP.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_h; exact E. }
        assert (COB : (ZdInitLibP.isnone ob = true /\ ZdInitLibHzP.oval_hz HZ ob = 0)
                     \/ (ZdInitLibP.isnone ob = false /\ ZdInitHookZcP.ZC_HDR < ZdInitLibHzP.oval_hz HZ ob
                         /\ ZdInitLibHzP.oval_hz HZ ob - ZdInitHookZcP.ZC_HDR + req_zc LBS 4 <= ATOP)).
        { eapply (ZdInitLibHzP.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_b; exact E. }
        assert (OVB : 0 <= ZdInitLibHzP.oval_hz HZ ow < 2^47 /\ 0 <= ZdInitLibHzP.oval_hz HZ op < 2^47 /\ 0 <= ZdInitLibHzP.oval_hz HZ oh < 2^47
                      /\ 0 <= ZdInitLibHzP.oval_hz HZ ob < 2^47).
        { (*           (     step 2): each pointer's bound from its own case split and ATOP_hi (2 + 2 + 2 + 2 cases, not 16) *)
          clear - COW COP COH COB AH RQW RQH RQB WS0 HS0 LBS0. rqa; unfold ZdInitHookZcP.ZC_HDR in *.
          refine (conj _ (conj _ (conj _ _)));
            [destruct COW as [(_ & W0)|(_ & W1 & W2)]| destruct COP as [(_ & P0)|(_ & P1 & P2)]
            | destruct COH as [(_ & H0)|(_ & H1 & H2)]| destruct COB as [(_ & B0')|(_ & B1 & B2)]]; lia. }
        (* the cases as implications (lia splits every disjunction in the context: keep the four out of it) *)
        assert (ZNW : ZdInitLibHzP.oval_hz HZ ow = 0 -> ZdInitLibP.isnone ow = true)
          by (destruct COW as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcP.ZC_HDR in X; lia]).
        assert (ZNP : ZdInitLibHzP.oval_hz HZ op = 0 -> ZdInitLibP.isnone op = true)
          by (destruct COP as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcP.ZC_HDR in X; lia]).
        assert (ZNH : ZdInitLibHzP.oval_hz HZ oh = 0 -> ZdInitLibP.isnone oh = true)
          by (destruct COH as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcP.ZC_HDR in X; lia]).
        assert (ZNB : ZdInitLibHzP.oval_hz HZ ob = 0 -> ZdInitLibP.isnone ob = true)
          by (destruct COB as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcP.ZC_HDR in X; lia]).
        assert (NZW : ZdInitLibHzP.oval_hz HZ ow <> 0 -> ZdInitLibP.isnone ow = false)
          by (destruct COW as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZP : ZdInitLibHzP.oval_hz HZ op <> 0 -> ZdInitLibP.isnone op = false)
          by (destruct COP as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZH : ZdInitLibHzP.oval_hz HZ oh <> 0 -> ZdInitLibP.isnone oh = false)
          by (destruct COH as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZB : ZdInitLibHzP.oval_hz HZ ob <> 0 -> ZdInitLibP.isnone ob = false)
          by (destruct COB as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        clear COW COP COH COB.
        (* the relro data the failure tail reads, untouched since the image *)
        assert (ZE5 : ro_cells psegs m5 AddrP.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrP.d_z_errmsg)]).
        { eapply ZdInitLibP.rpres_ro_cells; [exact RP5| | |].
          - apply ZdInitLibP.ro_C8_pristine'; [exact URO| vm_compute; reflexivity| unfold DP.RDriver_iface.PRELRO_LO; lia
                                             | unfold DP.RDriver_iface.PRELRO_HI; lia].
          - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - cbn. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE. intros a Ha [X|X]; [try unfold id in PVI; lia| unfold PAEF_BLOCK in X; lia]. }
        assert (ZM5 : ro_cells psegs m5 (addr! (AddrP.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)]).
        { eapply ZdInitLibP.rpres_ro_cells; [exact RP5| | |].
          - apply ZdInitLibP.ro_C8_pristine'; [exact URO| vm_compute; reflexivity| unfold DP.RDriver_iface.PRELRO_LO; lia
                                             | unfold DP.RDriver_iface.PRELRO_HI; lia].
          - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - cbn. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE. intros a Ha [X|X]; [try unfold id in PVI; lia| unfold PAEF_BLOCK in X; lia]. }
        (* + 0x24c: the four tests; the failure tail to deflateEnd, or the frame released to deflateReset *)
        apply implM_prefix'.
        eapply (ZdInitRaw2HzP.init2_seg5_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 _ m5 FR5 fc5) with (sp := sp) (lo := lo) (pv := pv) (S := S)
          (W := ZdInitLibHzP.oval_hz HZ ow) (P := ZdInitLibHzP.oval_hz HZ op) (H := ZdInitLibHzP.oval_hz HZ oh) (B := ZdInitLibHzP.oval_hz HZ ob);
          [exact MI5| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST5| clear - LOSP; lia| exact FRa5
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS5| exact DS5
          | exact MLR| exact WB9| clear - OVB; lia| clear - OVB; lia| clear - OVB; lia| clear - OVB; lia| clear - OVB; lia| exact PVI| clear - ES RA5; unfold id in RA5; lia| exact ZE5| exact ZM5| | ].
        - (* a NULL among the four: deflateEnd frees what was granted; Z_MEM_ERROR *)
          intros mF MIF STF FRF ZSF DSF MUF WMF NUL a2x a3x.
          apply evt_done.
          assert (ANY : (ZdInitLibP.isnone ow || ZdInitLibP.isnone op || ZdInitLibP.isnone oh || ZdInitLibP.isnone ob)%bool = true).
          { destruct NUL as [E|[E|[E|E]]]; [rewrite (ZNW E)| rewrite (ZNP E)| rewrite (ZNH E)| rewrite (ZNB E)];
              rewrite ?orb_true_r; reflexivity. }
          clear NUL.
          (* the model's failure state: its frees are the five new entries *)
          destruct (ZdInitFailP.dsF_fields G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as (DSTAT & DSELF & DWIN & DPRV & DHD & DPB).
          rewrite BW, TK1 in DWIN. rewrite BP, TK2 in DPRV. rewrite BH, TK3 in DHD. rewrite BB, TK4 in DPB.
          pose proof (ZdInitFailP.dsF_check G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as DCHK.
          pose proof (ZdInitFailP.de_frees_dsF G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as EF.
          rewrite BW, BP, BH, BB, TK1, TK2, TK3, TK4 in EF.
          set (DF := ZdInitFailP.dsF G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) in *.
          assert (EF' : ZdEndWalk1ZU.de_frees DF = map fst NB)
            by (change (ZdEndWalk1ZU.de_frees DF) with (ZdEndWalk1U.de_frees DF); rewrite EF; unfold NB; rewrite ZdInitFailP.nb5_keys; reflexivity).
          unfold TL, ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY.
          match goal with |- implM _ (replayD _ _ ?LOG _) _ _ _ => replace LOG with (map ZF (ZdEndWalk1ZU.de_frees DF)) end.
          2: { rewrite EF'. unfold NB. rewrite ZdInitFailP.nb5_keys, !map_app, !ZdEndWalk1ZU.map_ZF_oblk, TK1, TK2, TK3, TK4.
               reflexivity. }
          (* the library's state and the client bytes across the failure stores (the struct's status, strm->msg) *)
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) m5 mF _ errv5 ab _ HP5' AEF5 ERR5 AUX5 MUF WMF)
            as (AEFF & ERRF & AUXF & HPF).
          { constructor; [|constructor; [|constructor]].
            - right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg. split; [exact INS| lia].
            - destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
                split; [apply in_or_app; right; apply in_or_app; left; exact Hb| clear - B1 B2; lia]| left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]. }
          assert (RPF : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m5 mF).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) m5 mF (bv_unsigned sp) lo);
              [exact HP5'| exact MUF| exact WMF| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                          split; [unfold NL; apply ZdInitFailP.nl5_in_s| lia]|].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }
          destruct (ZdInitLibHzP.zs_fail_parts_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 mF pv S ZSF) as (MSGF & ZS4F).
          pose proof (ZdInitLibP.di_s5_size body0 pv 666 (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz HZ ow)
                        (ZdInitLibHzP.oval_hz HZ op) (ZdInitLibHzP.oval_hz HZ oh) (ZdInitLibHzP.oval_hz HZ ob)) as SZ5.
          assert (SN : 0 <= S) by lia.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 0 pv DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C00.
          rewrite Z.add_0_r in C00.
          pose proof (ZdInitLibP.sub_C4 mF S 5968 _ 8 666 DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C08.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 16 (ZdInitLibHzP.oval_hz HZ ob) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C16.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 96 (ZdInitLibHzP.oval_hz HZ ow) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C96.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 112 (ZdInitLibHzP.oval_hz HZ op) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C112.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 120 (ZdInitLibHzP.oval_hz HZ oh) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C120.
          (* deflateEnd on the model's failure state *)
          eapply (ZdInitEndZcP.dend_replay_zc ZFR) with (LB := LB) (LBL := NL ++ LBL) (lo := lo) (ab := ab) (errv := errv5)
            (ds := DF) (pv := pv) (S := S) (opq := 0) (PB := ZdInitLibHzP.oval_hz HZ ob) (HD := ZdInitLibHzP.oval_hz HZ oh)
            (PR := ZdInitLibHzP.oval_hz HZ op) (WN := ZdInitLibHzP.oval_hz HZ ow).
          + eapply RHEAP_perm; [exact HPF| apply Permutation_app_swap_app].
          + rewrite d_blocks_sd. apply lbl_rel_app; [unfold NB, NL; apply ZdInitFailP.nb5_rel| exact LBL0].
          + rewrite d_blocks_sd. unfold NB. apply ZdInitFailP.nb5_nodup_app; [exact AN0| exact IDS].
          + exact ERRF.
          + exact AUXF.
          + exact MIF.
          + rewrite USP. replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia. exact STF.
          + exact ATL.
          + rewrite USP. unfold ZdEndWalk1ZP.DE_STACK_P. lia.
          + rewrite USP. lia.
          + exact AB.
          + exact TP.
          + exact ZS4F.
          + exact PV0.
          + lia.
          + exact PV8.
          + rewrite USP. destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; split; [exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          + exact PVAB.
          + clear - PVA ATL LOSP USP. unfold id in PVA. try rewrite USP. lia.
          + exact C00.
          + rewrite DSTAT. exact C08.
          + exact C16.
          + exact C96.
          + exact C112.
          + exact C120.
          + lia.
          + lia.
          + rewrite ES. Z.div_mod_to_equations. lia.
          + exact DCHK.
          + rewrite DSTAT. unfold FINISH_STATE. lia.
          + exists (q0, A0, req_zc 1 5968). rewrite d_blocks_sd, DSELF.
            split; [unfold NB, NL; apply ZdInitFailP.nb5_self; exact AN0|].
            cbn [blk_addr blk_size fst snd]. rqg; unfold ZdInitHookZcP.ZC_HDR. split; lia.
          + rewrite d_blocks_sd, DPB. unfold NB, NL. apply ZdInitFailZcP.nb5_dptr_b_zc; try exact AN0.
          + rewrite d_blocks_sd, DHD. unfold NB, NL. apply ZdInitFailZcP.nb5_dptr_h_zc; try exact AN0.
          + rewrite d_blocks_sd, DPRV. unfold NB, NL. apply ZdInitFailZcP.nb5_dptr_p_zc; try exact AN0.
          + rewrite d_blocks_sd, DWIN. unfold NB, NL. apply ZdInitFailZcP.nb5_dptr_w_zc; try exact AN0.
          + rewrite EF'. unfold NB. apply ZdInitFailP.nb5_nodup; try exact AN0.
          + (* deflateEnd returned: deflateInit2_'s epilogue with Z_MEM_ERROR *)
            intros stk mk t0k t1k t2k a1k a2k a3k a4k a5k a6k a7k t3k t4k t5k t6k HPk SOk MIk STk ERRk AUXk ZSk RPk.
            rewrite d_blocks_sd, EF' in HPk, RPk |- *.
            destruct (ZdInitFailP.front_rems NB NL (d_blocks d) LBL ltac:(unfold NB, NL; apply ZdInitFailP.nb5_rel))
              as (EBR & ELR).
            rewrite ELR in HPk, RPk. rewrite EBR. rewrite USP in STk, RPk.
            replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x304))))
              with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x304))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
            assert (FRk : rw_cells psegs mk (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
            { eapply rpres_rw_cells; [exact RPk| exact FRF| left; lia|].
              unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. unfold id in PVA. lia. }
            eapply evt_cut.
            { eapply (ZdInitRaw2P.init2_seg6 mk FR5 fc5) with (sp := sp) (lo := lo);
                [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact STk| lia| exact FRk]. }
            intros ms6 (E6 & ST6). subst ms6. apply evt_done.
            unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
            apply implM_modify_ret'. apply evt_done.
            unfold ZdInitModelP.di_res. rewrite B0n. cbv beta iota zeta.
            unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY. cbv beta iota zeta.
            (*          's cells across deflateEnd's hook calls (client statics) *)
            destruct AEFF as (ARF & NCF & ELF & (restF & RL1 & EXTF)). unfold dd_tick in *.
            unfold PAEF_BLOCK, PAEF_EXT in ARF, NCF, ELF, EXTF.
            assert (AR6 : rw_cells psegs mk (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
              by (eapply rpres_rw_cells; [exact RPk| exact ARF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; clear - Ha HX PVI; lia]).
            match type of NCF with rw_cells _ _ ?X ?cs => assert (NC6 : rw_cells psegs mk X cs)
              by (eapply rpres_rw_cells; [exact RPk| exact NCF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; clear - Ha HX PVI; lia]) end.
            match type of ELF with rw_cells _ _ ?X ?cs => assert (EL6 : rw_cells psegs mk X cs)
              by (eapply rpres_rw_cells; [exact RPk| exact ELF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; clear - Ha HX PVI; lia]) end.
            match type of EXTF with rw_cells _ _ ?X ?cs => assert (EXT6 : rw_cells psegs mk X cs)
              by (eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096); [reflexivity| exact RPk| exact EXTF
                  | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| intros a Ha HX; cbv beta in HX; clear - Ha HX PVI; lia]) end.
            clear ARF NCF ELF EXTF.
            do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
            split; [reflexivity|]. split; [exact FRM5|].
            split; [rewrite ?sd_blocks_sd_blocks, ?d_alloc_n_sd; cbn [app]; reflexivity|].
            split; [rewrite d_alloc_n_sd, TK5; lia|].
            split; [intros b []|]. split; [constructor|].
            split; [exact I|].
            split; [cbn [app]; exact HPk|].
            split; [rewrite SOk; exact SO5|].
            split.
            { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
              split; [exact AR6|]. split; [exact NC6|]. split; [exact EL6|]. exists restF. split; [exact RL1| exact EXT6]. }
            split; [exact MIk|]. split; [exact ST6|]. split; [exact ERRk|]. split; [exact AUXk|].
            split.
            { eapply rpres_trans; [exact RP5|]. eapply rpres_trans; [exact RPF|].
              eapply rpres_weaken; [exact RPk| clear - LOSP; lia| intros b Hb; exact Hb
                                   | intros a Xa; cbv beta in Xa; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left; clear - Xa; lia]. }
            (* the z_stream's 112 bytes: its cells at mF, kept by deflateEnd but the state cell, which it stores *)
            split.
            { assert (WF : wr_at psegs mF pv 112)
                by (eapply rw_cells_wr_at; [exact ZSF| unfold ZdInitRawHzP.zs_fail_hz; simpl_sizes; lia]).
              assert (RZ : forall A k, pv <= A -> A + k <= pv + 112 -> rclient_range (LB ++ LBL) (bv_unsigned sp - 80) A k).
              { intros A k HA1 HA2. destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                  [right; right; exists b; split; [apply in_or_app; left; exact Hb| clear - B1 B2 HA1 HA2; lia]
                  | left; clear - PF1 PF2 HA1 HA2; lia]. }
              (*           (     step 2): the pieces' bounds read pv alone; deflateEnd's store set is [pv + 56, pv + 64) *)
              change 112 with (56 + 8 + 48). apply wr_at_join_zc; [lia| lia| |].
              - apply wr_at_join_zc; [lia| lia| |].
                + eapply rpres_wr_at; [exact RPk| eapply (wr_at_sub_zc mF pv 112); [exact WF| clear - WF; lia| clear - WF; lia]
                                      | apply RZ; clear - WF; lia| intros a Ha HX; cbv beta in HX; clear - Ha HX; lia].
                + eapply rw_cells_wr_at; [exact ZSk| unfold ZiEndWalkP.zs4_cells; simpl_sizes; lia].
              - eapply rpres_wr_at; [exact RPk| eapply (wr_at_sub_zc mF pv 112); [exact WF| clear - WF; lia| clear - WF; lia]
                                    | apply RZ; clear - WF; lia| intros a Ha HX; cbv beta in HX; clear - Ha HX; lia]. }
            split; [cbn [zr_rc zret_of_cs]; unfold Z_MEM_ERROR; lia|].
            split; [cbn [zr_rc zret_of_cs]; unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity| reflexivity].
        - (* all four granted: the frame released, deflateReset's tail call *)
          intros mO a1o a2o a3o MIO STO ZSO DSO MUO WMO NW NP NH NBz.
          pose proof (NZW NW) as IW. pose proof (NZP NP) as IP. pose proof (NZH NH) as IH. pose proof (NZB NBz) as IB.
          clear ZNW ZNP ZNH ZNB NZW NZP NZH NZB.
          destruct ow as [[[qW Aw] bW]|]; [|discriminate IW].
          destruct op as [[[qP Ap] bP]|]; [|discriminate IP].
          destruct oh as [[[qH Ah] bH]|]; [|discriminate IH].
          destruct ob as [[[qB Ab] bB]|]; [|discriminate IB].
          clear IW IP IH IB NW NP NH NBz.
          cbn [ZdInitLibP.isnone ZdInitLibHzP.oval_hz ZdInitLibHzP.obody_hz ZdInitLibP.oblkI] in BW, BP, BH, BB, OBW5, OBP5, OBH5, OBB5,
            OVB, HP5 |- *.
          assert (NLE : NL = [(qB, Ab, req_zc LBS 4); (qH, Ah, req_zc HS 2); (qP, Ap, req_zc WS 2); (qW, Aw, req_zc WS 2);
                              (q0, A0, req_zc 1 5968)]) by (unfold NL; apply ZdInitFailP.nl5_all).
          pose proof (ZdInitFailP.nb5_all qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 A0 (req_zc WS 2) (req_zc HS 2)
                        (req_zc LBS 4) (req_zc 1 5968) (d_blocks d) LBL AN0) as LK.
          cbv zeta in LK. fold NB NL in LK. destruct LK as (LKS & LKW & LKP & LKH & LKB).
          assert (WRR : 0 <= Deflate.di_wrap wb <= 2)
            by (unfold Deflate.di_wrap; destruct (wb <? 0); [|destruct (15 <? wb)]; lia).
          (* the four blocks' ranges *)
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qW, Aw, req_zc WS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; right; left; reflexivity)) as (RW1 & RW2 & RW3 & RW4 & RW5).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qP, Ap, req_zc WS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; left; reflexivity)) as (RP1' & RP2'' & RP3' & RP4' & RP5').
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qH, Ah, req_zc HS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; left; reflexivity)) as (RH1 & RH2 & RH3 & RH4 & RH5).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qB, Ab, req_zc LBS 4) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; left; reflexivity)) as (RB1 & RB2 & RB3 & RB4 & RB5).
          cbn [blk_addr blk_size fst snd] in RW1, RW2, RW3, RW4, RW5, RP1', RP2'', RP3', RP4', RP5', RH1, RH2, RH3, RH4, RH5,
            RB1, RB2, RB3, RB4, RB5.
          rq_in RW3; rq_in RW4; rq_in RW5; rq_in RP3'; rq_in RP4'; rq_in RP5'; rq_in RH3; rq_in RH4; rq_in RH5;
            rq_in RB3; rq_in RB4; rq_in RB5.
          (* srep_def r14: the struct and the four arrays outside the image (positive when below it) *)
          assert (IMG : id (((0 < S /\ S + 5968 <= AddrP.img_lo) \/ AddrP.img_hi <= S)
                        /\ ((0 < Aw + ZdInitHookZcP.ZC_HDR /\ Aw + ZdInitHookZcP.ZC_HDR + 2 * Z.shiftl 1 (Deflate.di_wb9 wb) <= AddrP.img_lo)
                            \/ AddrP.img_hi <= Aw + ZdInitHookZcP.ZC_HDR)
                        /\ ((0 < Ap + ZdInitHookZcP.ZC_HDR /\ Ap + ZdInitHookZcP.ZC_HDR + 2 * Z.shiftl 1 (Deflate.di_wb9 wb) <= AddrP.img_lo)
                            \/ AddrP.img_hi <= Ap + ZdInitHookZcP.ZC_HDR)
                        /\ ((0 < Ah + ZdInitHookZcP.ZC_HDR /\ Ah + ZdInitHookZcP.ZC_HDR + 2 * Z.shiftl 1 (ml + 7) <= AddrP.img_lo)
                            \/ AddrP.img_hi <= Ah + ZdInitHookZcP.ZC_HDR)
                        /\ ((0 < Ab + ZdInitHookZcP.ZC_HDR /\ Ab + ZdInitHookZcP.ZC_HDR + Z.shiftl 1 (ml + 6) * 4 <= AddrP.img_lo)
                            \/ AddrP.img_hi <= Ab + ZdInitHookZcP.ZC_HDR))).
          { unfold id, ZdInitHookZcP.ZC_HDR, WS, HS, LBS in *.
            refine (conj _ (conj _ (conj _ (conj _ _))));
              [clear - ES RA1 RA5; lia| clear - RW1 RW5; lia| clear - RP1' RP5'; lia| clear - RH1 RH5; lia
              | clear - RB1 RB5; lia]. }
          (* srep_def r14b: the five blocks themselves outside the image *)
          assert (BO5 : id (ZdRepP.blk_out (q0, A0, req_zc 1 5968) /\ ZdRepP.blk_out (qW, Aw, req_zc WS 2)
                            /\ ZdRepP.blk_out (qP, Ap, req_zc WS 2) /\ ZdRepP.blk_out (qH, Ah, req_zc HS 2)
                            /\ ZdRepP.blk_out (qB, Ab, req_zc LBS 4))).
          { unfold id, ZdRepP.blk_out. cbn [blk_addr blk_size fst snd]. rqg.
            refine (conj _ (conj _ (conj _ (conj _ _))));
              [clear - RA1 RA5; unfold id in RA5; lia| clear - RW1 RW5; lia| clear - RP1' RP5'; lia| clear - RH1 RH5; lia
              | clear - RB1 RB5; lia]. }
          clear RW5 RP5' RH5 RB5.
          (* the grants' bytes across seg5's stores (the struct, strm->msg: other blocks) *)
          assert (FWO : Forall (fun iv : Z * Z => (exists b, In b ((q0, A0, req_zc 1 5968) :: LB ++ LBL) /\ blk_addr b <= fst iv
                                                   /\ snd iv <= blk_addr b + blk_size b) \/ ATOP <= fst iv)
                          [(S, S + 5968); (pv + 48, pv + 56)]).
          { constructor; [left; exists (q0, A0, req_zc 1 5968); cbn [blk_addr blk_size fst snd]; rqg;
                          split; [left; reflexivity| clear - ES; lia]|].
            constructor; [destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                          [left; exists b; cbn [fst snd]; split; [right; apply in_or_app; left; exact Hb| clear - B1 B2; lia]
                          | right; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]| constructor]. }
          assert (HP5s : RHEAP st5 ([(qB, Ab, req_zc LBS 4); (qH, Ah, req_zc HS 2); (qP, Ap, req_zc WS 2); (qW, Aw, req_zc WS 2)]
                                   ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5) by exact HP5.
          assert (OBWO : ZdInitLibHzP.obody_hz HZ mO (Some (qW, Aw, bW)) (Z.to_nat (WS * 2))).
          { eapply (ZdInitLibHzP.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBW5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; right; right; left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          assert (OBPO : ZdInitLibHzP.obody_hz HZ mO (Some (qP, Ap, bP)) (Z.to_nat (WS * 2))).
          { eapply (ZdInitLibHzP.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBP5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; right; left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          assert (OBHO : ZdInitLibHzP.obody_hz HZ mO (Some (qH, Ah, bH)) (Z.to_nat (HS * 2))).
          { eapply (ZdInitLibHzP.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBH5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          assert (OBBO : ZdInitLibHzP.obody_hz HZ mO (Some (qB, Ab, bB)) (Z.to_nat (LBS * 4))).
          { eapply (ZdInitLibHzP.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBB5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          cbn [ZdInitLibHzP.obody_hz] in OBWO, OBPO, OBHO, OBBO.
          destruct OBWO as (CWO & LWO), OBPO as (CPO & LPO), OBHO as (CHO & LHO), OBBO as (CBO & LBO).
          clear OBW5 OBP5 OBH5 OBB5 FWO HP5s.
          (* the library's state and the client bytes at mO *)
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) m5 mO _ errv5 ab _ HP5' AEF5 ERR5 AUX5 MUO WMO)
            as (AEFO & ERRO & AUXO & HPO).
          { constructor; [|constructor; [|constructor]].
            - right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
              split; [exact INS| clear - ES; lia].
            - destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
                split; [apply in_or_app; right; apply in_or_app; left; exact Hb| clear - B1 B2; lia]| left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]. }
          assert (RPO : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m5 mO).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) m5 mO (bv_unsigned sp) lo);
              [exact HP5'| exact MUO| exact WMO| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                          split; [exact (ZdInitFailP.nl5_in_s _ _ _ _ _ _ _ _ _ _)| clear - ES; lia]|].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left;
                          clear - Ha; lia| constructor]. }
          assert (CTO : ro_cells psegs mO AddrP.d_configuration_table [CB 160 ZdReset2RawP.cfg_tab_bytes]).
          { assert (RCT : rclient_range (LB ++ LBL) (bv_unsigned sp) AddrP.d_configuration_table 160)
              by (right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia).
            assert (XCT : forall a, AddrP.d_configuration_table <= a < AddrP.d_configuration_table + 160 -> ~ ZcHkStmtP.zdcX pv a)
              by (unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; intros a Ha [X|X]; [try unfold id in PVI; clear - Ha X PVI; lia| unfold PAEF_BLOCK in X; clear - Ha X; lia]).
            eapply ZdInitLibP.rpres_ro_cells; [exact RPO| | exact RCT| exact XCT].
            eapply ZdInitLibP.rpres_ro_cells; [exact RP5| exact (ZdReset2P.cfg_tab_cells m URO)| exact RCT| exact XCT]. }
          (* the twin of the state deflateInit2_ hands to deflateReset *)
          set (L5 := bmap (NB ++ d_blocks d) (NL ++ LBL)).
          set (TW := ZdInitRepP.twinI body0 bW bP bH bB (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                       (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (Deflate.cs_init ZdInitOkP.zc0)
                       (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0 (Ab + ZdInitHookZcP.ZC_HDR)).
          assert (SR0 : ZdInitRstHzP.srep_atI0_hz AddrP.f_zcalloc AddrP.f_zcfree HZ mO L5 (fun _ => None) pv zstrm0 TW S (DSLayout.DSP pv (Aw + ZdInitHookZcP.ZC_HDR) (Ap + ZdInitHookZcP.ZC_HDR)
                                                                      (Ah + ZdInitHookZcP.ZC_HDR) (Ab + ZdInitHookZcP.ZC_HDR)) 0).
          { unfold WS, HS, LBS in *.
            eapply (ZdInitRepHzP.init_srepI0_hz AddrP.f_zcalloc AddrP.f_zcfree HZ junk0 junk1 JL0 JL1 mO L5 (fun _ => None) S body0 bW bP bH bB);
              [exact ZSO| exact DSO| exact LEN0| exact HZ56| exact CWO| exact LWO| clear - WS0; rewrite Z2Nat.id by lia; lia
              | exact CPO| exact LPO| clear - WS0; rewrite Z2Nat.id by lia; lia
              | exact CHO| exact LHO| clear - HS0; rewrite Z2Nat.id by lia; lia
              | exact CBO| exact LBO| clear - LBS0; rewrite Z2Nat.id by lia; lia
              | exact WRR| exact WB9| exact MLR| exact DLR| exact PV0| exact PV8| clear - PVAB AB; lia| clear - ES RA1; lia
              | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia
              (*           (     step 2): each 2^47 bound from its block's range (RA4 / RW4 / RP4' / RH4 / RB4) and ATOP_hi alone,
                 not `hl` (a rewrite in every hypothesis, then lia over the whole context) *)
              | exact (proj1 IMG)| clear - ES RA4 AH; lia
              | exact (proj1 (proj2 IMG))| clear - RW4 AH; unfold ZdInitHookZcP.ZC_HDR; lia
              | exact (proj1 (proj2 (proj2 IMG)))| clear - RP4' AH; unfold ZdInitHookZcP.ZC_HDR; lia
              | exact (proj1 (proj2 (proj2 (proj2 IMG))))| clear - RH4 AH; unfold ZdInitHookZcP.ZC_HDR; lia
              | exact (proj2 (proj2 (proj2 (proj2 IMG))))| clear - RB4 AH; unfold ZdInitHookZcP.ZC_HDR; lia
              | clear - RP2''; unfold ZdInitHookZcP.ZC_HDR; Z.div_mod_to_equations; lia| clear - RH2; unfold ZdInitHookZcP.ZC_HDR; Z.div_mod_to_equations; lia| |].
            - (* the five blocks, as the table names them *)
              fold TW. unfold ZdRepP.dsk_blocks_hz, ZdRepP.sgrant_at_hz.
              change (ds_self_blk TW) with (Z.to_N n).
              change (ds_window_blk TW) with (Some (Z.to_N (ZdInitModelP.tk1 n))).
              change (ds_prev_blk TW) with (Some (Z.to_N (ZdInitModelP.tk2 n))).
              change (ds_head_blk TW) with (Some (Z.to_N (ZdInitModelP.tk3 n))).
              change (ds_pending_buf_blk TW) with (Some (Z.to_N (ZdInitModelP.tk4 n))).
              change (arr_len (ds_window TW)) with (2 * Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_prev TW)) with (Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_head TW)) with (Z.shiftl 1 (ml + 7)).
              change (arr_len (ds_pending_buf TW)) with (Z.shiftl 1 (ml + 6) * 4).
              cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
              split.
              { exists (q0, A0, req_zc 1 5968). split; [exact LKS|]. cbn [blk_addr blk_size fst snd].
                rqg; unfold ZdInitHookZcP.ZC_HDR, DS6p.ds6p_SIZE. clear - ES. split; lia. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk1 n)). split; [reflexivity|]. exists (qW, Aw, req_zc WS 2).
                rewrite TK1. split; [exact LKW|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk2 n)). split; [reflexivity|]. exists (qP, Ap, req_zc WS 2).
                rewrite TK2. split; [exact LKP|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk3 n)). split; [reflexivity|]. exists (qH, Ah, req_zc HS 2).
                rewrite TK3. split; [exact LKH|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk4 n)). split; [reflexivity|]. exists (qB, Ab, req_zc LBS 4).
                rewrite TK4. split; [exact LKB|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              { (* r14b *)
                intros b blk Hb Lb.
                change (LibInvD.def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                                   Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)] in Hb.
                unfold id in BO5. destruct BO5 as (BOs & BOw & BOp & BOh & BOb).
                unfold L5 in Lb.   (* the lookups LK* name the map unfolded (set leaves bmap X Y k alone) *)
                destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]].
                - rewrite LKS in Lb. injection Lb as <-. exact BOs.
                - rewrite TK1, LKW in Lb. injection Lb as <-. exact BOw.
                - rewrite TK2, LKP in Lb. injection Lb as <-. exact BOp.
                - rewrite TK3, LKH in Lb. injection Lb as <-. exact BOh.
                - rewrite TK4, LKB in Lb. injection Lb as <-. exact BOb. }
            - (* the six ranges pairwise apart: six distinct heap blocks *)
              fold TW. unfold ZdRepP.dsk_apart.
              change (arr_len (ds_window TW)) with (2 * Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_prev TW)) with (Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_head TW)) with (Z.shiftl 1 (ml + 7)).
              change (arr_len (ds_pending_buf TW)) with (Z.shiftl 1 (ml + 6) * 4).
              cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
              destruct PVBC as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)].
              2:{ (* r9: the z_stream in the caller's frame, above every heap block; the five blocks among themselves *)
                match goal with |- ZdRepP.all_apart ((?a, ?n) :: ?r) =>
                  change (Forall (fun bk : Z * Z => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ ZdRepP.all_apart r) end.
                split.
                - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
                    clear - ES RA4 RW4 RP4' RH4 RB4 PF1 ATL LOSP; rqa; unfold ZdInitHookZcP.ZC_HDR, DS6p.ds6p_SIZE in *; lia.
                - assert (NDq : List.NoDup (map blk_id NL)).
                  { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5') as ND. rewrite map_app in ND.
                    exact (NoDup_app_remove_r _ _ ND). }
                  apply NoDup_rev in NDq. rewrite NLE in NDq. cbn [map app rev blk_id fst] in NDq.
                  eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                            [(q0, A0, req_zc 1 5968); (qW, Aw, req_zc WS 2); (qP, Ap, req_zc WS 2); (qH, Ah, req_zc HS 2);
                             (qB, Ab, req_zc LBS 4)]); [exact HP5'| | exact NDq|].
                  + intros b Hb. apply in_or_app. left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; reflexivity| right]).
                  + clear - ES RQ1 RQW RQH RQB.   (*           after           (     step 2): the pairs read these facts alone *)
                    rqa; unfold ZdInitHookZcP.ZC_HDR, WS, HS, LBS, DS6p.ds6p_SIZE in *.
                    repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
              assert (NDp : List.NoDup (map blk_id (NL ++ [bz]))).
              { rewrite map_app. apply (ZdInitLibP.nodup_prefix_pick _ (map blk_id (LB ++ LBL))).
                - rewrite <- map_app. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5').
                - apply in_map. apply in_or_app. left. exact Hbz. }
              apply NoDup_rev in NDp. rewrite NLE in NDp. cbn [map app rev blk_id fst] in NDp.
              eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                        [bz; (q0, A0, req_zc 1 5968); (qW, Aw, req_zc WS 2); (qP, Ap, req_zc WS 2); (qH, Ah, req_zc HS 2);
                         (qB, Ab, req_zc LBS 4)]); [exact HP5'| | exact NDp|].
              + intros b Hb. apply in_or_app. destruct Hb as [<-|Hb]; [right; apply in_or_app; left; exact Hbz|].
                left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; reflexivity| right]).
              + clear - ES Bz1 Bz2 RQ1 RQW RQH RQB.   (*           after           (     step 2): the pairs read these facts alone *)
                rqa; unfold ZdInitHookZcP.ZC_HDR, WS, HS, LBS, DS6p.ds6p_SIZE in *.
                repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
          clear IMG.
          (* the ranges deflateReset may write: the z_stream and the five blocks *)
          assert (EIV : ZdStmt2DP.strm_ivls L5 pv TW
                        = [(pv, pv + 112); (A0, A0 + req_zc 1 5968); (Aw, Aw + req_zc WS 2); (Ap, Ap + req_zc WS 2);
                           (Ah, Ah + req_zc HS 2); (Ab, Ab + req_zc LBS 4)]).
          { unfold ZdStmt2DP.strm_ivls, ZdStmt2DP.blk_ivls, ZdStmtDP.ZSTRM_SIZE.
            change (def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                       Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)].
            rewrite TK1, TK2, TK3, TK4. cbn [flat_map]. unfold L5. rewrite LKS, LKW, LKP, LKH, LKB. reflexivity. }
          (* deflateReset on the twin (zlib 1.4: it reads strstart, a grant field: 0 over the zeroed part of the block) *)
          assert (SSTW : 0 <= ds_strstart TW < 2^31)
            by (change (ds_strstart TW) with (ZIface.init_u32 (ZdInitCellP.bor body0) 172 0); rewrite SS0; lia).
          eapply evt_cut.
          { eapply (ZdInitRsHzP.resetI_hz CK AddrP.f_zcalloc AddrP.f_zcfree HZ zcalloc_nz zcfree_nz zc_hdr0 L5 (fun _ => None) mO FR5 fc5) with (lo := lo) (pv := pv) (z := zstrm0) (ds := TW)
              (S := S) (p := DSLayout.DSP pv (Aw + ZdInitHookZcP.ZC_HDR) (Ap + ZdInitHookZcP.ZC_HDR) (Ah + ZdInitHookZcP.ZC_HDR) (Ab + ZdInitHookZcP.ZC_HDR)) (gh := 0);
              [exact SR0| apply ZdInitOkP.twin_check| exact SSTW| | | exact CTO| exact ATL| exact PVI].
            - unfold ZdStmt2DP.zd_pre. split; [exact MIO|]. split; [exact STO|].
              split; [unfold ZdStmtDP.ZD_STACK_P; lia|]. split; [exact SP16|]. split; [exact RAE| exact FRM5].
            - unfold ZdStmt2DP.stk_apart. rewrite EIV. rqa; unfold WS, HS, LBS in *.
              repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
                clear - PVA ATL LOSP RA4 RW4 RP4' RH4 RB4; unfold id in PVA; lia. }   (* r9: the z_stream may sit above sp *)
          intros msR HR.
          (* zlib 1.4: the walk closes on Api14.deflateReset14_m; on the twin (gzhead 0) that is the 1.3.1 row
             (ZdReset2P.dr14_eq), which the statement's deflateInit2_m runs *)
          rewrite (ZdReset2P.dr14_eq TW zstrm0 eq_refl) in HR.
          change (mkZCall [] 0 zstrm0) with ZdInitOkP.zc0 in HR. unfold TW in HR.
          rewrite (ZdInitOkP.reset_twin body0 bW bP bH bB _ _ _ _ _ _ _ _ _ _ _ WRR) in HR. cbv beta iota in HR.
          destruct HR as (t0r & t1r & t2r & a1r & a2r & a3r & a4r & a5r & a6r & a7r & t3r & t4r & t5r & t6r & fcr & mR
                          & EMS & FRMR & RCR & MUR & WMR & MIR & STR' & SRR).
          subst msR. apply evt_done.
          (* no frees: the replay ends; the model's result is sLM over G0 *)
          unfold TL, ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb replayD].
          apply implMD_ret. apply evt_done.
          unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
          apply implM_modify_ret'. apply evt_done.
          unfold ZdInitModelP.di_res. rewrite B0n. unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb].
          rewrite (ZdInitOkP.di_s5_ok G0 BIT _ n _ _ ml _ st0 BW BP BH BB WRR). cbv beta iota zeta.
          (* the memory deflateReset wrote: the z_stream and the five blocks, the stack *)
          fold TW in MUR. rewrite EIV in MUR. cbn [app] in MUR.
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) mO mR _ errv5 ab _ HPO AEFO ERRO AUXO MUR WMR)
            as (AEFR & ERRR & AUXR & HPR).
          { rewrite NLE. rqa; unfold WS, HS, LBS in *.
            repeat apply Forall_cons; try apply Forall_nil.
            - destruct PVBC as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)];
                [right; exists bz; cbn [fst snd]; split; [apply in_or_app; right; apply in_or_app; left; exact Hbz| clear - Bz1 Bz2; lia]
                | left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia].
            - right. exists (q0, A0, 1 * 5968). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; right; right; left; reflexivity| lia].
            - right. exists (qW, Aw, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; right; left; reflexivity| lia].
            - right. exists (qP, Ap, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; left; reflexivity| lia].
            - right. exists (qH, Ah, Z.shiftl 1 (ml + 7) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; left; reflexivity| lia].
            - right. exists (qB, Ab, Z.shiftl 1 (ml + 6) * 4). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; left; reflexivity| lia].
            - left. cbn [fst snd]. split; [exact ATL| exact SPAB]. }
          assert (RPR : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) mO mR).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) mO mR (bv_unsigned sp) lo);
              [exact HPO| exact MUR| exact WMR| exact ATL| lia|].
            rewrite NLE. rqa; unfold WS, HS, LBS in *.
            repeat apply Forall_cons; try apply Forall_nil.
            - left. intros a Ha. cbn [fst snd] in Ha. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE. left. lia.
            - right; right. exists (q0, A0, 1 * 5968). cbn [fst snd blk_addr blk_size].
              split; [right; right; right; right; left; reflexivity| lia].
            - right; right. exists (qW, Aw, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; right; right; left; reflexivity| lia].
            - right; right. exists (qP, Ap, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; right; left; reflexivity| lia].
            - right; right. exists (qH, Ah, Z.shiftl 1 (ml + 7) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; left; reflexivity| lia].
            - right; right. exists (qB, Ab, Z.shiftl 1 (ml + 6) * 4). cbn [fst snd blk_addr blk_size].
              split; [left; reflexivity| lia].
            - right; left. cbn [fst snd]. lia. }
          (* the post: the five new entries, the model's sLM over G0 represented by the twin's sLM *)
          (* (C) setter-chain cure, proof only (s5,           ): the two sides of the machine-state equation below hold
             `zr_rc (zret_of_cs (ds_strm (sLM ..)) Z_OK)` over two different sLM worlds; the kernel tried to convert
             the worlds before reducing the projection. The projection equation is rewritten first *)
          assert (RCE : forall c r, zr_rc (zret_of_cs c r) = r) by reflexivity.
          do 18 eexists. exists NB, NL.
          split; [rewrite !RCE; reflexivity|]. split; [exact FRMR|].
          split; [rewrite d_alloc_n_sd; reflexivity|].
          split; [rewrite d_alloc_n_sd, TK5; lia|].
          split; [intros b Hb; rewrite d_alloc_n_sd, TK5; unfold NB in Hb; apply ZdInitFailP.nb5_ids in Hb; [lia| exact AN0]|].
          split; [unfold NB; apply ZdInitFailP.nb5_nodup; try exact AN0|].
          split; [unfold NB, NL; apply ZdInitFailP.nb5_rel|].
          split; [eapply RHEAP_perm; [exact HPR| apply Permutation_app_swap_app]|].
          split; [exact SO5|].
          split; [exact AEFR|].
          split; [exact MIR|]. split; [exact STR'|]. split; [exact ERRR|]. split; [exact AUXR|].
          split; [eapply rpres_trans; [exact RP5|]; eapply rpres_trans; [exact RPO| exact RPR]|].
          (* the z_stream's 112 bytes: its cells at mO, writable still after deflateReset (wmono) *)
          split; [eapply Frame.wr_at_transport;
                  [eapply rw_cells_wr_at; [exact ZSO| unfold ZdInitRawHzP.zs_st_hz; simpl_sizes; lia]| exact WMR]|].
          split; [cbn [zr_rc zret_of_cs]; unfold Z_OK; lia|].
          split; [cbn [zr_rc zret_of_cs]; reflexivity|].
          destruct (ZdInitOkP.sLM_facts (G0 n) (G0 (ZdInitModelP.tk1 n)) (G0 (ZdInitModelP.tk2 n)) (G0 (ZdInitModelP.tk3 n))
                      (G0 (ZdInitModelP.tk4 n)) (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                      (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (Deflate.cs_init (mkZCall [] 0 zstrm0))
                      (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0 _ eq_refl WRR MLR DLR
                      ltac:(lia)) as (R4 & LG & SY & GZ & DBK).
          destruct (ZdInitOkP.sLM_facts (ZdInitCellP.bor body0) (ZdInitCellP.bor bW) (ZdInitCellP.bor bP) (ZdInitCellP.bor bH) (ZdInitCellP.bor bB) (Z.to_N n)
                      (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n)) (Z.to_N (ZdInitModelP.tk3 n))
                      (Z.to_N (ZdInitModelP.tk4 n)) (Deflate.cs_init ZdInitOkP.zc0) (Deflate.di_wrap wb) (Deflate.di_wb9 wb)
                      ml (Deflate.di_level level) st0 _ eq_refl WRR MLR DLR ltac:(lia)) as (_ & _ & _ & GZt & _).
          split.
          { rewrite DBK. unfold NB. rewrite ZdInitFailP.nb5_all_keys, TK1, TK2, TK3, TK4.
            change [Z.to_N n; Z.to_N (n + 1); Z.to_N (n + 2); Z.to_N (n + 3); Z.to_N (n + 4)]
              with (rev [Z.to_N (n + 4); Z.to_N (n + 3); Z.to_N (n + 2); Z.to_N (n + 1); Z.to_N n]).
            apply Permutation_rev. }
          split; [|exact GZ].
          intros HA.
          exists (DeflInitLib.sLM (ZdInitCellP.bor body0) (ZdInitCellP.bor bW) (ZdInitCellP.bor bP) (ZdInitCellP.bor bH) (ZdInitCellP.bor bB) (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n))
                    (Z.to_N (ZdInitModelP.tk2 n)) (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n))
                    (Deflate.cs_init ZdInitOkP.zc0) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level)
                    st0 Z_DEFLATED).
          split; [apply ZdDeqInitU.sLM_deqs; exact WRR|].
          split; [|split; [exact R4| split; [exact LG| split; [exact SY|]]]].
          2: { (* r17 rider (       ): deflateInit2_'s state keeps dsk_rdi, at the returned stream *)
               apply ZdRdiPostU.rdi_init; [exact WB9| exact MLR| exact DLR| exact STR| reflexivity| exact WRR|].
               rewrite DeflInitLib.strm_LM. reflexivity. }
          exists S, (DSLayout.DSP pv (Aw + ZdInitHookZcP.ZC_HDR) (Ap + ZdInitHookZcP.ZC_HDR) (Ah + ZdInitHookZcP.ZC_HDR) (Ab + ZdInitHookZcP.ZC_HDR)), 0.
          rewrite !DeflInitLib.strm_LM in SRR |- *.
          eapply srep_at_HA_hz; [exact GZt| exact SRR].
  Qed.

  (** init2_zc_afterH: a tail of init2_zc_ok's proof below (G08 text 1369884f: AFTER_H's proof after its intros, l.1093-1236) as a named Section lemma (      Qed in the
      gate): the hypotheses the tail uses, in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma init2_zc_afterH :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (level : Z)
      (wb : Z)
      (ml : Z)
      (st0 : Z)
      (errv : word)
      (junk0 : list byte)
      (junk1 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (ERR : rw_cells psegs m RERRNO [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m)
      (URO : DP.Tr2.ArmStmtP.prelro_cells0 m)
      (ST : stk psegs m lo (bv_unsigned sp))
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 5 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (ZS : rw_cells psegs m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1])
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PVR : rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112)
      (PVBC : id ((exists b : block, In b LB /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (LR : - 2 ^ 31 <= level < 2 ^ 31)
      (WR : - 2 ^ 31 <= wb < 2 ^ 31)
      (MR : - 2 ^ 31 <= ml < 2 ^ 31)
      (SR : - 2 ^ 31 <= st0 < 2 ^ 31)
      (PVB : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (JL0 : length junk0 = 64%nat)
      (JL1 : length junk1 = 24%nat)
      (RQ1 : req_zc 1 5968 = 1 * 5968)
      (DB : Deflate.di_bad level Z_DEFLATED wb ml st0 = false),
    let Q : () * DS -> PState -> machine_state -> Prop := fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then ZdInitModelP.tk1 (d_alloc_n d) else ZdInitModelP.tk5 (d_alloc_n d)));;; ret (ZdInitModelP.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}) (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) pr.2) s' (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m' /\ wr_at psegs m' pv 112 /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31 /\ match os with | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds) /\ (forall HA : Z -> option Z, ZdRepP.srep_def_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds) /\ ds_gzhead ds = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms' in
    forall (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (LO0 : 0 <= lo)
      (NHX : forall a : Z, pv <= a < pv + 112 -> ~ ZcHookZaP.zc_X a)
      (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (PVI : pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv)
      (PVAB : pv + 112 <= ab)
      (MLR : 1 <= ml <= 9)
      (STR : 0 <= st0 <= 4)
      (DLR : 0 <= Deflate.di_level level <= 9)
      (DWR : 8 <= Deflate.di_wb wb <= 15)
      (W15 : -15 <= wb)
      (W8 : Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1)
      (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      (m1 : mem)
      (t1' : word)
      (a3' : word)
      (a7' : word)
      (MI1 : mem_inv psegs m1)
      (ST1 : stk psegs m1 lo (bv_unsigned sp + -80))
      (MU1 : munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM1 : wmono psegs m m1)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d)
      (ERR1 : rw_cells psegs m1 RERRNO [C4 errv])
      (AUX1 : rauxv_ok m1 ab)
      (HP1 : RHEAP st (LB ++ LBL) m1)
      (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m1)
      (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (q0 : bptr)
      (st2 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (FRa : bvmap 5 word)
      (fca : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A0 : Z)
      (b0 : byte)
      (b1 : byte)
      (b2 : byte)
      (b3 : byte)
      (b4 : byte)
      (b5 : byte)
      (b6 : byte)
      (b7 : byte)
      (bodyT : list byte)
      (FRM2 : frm0 fca)
      (SO2 : ps_so st2 = ps_so st)
      (S : Z)
      (ES : S = A0 + 0)
      (MI2 : mem_inv psegs m2)
      (ST2 : stk psegs m2 lo (bv_unsigned sp - 80))
      (RA1 : 0 < A0)
      (RA2 : A0 mod 16 = 0)
      (RA3 : 0 <= 1 * 5968)
      (RA4 : A0 + 1 * 5968 <= ATOP)
      (RA5 : id (A0 + 1 * 5968 <= AddrP.img_lo \/ AddrP.img_hi <= A0))
      (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (mz : mem)
      (body0 : list byte)
      (LEN0 : length body0 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D5 (Decimal.D9 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (HZ56 : init_u64 (ZdInitCellP.bor body0) 56 0 = 0)
      (SS0 : init_u32 (ZdInitCellP.bor body0) 172 0 = 0)
      (m3 : mem)
      (a4z' : word)
      (a5z' : word)
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp + -80))
      (FR3 : rw_cells psegs m3 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS3 : rw_cells psegs m3 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S))
      (DS3 : rw_cells psegs m3 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml))
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv2])
      (AUX3 : rauxv_ok m3 ab)
      (HP3 : RHEAP st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m3)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m3),
    let n : Z := d_alloc_n d in
    let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
    let WS : Z := 1 ≪ Deflate.di_wb9 wb in
    let HS : Z := 1 ≪ (ml + 7) in
    let LBS : Z := 1 ≪ (ml + 6) in
    let d1 : DS := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968) in
    let TL : list zev := if ZdInitModelP.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
    forall (WS0 : 0 < WS)
      (WS15 : WS <= 2 ^ 15)
      (HS0 : 0 < HS)
      (HS16 : HS <= 2 ^ 16)
      (LBS0 : 0 < LBS)
      (LBS15 : LBS <= 2 ^ 15)
      (RQW : req_zc WS 2 = WS * 2)
      (RQH : req_zc HS 2 = HS * 2)
      (RQB : req_zc LBS 4 = LBS * 4)
      (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> ps_so st5 = ps_so st -> aef_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) -> mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab -> rw_cells psegs m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegs m5 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) -> rw_cells psegs m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op) (ZdInitLibHzP.oval_hz 0 oh)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 ob (Z.to_nat (LBS * 4)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5 -> implM psegs (replayD raw_malloc raw_free TL (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2)) (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 ob)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegs)))
      (ow : option (bptr * Z * list byte))
      (op : option (bptr * Z * list byte))
      (oh : option (bptr * Z * list byte))
      (st4 : PState)
      (m4 : mem)
      (errv4 : word)
      (FR4 : bvmap 5 word)
      (fc4 : bv 32)
      (t0c : word)
      (t1c : word)
      (t2c : word)
      (a1c : word)
      (a2c : word)
      (a3c : word)
      (a4c : word)
      (a5c : word)
      (a6c : word)
      (a7c : word)
      (t3c : word)
      (t4c : word)
      (t5c : word)
      (t6c : word)
      (BW : BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow)
      (BP : BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op)
      (BH : BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh)
      (FRM4 : frm0 fc4)
      (HP4 : RHEAP st4 (ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4)
      (SO4 : ps_so st4 = ps_so st)
      (AEF4 : aef_cells psegs PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick (dd_tick (dd_tick d)))))
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo (bv_unsigned sp - 80))
      (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4])
      (AUX4 : rauxv_ok m4 ab)
      (FRa4 : rw_cells psegs m4 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS4 : rw_cells psegs m4 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S))
      (DS4 : rw_cells psegs m4 S (ZdInitRawP.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op)))
      (OBW4 : ZdInitLibHzP.obody_hz 0 m4 ow (Z.to_nat (WS * 2)))
      (OBP4 : ZdInitLibHzP.obody_hz 0 m4 op (Z.to_nat (WS * 2)))
      (OBH4 : ZdInitLibHzP.obody_hz 0 m4 oh (Z.to_nat (HS * 2)))
      (RP4 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m4),
    implM psegs (replayD raw_malloc raw_free (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL) (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))) st4 Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 oh)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR4 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) fc4 None m4 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB Q AL AH LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 n BIT WS HS LBS d1 TL WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB AFTER_B ow op oh st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c BW BP BH FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRaw2HzP.init2_seg4_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibHzP.oval_hz HZ ow)
          (P := ZdInitLibHzP.oval_hz HZ op) (H := ZdInitLibHzP.oval_hz HZ oh);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST4| clear - LOSP; lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | clear - MLR; lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        set (PRE := ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- !app_assoc; exact HP4).
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_zc 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_zc 1 5968) + blk_size (q0, A0, req_zc 1 5968))
                        [(S, S + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; rqg; lia| constructor]).
        assert (INQ : In (q0, A0, req_zc 1 5968) (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL))
          by (apply in_or_app; right; left; reflexivity).
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [exact INQ| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_zc 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OBW5 : ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzP.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
          rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzP.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
          rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBH5 : ZdInitLibHzP.obody_hz HZ m5 oh (Z.to_nat (HS * 2))).
        { eapply (ZdInitLibHzP.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBH4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4.
        (* the pending_buf's zalloc *)
        eapply (ZdInitHookZcP.di_za ZAD ZAG) with
          (d := ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op
                  (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))
          (dd := dd_tick (dd_tick (dd_tick (dd_tick d)))) (LB := PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { lia. }
        - intros BB t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))))
            with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_B ow op oh None st4 m6 errv6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s4_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s4_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBH5|].
            intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BB q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 A body
            FRM6 HP6 SO6 BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))))
            with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_B ow op oh (Some (q, A, body)) st6 m6 errv6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s4_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s4_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBH5|].
            intros q' A' b' E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibHzP.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
  Qed.

  (** init2_zc_afterP: a tail of init2_zc_ok's proof below (G08 text 1369884f: AFTER_P's proof after its intros, l.1266-1392) as a named Section lemma (      Qed in the
      gate): the hypotheses the tail uses, in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma init2_zc_afterP :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (level : Z)
      (wb : Z)
      (ml : Z)
      (st0 : Z)
      (errv : word)
      (junk0 : list byte)
      (junk1 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (ERR : rw_cells psegs m RERRNO [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m)
      (URO : DP.Tr2.ArmStmtP.prelro_cells0 m)
      (ST : stk psegs m lo (bv_unsigned sp))
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 5 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (ZS : rw_cells psegs m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1])
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PVR : rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112)
      (PVBC : id ((exists b : block, In b LB /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (LR : - 2 ^ 31 <= level < 2 ^ 31)
      (WR : - 2 ^ 31 <= wb < 2 ^ 31)
      (MR : - 2 ^ 31 <= ml < 2 ^ 31)
      (SR : - 2 ^ 31 <= st0 < 2 ^ 31)
      (PVB : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (JL0 : length junk0 = 64%nat)
      (JL1 : length junk1 = 24%nat)
      (RQ1 : req_zc 1 5968 = 1 * 5968)
      (DB : Deflate.di_bad level Z_DEFLATED wb ml st0 = false),
    let Q : () * DS -> PState -> machine_state -> Prop := fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then ZdInitModelP.tk1 (d_alloc_n d) else ZdInitModelP.tk5 (d_alloc_n d)));;; ret (ZdInitModelP.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}) (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) pr.2) s' (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m' /\ wr_at psegs m' pv 112 /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31 /\ match os with | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds) /\ (forall HA : Z -> option Z, ZdRepP.srep_def_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds) /\ ds_gzhead ds = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms' in
    forall (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (LO0 : 0 <= lo)
      (NHX : forall a : Z, pv <= a < pv + 112 -> ~ ZcHookZaP.zc_X a)
      (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (PVI : pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv)
      (PVAB : pv + 112 <= ab)
      (MLR : 1 <= ml <= 9)
      (STR : 0 <= st0 <= 4)
      (DLR : 0 <= Deflate.di_level level <= 9)
      (DWR : 8 <= Deflate.di_wb wb <= 15)
      (W15 : -15 <= wb)
      (W8 : Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1)
      (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      (m1 : mem)
      (t1' : word)
      (a3' : word)
      (a7' : word)
      (MI1 : mem_inv psegs m1)
      (ST1 : stk psegs m1 lo (bv_unsigned sp + -80))
      (MU1 : munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM1 : wmono psegs m m1)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d)
      (ERR1 : rw_cells psegs m1 RERRNO [C4 errv])
      (AUX1 : rauxv_ok m1 ab)
      (HP1 : RHEAP st (LB ++ LBL) m1)
      (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m1)
      (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (q0 : bptr)
      (st2 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (FRa : bvmap 5 word)
      (fca : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A0 : Z)
      (b0 : byte)
      (b1 : byte)
      (b2 : byte)
      (b3 : byte)
      (b4 : byte)
      (b5 : byte)
      (b6 : byte)
      (b7 : byte)
      (bodyT : list byte)
      (FRM2 : frm0 fca)
      (SO2 : ps_so st2 = ps_so st)
      (S : Z)
      (ES : S = A0 + 0)
      (MI2 : mem_inv psegs m2)
      (ST2 : stk psegs m2 lo (bv_unsigned sp - 80))
      (RA1 : 0 < A0)
      (RA2 : A0 mod 16 = 0)
      (RA3 : 0 <= 1 * 5968)
      (RA4 : A0 + 1 * 5968 <= ATOP)
      (RA5 : id (A0 + 1 * 5968 <= AddrP.img_lo \/ AddrP.img_hi <= A0))
      (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (mz : mem)
      (body0 : list byte)
      (LEN0 : length body0 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D5 (Decimal.D9 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (HZ56 : init_u64 (ZdInitCellP.bor body0) 56 0 = 0)
      (SS0 : init_u32 (ZdInitCellP.bor body0) 172 0 = 0)
      (m3 : mem)
      (a4z' : word)
      (a5z' : word)
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp + -80))
      (FR3 : rw_cells psegs m3 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS3 : rw_cells psegs m3 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S))
      (DS3 : rw_cells psegs m3 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml))
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv2])
      (AUX3 : rauxv_ok m3 ab)
      (HP3 : RHEAP st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m3)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m3),
    let n : Z := d_alloc_n d in
    let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
    let WS : Z := 1 ≪ Deflate.di_wb9 wb in
    let HS : Z := 1 ≪ (ml + 7) in
    let LBS : Z := 1 ≪ (ml + 6) in
    let d1 : DS := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968) in
    let TL : list zev := if ZdInitModelP.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
    forall (WS0 : 0 < WS)
      (WS15 : WS <= 2 ^ 15)
      (HS0 : 0 < HS)
      (HS16 : HS <= 2 ^ 16)
      (LBS0 : 0 < LBS)
      (LBS15 : LBS <= 2 ^ 15)
      (RQW : req_zc WS 2 = WS * 2)
      (RQH : req_zc HS 2 = HS * 2)
      (RQB : req_zc LBS 4 = LBS * 4)
      (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> ps_so st5 = ps_so st -> aef_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) -> mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab -> rw_cells psegs m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegs m5 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) -> rw_cells psegs m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op) (ZdInitLibHzP.oval_hz 0 oh)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 ob (Z.to_nat (LBS * 4)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5 -> implM psegs (replayD raw_malloc raw_free TL (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2)) (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 ob)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegs)))
      (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> ps_so st5 = ps_so st -> aef_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) -> mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab -> rw_cells psegs m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegs m5 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) -> rw_cells psegs m5 S (ZdInitRawP.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5 -> implM psegs (replayD raw_malloc raw_free (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL) (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 oh)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) fc5 None m5 (seg_rom psegs)))
      (ow : option (bptr * Z * list byte))
      (op : option (bptr * Z * list byte))
      (st4 : PState)
      (m4 : mem)
      (errv4 : word)
      (FR4 : bvmap 5 word)
      (fc4 : bv 32)
      (t0c : word)
      (t1c : word)
      (t2c : word)
      (a1c : word)
      (a2c : word)
      (a3c : word)
      (a4c : word)
      (a5c : word)
      (a6c : word)
      (a7c : word)
      (t3c : word)
      (t4c : word)
      (t5c : word)
      (t6c : word)
      (BW : BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow)
      (BP : BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op)
      (FRM4 : frm0 fc4)
      (HP4 : RHEAP st4 (ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4)
      (SO4 : ps_so st4 = ps_so st)
      (AEF4 : aef_cells psegs PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick (dd_tick d))))
      (MI4 : mem_inv psegs m4)
      (ST4 : stk psegs m4 lo (bv_unsigned sp - 80))
      (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4])
      (AUX4 : rauxv_ok m4 ab)
      (FRa4 : rw_cells psegs m4 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS4 : rw_cells psegs m4 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S))
      (DS4 : rw_cells psegs m4 S (ZdInitRawP.di_s2 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow)))
      (OBW4 : ZdInitLibHzP.obody_hz 0 m4 ow (Z.to_nat (WS * 2)))
      (OBP4 : ZdInitLibHzP.obody_hz 0 m4 op (Z.to_nat (WS * 2)))
      (RP4 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m4),
    implM psegs (replayD raw_malloc raw_free (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2 :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL) (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2))) st4 Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 op)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR4 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) fc4 None m4 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB Q AL AH LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 n BIT WS HS LBS d1 TL WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB AFTER_B AFTER_H ow op st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c BW BP FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRaw2HzP.init2_seg3_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibHzP.oval_hz HZ ow)
          (P := ZdInitLibHzP.oval_hz HZ op);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST4| clear - LOSP; lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | clear - MLR; lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        set (PRE := ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- app_assoc; exact HP4).
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_zc 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_zc 1 5968) + blk_size (q0, A0, req_zc 1 5968))
                        [(S, S + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; rqg; lia| constructor]).
        assert (INQ : In (q0, A0, req_zc 1 5968) (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL))
          by (apply in_or_app; right; left; reflexivity).
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [exact INQ| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_zc 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OBW5 : ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzP.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; left; reflexivity|].
          rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzP.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OBW4 OBP4.
        (* the head's zalloc *)
        eapply (ZdInitHookZcP.di_za ZAD ZAG) with
          (d := ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2))
          (dd := dd_tick (dd_tick (dd_tick d))) (LB := PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { lia. }
        - intros BH t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))))
            with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_H ow op None st4 m6 errv6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s3_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s3_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BH q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 A body
            FRM6 HP6 SO6 BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))))
            with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_H ow op (Some (q, A, body)) st6 m6 errv6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s3_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s3_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow. split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcP.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibHzP.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
  Qed.

  (** compress2's deflateInit2_ call (ZcHkStmtU's DINIT_ZC) *)
  Theorem init2_zc_ok : ZcHkStmtP.deflateInit2_zcP.
  Proof.
    unfold ZcHkStmtP.deflateInit2_zcP.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0
      errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR.
    unfold ZdStmtDP.ZD_STACK_P, ZdStmtDP.ZD_TICKS, ZdStmtDP.ZSTRM_SIZE in *.
    (* r9: the z_stream in a client heap block, or in the caller's frame [sp, ab) *)
    assert (PVB : (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b)
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab))
      by (destruct PVBC as [(b & Hb & B1 & B2)|(F1 & F2)];
          [left; exists b; split; [apply in_or_app; left; exact Hb| lia]| right; lia]).
    match type of PVBC with ?T => change (id T) in PVBC end. match type of PVB with ?T => change (id T) in PVB end.
    (* compress2's junk: 64 and 24 bytes *)
    destruct (zs_zc_lens m pv junk0 junk1 ZS) as (JL0 & JL1).
    (* the state's request *)
    assert (RQ1 : req_zc 1 5968 = 1 * 5968) by (vm_compute; reflexivity).
    (* zlib 1.4 (                 ): the install branch takes zcalloc / zcfree pc-relative; 1.3.1's two GOT slots are
       gone from the image (AddrP has one deflateInit2_ slot, z_errmsg's), and from ZdInitRawZcP / ZdInitBadZcP *)
    destruct (Deflate.di_bad level Z_DEFLATED wb ml st0) eqn:DB.
    { (* refused parameters: Z_STREAM_ERROR, strm->msg = Z_NULL, no hook call *)
      unfold zliftD. apply implM_getD'.
      assert (RUN : Deflate.deflateInit2_m (hooksD req_zc G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      rewrite RUN. cbn [zg_log zg_tick rev]. apply implMD_bind_cps.
      destruct (ZdInitLibHzP.pv_place_hz ZcHookZaP.zc_X zc_X_img st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
        as (NHX & PVA & PVI & PVAB).
      pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
      cbn [replayD].
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitBadZcP.init2_bad_zc m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
                  level wb ml st0 junk0 junk1); [exact MI| exact ST| lia| exact ZS| exact PV0| lia| exact PV8|
                                    | exact PVI| lia| exact LR| exact WR| exact MR| exact SR| exact DB].
        lia. }   (* r9: heap block (below ATOP <= lo) or caller frame (at or above sp) *)
      intros ms1 (m1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & E1 & MI1 & ST1 & ZS1 & MU1 & WM1).
      subst ms1. apply evt_done. apply implMD_ret. apply evt_done.
      unfold Q. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta iota zeta.
      destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
      { constructor; [left; cbn [fst snd]; lia|].
        constructor; [|constructor; [|constructor]];
          (destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
            split; [apply in_or_app; left; exact Hb| lia]| left; cbn [fst snd]; lia]). }
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM|].
      split; [apply ZiCopyWalkPLem.sd_alloc_n_self0|].
      split; [rewrite d_alloc_n_sd; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP1|].
      split; [reflexivity|].
      split; [exact AEF1|].
      split; [exact MI1|]. split; [exact ST1|]. split; [exact ERR1|]. split; [exact AUX1|].
      split.
      { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
        constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left; lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }
      (* the z_stream's 112 bytes: its cells at m1 *)
      split; [eapply rw_cells_wr_at; [exact ZS1| unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; lia]|].
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR; lia|].
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [reflexivity| reflexivity]. }
    unfold zliftD. apply implM_getD'.
    rewrite (ZdInitModelHzP.dinit_run_r req_zc G0 (mkZCall [] 0 zstrm0) level wb ml st0 (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
    cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitModelHzP.di_log_cons_r.
    apply implMD_bind_cps.
    match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
    destruct (ZdInitLibHzP.pv_place_hz ZcHookZaP.zc_X zc_X_img st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
      as (NHX & PVA & PVI & PVAB).
    match type of PVA with ?T => change (id T) in PVA end.   (* r9: a disjunction; out of every lia's sight *)
    destruct (ZdInitRawU.di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
    assert (WB9 : 9 <= Deflate.di_wb9 wb <= 15) by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
    (* the entry, the checks, `strm->msg = Z_NULL`, on to the state's zalloc *)
    apply implM_prefix'.
    eapply (ZdInitRawZcP.init2_seg0_zc _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
              level wb ml st0 junk0 junk1 MI ST ltac:(lia) ZS PV0 ltac:(lia) PV8 ltac:(unfold id in PVA; lia) PVI
              ltac:(lia) LR WR MR SR DB).
    intros m1 t1' a3' a7' MI1 ST1 FR1 ZS1 MU1 WM1.   (* zlib 1.4 on P: no unwritten slot, the frame's first cell is s8 *)
    zstep.
    apply evt_done.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; lia).
    destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
    { constructor; [left; cbn [fst snd]; lia|].
      constructor; [|constructor; [|constructor]];
        (destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
          [right; exists b; cbn [fst snd]; split; [exact Hb| lia]| left; cbn [fst snd]; lia]). }
    assert (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m1).
    { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
      constructor; [right; cbn [fst snd]; split; lia|].
      constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left; lia|].
      constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }
    assert (MSG1 : rw_cells psegs m1 (pv + 48) [C8 (Z_to_bv 64 0)]) by (apply (ZdInitLibHzP.zs_msg0_msg_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1); [exact ZS1| lia]).
    (* the state's zalloc *)
    eapply (ZdInitHookZcP.di_za ZAD ZAG) with (d := d) (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv).
    { unfold hook_preR. rewrite USP.
      split; [exact HP1|]. split; [exact AEF1|]. split; [exact ERR1|]. split; [exact AUX1|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    { reflexivity. }
    { lia. }
    { lia. }
    { lia. }
    - (* the state is refused: Z_MEM_ERROR, nothing granted *)
      intros B0 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 FRM2 HP2 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbn [replayD]. rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x158))))
        with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x158))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia. }
      assert (MSG2 : rw_cells psegs m2 (pv + 48) [C8 (Z_to_bv 64 0)]).
      { eapply rpres_rw_cells; [exact RP2| exact MSG1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; simpl_sizes; split; [exact Hb| lia]| left; lia].
        - simpl_sizes. intros a Ha. apply NHX. lia. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitRawP.init2_seg1_null m2 FRa fca) with (sp := sp) (lo := lo); [| lia| exact FR2].
        replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST2 by lia. exact ST2. }
      intros ms3 (E3 & ST3). subst ms3. apply evt_done.
      apply implMD_ret. apply evt_done. unfold Q. cbv beta. cbn [fst snd].
      apply implM_modify_ret'. apply evt_done.
      unfold ZdInitModelP.di_res. rewrite B0. cbv beta iota zeta.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM2|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; unfold ZdInitModelP.tk1; rewrite m32_small by lia; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP2|].
      split; [reflexivity|].
      split; [exact AEF2|].
      split; [exact MI2|]. split; [exact ST3|]. split; [exact ERR2|]. split; [exact AUX2|].
      split.
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }
      (* the z_stream's 112 bytes: its cells at m1, kept by zcalloc (outside zc_X) *)
      split.
      { eapply rpres_wr_at; [exact RP2| eapply rw_cells_wr_at; [exact ZS1| unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; lia]| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; right; exists b; split; [exact Hb| lia]| left; lia].
        - intros a Ha. apply NHX. lia. }
      split; [vm_compute; split; congruence|].
      split; [intros Ezr; vm_compute in Ezr; discriminate Ezr|]. split; [reflexivity| reflexivity].
    - (* the state is granted *)
      intros B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 bodyG
        FRM2 HP2 SO2 BODY0 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbv iota. unfold ZdInitModelHzP.di_rest_r. cbn [app].
      rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x158))))
        with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x158))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      unfold ZdInitHookZcP.ZC_HDR in *.
      remember (A0 + 0) as S eqn:ES.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q0, A0, req_zc 1 5968) HP2 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. rewrite ?RQ1 in RA3, RA4, RA5.
      (* every lia below would split each disjunction in sight: hide the ones read only by exact / a cleared lia *)
      match type of RA5 with ?T => change (id T) in RA5 end.
      assert (PVS0 : pv + 112 <= S \/ S + 5968 <= pv).
      { destruct PVB as [(bv & Hbv & B1 & B2)|(PF1 & PF2)];
          [| right; clear - ES RA4 PF1 ATL LOSP; rqa; lia].   (* r9: the frame is above the heap *)
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND2. cbn [map] in ND2.
        inversion ND2 as [|? ? NIN ND2']; subst.
        assert (NE : blk_id (q0, A0, req_zc 1 5968) <> blk_id bv).
        { intros E. apply NIN. cbn [blk_id fst] in E |- *. rewrite E. apply in_map. exact Hbv. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP2 (or_introl eq_refl) (or_intror Hbv) NE) as [D|D];
          cbn [blk_addr blk_size fst snd] in D; rqa; lia. }
      match type of PVS0 with ?T => change (id T) in PVS0 end.
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia. }
      assert (ZS2 : rw_cells psegs m2 pv (ZdInitRawHzP.zs_msg0_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1)).
      { eapply rpres_rw_cells; [exact RP2| exact ZS1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; split; [exact Hb| lia]| left; lia].
        - unfold ZdInitRawHzP.zs_msg0_hz. simpl_sizes. intros a Ha. apply NHX. lia. }
      assert (RP2' : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m2).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }
      (* zlib 1.4 (                 ; as DP/Zd/ZdInit2P): + 0x158 .. memset(S + 8, 0, 5960), back at + 0x190, then the
         setup stores (ZdInitRawP.init2_seg1a, F_memset.memset_spec, ZdInitRawHzP.init2_seg1b_hz). The first 8 bytes of
         the block stay the grant's; the block is taken apart at byte 8 and put together after the memset. *)
      assert (LENG : length bodyG = 5968%nat) by (destruct BODY0 as [[[L0 _] _] _]; exact L0).
      destruct bodyG as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 bodyT]]]]]]]];
        try (exfalso; apply (f_equal (fun n => Nat.leb 100 n)) in LENG; vm_compute in LENG; discriminate LENG).
      assert (LENT : length bodyT = 5960%nat)
        by (apply (proj1 (Nat.add_cancel_l (length bodyT) 5960 8)); exact LENG).
      assert (B2 : rw_cells psegs m2 S [CB 8 [b0; b1; b2; b3; b4; b5; b6; b7]; CB 5960 bodyT]).
      { eapply InitMem.rw_cells_recast; [exact BODY0| | |].
        - cbn [cells_wf cell_wf]. split; [reflexivity|]. split; [exact LENT | exact I].
        - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
        - reflexivity. }
      destruct (zc_CB_unjoin m2 S _ _ _ _ B2) as (BH & BT).
      apply implM_prefix'.
      eapply (ZdInitRawP.init2_seg1a _ m2 FRa fca) with (pv := pv) (S := S) (w := Deflate.di_wb wb)
        (wb9 := Deflate.di_wb9 wb); [lia| lia| lia| reflexivity|].
      assert (HCB : rw_cells psegs m2 (bv_unsigned (Z_to_bv 64 (S + 8))) [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 5960))) bodyT])
        by (rewrite !unsigned_lit by lia; exact BT).
      eapply evt_cut; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.F_memset.memset_spec; [exact HCB | exact MI2] |].
      intros msz (t0z & t1z & t2z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & mz
                  & Ez & MUz & WMz & MIz & CBz).
      subst msz. rewrite !unsigned_lit in MUz, CBz by lia. change (0 mod 256) with 0 in CBz.
      rewrite ret_pc_even by (first [lia | reflexivity]).
      pose proof (rw_cells_transport psegs _ m2 mz _ _ BH MUz WMz
                    ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as BHz.
      assert (BZ : rw_cells psegs mz S [CB 5968 ([b0; b1; b2; b3; b4; b5; b6; b7] ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960))]).
      { eapply InitMem.rw_cells_recast; [exact (zc_CB_join mz S 8 (Z.to_nat 5960) _ _ BHz CBz)| | |].
        - cbn [cells_wf cell_wf]. split; [rewrite length_app, repeat_length; reflexivity | exact I].
        - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
        - reflexivity. }
      remember ([b0; b1; b2; b3; b4; b5; b6; b7] ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)) as body0 eqn:EB0 in *.
      assert (LEN0 : length body0 = 5968%nat) by (rewrite EB0, length_app, repeat_length; reflexivity).
      assert (HZ56 : ZIface.init_u64 (ZdInitCellP.bor body0) 56 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      assert (SS0 : ZIface.init_u32 (ZdInitCellP.bor body0) 172 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      assert (DSz : rw_cells psegs mz S (ZdInitRawP.di_pieces body0))
        by (apply ZdInitRawP.di_pieces_split; [exact LEN0| exact BZ]).
      pose proof (rw_cells_transport psegs _ m2 mz _ _ FR2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawP.di_frame; simpl_sizes; repeat split; lia)) as FRz.
      pose proof (rw_cells_transport psegs _ m2 mz _ _ ZS2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; unfold id in PVS0;
                          repeat split; lia)) as ZSz.
      assert (STz : stk psegs mz lo (bv_unsigned sp + -80)).
      { eapply stk_transport_disjoint;
          [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST2 | exact MUz | exact WMz |].
        cbn [disjoint_from]. repeat split; lia. }
      (* + 0x190 .. + 0x1fc: the setup stores, on to the window's zalloc *)
      eapply (ZdInitRawHzP.init2_seg1b_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 _ mz FRa fca) with (sp := sp) (lo := lo) (pv := pv) (S := S);
        [exact MIz| exact STz| clear - LOSP; lia| exact FRz
        | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia
        | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia
        | clear - ES RA4 ATL; lia| exact ZSz| exact DSz
        | clear - MLR; lia| exact WB9| ].   (*           after           (     step 2): each premise from its own facts *)
      intros m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 MU3' WM3'.
      zstep.
      apply evt_done.
      (* m2 -> m3 in one write set: the memset and the stores lie in the z_stream's state cell and the new struct *)
      assert (MU3 : munch [(pv + 56, pv + 64); (S, S + 5968)] m2 m3).
      { apply (munch_trans _ m2 mz m3); [| exact MU3'].
        eapply munch_weaken; [|exact MUz]. intros x Hx. cbn [outside] in Hx |- *. repeat split; lia. }
      pose proof (wmono_trans psegs m2 mz m3 WMz WM3') as WM3.
      clear EB0 MU3' WM3' MUz WMz MIz STz FRz ZSz DSz CBz HCB BZ BHz BH BT B2 LENG LENT.
      clear FR1 ZS1 MSG1 RP2 BODY0.
      (* the library's state and the client bytes across seg1's stores (the z_stream's state cell, the new struct) *)
      destruct (ZdInitLibP.keep_lib st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m2 m3 (dd_tick d) errv2 ab _ HP2 AEF2 ERR2 AUX2
                  MU3 WM3) as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [|constructor; [|constructor]].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; exists b; cbn [fst snd]; split; [right; exact Hb| lia]| left; cbn [fst snd]; lia].
        - right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [left; reflexivity| lia]. }
      assert (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m3).
      { eapply rpres_trans; [exact RP2'|].
        eapply (ZdInitLibP.rpres_fresh st2 [(q0, A0, req_zc 1 5968)] (LB ++ LBL) m2 m3 (bv_unsigned sp) lo);
          [exact HP2| exact MU3| exact WM3| exact ATL| lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE; left; lia|].
        constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                      split; [left; reflexivity| lia]| constructor]. }
      clear MU3 WM3 HP2 AEF2 ERR2 AUX2 RP2' FR2 ZS2.
      set (n := d_alloc_n d).
      set (BIT := aef_bit (d_sched32 d) (sched_ext (d_cfg d))).
      set (WS := Z.shiftl 1 (Deflate.di_wb9 wb)). set (HS := Z.shiftl 1 (ml + 7)). set (LBS := Z.shiftl 1 (ml + 6)).
      set (d1 := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968)).
      match goal with |- context [replayD raw_malloc raw_free (_ :: _ :: _ :: _ :: ?T) _] => set (TL := T) end.
      assert (WS0 : 0 < WS) by (unfold WS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (WS15 : WS <= 2^15) by (unfold WS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
      assert (HS0 : 0 < HS) by (unfold HS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (HS16 : HS <= 2^16) by (unfold HS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
      assert (LBS0 : 0 < LBS) by (unfold LBS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (LBS15 : LBS <= 2^15) by (unfold LBS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
      (* the three array requests, as products (zcalloc's unsigned product does not wrap) *)
      assert (RQW : req_zc WS 2 = WS * 2) by (apply req_zc_small; lia).
      assert (RQH : req_zc HS 2 = HS * 2) by (apply req_zc_small; lia).
      assert (RQB : req_zc LBS 4 = LBS * 4) by (apply req_zc_small; lia).
      (* after the pending_buf's zalloc (+ 0x24c) *)
      assert (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2)
                    ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab ->
         rw_cells psegs m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m5 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) ->
         rw_cells psegs m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz HZ ow)
                                (ZdInitLibHzP.oval_hz HZ op) (ZdInitLibHzP.oval_hz HZ oh)) ->
         ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibHzP.obody_hz HZ m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 ob (Z.to_nat (LBS * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5 ->
         implM psegs (replayD raw_malloc raw_free TL
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))
                           (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegs))).
      { (* the context this decision's proof does not read (its closed form's parameters, measured): out of every
           tactic's and the kernel's way *)
        exact (init2_zc_afterB d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB).
        }
      (* after the head's zalloc (+ 0x228) *)
      assert (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2)
                    ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) ->
         mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab ->
         rw_cells psegs m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m5 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) ->
         rw_cells psegs m5 S (ZdInitRawP.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz HZ ow)
                                (ZdInitLibHzP.oval_hz HZ op)) ->
         ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibHzP.obody_hz HZ m5 oh (Z.to_nat (HS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5 ->
         implM psegs (replayD raw_malloc raw_free
                        (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ oh))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) fc5 None m5 (seg_rom psegs))).
      { intros ow op oh st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4 RP4.
        exact (init2_zc_afterH d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB AL AH LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB AFTER_B ow op oh st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c BW BP BH FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4 RP4).
      }
      (* after the prev's zalloc (+ 0x20c) *)
      assert (AFTER_P : forall (ow op : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2)
                    ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick d))) ->
         mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab ->
         rw_cells psegs m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m5 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) ->
         rw_cells psegs m5 S (ZdInitRawP.di_s2 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz HZ ow)) ->
         ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5 ->
         implM psegs (replayD raw_malloc raw_free
                        (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2
                         :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelP.tk2 n) op (req_zc WS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ op))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) fc5 None m5 (seg_rom psegs))).
      { intros ow op st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 RP4.
        exact (init2_zc_afterP d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB AL AH LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB AFTER_B AFTER_H ow op st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c BW BP FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 RP4).
      }
      (* after the window's zalloc (+ 0x1f0) *)
      assert (AFTER_W : forall (ow : option (bptr * Z * list byte)) (st4 : PState) (m4 : mem) (errv4 : word)
                 (FR4 : bvmap 5 word) (fc4 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow ->
         frm0 fc4 ->
         RHEAP st4 (ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4 ->
         ps_so st4 = ps_so st ->
         aef_cells psegs PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d)) ->
         mem_inv psegs m4 -> stk psegs m4 lo (bv_unsigned sp - 80) -> rw_cells psegs m4 RERRNO [C4 errv4] -> rauxv_ok m4 ab ->
         rw_cells psegs m4 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m4 pv (ZdInitRawHzP.zs_st_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 S) ->
         rw_cells psegs m4 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) ->
         ZdInitLibHzP.obody_hz HZ m4 ow (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m4 ->
         implM psegs (replayD raw_malloc raw_free
                        (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) WS 2
                         :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2
                         :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))) st4 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ ow))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR4 (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))) fc4 None m4 (seg_rom psegs))).
      { intros ow st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OB4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRaw2HzP.init2_seg2_hz AddrP.f_zcalloc AddrP.f_zcfree junk0 junk1 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibHzP.oval_hz HZ ow);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST4| clear - LOSP; lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | clear - MLR; lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 (dd_tick (dd_tick d)) errv4 ab _ HP4 AEF4 ERR4 AUX4 MU5 WM5)
          as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtP.zdcX pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (ZdInitLibP.oblkI ow (req_zc WS 2) ++ [(q0, A0, req_zc 1 5968)]) (LB ++ LBL)
                    m4 m5 (bv_unsigned sp) lo); [rewrite <- app_assoc; exact HP4| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OB5 : ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2))).
        { eapply ZdInitLibHzP.obody_tr_hz; [exact OB4| exact MU5| exact WM5|].
          intros q A b E. subst ow. cbn [ZdInitLibP.oblkI app] in HP4.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. cbn [map] in ND.
          apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
          assert (NE : blk_id (q, A, req_zc WS 2) <> blk_id (q0, A0, req_zc 1 5968))
            by (intros E; apply NI; cbn [blk_id fst] in E |- *; rewrite E; left; reflexivity).
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP4 (or_introl eq_refl) (or_intror (or_introl eq_refl)) NE)
            as [D|D].   (*           (    ): one sentence split in three, the same tactics *)
          all: cbn [blk_addr blk_size fst snd] in D; rqa; unfold ZdInitHookZcP.ZC_HDR in *; cbn [disjoint_from].
          1: (rewrite Z2Nat.id by lia; lia).   (*           (    ): the two goals one sentence each *)
          1: (rewrite Z2Nat.id by lia; lia). }
        clear MU5 WM5 HP4 AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OB4.
        (* the prev's zalloc *)
        eapply (ZdInitHookZcP.di_za ZAD ZAG) with (d := ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
          (dd := dd_tick (dd_tick d)) (LB := ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { lia. }
        - intros BP t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))))
            with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_P ow None st4 m6 errv6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact FRM6.
          + exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OB5|].
            intros q A b E. subst ow. split; [left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; rewrite Z2Nat.id by lia; lia].
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BP q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 A body
            FRM6 HP6 SO6 BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))))
            with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_P ow (Some (q, A, body)) st6 m6 errv6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact FRM6.
          + exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OB5|].
            intros q' A' b' E. subst ow. split; [left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; rewrite Z2Nat.id by lia; lia].
          + cbn [ZdInitLibHzP.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }
      (* the window's zalloc *)
      eapply (ZdInitHookZcP.di_za ZAD ZAG) with (d := d1) (dd := dd_tick d) (LB := (q0, A0, req_zc 1 5968) :: LB ++ LBL)
        (lo := lo) (ab := ab) (errv := errv2).
      { unfold hook_preR. rewrite USP.
        split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
        split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST3|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
        split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
        split; [exact FRM2|].
        unfold dd_tick. rewrite d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
        split; [exact SCH|]. split; [rewrite m32_small by lia; lia|]. split; [rewrite m32_small by lia; lia|]. exact CFG. }
      { reflexivity. }
      { unfold WS. pose proof (Z.shiftl_nonneg 1 (Deflate.di_wb9 wb)). rewrite Z.shiftl_1_l.
        split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]. }
      { lia. }
      { unfold WS. rewrite Z.shiftl_1_l. assert (2 ^ Deflate.di_wb9 wb <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). lia. }
      -- intros BW t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 errv4 FRM4 HP4 AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))))
          with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        eapply (AFTER_W None st2 m4 errv4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + eapply rpres_rw_cells; [exact RP4| exact FR3| left; lia|].
          unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes; split; [right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
        + eapply rpres_rw_cells; [exact RP4| exact DS3| |].
          * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s1_size.
            cbn [blk_addr blk_size fst snd]. rqg. split; [left; reflexivity| lia].
          * rewrite di_s1_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + exact I.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
      -- intros BW q st4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 errv4 A body
           FRM4 HP4 SO4 BODY AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))))
          with (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        eapply (AFTER_W (Some (q, A, body)) st4 m4 errv4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + rewrite SO4. exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + eapply rpres_rw_cells; [exact RP4| exact FR3| left; lia|].
          unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes; split; [right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
        + eapply rpres_rw_cells; [exact RP4| exact DS3| |].
          * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s1_size.
            cbn [blk_addr blk_size fst snd]. rqg. split; [left; reflexivity| lia].
          * rewrite di_s1_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + cbn [ZdInitLibHzP.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
  Qed.
End Main.


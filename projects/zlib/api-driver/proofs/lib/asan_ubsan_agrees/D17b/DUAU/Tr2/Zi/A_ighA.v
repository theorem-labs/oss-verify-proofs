(*                      (helper under                          , owner          ;                      ): the AU r2 proof of
   the PLACED AU                                                   (        ), a WALK-FREE text (the inflateGetHeader walk
   is the placed AU A_leafF.aghA_ok):               r14 (                         , TOOLS         ) of the green ASan r2
   D17b/DUA/Tr2/Zi/A_ighA.v 0ff85cb3 (16 path rewrites, 0 AddrA names; 1 REVIEW-VOCAB line, the ArmStmtA import, which the
   AU statement imports too). ONE hand edit, from the AU statement: the AU A_ighStmt and A_leafStmt.aghA take the new
   premise `hp mod 8 = 0` (the Both inflateGetHeader traps on an unaligned head;                                section 2),
   and aghA takes `0 < hp` (the ASan aghA had `0 <= hp`): igh_okA intros HP8 after HP0 and passes HP0 HP8 to aghA_ok.
   RELABEL DATA CHECK: no image-data literal and no image address in the code. Its only numerals are struct sizes and offsets
   (z_stream 112, inflate_state 7176, the state's field range S + 168 .. S + 7160, the page 4096), the same zlib layout on
   both images; namecheck AddrAU 0 used / 0 missing, decscan 0 lines, hexdec 0 pairs, addr-audit v3 OK. *)
(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_ighA.v (       , md5                                 ) by               (no change) +             ; bundle claim                 Walked code inflateGetHeader: 102 instructions, the same in r2 and 11-15 up to relocation (objdump: the shadow-base .got load, ShadowA.A_SHGOT, and one pc-relative add). No literal values; declines_a1: none. Its leaf lemma A_leafF.aghA_ok is              's r2 port (kept word for word in statement). *)
(* pc-inflate (ASan arm 18's inflateGetHeader, the whole call,           ;                    drafts A_ighStmt, pc-inflate
   proves it on its machine piece): THE PROOF of A_ighStmt.inflateGetHeader_stmtA (r2: U's IBL, 0 < hid) on
   A_leafStmt.aghA (A_leafF.aghA_ok):
   - aghA's premises from the representation: the state S is the grant of is_self_blk (isk_blocksA), its block in LB by
     IBL, so it lies below ATOP and off the frame; the live cells from zsrepA and isl_scalars; the shadow from isk_shA;
     the mode from isk_rangesA, so the model's inflateStateCheck is false;
   - wrap & 2 = 0: only the frame moved, so srep_infA by ZiRepLawsA.srep_infA_frame;
   - Z_OK: the head field (S + 56) holds hp and the done field 0: srep_infA at iset_head ist hid with the twin
     iset_head s' hid, the scalars by MemRel.fields_agree_field, the rest by agreement off the three stores;
   - the heap by AI_frame (the frame, the state's block, the header's block), the frame rule from munch.
   Addresses through AddrA only. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 GzHeader InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt ZiRepA ZiRepLawsA A_leafStmt A_leafF A_ighStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.   (* zlib 1.4: the twin's relation is SEQr *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the twin's core fields the call reads *)
Lemma seq_factsI : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_wrap s' = is_wrap s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

(** SEQ across the same head update on both sides (ZiHeadUpdU.seq_upd_head's) *)
Lemma seq_headI : forall s1 s2 v, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_head s1 v) (iset_head s2 v).
Proof.
  intros s1 s2 v SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *. destruct SQ as (E & R). split; [| exact R].
  unfold InflateIeq.icoreq in *.
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk is_reqwrap is_reqbits iset_head].
  injection E. intros. congruence.
Qed.

(** two ranges apart pointwise are apart *)
Lemma apart_of_pointwiseI : forall a n b k, 0 < n -> 0 < k -> (forall x, a <= x < a + n -> ~ (b <= x < b + k)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k N K H. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (b + k) a) as [L2|L2]; [right; exact L2|]. exfalso. apply (H (Z.max a b)); lia.
Qed.

(** an E1 cell inside a writable range is an rw cell (A_icViewA's) *)
Lemma wr_at_subI : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (W0 & W1 & W) L1 L2 L3. split; [lia|]. split; [lia|]. intros i Hi.
  replace (A' + i) with (A + (A' - A + i)) by lia. apply W. lia.
Qed.
Lemma cell_rw_C8I : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (wz v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subI; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4I : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (wz v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subI; [exact W| lia| lia| lia].
Qed.

(** a zero (an addressable) shadow across stores that only touch application memory (A_i2wKitA's) *)
Lemma shz0_munchI : forall W (m m' : mem) P len,
  shz0 psegs m P len -> munch W m m' -> Forall (fun iv => amem_rng (fst iv) (snd iv - fst iv)) W ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 -> shz0 psegs m' P len.
Proof.
  intros W m m' P len H MU FW P0 P8 L0 PH.
  eapply ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact H|].
  intros a Ha.
  assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  apply MU. rewrite Mem.wa_unsigned by (unfold SHB in SR; lia).
  clear - FW SR. induction FW as [|[l h] W' Hlh FW' IH]; cbn [outside fst snd] in *; [exact I|].
  split; [| exact IH]. unfold amem_rng, HIGHMEM_LO, SHB in *. lia.
Qed.
Lemma shz_munchI : forall W (m m' : mem) P len,
  shz psegs m P len -> munch W m m' -> Forall (fun iv => amem_rng (fst iv) (snd iv - fst iv)) W ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 -> shz psegs m' P len.
Proof.
  intros W m m' P len H MU FW P0 P8 L0 PH.
  eapply ZiRepLawsA.shz_keepK; [exact P0| exact P8| exact L0| exact H|].
  intros a Ha.
  assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  apply MU. rewrite Mem.wa_unsigned by (unfold SHB in SR; lia).
  clear - FW SR. induction FW as [|[l h] W' Hlh FW' IH]; cbn [outside fst snd] in *; [exact I|].
  split; [| exact IH]. unfold amem_rng, HIGHMEM_LO, SHB in *. lia.
Qed.

(** the z_stream's 112 bytes have 14 shadow bytes *)
Lemma nshz112I : forall P, 0 <= P -> P mod 8 = 0 -> Z.of_nat (nshz P 112) = 14.
Proof.
  intros P P0 P8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the shadow of an address below 2^47 lies below HighMem *)
Lemma shadow_lowI : forall a, 0 <= a < 2^47 -> shadow_of a < HIGHMEM_LO.
Proof. intros a Ha. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. Qed.

(** agreement off a store set *)
Lemma munch_agreeI : forall W (m m' : mem) lo hi, munch W m m' -> 0 <= lo -> hi <= 2^64 ->
  (forall x, lo <= x < hi -> outside W x) -> ZiRepLawsA.agree_on m m' lo hi.
Proof. intros W m m' lo hi MU L0 H1 H x Hx. apply MU. rewrite Mem.wa_unsigned by lia. apply H. exact Hx. Qed.

(** the z_stream's cells under agreement on its 112 bytes (ZiRepLawsA.srep_infA_at_keep's first part) *)
Ltac rwkI AZ := eapply ZiRepLawsA.rw_cells_keepK; [eassumption|]; eapply ZiRepLawsA.agree_on_sub; [exact AZ| |];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
Lemma zsrepA_keepI : forall mok za zf (m m' : mem) pv S z, ZRepA.zsrepA mok za zf m pv S z ->
  ZiRepLawsA.agree_on m m' pv (pv + 112) -> ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ZS AZ.
  destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                  & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
  split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|].
  split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|].
  split; [exists ma; split; [exact MOK| rwkI AZ]|].
  split; [exists ni, ai, no, ao, rs; split; [rwkI AZ| split; [rwkI AZ| split; [rwkI AZ| split; [rwkI AZ| rwkI AZ]]]]|].
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))).
Qed.

Section IghA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** a client address at sp is off the callee's 16-byte frame *)
  Lemma client_off_frameI : forall L RNG st LB (m : mem) spZ lo a,
    AHEAPa L RNG st LB m -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 16 <= spZ ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB spZ a -> ~ (spZ - 16 <= a < spZ).
  Proof.
    intros L RNG st LB m spZ lo a HP LOA LOH LOS CA.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (BB : forall b, In b LB -> 0 <= ABase.ab_addr b /\ ABase.ab_addr b + ABase.ab_size b <= ATOP).
    { intros b Hb. pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B1 & B2 & B3).
      unfold ABase.AIMG_HI in B1. lia. }
    assert (CB : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= ABase.AIMG_HI).
    { intros iv Hiv. split; [exact (AMalloc_iface.AI_aci_lo AI iv Hiv)| exact (AMalloc_iface.AI_aci_img AI iv Hiv)]. }
    unfold AMalloc_iface.aclient_addr in CA. unfold ABase.AIMG_HI in CB. unfold HIGHMEM_LO in LOH.
    destruct CA as [CA|[CA|[CA|CA]]].
    - lia.
    - destruct CA as (iv & Hiv & H1). destruct (CB iv Hiv). lia.
    - destruct CA as (b & Hb & H1). destruct (BB b Hb). lia.
    - destruct CA as (a' & R & ->).
      assert (A' : 0 <= a' < 2^47).
      { destruct R as [R|[R|R]].
        - lia.
        - destruct R as (iv & Hiv & H1). destruct (CB iv Hiv). lia.
        - destruct R as (cls & A0 & n0 & Hb & H1). destruct (BB _ Hb) as [B1 B2]. cbn in B1, B2. lia. }
      unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

  Theorem igh_okA : A_ighStmt.inflateGetHeader_stmtA AI.
  Proof.
    unfold A_ighStmt.inflateGetHeader_stmtA.
    intros L RNG s LB FK Lm HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv hp hid z ist h dn
      HP MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 SR IBL PVB PVS HID HAH HP0 HP8 DC DSH DAM DIM DST HPB DAP
      RSTK RSTKS RIMG RIMGS RPV RPVS RBLK RD RDS.
    (* sp as a number *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_ighStmt.IGH_STACK_A in LOS, SZ0.
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; unfold HIGHMEM_LO in LOH; lia).
    (* the twin and its witnesses *)
    pose proof SR as (s' & SQR & S & W & h0 & SAt).
    pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
    destruct (seq_factsI ist s' SQ) as (EMD & EWR & ESB & EWB).
    pose proof SAt as (ZSR & GZ & SC & LN & WK & CD & WN & RG & BL & WRb & APt & IV & SH).
    pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
    pose proof ZSR as (ZS56 & ZS64 & ZS72 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    pose proof RG as (RM & _ & RWR & _). unfold HEAD, SYNC in RM.
    pose proof SH as (SZP & SZS & SZW).
    pose proof WRb as (WS & WW & WZ).
    pose proof APt as (APS & APW).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM, APS, APW, SZS, WS.
    destruct (ZiRepLawsA.isk_blocksA_fp Lm s' ist S W BL ESB EWB) as (FPS & FPW).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in FPS.
    (* the state's block: in LB by IBL, so above the image and below ATOP *)
    pose proof BL as (GS & GW).
    destruct GS as ([[pS AS] nS] & LS & ES & ESZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in ES, ESZ.
    unfold A_hookStmt.HOOK_HDR_A, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ES, ESZ.
    pose proof (IBL _ _ LS) as HSB.
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pS AS nS HP (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ HSB))))
      as (NBS & (ABKS & N0S & ATPS & A16S) & R1S & R2S & _).
    assert (BLKB : forall b blk, Lm b = Some blk ->
              ABase.AIMG_HI <= ab3_addr blk /\ 0 <= ab3_size blk /\ ab3_addr blk + ab3_size blk <= ATOP).
    { intros b blk HL. pose proof (IBL b blk HL) as HI. destruct blk as [[p0 A0] n0].
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ HI))))
        as B. cbn [to_ablock ABase.ab_addr ABase.ab_size] in B. unfold ab3_addr, ab3_size. cbn [fst snd]. exact B. }
    (* the header's block *)
    destruct HPB as ([[pH AH0] nH] & HbH & HB1 & HB2). unfold ab3_addr, ab3_size in HB1, HB2. cbn [fst snd] in HB1, HB2.
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ HbH))))
      as HBB.
    cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd] in HBB.
    (* the stream's footprint: below 2^47, and below the stack or at / above sp *)
    assert (PVB47 : pv + 112 <= 2^47) by (clear - PVM; unfold amem_rng, SHB in PVM; lia).
    assert (FPB : forall x, LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) x ->
                    0 <= x < 2^47 /\ (x < lo \/ spZ <= x)).
    { intros x [FX|FX].
      - unfold LibRepA.fp_strmA in FX. clear - FX PVS PV0 PVB47. lia.
      - destruct FX as (b & blk & _ & HL & HX). destruct (BLKB b blk HL) as (B1 & B2 & B3).
        unfold ABase.AIMG_HI in B1. clear - HX B1 B2 B3 AH LOA. lia. }
    assert (OFF : forall x, LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) x ->
                    ~ (spZ - 16 <= x < spZ)).
    { intros x FX. destruct (FPB x FX) as [_ X]. clear - X LOS. lia. }
    assert (OFFS : forall x, LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) x ->
                     ~ (spZ - 16 <= shadow_of x < spZ)).
    { intros x FX. destruct (FPB x FX) as [X _]. pose proof (shadow_lowI x X) as XL. clear - XL LOH LOS. lia. }
    (* the done field apart from the z_stream and from the state *)
    assert (DAPV : hp + 76 <= pv \/ pv + 112 <= hp + 72).
    { assert (PW : forall x, hp + 72 <= x < hp + 72 + 4 -> ~ (pv <= x < pv + 112))
        by (intros x Hx; exact (proj1 (DAP x ltac:(lia)))).
      destruct (apart_of_pointwiseI (hp + 72) 4 pv 112 ltac:(lia) ltac:(lia) PW) as [X|X]; [left| right]; lia. }
    assert (DAPS : hp + 76 <= S \/ S + 7176 <= hp + 72).
    { assert (PW : forall x, hp + 72 <= x < hp + 72 + 4 -> ~ (S <= x < S + 7176))
        by (intros x Hx Hs; exact (proj2 (DAP x ltac:(lia)) (FPS x Hs))).
      destruct (apart_of_pointwiseI (hp + 72) 4 S 7176 ltac:(lia) ltac:(lia) PW) as [X|X]; [left| right]; lia. }
    (* aghA's premises *)
    assert (GEO : A_leafStmt.alfA_geo spZ lo pv S).
    { unfold A_leafStmt.alfA_geo.
      refine (conj LOS (conj SP16 (conj _ (conj _ (conj PV0 (conj PV8 (conj PVM (conj PVS (conj PVI
               (conj _ (conj _ (conj SM (conj _ (conj SI (conj APS _))))))))))))))).
      - clear - SPT TOP47. lia.
      - clear - LOH LOS. lia.
      - clear - SI. lia.
      - clear - S16. Z.div_mod_to_equations. lia.
      - left. clear - ESZ ATPS LOA. lia.
      - clear - LOA AL. lia. }
    assert (FP0 : A_leafStmt.alfA_fp RNG spZ pv S).
    { unfold A_leafStmt.alfA_fp.
      refine (conj RIMG (conj _ (conj RPV (conj _ (conj _ _))))).
      - eapply rng_sub; [exact RSTK| clear - LOS; lia| clear - SPT; lia].
      - rewrite (nshz112I pv) in RPVS by (clear - PV0 PV8; lia). exact RPVS.
      - eapply rng_sub; [exact R1S| clear - ES; lia| clear - ESZ; lia].
      - eapply rng_sub; [exact R2S| |]; unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF;
          rewrite !Z.shiftr_div_pow2 by lia; clear - ES ESZ A16S N0S ABKS; unfold ABase.ablk, ABase.AIMG_HI in ABKS;
          Z.div_mod_to_equations; lia. }
    assert (ZSH : rw_cells psegs m (pv + 56)
                    [C8 (wz S); C8 (wz (ZRepA.hka_za ZRepA.HKA_FA)); C8 (wz (ZRepA.hka_zf ZRepA.HKA_FA))]).
    { change [C8 (wz S); C8 (wz (ZRepA.hka_za ZRepA.HKA_FA)); C8 (wz (ZRepA.hka_zf ZRepA.HKA_FA))]
        with ([C8 (wz S)] ++ [C8 (wz (ZRepA.hka_za ZRepA.HKA_FA)); C8 (wz (ZRepA.hka_zf ZRepA.HKA_FA))]).
      apply Startup_kit.rw_cells_app. split; [exact ZS56|]. cbn [cells_size csize Nat.add].
      change [C8 (wz (ZRepA.hka_za ZRepA.HKA_FA)); C8 (wz (ZRepA.hka_zf ZRepA.HKA_FA))]
        with ([C8 (wz (ZRepA.hka_za ZRepA.HKA_FA))] ++ [C8 (wz (ZRepA.hka_zf ZRepA.HKA_FA))]).
      apply Startup_kit.rw_cells_app. split.
      - replace (pv + 56 + Z.of_nat 8) with (pv + 64) by lia. exact ZS64.
      - cbn [cells_size csize Nat.add]. replace (pv + 56 + Z.of_nat 8 + Z.of_nat 8) with (pv + 72) by lia. exact ZS72. }
    pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0. pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8m.
    pose proof (ISLayout.isl_wrap _ _ _ _ _ _ _ SC) as C16. pose proof (ISLayout.isl_head _ _ _ _ _ _ _ SC) as C48.
    cbn [ISLayout.q_strm is_mode is_wrap is_head iset_head] in C0, C8m, C16, C48. rewrite Z.add_0_r in C0.
    assert (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]).
    { change [C8 (wz pv); C4 (wz (is_mode s'))] with ([C8 (wz pv)] ++ [C4 (wz (is_mode s'))]).
      apply Startup_kit.rw_cells_app. split.
      - eapply cell_rw_C8I; [exact C0| exact WS| lia| lia].
      - cbn [cells_size csize Nat.add]. replace (S + Z.of_nat 8) with (S + 8) by lia.
        eapply cell_rw_C4I; [exact C8m| exact WS| lia| lia]. }
    assert (LIVE : A_leafStmt.alfA_live m pv S (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (is_mode s')).
    { unfold A_leafStmt.alfA_live. refine (conj ZSH (conj SMD (conj SZP (conj SZS _)))).
      cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.HKA_FA]. unfold A_hookStmt.A_FA_ZALLOC, A_hookStmt.A_FA_ZFREE.
      split; [lia| split; [lia| clear - RM; lia]]. }
    assert (WC : rw_cells psegs m (S + 16) [C4 (wz (is_wrap s'))]) by (eapply cell_rw_C4I; [exact C16| exact WS| lia| lia]).
    assert (HC : rw_cells psegs m (S + 56) [C8 (wz h0)]) by (eapply cell_rw_C8I; [exact C48| exact WS| lia| lia]).
    assert (DCX : rw_cells psegs m (hp + 72) [C4 (wz (bv_unsigned dn))]) by (rewrite Z_to_bv_bv_unsigned; exact DC).
    (* the stores' footprint: application memory *)
    assert (FW1 : Forall (fun iv => amem_rng (fst iv) (snd iv - fst iv)) [(spZ - 16, spZ)]).
    { constructor; [| constructor]. cbn [fst snd]. unfold amem_rng. right. unfold HIGHMEM_LO in LOH |- *.
      clear - LOH LOS SPT TOP47. lia. }
    assert (FW3 : Forall (fun iv => amem_rng (fst iv) (snd iv - fst iv))
                    [(spZ - 16, spZ); (S + 56, S + 64); (hp + 72, hp + 76)]).
    { constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd]; unfold amem_rng.
      - right. unfold HIGHMEM_LO in LOH |- *. clear - LOH LOS SPT TOP47. lia.
      - clear - SM. unfold amem_rng in SM. lia.
      - clear - DAM. unfold amem_rng in DAM. lia. }
    refine (A_leafF.aghA_ok RNG FR fc spZ lo pv S hp _ m (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA)
              (is_mode s') (is_wrap s') h0 (bv_unsigned dn)
              ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              GEO FP0 ST MI RT LIVE WC RWR HC DCX DSH HP0 HP8 DAM DIM DST DAPV DAPS RD RDS _ _).
    - (* wrap & 2 = 0: Z_STREAM_ERROR, only the frame written *)
      intros KH m' a1' a2' a3' a4' a5' a6' a7' MU WM MI' RT' ST'.
      assert (EM : InflateApi2.inflateGetHeader_m ist hid h = (ist, Z_STREAM_ERROR, h)).
      { unfold InflateApi2.inflateGetHeader_m, Inflate.inflateStateCheck. rewrite <- EMD, <- EWR.
        replace ((is_mode s' <? HEAD) || (SYNC <? is_mode s')) with false
          by (unfold HEAD, SYNC; symmetry; apply orb_false_iff; split; apply Z.ltb_ge; lia).
        replace (Z.land (is_wrap s') 2 =? 0) with true by (symmetry; apply Z.eqb_eq; exact KH).
        reflexivity. }
      unfold A_ighStmt.igh_postA. rewrite EM. cbv beta iota.
      exists t0, t1, t2, a1', a2', a3', a4', a5', a6', a7', t3, t4, t5, t6, FR, fc, m'.
      rewrite USP.
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (AMalloc_iface.AI_frame AI _ _ _ _ m m' _ HP MU WM _).
        constructor; [| constructor]; cbn [fst snd]. left; left. clear - LOA LOS SPT TOP47. lia. }
      split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
      split.
      { unfold stk_shz0, A_ighStmt.IGH_STACK_A in SZ0 |- *. eapply shz0_munchI; [exact SZ0| exact MU| exact FW1| | | |].
        - unfold HIGHMEM_LO in LOH. clear - LOH LOS. lia.
        - clear - SP16. Z.div_mod_to_equations. lia.
        - lia.
        - clear - SPT TOP47. lia. }
      split.
      { intros a Ha CA NX. split; [| apply WM]. apply MU. rewrite (Mem.wa_unsigned a Ha). cbn [outside].
        split; [exact (client_off_frameI L RNG (psa_m s) _ m spZ lo a HP LOA LOH LOS CA)| exact I]. }
      split; [unfold Z_STREAM_ERROR; lia|].
      split.
      { apply (ZiRepLawsA.srep_infA_frame m m' Lm HA pv z ist SR).
        intros a Ha PA. split; [| apply WM].
        apply MU. rewrite (Mem.wa_unsigned a Ha). cbn [outside]. split; [| exact I].
        destruct PA as [PA|(a' & PA & ->)]; [exact (OFF a PA)| exact (OFFS a' PA)]. }
      split; [reflexivity|].
      split; [intros E; exfalso; unfold Z_STREAM_ERROR, Z_OK in E; lia|].
      intros _. split; [reflexivity|].
      assert (AGD : ZiRepLawsA.agree_on m m' (hp + 72) (hp + 76)).
      { eapply munch_agreeI; [exact MU| lia| clear - HB2 HBB AH; lia|].
        intros x Hx. cbn [outside]. split; [clear - Hx DST LOS; lia| exact I]. }
      eapply ZiRepLawsA.rw_cells_keepK; [exact DC|]. eapply ZiRepLawsA.agree_on_sub; [exact AGD| lia| cbn; lia].
    - (* gzip wrap: Z_OK, the head field and the done field written *)
      intros KH m' a1' a2' a3' a4' a5' a6' a7' MU WM MI' RT' ST' LIVE' HC' DC'.
      assert (EM : InflateApi2.inflateGetHeader_m ist hid h = (iset_head ist hid, Z_OK, GzHeader.gzh_set_done h 0)).
      { unfold InflateApi2.inflateGetHeader_m, Inflate.inflateStateCheck. rewrite <- EMD, <- EWR.
        replace ((is_mode s' <? HEAD) || (SYNC <? is_mode s')) with false
          by (unfold HEAD, SYNC; symmetry; apply orb_false_iff; split; apply Z.ltb_ge; lia).
        replace (Z.land (is_wrap s') 2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KH).
        reflexivity. }
      unfold A_ighStmt.igh_postA. rewrite EM. cbv beta iota.
      exists t0, t1, t2, a1', a2', a3', a4', a5', a6', a7', t3, t4, t5, t6, FR, fc, m'.
      rewrite USP.
      assert (OUT3 : forall x, (LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) x) ->
                       ~ (S + 56 <= x < S + 64) ->
                       outside [(spZ - 16, spZ); (S + 56, S + 64); (hp + 72, hp + 76)] x).
      { intros x FX NS. cbn [outside]. split; [exact (OFF x FX)|]. split; [exact NS|]. split; [| exact I].
        intros Hx. destruct (DAP x Hx) as (N1 & N2). destruct FX; contradiction. }
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (AMalloc_iface.AI_frame AI _ _ _ _ m m' _ HP MU WM _).
        constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
        - left; left. clear - LOA LOS SPT TOP47. lia.
        - right; left. exists (to_ablock (pS, AS, nS)). split; [apply in_or_app; left; apply in_map; exact HSB|].
          cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
        - right; left. exists (to_ablock (pH, AH0, nH)). split; [apply in_or_app; left; apply in_map; exact HbH|].
          cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - HB1 HB2. lia. }
      split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
      split.
      { unfold stk_shz0, A_ighStmt.IGH_STACK_A in SZ0 |- *. eapply shz0_munchI; [exact SZ0| exact MU| exact FW3| | | |].
        - unfold HIGHMEM_LO in LOH. clear - LOH LOS. lia.
        - clear - SP16. Z.div_mod_to_equations. lia.
        - lia.
        - clear - SPT TOP47. lia. }
      split.
      { intros a Ha CA NX. split; [| apply WM]. apply MU. rewrite (Mem.wa_unsigned a Ha).
        unfold A_ighStmt.ighX in NX. cbn [outside].
        split; [exact (client_off_frameI L RNG (psa_m s) _ m spZ lo a HP LOA LOH LOS CA)|].
        split; [intros Hx; apply NX; right; left; apply FPS; clear - Hx; lia|].
        split; [intros Hx; apply NX; right; right; exact Hx| exact I]. }
      split; [unfold Z_OK; lia|].
      split.
      { (* the representation at the model's new state, its twin iset_head s' hid *)
        unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
        exists (iset_head s' hid).
        split; [exact (ZiSeqR.seqr_mk _ _ (seq_headI ist s' hid SQ) (ZiSeqR.seqr_reqwrap _ _ SQR)
                         (ZiSeqR.seqr_reqbits _ _ SQR))|].
        exists S, W, hp.
        assert (AZ : ZiRepLawsA.agree_on m m' pv (pv + 112)).
        { eapply munch_agreeI; [exact MU| clear - PV0; lia| clear - PVB47; lia|].
          intros x Hx. apply OUT3; [left; exact Hx|]. clear - Hx APS. lia. }
        assert (AS1 : ZiRepLawsA.agree_on m m' (S + 168) (S + 7160)).
        { eapply munch_agreeI; [exact MU| clear - SI; lia| clear - SH47; lia|].
          intros x Hx. apply OUT3; [right; apply FPS; clear - Hx; lia| clear - Hx; lia]. }
        unfold ZiRepA.srep_infA_at_hz.
        refine (conj (zsrepA_keepI _ _ _ m m' pv S z ZSR AZ) (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
                 (conj RG (conj BL (conj _ (conj APt (conj IV _)))))))))))).
        - (* the header map at the new id *)
          unfold ZRepA.gzh_addrA. cbn [is_head iset_head].
          destruct (Z.eqb_spec hid 0) as [E|_]; [lia|].
          split; [exact HID|]. split; [exact HAH|]. unfold ABase.AIMG_HI in HBB. clear - HP0 HB2 HBB AH. lia.
        - (* the scalars: the head field written, every other field kept *)
          assert (CH : MemRel.cell Segs6a.s6a_segs m' (S + 56) 8 hp).
          { pose proof (CellBridge.rw_cells_C8_cell psegs m' (S + 56) (wz hp) HC') as C.
            rewrite unsigned_lit in C by (unfold ABase.AIMG_HI in HBB; clear - HP0 HB2 HBB AH; lia). exact C. }
          assert (AO : MemRel.agree_out [(spZ - 16, 16); (S + 56, 8); (hp + 72, 4)] m m').
          { intros x NI. apply MU. cbn [MemRel.in_franges] in NI. cbn [outside].
            split; [intros Hx; apply NI; left; lia|]. split; [intros Hx; apply NI; right; left; lia|].
            split; [intros Hx; apply NI; right; right; left; lia| exact I]. }
          assert (HF : forall x, MemRel.in_franges [(spZ - 16, 16); (S + 56, 8); (hp + 72, 4)] x -> S <= x < S + 7176 ->
                         S + 56 <= x < S + 56 + Z.of_nat 8).
          { intros x IX SX. cbn [MemRel.in_franges Z.of_nat Pos.of_succ_nat Pos.succ] in IX |- *.
            destruct IX as [IX|[IX|[IX|[]]]]; [| lia|].
            - exfalso. clear - IX SX ESZ ATPS LOA LOS. lia.
            - exfalso. clear - IX SX DAPS. lia. }
          exact (MemRel.fields_agree_field Segs6a.s6a_segs _ m m' S ISLayout.isl_layout _ 7176 9%nat 56 8%nat hp SC eq_refl
                   ltac:(vm_compute; reflexivity) ISLayout.isl_layout_within AO HF CH ltac:(lia) ltac:(lia)).
        - eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS1| lia| lia]| exact LN].
        - eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS1| lia| lia]| exact WK].
        - eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS1| lia| lia]| exact CD].
        - (* the window *)
          cbn [is_window iset_head]. intros WNZ. destruct (WIV WNZ) as (WB0 & WLEN & W16 & WIH & WT & WAM).
          assert (AW : ZiRepLawsA.agree_on m m' W (W + arr_len (is_window s'))).
          { eapply munch_agreeI; [exact MU| clear - WIH; lia| clear - WT; lia|].
            intros x Hx. apply OUT3; [right; apply (FPW WNZ); exact Hx|].
            destruct (APW WNZ) as (_ & AW2). clear - Hx AW2. lia. }
          eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| | exact (WN WNZ)].
          replace (W + 1 * arr_len (is_window s')) with (W + arr_len (is_window s')) by lia. exact AW.
        - (* writable *)
          unfold ZiRepA.isk_wrA. cbn [is_window iset_head].
          split; [exact (wr_at_transport psegs m m' S _ WS WM)|].
          split; [intros WNZ; exact (wr_at_transport psegs m m' W _ (WW WNZ) WM)| exact (wr_at_transport psegs m m' pv 112 WZ WM)].
        - (* the shadow *)
          unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [is_window iset_head].
          split; [eapply shz0_munchI; [exact SZP| exact MU| exact FW3| lia| exact PV8| lia| lia]|].
          split; [eapply shz0_munchI; [exact SZS| exact MU| exact FW3| lia| clear - S16; Z.div_mod_to_equations; lia| lia| lia]|].
          intros WNZ. destruct (WIV WNZ) as (WB0 & WLEN & W16 & WIH & WT & WAM).
          eapply shz_munchI; [exact (SZW WNZ)| exact MU| exact FW3| lia| clear - W16; Z.div_mod_to_equations; lia
                             | rewrite WLEN; apply Z.pow_pos_nonneg; lia| lia]. }
      split; [reflexivity|].
      split; [intros _; exact DC'|].
      intros E. exfalso. apply E. reflexivity.
  Qed.
End IghA.

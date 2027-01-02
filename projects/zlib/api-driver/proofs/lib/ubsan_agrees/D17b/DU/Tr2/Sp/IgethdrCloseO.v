(*                     (claim                  ;     's           order, helper piece of row U_A18): the rc = Z_OK close of the
   inflateGetHeader arm (DU, r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}). After the site
                                       (        ) returns, the arm writes the 48-byte ihdr record at PDSL_STATICS + 40 (and
   nothing else); [igethdr_close_ok_minvc] closes MemInvPc at the library representation [librep] over the new model state
   [sd_t d (zt_set_ihdr (d_t d) hid)], from MemInvPc at the site's representation [P] and the site's close premise
   [igethdr_close_ok librep P t ..]. [igethdr_close_presP] gives presP F W for ANY W across the same write (the record lies in
   the library's statics [plib_w]).
   Route: 11-15 D17b/DP/Sp/P_infhdrO.v l.1579-1638 (MC13 / PR1213: every conjunct transported off [IH_REC, IH_REC + 48) =
   [PDSL_STATICS + 40, PDSL_STATICS + 88), heap blocks through RHEAP_block_range_proof; the library representation from the
   close premise in place of the 11-15 SETIHDR). The arena-chain transport is P_fr_mut2.arena_chain_keep's text (local copy,
   so this module does not pull P_fr_mut2's imports). Statement agreed with                   *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import igethdr_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the size of a concrete cell list, by conversion once *)
Local Ltac szc :=
  lazymatch goal with
  | |- context [Z.of_nat (cells_size ?cs)] => let v := eval cbn in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** the three scratch payload cells' sizes without unary nat reduction (cbn on [CB 32768 _] costs ~58 s) *)
Local Lemma szCB : forall n bs, Z.of_nat (cells_size [CB n bs]) = Z.of_nat n.
Proof. intros n bs. cbn [cells_size csize]. rewrite Nat.add_0_r. reflexivity. Qed.
Local Lemma n8192 : Z.of_nat 8192 = 8192.  Proof. vm_compute. reflexivity. Qed.
Local Lemma n16384 : Z.of_nat 16384 = 16384.  Proof. vm_compute. reflexivity. Qed.
Local Lemma n32768 : Z.of_nat 32768 = 32768.  Proof. vm_compute. reflexivity. Qed.

(** P_fr_mut2.arena_chain_keep (D17b/DU/Tr2/Sp/P_fr_mut2.v l.106), same text *)
Local Lemma arena_chain_keepIC : forall m m' head ar LA,
  (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
  arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
  - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
Qed.

Section IgethdrClose.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** MemInvPc after the 48-byte ihdr record write, at the library representation and the model state with the header set *)
  Lemma igethdr_close_ok_minvc : forall (P : mem -> DS -> list Z -> list block -> list block -> Prop)
      (F : actxP) (d : DS) (st : PState) (m m' : mem) (c : vmc) (t : DslZlib.zt) (hid H pe pn pc emx nmx cmx : Z),
    pactx_ok F -> MemInvPc P hp F d st m c -> d_t d = t ->
    igethdr_close_ok librep P t hid H pe pn pc emx nmx cmx ->
    rw_cells psegs m' (PDSL_STATICS + 40) [C8 (Z_to_bv 64 H); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                          C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
    munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MemInvPc librep hp F (sd_t d (zt_set_ihdr (d_t d) hid)) st m' c.
  Proof.
    intros P F d st m m' c t hid H pe pn pc emx nmx cmx AOK MC ET CLOSE RW MU WM MI'.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold ARM_STACK_P, P_TR_FRAME in ALO, AAB.
    (* a cell range clear of the record: unchanged *)
    assert (T : forall A0 cs, rw_cells psegs m A0 cs ->
                A0 + Z.of_nat (cells_size cs) <= PDSL_STATICS + 40 \/ PDSL_STATICS + 88 <= A0 -> rw_cells psegs m' A0 cs).
    { intros A0 cs H0 D. eapply rw_cells_transport; [exact H0| exact MU| exact WM|]. cbn [disjoint_from]. split; [exact D| exact I]. }
    (* a range inside a heap block (blocks lie outside the image) *)
    assert (TB : forall b A0 cs, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
                 rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
    { intros b A0 cs Hb B1 B2 H0. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply T; [exact H0|]. unfold PDSL_STATICS. clear - B1 B2 R1 R3 R4 R5. lia. }
    (* the stack side: every SPF-relative cell lies above the record *)
    assert (TS : forall A0 cs, rw_cells psegs m A0 cs -> ac_lo F <= A0 -> rw_cells psegs m' A0 cs).
    { intros A0 cs H0 HA. apply T; [exact H0|]. right. unfold PDSL_STATICS. clear - HA CE AL. lia. }
    (* the conjuncts at m', stated at d *)
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. apply TS; [exact V|]. unfold P_V_OFF. clear - ALO. lia. }
    assert (WF' : vm_wf (sd_t d (zt_set_ihdr (d_t d) hid))) by (destruct WF; constructor; assumption).
    assert (BAND' : PCONSTS_any F m').
    { destruct BAND as (af & rp & PCB). exists af, rp. unfold PCONSTS in *. destruct PCB as (PC1 & PC2 & PC3).
      split; [| split]; (apply TS; [eassumption| unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; clear - ALO; lia]). }
    assert (CH' : arena_chain psegs m' (mv_arena c) (d_arena d) LA).
    { eapply arena_chain_keepIC; [| exact CH]. intros b A0 cs Hb B1 B2 H0.
      apply (TB b); [apply in_or_app; right; apply in_or_app; left; exact Hb| exact B1| exact B2| exact H0]. }
    assert (SCR' : scratch_ok m' (sd_t d (zt_set_ihdr (d_t d) hid)) LA).
    { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
      assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity. }
      assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity. }
      assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity. }
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [apply T; [exact SCC| left; szc; unfold PDSL_STATICS; lia]|].
      split; [apply (TB _ _ _ IN1); [cbn [blk_addr fst snd]; lia| rewrite szCB, n8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]|].
      split; [apply (TB _ _ _ IN2); [cbn [blk_addr fst snd]; lia| rewrite szCB, n16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]|].
      apply (TB _ _ _ IN3); [cbn [blk_addr fst snd]; lia| rewrite szCB, n32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
    assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      constructor; [| constructor]. right; left. cbn [fst snd]. unfold PDSL_STATICS, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
    assert (LR' : librep m' (sd_t d (zt_set_ihdr (d_t d) hid)) (pws c) LA LBL)
      by exact (CLOSE st m m' d (pws c) (ac_lb F) LA LBL LR HP ET RW MU WM).
    assert (ALLOCINJ' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { destruct ALLOCINJ as (AE1 & AE2 & AE3 & rest & LRr & AE4). unfold allocinj_cells.
      split; [apply T; [exact AE1| right; unfold PAEF_BLOCK, PDSL_STATICS; lia]|].
      split; [apply T; [exact AE2| right; unfold PAEF_BLOCK, PDSL_STATICS; lia]|].
      split; [apply T; [exact AE3| right; unfold PAEF_BLOCK, PDSL_STATICS; lia]|].
      exists rest. split; [exact LRr| apply T; [exact AE4| right; unfold PAEF_EXT, PDSL_STATICS; lia]]. }
    assert (SO' : stdout_file m' (ps_so st)).
    { destruct SO as (flags & mode & tail & bufbytes & SF1 & SF2 & SF3 & SF4 & SF5 & SF6).
      exists flags, mode, tail, bufbytes. split; [apply T; [exact SF1| left; szc; unfold PDSL_STATICS; lia]|].
      split; [exact SF2|]. split; [apply T; [exact SF3| right; unfold PDSL_STATICS; lia]|].
      split; [exact SF4|]. split; [exact SF5| exact SF6]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (QI1 & QI2 & QI3 & QI4 & QI5).
    assert (PAY' : bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d))).
    { eapply bytes_at_transport; [exact PAY| exact MU|]. cbn [disjoint_from]. split; [| exact I]. unfold to_bytes. rewrite length_map.
      unfold zlength in *. unfold PDSL_STATICS. clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5. lia. }
    assert (CFG' : bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))).
    { eapply bytes_at_transport; [exact CFG| exact MU|]. cbn [disjoint_from]. split; [| exact I]. unfold to_bytes. rewrite length_map.
      unfold zlength in *. unfold PDSL_STATICS. clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5. lia. }
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]) by (apply T; [exact ERR| right; unfold RERRNO, PDSL_STATICS; lia]).
    assert (UP' : stdout_ptr_cells m').
    { destruct UP as [UPa UPb]. unfold stdout_ptr_cells.
      split; [apply T; [exact UPa| left; szc; unfold PGOT_STDOUT, PDSL_STATICS; lia]| apply T; [exact UPb| left; szc; unfold PSTDOUT_CONST, PDSL_STATICS; lia]]. }
    assert (UR' : prelro_cells0 m').
    { intros a Ha. rewrite <- (UR a Ha). apply MU. unfold PRELRO_LO, PRELRO_HI in Ha. unfold wz. rewrite unsigned_lit by lia.
      cbn [outside]. split; [| exact I]. unfold PDSL_STATICS. lia. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I]. right.
      unfold PDSL_STATICS. clear - CE AL. lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [| constructor]. cbn [fst snd].
      unfold RAUXV_CELL, PDSL_STATICS. split; [clear - CE ALO AAB AL; lia| left; lia]. }
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL|]. split; [exact WF'|]. split; [exact BAND'|].
    split; [exact CH'|]. split; [exact SCR'|]. split; [exact HP'|]. split; [exact LR'|].
    split; [exact ALLOCINJ'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|].
    split; [exact MI'|]. split; [exact ST'| exact AUX'].
  Qed.

  (** what the record write keeps for the spine: every [pclient] byte, for ANY window [W] (the record is in [plib_w]) *)
  Lemma igethdr_close_presP : forall (P : mem -> DS -> list Z -> list block -> list block -> Prop)
      (F : actxP) (d : DS) (st : PState) (m m' : mem) (c : vmc) (W : Z -> Prop),
    pactx_ok F -> MemInvPc P hp F d st m c ->
    munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros P F d st m m' c W AOK MC MU WM a Ha HC.
    destruct MC as (LA & LBL & errv & _ & _ & _ & _ & _ & _ & HP & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by exact Ha. cbn [outside]. split; [| exact I].
    unfold pclient in HC. destruct HC as [[HS _]|[(b & Hb & Hr)|[_ NU]]].
    - unfold PDSL_STATICS. clear - HS CE ALO AL. lia.
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (R1 & _ & R3 & R4 & R5).
      unfold PDSL_STATICS. clear - Hr R1 R3 R4 R5. lia.
    - intros X. apply NU. left. unfold PLIB_W_LO, PLIB_W_HI. unfold PDSL_STATICS in X. lia.
  Qed.
End IgethdrClose.

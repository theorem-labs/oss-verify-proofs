(*              (ASan deflate, deflateSetDictionary): the proof of A_sdbStmt.asdA_body: D6A/SetDict6aD.sd_loopsA's
   E1 run, carried onto the walk's machine state (mkst over mkFP F fc is MS; the end registers as a full tree, CkP's
   rfull), with its premises from the statement's (the frame's slot 176 and its mapped spill slots from the head's
   asdA_frame) and its post turned into what the tail pieces read: the E1 cells as rw_cells (written bytes are
   mapped, so writable), the frame from the head's cells outside the body's write set and the body's own spills.
   zlib 1.4 (                 ): the frame is 304 bytes, the E1 run takes its first 200 with strm at slot 192
   (mmap-port's 1.4 SetDict6aD.sd_loopsA, entry registers s2 / s7 / s9 / s10 / s11, exit s8); the head's frame is
   A_sdStmt.asdA_fwframe (slot 80 = pv + 8); the body leaves the slots 48 .. 88 and 192 .. 304 alone and spills the
   tail's 88 .. 112 (SetDict6aC.TSL). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel DSLayout ZSLayout FillWinMem SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DKBase6a FillWin6aA FillWinF6aK SetDict6aA SetDict6aC SetDict6aD AsanCalleeFk6a AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_sdStmt A_sdtStmt A_sdbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.RegsFull.
Module SK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.
Module SKA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.CellBridge.
Module SDC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SetDict6aC.
Module SDD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SetDict6aD.

(** a silent footprint run from a full-tree state, then the walk on from its end (BridgeKit.evt_of_msteps_mkR's) *)
Lemma evtF_of_mstepsF_mkR : forall segs RNG (Q : machine_state -> Prop) (R F : bvmap 5 word) (pc pc' : word) (fc : bv 32)
    (m m' ro : word -> option byte) (R' : bvmap 5 word),
  RF.rfull R ->
  mstepsF segs RNG (@OP.mkst (OP.mkFP F fc) R pc m ro) (@OP.mkst (OP.mkFP F fc) R' pc' m' ro) ->
  (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
     R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
     evtF segs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F pc' fc None m' ro)) ->
  evtF segs RNG Q (MS R F pc fc None m ro).
Proof.
  intros segs RNG Q R F pc pc' fc m m' ro R' HR HS HQ.
  rewrite !BK.mkst_MS in HS.
  pose proof (RF.msteps_rfull segs _ _ (mstepsF_msteps segs RNG _ _ HS) HR) as HR'. cbn [ms_regs MS] in HR'.
  destruct HR' as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                   & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E).
  destruct (HQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) as (ms2 & H2 & HQ2).
  exists ms2. split; [| exact HQ2]. eapply mstepsF_trans; [exact HS|]. rewrite E. exact H2.
Qed.

(** kit cells: one cell then the rest, and the same cells at an equal address *)
Lemma rw_cons : forall (m : mem) A c cs,
  rw_cells psegs m A [c] -> rw_cells psegs m (A + Z.of_nat (csize c)) cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A c cs H1 H2. apply (proj2 (SK.rw_cells_app psegs m A [c] cs)). cbn [cells_size]. rewrite Nat.add_0_r.
  split; assumption.
Qed.
Lemma rw_at_eq : forall (m : mem) A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs E H. subst B. exact H. Qed.
Lemma rw_split1 : forall (m : mem) A c cs,
  rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. apply (proj1 (SK.rw_cells_app psegs m A [c] cs)) in H. cbn [cells_size] in H.
  rewrite Nat.add_0_r in H. exact H.
Qed.

(** mapped bytes are writable *)
Lemma wr_at_of_mapped : forall (m : mem) a n, MemRel.mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 ->
  Mem.wr_at psegs m a n.
Proof.
  intros m a n H H0 H1. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (Hm : m (Mem.wa (a + i)) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  unfold wview. destruct (m (Mem.wa (a + i))); [discriminate | contradiction].
Qed.

(** an E1 cell on mapped bytes is a kit cell *)
Lemma rw_of_cell8 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 8 v -> MemRel.mapped m a 8 -> 0 <= a ->
  a + 8 <= 2 ^ 64 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CBr.cell_ro_cells_C8 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.
Lemma rw_of_cell4 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 4 v -> MemRel.mapped m a 4 -> 0 <= a ->
  a + 4 <= 2 ^ 64 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CBr.cell_ro_cells_C4 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma mapped_sub' : forall (m : mem) a n a' n', MemRel.mapped m a n -> a <= a' -> a' + n' <= a + n ->
  MemRel.mapped m a' n'.
Proof. intros m a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

Lemma shadow_of_div : forall x, 0 <= x -> shadow_of x = x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Section Proof.
Context {rc : runConstT}.

Theorem asdA_body_ok : asdA_body.
Proof.
  intros RNG F fc sp lo pv S Q m p zp ds ROM nxt avl wv jA jB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
         y3 y4 y5 y6 y7 a1 a2 a3 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 GEO FP ST MI RTC FR EPV ENV WV K.
  destruct ENV as (HFW & HF & Hwrap0 & HD2 & PV2 & HROM & ROM_local & HUB & HSHW & HAM & HINP & HLFimg & HAP & L0 & HB0
                   & Hq0 & Hhw0).
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  pose proof FP as (P1 & P2 & P3 & P4 & P5 & P6).
  unfold HIGHMEM_LO in G4. unfold amem_rng, SHB, HIGHMEM_LO in G7, G11.
  (* sd_loopsA's frame premises (zlib 1.4: the spill area is the frame's first 200 bytes, strm at slot 192) *)
  assert (HFRimg : forall x, sp - 304 <= x < sp - 304 + 200 -> DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI -> False).
  { intros x Hx Hi. unfold DKBase6a.IMG6A_HI in Hi. lia. }
  assert (HFRap : MemRel.disj_franges (SetDict6aA.RGS S p zp ds) (sp - 304) 200).
  { intros x Hx. apply HAP. lia. }
  assert (HFRb : sp - 304 + 304 <= 2 ^ 47) by lia.
  assert (HFR : rng RNG (sp - 304) 200) by (eapply rng_sub; [exact P2 | lia | lia]).
  pose proof FR as FRs. unfold asdA_fwframe in FRs.
  apply (proj1 (SK.rw_cells_app psegs m (sp - 304) [CB 48 jA; C8 (Z_to_bv 64 nxt); C8 (Z_to_bv 64 (shadow_of pv));
           C8 (Z_to_bv 64 avl); C8 (Z_to_bv 64 (shadow_of (pv + 8))); C8 (Z_to_bv 64 (pv + 8)); CB 104 jB] _)) in FRs.
  destruct FRs as (FRlo & FRhi). cbn [cells_size csize length Nat.add] in FRhi.
  apply (proj1 (SK.rw_cells_app psegs m _ [C8 (Z_to_bv 64 pv)] _)) in FRhi. destruct FRhi as (FR192 & FRsv).
  assert (H192 : MemRel.cell Segs6a.s6a_segs m (sp - 304 + 192) 8 (DSLayout.p_strm p)).
  { rewrite EPV. pose proof (CBr.rw_cells_C8_cell psegs m _ _ FR192) as C. rewrite Z_to_bv_unsigned in C.
    unfold bv_wrap, bv_modulus in C. change (2 ^ Z.of_N 64) with (2 ^ 64) in C.
    rewrite Z.mod_small in C by (unfold amem_rng, SHB, HIGHMEM_LO in G7; lia).
    replace (sp - 304 + 192) with (sp - 304 + Z.of_nat 192) by reflexivity. exact C. }
  assert (HFRm : MemRel.mapped m (sp - 304) 200).
  { pose proof (A_zallocA.cells_mapped m _ _ FRlo ltac:(lia)) as M1.
    pose proof (A_zallocA.cells_mapped m _ _ FR192 ltac:(lia)) as M2.
    cbn [cells_size csize Nat.add] in M1, M2.
    intros x Hx. destruct (Z.lt_ge_cases (bv_unsigned x) (sp - 304 + 192)) as [Hl|Hg]; [apply M1 | apply M2]; lia. }
  (* the E1 run (zlib 1.4 registers: s2 = S + 180, s7 = S + 5932, s9 = S + 48, s10 = wv, s11 = shadow (S + 48)) *)
  set (regs := mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                   (Z_to_bv 64 S) a1 a2 a3 y14 y15 y16 y17 (Z_to_bv 64 (S + 180)) y19 y20 y21 y22
                   (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 wv) (Z_to_bv 64 (shadow_of (S + 48)))
                   y28 y29 y30 y31).
  assert (O1 : OP.getr regs 1 = ((waddr! (AddrA.f_deflateSetDictionary + 0x2d0)) : word))
    by (apply bv_eq; vm_compute; reflexivity).
  assert (O2 : OP.getr regs 2 = SymEx2Expr.zw (sp - 304)) by reflexivity.
  assert (O10 : OP.getr regs 10 = SymEx2Expr.zw S) by reflexivity.
  assert (O8 : OP.getr regs 8 = SymEx2Expr.zw 2147450880) by reflexivity.
  assert (O9 : OP.getr regs 9 = SymEx2Expr.zw S) by reflexivity.
  assert (O18 : OP.getr regs 18 = SymEx2Expr.zw (S + 180)) by reflexivity.
  assert (O23 : OP.getr regs 23 = SymEx2Expr.zw (S + 5932)) by reflexivity.
  assert (O25 : OP.getr regs 25 = SymEx2Expr.zw (S + 48)) by reflexivity.
  assert (O26 : OP.getr regs 26 = SymEx2Expr.zw wv) by reflexivity.
  assert (O27 : OP.getr regs 27 = SymEx2Expr.zw ((S + 48) / 2 ^ 3 + 2147450880))
    by (change (Z_to_bv 64 (shadow_of (S + 48)) = Z_to_bv 64 ((S + 48) / 2 ^ 3 + 2147450880));
        rewrite shadow_of_div by lia; reflexivity).
  destruct (@SDD.sd_loopsA (OP.mkFP F fc) m S (sp - 304) p zp ds ROM RNG HFW HF Hwrap0 HD2 PV2 HROM ROM_local HUB HSHW
              HAM AsanCalleeFk6a.asan_memcpy_run6aFk_ok AsanCalleeFk6a.asan_memset_run6aFk_ok
              Ck6aProofF.adler32_run6aF_ok Ck6aProofF.crc32_run6aF_ok HINP HLFimg HFRimg HFRap HFRb HFR H192 HFRm
              regs wv O1 O2 O10 O8 O9 O18 O23 O25 O26 O27 WV L0 HB0 Hq0 Hhw0)
    as (R & m' & RUN & HRI & HK & HW & Hhw & L3 & B2 & B8 & B9 & B24 & B12 & B10 & HTS & B3 & B4).
  set (Y := setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) in *.
  pose proof HRI as (Hz & HAG & GR & Hrom').
  (* what is mapped after the run *)
  pose proof (FillWinMem.fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0.
  pose proof (FillWinMem.fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW) as MZ0.
  assert (MS' : MemRel.mapped m' S 5968) by (intros x Hx; apply GR, MS0, Hx).
  assert (MZ' : MemRel.mapped m' pv 112) by (intros x Hx; apply GR; rewrite <- EPV in Hx; apply MZ0; exact Hx).
  assert (MF' : MemRel.mapped m' (sp - 304) 200) by (intros x Hx; apply GR, HFRm, Hx).
  (* the shadow facts after the run *)
  pose proof (SetDict6aA.SHW_SRI m S (sp - 304) p zp ds ROM HFW HSHW HAM HLFimg HFRimg m' Y HRI) as SH.
  destruct SH as (RTC' & _ & SSS & _ & _ & _ & SSZ & _).
  (* fill_window's write set misses the whole frame *)
  assert (LFW304 : forall x, sp - 304 <= x < sp - 304 + 304 -> ~ MemRel.in_franges (FillWin6aA.LF S (sp - 304) p ds) x).
  { intros x Hx HL. unfold FillWin6aA.LF, FillWin6aA.FW_STK in HL. cbn [MemRel.in_franges] in HL.
    apply (HAP x Hx). unfold SetDict6aA.RGS, DSLayout.dsl_SIZE, ZSLayout.zsl_SIZE. cbn [MemRel.in_franges]. lia. }
  (* zlib 1.4: the body writes the slots 8 .. 48 and 88 .. 192 (SetDict6aA.LFF); 48 .. 88 and 192 .. 304 stay *)
  assert (LFFk : forall x, (sp - 304 + 48 <= x < sp - 304 + 88 \/ sp - 304 + 192 <= x < sp - 304 + 304) ->
                 ~ MemRel.in_franges (SetDict6aA.LFF S (sp - 304) p ds) x).
  { intros x Hx HL. unfold SetDict6aA.LFF in HL. cbn [MemRel.in_franges] in HL.
    destruct HL as [HL|[HL|HL]]; [lia | lia | exact (LFW304 x ltac:(lia) HL)]. }
  (* the head's frame cells the body leaves alone *)
  apply rw_split1 in FRlo. destruct FRlo as (_ & FR1). apply rw_split1 in FR1. destruct FR1 as (F48 & FR1).
  apply rw_split1 in FR1. destruct FR1 as (F56 & FR1). apply rw_split1 in FR1. destruct FR1 as (F64 & FR1).
  apply rw_split1 in FR1. destruct FR1 as (F72 & FR1). apply rw_split1 in FR1. destruct FR1 as (F80 & _).
  cbn [csize] in F48, F56, F64, F72, F80.
  assert (T48 : rw_cells psegs m' (sp - 304 + 48) [C8 (Z_to_bv 64 nxt)]).
  { eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact F48 | exact HAG |]]; [lia|].
    intros x Hx. apply LFFk. cbn [cells_size csize] in Hx. lia. }
  assert (T56 : rw_cells psegs m' (sp - 304 + 56) [C8 (Z_to_bv 64 (shadow_of pv))]).
  { eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact F56 | exact HAG |]]; [lia|].
    intros x Hx. apply LFFk. cbn [cells_size csize] in Hx. lia. }
  assert (T64 : rw_cells psegs m' (sp - 304 + 64) [C8 (Z_to_bv 64 avl)]).
  { eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact F64 | exact HAG |]]; [lia|].
    intros x Hx. apply LFFk. cbn [cells_size csize] in Hx. lia. }
  assert (T72 : rw_cells psegs m' (sp - 304 + 72) [C8 (Z_to_bv 64 (shadow_of (pv + 8)))]).
  { eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact F72 | exact HAG |]]; [lia|].
    intros x Hx. apply LFFk. cbn [cells_size csize] in Hx. lia. }
  assert (T80 : rw_cells psegs m' (sp - 304 + 80) [C8 (Z_to_bv 64 (pv + 8))]).
  { eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact F80 | exact HAG |]]; [lia|].
    intros x Hx. apply LFFk. cbn [cells_size csize] in Hx. lia. }
  assert (T192 : rw_cells psegs m' (sp - 304 + 192) [C8 (Z_to_bv 64 pv)]).
  { eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact FR192 | exact HAG |]]; [lia|].
    intros x Hx. apply LFFk. cbn [cells_size csize] in Hx. lia. }
  assert (Tsv : rw_cells psegs m' (sp - 304 + 200)
                  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
  { eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact FRsv | exact HAG |]]; [cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. apply LFFk. cbn [cells_size csize Nat.add] in Hx. lia. }
  (* the body's spills the tail reads (zlib 1.4: slots 88 .. 112, SetDict6aC.TSL) *)
  unfold SDC.TSL in HTS. cbn [SetDict6aA.sslots] in HTS. destruct HTS as (S88 & S96 & S104 & S112 & _).
  rewrite <- shadow_of_div in S96 by lia.
  assert (T88 : rw_cells psegs m' (sp - 304 + 88) [C8 (Z_to_bv 64 (S + 5932))])
    by (apply rw_of_cell8; [exact S88 | eapply mapped_sub'; [exact MF' | lia | lia] | lia | lia]).
  assert (T96 : rw_cells psegs m' (sp - 304 + 96) [C8 (Z_to_bv 64 (shadow_of (S + 48)))])
    by (apply rw_of_cell8; [exact S96 | eapply mapped_sub'; [exact MF' | lia | lia] | lia | lia]).
  assert (T104 : rw_cells psegs m' (sp - 304 + 104) [C8 (Z_to_bv 64 wv)])
    by (apply rw_of_cell8; [exact S104 | eapply mapped_sub'; [exact MF' | lia | lia] | lia | lia]).
  assert (T112 : rw_cells psegs m' (sp - 304 + 112) [C8 (Z_to_bv 64 (S + 48))])
    by (apply rw_of_cell8; [exact S112 | eapply mapped_sub'; [exact MF' | lia | lia] | lia | lia]).
  destruct (AsanMemset6a.am_rwc_of_mapped m' (sp - 304) 48 ltac:(eapply mapped_sub'; [exact MF' | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia)) as (jA' & TA).
  destruct (AsanMemset6a.am_rwc_of_mapped m' (sp - 304 + 120) 72 ltac:(eapply mapped_sub'; [exact MF' | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia)) as (jC & TC).
  (* the state's cells after the run *)
  pose proof Hz as (DSC & _ & _ & _ & ZSC & _).
  pose proof ZSC as ZN. apply ZSLayout.zsl_next_in in ZN. pose proof ZSC as ZA. apply ZSLayout.zsl_avail_in in ZA.
  rewrite EPV, Z.add_0_r in ZN. rewrite EPV in ZA.
  pose proof DSC as C48. apply DSLayout.dsl_wrap in C48.
  pose proof DSC as C152. apply DSLayout.dsl_block_start in C152.
  pose proof DSC as C160. apply DSLayout.dsl_match_length in C160.
  pose proof DSC as C168. apply DSLayout.dsl_match_available in C168.
  pose proof DSC as C172. apply DSLayout.dsl_strstart in C172.
  pose proof DSC as C176. apply DSLayout.dsl_match_start in C176.
  pose proof DSC as C180. apply DSLayout.dsl_lookahead in C180.
  pose proof DSC as C184. apply DSLayout.dsl_prev_length in C184.
  pose proof DSC as C5932. apply DSLayout.dsl_insert in C5932.
  (* the run on the walk *)
  change psegs with Segs6a.s6a_segs.
  replace (Z_to_bv 64 AddrA.f_fill_window) with ((waddr! AddrA.f_fill_window) : word)
    by (apply bv_eq; vm_compute; reflexivity).
  fold regs.
  eapply (evtF_of_mstepsF_mkR Segs6a.s6a_segs RNG Q regs F _ _ fc m m' (seg_rom Segs6a.s6a_segs) R);
    [apply RF.rfull_mkR | exact RUN |].
  intros z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30
         z31 ER.
  subst R.
  change (z2 = Z_to_bv 64 (sp - 304)) in B2. change (z8 = Z_to_bv 64 2147450880) in B8.
  change (z9 = Z_to_bv 64 S) in B9. change (z24 = Z_to_bv 64 ((S + 180) / 2 ^ 3 + 2147450880)) in B24.
  change (z12 = Z_to_bv 64 (ds_lookahead Y)) in B12.
  change (z3 = y3) in B3. change (z4 = y4) in B4.
  subst z2 z3 z4 z8 z9 z12 z24.
  replace ((S + 180) / 2 ^ 3 + 2147450880) with (shadow_of (S + 180)) by (rewrite shadow_of_div by lia; reflexivity).
  lazymatch goal with |- context [if ?c then ?a else ?b] =>
    replace (if c then a else b) with (Z_to_bv 64 (asd_exit ds))
      by (unfold asd_exit; destruct c; apply bv_eq; vm_compute; reflexivity)
  end.
  apply (K m' jA' jC z1 z5 z6 z7 z10 z11 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z25 z26 z27 z28 z29 z30 z31).
  - exact (A_dkitF.stk_wmonoA m m' lo (sp - 304) ST G16 (SKA.wmono_grow psegs m m' GR)).
  - exact (proj2 ROM_local m' Hrom').
  - exact RTC'.
  - unfold asdA_tframe.
    apply rw_cons; [exact TA|].
    apply rw_cons; [eapply rw_at_eq; [| exact T48]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T56]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T64]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T72]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T80]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T88]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T96]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T104]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T112]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact TC]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T192]; cbn [csize]; lia|].
    eapply rw_at_eq; [| exact Tsv]; cbn [csize]; lia.
  - apply rw_cons; [apply rw_of_cell8; [exact ZN | eapply mapped_sub'; [exact MZ' | lia | lia] | lia | lia]|].
    eapply rw_at_eq; [| apply rw_of_cell4; [exact ZA | eapply mapped_sub'; [exact MZ' | lia | lia] | lia | lia]];
      cbn [csize]; lia.
  - apply rw_of_cell4; [exact C48 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia].
  - apply rw_cons; [apply rw_of_cell8; [exact C152 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]|].
    eapply rw_at_eq; [| apply rw_of_cell4; [exact C160 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]];
      cbn [csize]; lia.
  - apply rw_cons; [apply rw_of_cell4; [exact C168 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]|].
    apply rw_cons; [eapply rw_at_eq; [| apply rw_of_cell4; [exact C172 | eapply mapped_sub'; [exact MS' | lia | lia]
                                                            | lia | lia]]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| apply rw_of_cell4; [exact C176 | eapply mapped_sub'; [exact MS' | lia | lia]
                                                            | lia | lia]]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| apply rw_of_cell4; [exact C180 | eapply mapped_sub'; [exact MS' | lia | lia]
                                                            | lia | lia]]; cbn [csize]; lia|].
    eapply rw_at_eq; [| apply rw_of_cell4; [exact C184 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]];
      cbn [csize]; lia.
  - apply rw_of_cell4; [exact C5932 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia].
  - rewrite <- EPV. exact SSZ.
  - exact SSS.
  - unfold asd_out. split; [exact Hz|]. split; [exact HAG|]. split; [exact GR|]. split; [exact Hrom'|].
    split; [exact HK|]. split; [exact HW|]. split; [exact Hhw | exact L3].
  - intros H3. specialize (B10 H3). change (z10 = Z_to_bv 64 (DSLayout.p_strm p)) in B10. rewrite EPV in B10. exact B10.
Qed.

End Proof.

(*                         (                   ;                ): NEW AU text, tree path D17b/DUAU/Tr2/Sp/A_serKcallA.v.
   The SI / SD tops' zlib-call glue, at a K body's call site (A_serCallA's ser_geoA / ser_memA at the body's sp):
     [ser_mem_callA]: ser_memA after a contract call that wrote its window Wc and the stack below sp (the AU contracts'
       zi_retA / zd_retA post: munch (Wc ++ [(lo, sp)]), wmono, mem_inv, stk, rt_cellsA): A_serCallA.ser_mem_ownA's
       proof, with the stack below sp a client range (lo >= ATOP + 4096) and the runtime cells from rt_cellsA;
     [ser_keeps_heapA]: a run that keeps the callers' bytes (A_serKeptA.ser_keepA) between two memories where the heap
       stands with the same blocks keeps every byte of those heap blocks and its shadow (LibRepA.keepsA over
       with_shadowA): the bytes are in_block, the shadow is A_serWrapA.ser_heapsh_keepA's (AI_block's ablock_shadow at
       both ends), the writability is wmono's;
     [kshp_sliceA] / [kshp_sliceDA]: the slice facts (A_irwStmt.slice_okIA / ZdStmtA.slice_okA) of a 4-byte local of the
       class-1 fake frame whose shadow byte in the frame's pattern (A_serKhdA.kshpA) is 4: the ONE home of the tops'
       derivation for the kit r3 callee premises (                   (c)).
   Statements                   *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_serU32AW A_serKeptA A_serCallA ShadowKitA LibRepA ArmFrameA A_serWrapA A_serKhdA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Local Lemma kc_outside_app : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; cbn [app outside] in *; [exact H2|].
  destruct H1 as [A B]. split; [exact A| exact (IH W2 x B H2)].
Qed.

(** cells at A then right after: split and joined (the getDictionary calls' 32768-byte prefix of ser_win's cell) *)
Lemma kc_rw_app_l : forall segs (m : mem) A (c1 c2 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell),
  rw_cells segs m A (c1 ++ c2) ->
  rw_cells segs m A c1 /\ rw_cells segs m (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size c1)) c2.
Proof.
  intros segs m A c1 c2 ((WF & BA) & (W0 & W1 & W)).
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf_app in WF as [WF1 WF2].
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_app in BA.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in BA as [B1 B2].
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length c1 WF1) in B2.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app in W1, W.
  split.
  - split; [split; [exact WF1| exact B1]|]. split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
  - split; [split; [exact WF2| exact B2]|]. split; [lia|]. split; [lia|]. intros i Hi.
    replace (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size c1) + i)
      with (A + (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size c1) + i)) by lia.
    apply W. lia.
Qed.

Lemma kc_rw_app : forall segs (m : mem) A (c1 c2 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell),
  rw_cells segs m A c1 -> rw_cells segs m (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size c1)) c2 ->
  rw_cells segs m A (c1 ++ c2).
Proof.
  intros segs m A c1 c2 ((WF1 & B1) & (U0 & U1 & U)) ((WF2 & B2) & (V0 & V1 & V)).
  split.
  - split.
    + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf_app. split; [exact WF1| exact WF2].
    + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_app. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app.
      split; [exact B1|]. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length c1 WF1). exact B2.
  - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.ltb_spec i (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size c1))) as [Hl|Hl].
    + apply U. lia.
    + replace (A + i) with (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size c1)
                              + (i - Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size c1))) by lia.
      apply V. lia.
Qed.

Section KcallA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** ser_memA after a call that wrote Wc and the stack below sp *)
  Lemma ser_mem_callA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S sp lo W : Z)
      (m m' : mem) (Wc : list (Z * Z)),
    A_serCallA.ser_geoA L RNG LB S sp lo W -> 4096 <= W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo ->
    A_serCallA.ser_memA AI L RNG st LB S sp lo W m ->
    munch (Wc ++ [(lo, sp)]) m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    stk psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
    Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) LB
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) (fst iv) (snd iv - fst iv)) Wc ->
    (forall x, shadow_of (sp - W) <= x < HIGHMEM_LO -> outside Wc x) ->
    A_serCallA.ser_memA AI L RNG st LB S sp lo W m'.
  Proof.
    intros L RNG st LB S sp lo W m m' Wc G WB LOA CM MU WM MI' ST' RT' CL OUTW.
    destruct G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA' & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    destruct CM as (ST & MI & SHB0 & UAR0 & UGOT & HA & SZ & SZS).
    destruct RT' as (SHB' & UAR' & UGOT' & _ & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (OUT : forall x, shadow_of (sp - W) <= x < HIGHMEM_LO -> outside (Wc ++ [(lo, sp)]) x).
    { intros x Hx. apply kc_outside_app; [exact (OUTW x Hx)|]. cbn [outside]. unfold HIGHMEM_LO in Hx.
      split; [lia| exact I]. }
    unfold A_serCallA.ser_memA.
    split; [exact ST'|]. split; [exact MI'|]. split; [exact SHB'|]. split; [exact UAR'|]. split; [exact UGOT'|].
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m' _ HA MU WM _).
      apply Forall_app. split; [exact CL|]. constructor; [| constructor].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      cbn [fst snd]. left. left. split; lia. }
    split.
    { unfold stk_shz0 in *. eapply (A_serU32AW.u32_shz0_munch _ m m'); [exact SZ| exact MU|].
      intros x Hx. rewrite A_minvA.nshz_val in Hx by lia. apply OUT.
      rewrite A_minvA.shadow_of_div in Hx |- *. unfold HIGHMEM_LO, SHB in *. Z.div_mod_to_equations. lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS| exact MU|].
    intros j Hj. rewrite repeat_length in Hj. apply OUT.
    rewrite !A_minvA.shadow_of_div. unfold HIGHMEM_LO, SHB in *. Z.div_mod_to_equations. lia.
  Qed.

  (** the callers' heap blocks and their shadow, kept between two heap memories *)
  Lemma ser_keeps_heapA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBx : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (m0 m1 : mem) (P : Z -> Prop),
    A_serKeptA.ser_keepA LB WT m0 m1 -> wmono psegs m0 m1 ->
    AHEAPa L RNG st LBx m0 -> AHEAPa L RNG st LBx m1 ->
    (forall a, P a -> exists p A n,
        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB
        /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LBx
        /\ A <= a < A + n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m0 m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.with_shadowA P).
  Proof.
    intros L RNG st LB LBx WT m0 m1 P KP WM H0 H1 HB a R [Pa|(a' & Pa' & ->)].
    - destruct (HB a Pa) as (p & A & n & IN & _ & Ha).
      split; [| intros WV; exact (WM _ WV)].
      apply KP; [exact R|]. right. left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
      split; [exact IN|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      exact Ha.
    - destruct (HB a' Pa') as (p & A & n & _ & INx & Ha).
      exact (A_serWrapA.ser_heapsh_keepA AI L RNG st LBx m0 m1 p A n a' H0 H1 INx Ha).
  Qed.

  (** a 4-byte local of dsl_serialize's class-1 fake frame (F0 + 8 k, k = 8 / 10 / 12 / 14) whose shadow byte in the
      frame's pattern is 4: the slice facts the AU contracts ask of a pointer argument (                   (c): ONE home
      for the SI and SD tops). shz: the byte; asan_win: the pattern's writability over the frame's upper half (64-aligned);
      rng / win_shad_rng: the frame and its shadow in the footprint *)
  Lemma kshp_sliceA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (F0 k b4 b6 b8 b10 b12 b14 : Z),
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16 ->
    rw_cells psegs m (shadow_of F0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKhdA.kshpA b4 b6 b8 b10 b12 b14) ->
    (k = 8 /\ b8 = 4) \/ (k = 10 /\ b10 = 4) \/ (k = 12 /\ b12 = 4) \/ (k = 14 /\ b14 = 4) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA RNG m (F0 + 8 * k) 4.
  Proof.
    intros RNG m F0 k b4 b6 b8 b10 b12 b14 F0P F64 ABK RFB RSF PAT KB.
    assert (K : 8 <= k <= 14) by lia.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ PAT) as BA.
    assert (WR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m (shadow_of F0) 16).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_wr_at _ _ _ _ 16 PAT).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKhdA.kshpA. cbn. lia. }
    assert (BY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (shadow_of F0 + k) [Z_to_bv 8 4]).
    { destruct BA as (B0 & B1 & BA).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKhdA.kshpA in B1. cbn in B1.
      split; [lia|]. split; [cbn [length]; lia|].
      intros i Hi. cbn [length] in Hi. assert (I0 : i = 0%nat) by lia. subst i. cbn [nth_error]. rewrite Z.add_0_r.
      specialize (BA (Z.to_nat k)). rewrite Z2Nat.id in BA by lia. rewrite BA.
      - destruct KB as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]; reflexivity.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKhdA.kshpA. cbn. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA. intros P n Q1 Q2 Q3.
    assert (SHP : shadow_of P = shadow_of F0 + k)
      by (rewrite !A_minvA.shadow_of_div; clear - Q1 Q2 Q3 K F64 F0P; Z.div_mod_to_equations; lia).
    assert (N1 : nshz P n = 1%nat).
    { unfold nshz. replace (Z.shiftr (P + n - 1) 3 - Z.shiftr P 3 + 1) with 1; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Q1 Q2 Q3 K F64 F0P. Z.div_mod_to_equations. lia. }
    split.
    { exists 4. split.
      - right. split; [lia|]. clear - Q1 Q2 Q3 K F64 F0P. Z.div_mod_to_equations. lia.
      - unfold shz_bytes. rewrite N1, SHP. cbn [Nat.pred repeat app]. exact BY. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split.
      { unfold amem_rng. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK.
        unfold HIGHMEM_LO, SHB. lia. }
      split; [lia|].
      exists (F0 + 64), (F0 + 128).
      split; [clear - F64; Z.div_mod_to_equations; lia|]. split; [clear - F64; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      assert (S64 : shadow_of (F0 + 64) = shadow_of F0 + 8)
        by (rewrite !A_minvA.shadow_of_div; clear - F64 F0P; Z.div_mod_to_equations; lia).
      assert (N8 : Z.of_nat (nshz (F0 + 64) (F0 + 128 - (F0 + 64))) = 8)
        by (rewrite A_minvA.nshz_val by lia; clear - F64 F0P; Z.div_mod_to_equations; lia).
      rewrite S64, N8. destruct WR as (W0 & W1 & W2). split; [lia|]. split; [lia|].
      intros i Hi. replace (shadow_of F0 + 8 + i) with (shadow_of F0 + (8 + i)) by lia. apply W2. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFB| lia| lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    rewrite A_minvA.shadow_of_div in RSF. unfold SHB in RSF.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSF| |]; clear - Q1 Q2 Q3 K F64 F0P; Z.div_mod_to_equations; lia.
  Qed.

  (** ser_win's 32768-byte prefix (the getDictionary calls' dictionary buffer): the slice facts from its zero shadow
      (GS_SERWIN, carried) and LAWS' al_gs_spine (the dslc band's writable shadow, carried): every slice's 64-aligned
      cover lies inside [d_fa_n, d_environ) (                    ONE home with kshp_sliceA) *)
  Lemma kser_win_sliceA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem),
    shz psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA RNG m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768.
  Proof.
    intros RNG m SWZ SHW RIMG RISH P n Q1 Q2 Q3. split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.shz_sub; [exact SWZ| lia| lia| lia| lia]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB; lia|].
      split; [lia|]. exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
      split; [clear; Z.div_mod_to_equations; lia|]. split; [clear; Z.div_mod_to_equations; lia|].
      split; [clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia|]. split; [clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHW];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI;
        clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RIMG| lia| lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    pose proof RISH as RISH'. rewrite !A_minvA.shadow_of_div in RISH'. unfold SHB in RISH'.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RISH'| |]; clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia.
  Qed.

  Lemma kser_win_sliceDA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem),
    shz psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768.
  Proof. intros RNG m H1 H2 H3 H4. exact (kser_win_sliceA RNG m H1 H2 H3 H4). Qed.

  (** the same slice in ZdStmtA's form (the deflate contracts) *)
  Lemma kshp_sliceDA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (F0 k b4 b6 b8 b10 b12 b14 : Z),
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16 ->
    rw_cells psegs m (shadow_of F0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKhdA.kshpA b4 b6 b8 b10 b12 b14) ->
    (k = 8 /\ b8 = 4) \/ (k = 10 /\ b10 = 4) \/ (k = 12 /\ b12 = 4) \/ (k = 14 /\ b14 = 4) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (F0 + 8 * k) 4.
  Proof. intros. exact (kshp_sliceA RNG m F0 k b4 b6 b8 b10 b12 b14 H H0 H1 H2 H3 H4 H5). Qed.
End KcallA.

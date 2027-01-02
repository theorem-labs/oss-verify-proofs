(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   THE INLINED dsl_zalloc(newn) OF dsl_dup AS ONE STATEMENT OF THE MODEL's dsl_zalloc, from the malloc call (the jal at
   target_run + 0x3990; the caps and the scratch stores before it: A27_zalA.a27o_s5 / a27o_cap1 / a27o_cap2) to the
   copy's __asan_memcpy call (+ 0x3a28). Port of the 11-15         D17b/DUA/Sp/A27_zsiteA (      ;           's e12
   base) to my r2 walk (A27_zalA: a27o_mal, a27o_link). r2 changes: the size in s4 is newn + 16 (the cap's `add
   s4,a2,16`; the statement takes it in that form and the proof rewrites it to the model's 16 + newn), the source
   length in s5, the node in s6, lm in s8, V in s10; the link loads the address of V.arena from the frame word 496
   (11-15 472), the shadow base from 456 (512) and newn from 160 (240). The raw layer (      A_zinlA,          's r2
   edition, the 11-15 names) and A_zallocA / A_copyZA / A_armexitA are cited as in 11-15. The 11-15 header follows.
           ONE THING arm 27's link does that the raw layer's link does not: between the node's header stores and V's
   two stores it stores the frame word 144 (len = l16 % n + 1). The raw layer's link (A_zinlA.zinl_linkA) changes the
   node's header and V only, so the result is stated at the memory IN BETWEEN ([mix27]: the frame word as before the
   link, everything else as after it: the raw result holds there), followed by the frame word's own store. Also here:
   [zrefuse27]: the model's dsl_zalloc refused by the live cap makes no machine step. THE MODEL's LEAF AT THE ALLOC
   (`dsl_zalloc .. None => unrD`) is not walked here: the machine's malloc has no NULL outcome (AI_malloc's post,
   taken through ImplAKit.implMDA_amalloc).
   Every proof here ends in Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a ImplA ImplAKit Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_zinlA A_copyZA A_armexitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A27_pcA A27_zalA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation wz z := (Z_to_bv 64 z).

(** the memory in between two memories: [lo, hi) from m1, the rest from m2 (the patched DUA/Sp/A27_mutA's mixV27) *)
Definition mix27 (lo hi : Z) (m1 m2 : mem) : mem :=
  fun x => if (lo <=? bv_unsigned x) && (bv_unsigned x <? hi) then m1 x else m2 x.

Lemma outside_app27 : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x; cbn [app outside]; [tauto|]. rewrite IH. tauto.
Qed.

Section Mix27.
  Context {rc : runConstT}.

  Lemma wview_pt27 : forall (m m' : mem) x, m x = m' x -> wview psegs m x = wview psegs m' x.
  Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

  (** a memory change over the windows W and one more window [lo, hi), split at the memory in between: first the
      change over W, then the change over [lo, hi) (the patched mix_split27, for any W) *)
  Lemma mix_split27 : forall (W : list (Z * Z)) (m m' : mem) lo hi,
    munch (W ++ [(lo, hi)]) m m' -> wmono psegs m m' -> mem_inv psegs m -> mem_inv psegs m' ->
    munch W m (mix27 lo hi m m') /\ wmono psegs m (mix27 lo hi m m') /\ mem_inv psegs (mix27 lo hi m m')
    /\ munch [(lo, hi)] (mix27 lo hi m m') m' /\ wmono psegs (mix27 lo hi m m') m'
    /\ (forall a, 0 <= a < 2 ^ 64 -> ~ (lo <= a < hi) -> mix27 lo hi m m' (Mem.wa a) = m' (Mem.wa a)).
  Proof.
    intros W m m' lo hi MU WM MI MI'.
    assert (EQ : forall x, mix27 lo hi m m' x = if (lo <=? bv_unsigned x) && (bv_unsigned x <? hi) then m x else m' x)
      by reflexivity.
    split; [| split; [| split; [| split; [| split]]]].
    - intros x Hx. rewrite EQ. destruct ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) eqn:E; [reflexivity|].
      apply MU. apply outside_app27. split; [exact Hx|]. cbn [outside]. split; [| exact I].
      apply andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
    - intros x Hx. destruct ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) eqn:E.
      + rewrite (wview_pt27 (mix27 lo hi m m') m x) by (rewrite EQ, E; reflexivity). exact Hx.
      + rewrite (wview_pt27 (mix27 lo hi m m') m' x) by (rewrite EQ, E; reflexivity). apply WM. exact Hx.
    - intros a b H. rewrite EQ in H.
      destruct ((lo <=? bv_unsigned a) && (bv_unsigned a <? hi)); [exact (MI a b H)| exact (MI' a b H)].
    - intros x Hx. rewrite EQ. destruct ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) eqn:E; [| reflexivity].
      exfalso. cbn [outside] in Hx. apply andb_true_iff in E. destruct E as [E1 E2].
      apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply (proj1 Hx). lia.
    - intros x Hx. destruct ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) eqn:E.
      + apply WM. rewrite (wview_pt27 (mix27 lo hi m m') m x) in Hx by (rewrite EQ, E; reflexivity). exact Hx.
      + rewrite (wview_pt27 (mix27 lo hi m m') m' x) in Hx by (rewrite EQ, E; reflexivity). exact Hx.
    - intros a Ha NI. rewrite EQ. rewrite Mem.wa_unsigned by lia.
      destruct ((lo <=? a) && (a <? hi)) eqn:E; [| reflexivity].
      exfalso. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
  Qed.
End Mix27.

(*           (    speed): the side goals of the link's memory-in-between facts, by lia over the few facts they need *)
Local Ltac agr_side AB VB VFR S32 S47 := cbn [cells_size csize]; clear - AB VB VFR S32 S47; lia.

Section ZSite27A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** the model's dsl_zalloc refused by the live cap: no machine step *)
  Lemma zrefuse27 : forall (RNG : footprint) (d : DS) (s : PStateA) (n : Z)
      (Q : bool * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    0 <= n <= 65536 -> 0 <= d_live d -> 4194304 < d_live d + (16 + n) ->
    evtF psegs RNG (Q (false, d) s RNG) ms ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s Q ms.
  Proof.
    intros RNG d s n Q ms NR L0 GT H.
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. change (Z.of_N 65536) with 65536 in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    - cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_retD. exact H.
    - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia.
      change (Z.of_N 4194304) with 4194304 in LOK. change (Z.of_N 16) with 16 in LOK. lia.
  Qed.

  (** THE POST. [mP] = the memory in between (the raw result's), [m'] = the memory at the memcpy call (the frame
      word 144 stored). The machine: at __asan_memcpy's entry with a0 = s6 = the payload A + 16, a1 = s2 = the source,
      a2 = s4 = n (the copy's size), a3 = l16's high byte << 8, s5 = nl (the source's length), s8 = lm =
      (c1 * 256 + c0) mod nl *)
  Definition zsite27_postA (L : alayout) (RNG : footprint) (S1 vA lo n c0 c1 nl : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (x3 x8 x18 x19 x23 x25 x27 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      fp_le RNG RNG'
      /\ exists (p : aptrA) (A : Z) (mP m' : mem) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
           r = (true, zgrantA d p (16 + n))
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI L RNG' S1 vA n lo v s s' LB m mP p A
           /\ munch [(S1 + 144, S1 + 152)] mP m' /\ wmono psegs mP m' /\ mem_inv psegs m'
           /\ rw_cells psegs m' (S1 + 144) [C8 (wz ((c1 * 256 + c0) mod nl + 1))]
           /\ ms' = MS (mkR (wz A27_pcA.A27_RET_MC) (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) (wz (A + 16)) x18 (wz n)
                            (wz (c1 * 256)) a4 a5 a6 a7 x18 x19 (wz n) (wz nl) (wz (A + 16)) x23
                            (wz ((c1 * 256 + c0) mod nl)) x25 (wz vA) x27 t3 t4 t5 t6)
                       FR (wz AddrA.f___asan_memcpy) fc None m' (seg_rom psegs).

  (** THE SITE, from the malloc call (a0 = s4 = n + 16, s5 = nl): A_zinlA's raw entry at the site's sp (= s1), the
      live cap held, the four frame words the link loads (496 = the address of V.arena, 456 = the shadow base,
      136 / 144 = l16's two bytes, 160 = n), target_run's record and the trace's row *)
  Lemma zsite27A : forall (L : alayout) (RNG : footprint) (S1 vA lo n c0 c1 nl : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA n lo v d s LB m ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    (vA + 648 <= S1 \/ S1 + 704 <= vA) ->
    mv_live v + (16 + n) <= 4194304 -> 0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 < nl < 2 ^ 64 ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 136) [C8 (wz (c1 * 256)); C8 (wz c0)] -> rw_cells psegs m (S1 + 160) [C8 (wz n)] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: A27_pcA.A27_RET_MAL
          :: (if bv_unsigned x8 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
              then [A_MAIN_TR_RA] else []))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (zsite27_postA L RNG S1 vA lo n c0 c1 nl v d s LB m FR fc x3 x8 x18 x19 x23 x25 x27)
      (MS (mkR (wz A27_pcA.A27_RET_MAL) (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) (wz (n + 16)) x11 x12 x13 x14 x15
               x16 x17 x18 x19 (wz (n + 16)) (wz nl) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S32 S47 S1T VFR LOK2 C0R C1R NLR C496 C456 C136 C160 TR UTR RV.
    replace (n + 16) with (16 + n) by lia.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A27_pcA.A27_RET_MAL < 2 ^ 64
                  /\ A27_pcA.A27_RET_MAL <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC)
      by (unfold A27_pcA.A27_RET_MAL, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). assert (S0 : 0 <= S1) by lia.
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    (* the unwinder's premise of the malloc call *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A27_pcA.A27_RET_MAL x8
                ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
    (* the model's head: getD, then the two caps (both hold) *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. change (Z.of_N 65536) with 65536 in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia.
      change (Z.of_N 4194304) with 4194304 in LBIG. change (Z.of_N 16) with 16 in LBIG. lia. }
    cbv beta iota.
    clear NOK LOK.   (*           (    speed): the two N-typed cap facts are spent; zify splits on them in every lia *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (ASegKitA.aef_malloc_jmpS FR fc).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by (rewrite N2Z.inj_add, Z2N.id by lia; reflexivity).
    (* malloc(16 + n), through the heap interface *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d s
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so s
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                          (wz A27_pcA.A27_RET_MAL) (wz S1) x3 (wz RATP_A) x8 (wz S1) x18 x19 (wz (16 + n)) (wz nl) x22 x23
                          x24 x25 (wz vA) x27 FR fc (psa_m s) LB (16 + n) lo m (psa_m s', Some p) RNG' ms'
                 | None => False
                 end)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB (16 + n) lo tr RESV);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
        all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                   | exact RMP | reflexivity
                   | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                   | lia ].
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
    (* after malloc: the new block A of 16 + n bytes *)
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                     & EMS & MI2 & ST2 & HPR & RR).
    subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
    cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
    rewrite unsigned_lit in HPR, ST2 by lia.
    assert (MAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA AI L RNG RNG' S1 n lo s s' LB m m2 p A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
      split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
      split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
      split; [exact RA| exact RAS]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA n lo v d s s' LB m
                m2 p A PRE MAL) as (AR & MP).
    eapply (A27_zalA.a27o_mal FR fc S1 vA _ RNG' m2 A); [lia | intros E; exfalso; lia | intros _].
    (* __asan_memset(A, 0, 16 + n): mmap-port's footprint contract *)
    destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                    & MP17).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 (16 + n));
        rewrite ?unsigned_lit by lia;
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      all: first [ assumption | reflexivity | (intros _; split; assumption) | (intros _; assumption) | lia ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR
                      & MI3).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ3, MI3.
    rewrite unsigned_lit in AG, SZ3 by lia.
    assert (MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA S1 A (16 + n) m2 m3).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
      split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA n lo v d s s' LB
                  m m2 m3 p A PRE MAL MSET) as LP.
    destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                    & RVS3 & FRK).
    pose proof (A_copyZA.vat_arena_liveA m3 vA v V3) as (CVA3 & CVL3).
    (* the block's two header words, its two shadow bytes *)
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 A [C8 (wz 0)] _) BZ)
      as [BZ0 BZr].
    change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in BZr.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (A + 8) [C8 (wz 0)] _)
                  BZr) as [BZ8 _].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app _ m3 (Z.shiftr A 3 + SHB)
                         [Z_to_bv 8 0] [Z_to_bv 8 0]) SAZ) as [SA0 SA1].
    change (Z.of_nat (length [Z_to_bv 8 0])) with 1 in SA1.
    assert (ESH : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1).
    { replace (A + 8) with (A + 8 * 1) by lia. apply shr3_add; [clear - A16; Z.div_mod_to_equations; lia| lia| lia]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    assert (RFR : forall o, 0 <= o -> o + 8 <= 672 -> rng RNG' (S1 + o) 8)
      by (intros o O1 O2; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
          [exact FSTK2| clear - LOS S1T O1 O2 LO0; lia| clear - LOS S1T O1 O2 LO0; lia]).
    assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
      by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
    assert (C456' : rw_cells psegs m3 (S1 + 456) [C8 (wz SHB)])
      by (apply (FRK _ _ C456); [lia| change (Z.of_nat (cells_size [C8 (wz SHB)])) with 8; lia]).
    assert (C136' : rw_cells psegs m3 (S1 + 136) [C8 (wz (c1 * 256)); C8 (wz c0)])
      by (apply (FRK _ _ C136); [lia| change (Z.of_nat (cells_size [C8 (wz (c1 * 256)); C8 (wz c0)])) with 16; lia]).
    assert (C160' : rw_cells psegs m3 (S1 + 160) [C8 (wz n)])
      by (apply (FRK _ _ C160); [lia| change (Z.of_nat (cells_size [C8 (wz n)])) with 8; lia]).
    assert (AMR : amem_rng A (16 + n)).
    { pose proof BR as (BK & _ & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; clear - B1 B2 NR; lia. }
    assert (AB : 0 < A /\ A + (16 + n) <= S1 /\ 0 <= n) by (clear - ALOB LOS A0 NR; lia).
    eapply (A27_zalA.a27o_link FR fc S1 vA _ RNG' m3 A (16 + n) (mv_live v) c0 c1 nl n (wz (mv_arena v)) (wz 0) (wz 0));
      [ exact AMR | lia | lia | exact C0R | exact C1R | exact NLR | lia
      | exact S32 | exact S47 | lia | lia | exact VFR | exact MI3' | lia
      | exact SA0
      | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
      | exact C496' | exact C456' | exact C136' | exact C160' | exact CVA3 | exact CVL3 | exact BZ0 | exact BZ8
      | unfold VSIZE in BV; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
      | rewrite ESH; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
      | exact (RFR 496 ltac:(lia) ltac:(lia)) | exact (RFR 456 ltac:(lia) ltac:(lia))
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]
      | exact (RFR 160 ltac:(lia) ltac:(lia))
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
      | ].
    intros m' MU WM MI' HC0 HC8 HCV0 HCV8 HC136.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* the memory in between: the link proper (the node's header, V's two words), then the frame word 144 *)
    destruct (mix_split27 [(A, A + 16); (vA + 176, vA + 192)] m3 m' (S1 + 144) (S1 + 152) MU WM MI3' MI')
      as (MUa & WMa & MIa & MUb & WMb & EQP).
    set (mP := mix27 (S1 + 144) (S1 + 152) m3 m') in *.
    assert (AGR : forall B cs, rw_cells psegs m' B cs -> 0 <= B -> B + Z.of_nat (cells_size cs) <= 2 ^ 64 ->
              (B + Z.of_nat (cells_size cs) <= S1 + 144 \/ S1 + 152 <= B) -> rw_cells psegs mP B cs).
    { intros B cs H B0 BH D. eapply A_armexitA.rw_cells_agreeA; [exact H|]. intros a Ha. apply EQP; clear - Ha B0 BH D; lia. }
    assert (LINK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA vA n v A m3 mP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
      split; [exact MUa|]. split; [exact WMa|]. split; [exact MIa|]. split.
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mP A
                        [C8 (wz (mv_arena v))] [C8 (wz (16 + n))])).
        split; [apply AGR; [exact HC0| agr_side AB VB VFR S32 S47| agr_side AB VB VFR S32 S47
                                     | agr_side AB VB VFR S32 S47]|].
        change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8.
        apply AGR; [exact HC8| agr_side AB VB VFR S32 S47| agr_side AB VB VFR S32 S47| agr_side AB VB VFR S32 S47].
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mP (vA + 176)
                        [C8 (wz A)] [C8 (wz (mv_live v + (16 + n)))])).
        split; [apply AGR; [exact HCV0| agr_side AB VB VFR S32 S47| agr_side AB VB VFR S32 S47
                                      | agr_side AB VB VFR S32 S47]|].
        change (Z.of_nat (cells_size [C8 (wz A)])) with 8.
        replace (vA + 176 + 8) with (vA + 184) by (clear; lia).
        apply AGR; [exact HCV8| agr_side AB VB VFR S32 S47| agr_side AB VB VFR S32 S47| agr_side AB VB VFR S32 S47]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA n lo v d s s' LB
                  m m2 m3 mP p A PRE MAL MSET LINK LOK2) as RAW.
    unfold zsite27_postA. cbv beta iota.
    split; [exact LE|].
    exists p, A, mP, m'. do 11 eexists.
    split; [reflexivity|]. split; [exact RAW|]. split; [exact MUb|]. split; [exact WMb|]. split; [exact MI'|].
    split; [| reflexivity].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' (S1 + 136)
                         [C8 (wz (c1 * 256))] [C8 (wz ((c1 * 256 + c0) mod nl + 1))]) HC136) as [_ H144].
    change (Z.of_nat (cells_size [C8 (wz (c1 * 256))])) with 8 in H144.
    replace (S1 + 136 + 8) with (S1 + 144) in H144 by lia. exact H144.
  Qed.
End ZSite27A.

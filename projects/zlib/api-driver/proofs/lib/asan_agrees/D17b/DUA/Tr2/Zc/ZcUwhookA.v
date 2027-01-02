(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcUwhookA.v (replay 0) by           's relabel_a1 + repath_a1, then counted hand rules (   ,                  ):     speed: after the hook call's post the context's disjunctions are hidden (Local Ltac hide_ors, as          's A_uwhookA) from the heavy lias (proof only, every declaration's full type unchanged);       one settings line, #[local] Set Keyed Unification, which         inherited from AsanW/AInstanceF (Global there, #[local] in its r2 edition         );      one settings line, #[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false), the value its imports read (      zf1). Names and statements are kept otherwise. *)
(* unit-d            (zc item 6, piece Z3: the zc UWC socket's discharge;           item 1): updatewindow(strm, end,
   copy) entered with the window UNSET at zlib's OWN hooks, the twin of       's                           (generated from
   its lines 178-695 by unit-d's                    , then edited where the copied bytes may sit in a fake frame). What
   differs from uw_hookA:
   - the hook is ZcHookA.zc_zalloc_hookA (zcalloc ->            -> malloc, at req_zc): the window IS the granted block
     (A, no header), errno's cell is in the PRE and in each outcome's post, the client keep is but ZcHkStmtIA.zcXA;
   - malloc's unwinder premise at zcalloc's tail call (updatewindow's sp and ra, the caller's frame pointer x8 above
     updatewindow's frame), kept across updatewindow's frame write by ZcUwKitA.aunw_keep_fpZ; the stack below
     updatewindow's frame is AMALLOC_STACK;
   - the copied bytes [e - copy, e) lie in a heap block OR (uncompress2's 1-byte output) in a live fake frame with
     their shadow facts at m (ZcUwKitA.fksrcU); the hook keeps those (the shadow of a fake-frame byte is a client
     address) and updatewindow's own writes miss them.
   A_uwhookA's kit (eqonU and the rest) is Required, not copied. NEW.
   r1 (                         , zlib 1.4): the 1.4 A_uwhookA's hunks, applied to this twin (its fake-frame hand
   edits kept): the window block is A_updwinStmt.uw_blk (fields at S + 68, the window pointer at S + 88; the
   shadow of S + 68 .. S + 96 by A_uwhookA.shz0_6468U), the state's first 96 bytes in a heap block. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF A_uwbodyF A_uwFromWinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_uwhookA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcHkStmtIA ZcUwKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.   (* LAST *)
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*                the value its imports read (      zf1), stated text-locally *)
Local Ltac hide_ors := repeat match goal with H : ?A \/ ?B |- _ => change (id (A \/ B)) in H end.   (* r2 speed (   ), as          's A_uwhookA *)
Local Ltac unhide_ors := repeat match goal with H : id (?A \/ ?B) |- _ => change (A \/ B) in H end.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.

Section UwHookZ.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable garb : Z -> Z -> Z.
  (** the laid machine contracts (A_updwinF, A_uwFromWinF, A_hookF prove them) and __asan_memcpy's *)
  Hypothesis UWE0 : auwA_enter0.
  Hypothesis UWZ0 : auwA_za0.
  Hypothesis UWZW : auwA_zaW.
  Hypothesis UWF : auwA_from_win.
  Hypothesis MC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.
  Hypothesis ZH : ZcHookA.zc_zalloc_hookA AI RESV garb.

  (** the post at updatewindow's return; [r] = (the model's answer, d'): the tick advanced once; on a grant the block
      joins, the window W = A (zc: no header) is set and filled (uw_out over the grant's bytes), a0 = 0; on a denial nothing joins,
      the window stays NULL, a0 = 1. Callee-saved registers kept; every client address of LB at sp but S's window block
      and the hook's two counters kept *)
  Definition uw_hook_postZA (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (s : PStateA)
      (LB : list ablock) (sp lo S copy wbits wsize whave wnext : Z) (dcb : list byte) (m : mem)
      (r : option (N * (Z -> Z)) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(o, d') := r in
    fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (nb : list (N * (aptrA * Z))) (NL : list ablock),
      d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
      /\ AHEAPa L RNG' (psa_m s') (NL ++ LB) m' /\ psa_so s' = psa_so s /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ rt_cellsA m' /\ stk psegs m' lo sp /\ stk_shz0 psegs m' (sp - 112) AM_STK
      /\ (exists errv', rw_cells psegs m' RERRNO_A [C4 errv'])
      /\ (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
            ~ ZcHkStmtIA.zcXA a -> ~ (S + 68 <= a < S + 96) -> ~ (shadow_of (sp - 112 - AM_STK) <= a < shadow_of (sp - 112)) ->
            eqonU m m' a)
      /\ match o with
         | None =>
             nb = [] /\ NL = []
             /\ ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs)
             /\ uw_blk m' S wbits wsize whave wnext 0
         | Some (b, _) =>
             b = Z.to_N (d_alloc_n d)
             /\ exists (p : aptrA) (A wh' wn' : Z) (body bs' : list byte),
                  nb = [(b, (p, req_zc (2 ^ wbits) 1))] /\ NL = [HB p A (req_zc (2 ^ wbits) 1)]
                  /\ uw_out wbits wsize whave wnext copy body dcb = (wh', wn', bs')
                  /\ ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m'
                              (seg_rom psegs)
                  /\ uw_blk m' S wbits (2 ^ wbits) wh' wn' A
                  /\ rw_cells psegs m' A [CB (Z.to_nat (2 ^ wbits)) bs']
         end.

  (* ------------------------------------------------------------------ *)
  (** ** a live heap block's facts at any memory AHEAP holds (AI_block, AI_block_bounds) *)
  (* ------------------------------------------------------------------ *)
  Lemma blk_boundsU : forall L RNG st LB m p A k, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    1 <= k /\ A mod 16 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= A /\ A + k <= ATOP
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk A (A + k) /\ rng RNG A k.
  Proof.
    intros L RNG st LB m p A k HA IN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & _) & (BK & BN0 & BT & BM) & RA & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (B1 & _).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr] in B1.
    split; [lia|]. split; [exact BM|]. split; [exact B1|]. split; [exact BT|]. split; [exact BK| exact RA].
  Qed.

  Lemma shz0_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> shz0 psegs m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3 H4 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & BN0 & BT & BM) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
    eapply (shz0_of_ablockU m A k P len SB); [lia| unfold ATOP_MAX in *; lia| Z.div_mod_to_equations; lia| exact H3| exact H4
                                            | exact H1| exact H2| exact H5].
  Qed.

  Lemma shz_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 < len -> shz psegs m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & BN0 & BT & BM) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any psegs m A k P len SB);
      [lia| unfold ATOP_MAX in *; lia| Z.div_mod_to_equations; lia| exact H1| exact H2| exact H5].
  Qed.

  Lemma asan_win_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 <= len -> asan_win m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & N2) & (BK & BN0 & BT & BM) & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
    split; [unfold amem_rng, SHB, HIGHMEM_LO; unfold ATOP_MAX, ATOP_MIN in *; lia|].
    split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
    replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad RLO)
      by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
    replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
    unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

  (** a client address of LB at sp avoids any window below sp, above the image, apart from LB's blocks and outside
      the shadow region [SHB, HIGHMEM_LO) *)
  Lemma client_notinU : forall L RNG st LB m sp a X Y, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    Y <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= X ->
    (forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b <= X
                          \/ Y <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b) ->
    (Y <= SHB \/ HIGHMEM_LO <= X) ->
    ~ (X <= a < Y).
  Proof.
    intros L RNG st LB m sp a X Y HA HC HY HX HB HS R.
    pose proof (@ATOP_hi rc) as AH.
    destruct HC as [HC|[HC|[(b & Hb & Hr)|(a' & Ha' & Ea)]]].
    - lia.
    - destruct HC as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv). lia.
    - destruct (HB b Hb); lia.
    - assert (A' : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Ha'|[(iv & Hiv & Hr)|(cls & A & n & Hin & Hr)]].
        - lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hin) as (B1 & B2 & B3).
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in B1, B2, B3.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, ATOP_MAX in *. lia. }
      subst a. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in R.
      rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R. unfold SHB, HIGHMEM_LO in HS.
      Z.div_mod_to_equations. lia.
  Qed.

  Lemma client_monoU : forall LB sp sp' a, sp' <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp' a.
  Proof. intros LB sp sp' a H [X|X]; [left; lia| right; exact X]. Qed.

  (** the image cells are not stack addresses: zcXA lies in the image *)
  Lemma zcXA_imgU : forall a, ZcHkStmtIA.zcXA a -> a < AddrA.img_hi.
  Proof. intros a H. pose proof (ZcUwKitA.zcXA_imgZ a H). lia. Qed.

  (* ------------------------------------------------------------------ *)
  (** ** uw_hookA: updatewindow with the window unset, around ONE zalloc of the model *)
  (* ------------------------------------------------------------------ *)
  Lemma uw_hookZA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (s : PStateA) (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (sp lo pv S e copy wbits wsize whave wnext opq : Z) (dcb : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (* updatewindow's entry with the window unset (auwA_enter0), strm->zalloc = fa_zalloc_hook *)
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 ZcHookA.A_ZCALLOC)] ->
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    uw_blk m S wbits wsize whave wnext 0 -> shz0 psegs m (pv + 56) 32 -> shz0 psegs m (S + 68) 28 ->
    8 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    0 <= opq < 2 ^ 64 -> 0 <= copy < 2 ^ 31 -> copy <= e -> e < 2 ^ 64 -> x4 = Z_to_bv 64 RATP_A ->
    stk_shz0 psegs m (sp - 112) AM_STK ->
    (* the heap at the hook (zalloc_hookA) *)
    AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> hook_ciA CI ->
    ATOP + 4096 <= lo -> lo <= sp - 112 - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    (* zc: errno in a client range and its cell; malloc's unwinder at zcalloc's tail call (updatewindow's sp and ra,
       the caller's frame pointer x8 above updatewindow's frame) *)
    ZcHookA.zc_ci_errnoA AI -> (exists errv, rw_cells psegs m RERRNO_A [C4 errv]) ->
    (exists tr, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC (Z_to_bv 64 (sp - 112)) x8 (Z_to_bv 64 A_UW_RA_ZA) tr) ->
    sp + 16 <= bv_unsigned x8 ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    2 ^ wbits <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
    (* S lies in a heap block of LB; the copied bytes [e - copy, e), when there are any, in a heap block or (zc) in a
       live fake frame with their shadow facts (uncompress2's 1-byte output) *)
    in_lbU LB S 96 ->
    bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> rng RNG (e - copy) copy ->
    (0 < copy -> (in_lbU LB (e - copy) copy \/ ZcUwKitA.fksrcU LB m RNG (e - copy) copy)
                 /\ (e <= S + 68 \/ S + 96 <= e - copy)) ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req_zc garb (fun hk => zalloc hk (2 ^ wbits) 1) d) s
      (uw_hook_postZA x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc L RNG d s LB sp lo S copy wbits wsize whave
         wnext dcb m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_UW) fc None m (seg_rom psegs)).
  Proof.
    intros L RNG d s LB m F fc sp lo pv S e copy wbits wsize whave wnext opq dcb
      x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      GEO FPU ST MI RT PS PZ PO SC SZP SZS WB WS WH WN OPQ CP CE EB X4 SSZ
      HA RV HCI ALO LOS STOP ECI ERR0 AUW X8H AEF SCH ALN CFGB REQ RLO INS BYC LC CPL RCP CPF.
    subst x4.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15).
    pose proof FPU as (F1 & F2 & F3 & F4 & F5 & F6).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
    destruct INS as (pS & AS & kS & INS & SA1 & SA2).
    pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INS) as (SK1 & SM16 & SIMG & STOPb & SBK & SRNG).
    assert (WSZ : 2 ^ 8 <= 2 ^ wbits <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
    change (2 ^ 8) with 256 in WSZ. change (2 ^ 15) with 32768 in WSZ.
    assert (WM8 : (2 ^ wbits) mod 8 = 0).
    { replace wbits with ((wbits - 3) + 3) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8.
      apply Z.mod_mul. lia. }
    set (ws := 2 ^ wbits) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (UWE0 RNG F fc sp lo pv S _ m e copy wbits wsize whave wnext opq ZcHookA.A_ZCALLOC
              x1 x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              x28 x29 x30 x31 GEO FPU ST MI RT PS PZ PO SC SZP SZS);
      [ lia | exact OPQ | unfold ZcHookA.A_ZCALLOC; lia | unfold ZcHookA.A_ZCALLOC; reflexivity | lia | lia | ].
    intros m1 junk MU1 WM1 MI1 RT1 ST1 FR1 PS1 PZ1 PO1 SC1 SZP1 SZS1.
    apply ExecF.evtF_done.
    (* what the frame write keeps *)
    assert (E01 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 112 <= a < sp) -> eqonU m m1 a).
    { intros a Ha Hn. eapply munch_eqonU; [exact MU1| exact WM1| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
    assert (HA1 : AHEAPa L RNG (psa_m s) LB m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 [(sp - 112, sp)] HA MU1 WM1).
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_eqonU; [exact AEF|]. intros a Ha. apply E01; lia. }
    (* zc: errno's cell and malloc's unwinder premise across updatewindow's frame write *)
    assert (EIMG : 0 <= RERRNO_A /\ RERRNO_A + 4 <= AddrA.img_hi) by (vm_compute; split; discriminate).
    assert (ERR1 : exists errv, rw_cells psegs m1 RERRNO_A [C4 errv]).
    { destruct ERR0 as (errv & ERRm). exists errv. eapply rw_cells_eqonU; [exact ERRm|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply E01; lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA) as (_ & _ & T47 & _).
    destruct AUW as (tr1 & AUM).
    assert (AUM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m1 L RNG lo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC (Z_to_bv 64 (sp - 112)) x8
                     (Z_to_bv 64 A_UW_RA_ZA) tr1).
    { eapply ZcUwKitA.aunw_keep_fpZ; [exact AUM|]. intros a Ha. pose proof (bv_unsigned_in_range 64 x8) as XR.
      unfold bv_modulus in XR. change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
      exact (proj1 (E01 a ltac:(lia) ltac:(lia))). }
    eapply implMDA_post_evtU.
    { eapply (ZH L RNG d s LB m1 (Z_to_bv 64 A_UW_RA_ZA) x3 x5 x6 x7 x8 (Z_to_bv 64 e) (Z_to_bv 64 opq)
                (Z_to_bv 64 ZcHookA.A_ZCALLOC) (Z_to_bv 64 0) x15 x16 x17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) x20
                (Z_to_bv 64 SHB) (Z_to_bv 64 S) x23 (Z_to_bv 64 (shadow_of (S + 88))) x25 x26 x27 x28 x29 x30 x31 F fc
                (sp - 112) lo ws 1 tr1);
        [ exact HA1 | exact RV | exact HCI | exact ECI | exact MI1 | exact ST1 | exact ALO | exact LOS
        | Z.div_mod_to_equations; lia | lia | exact AUM1 | lia | vm_compute; discriminate | vm_compute; discriminate
        | exact RT1 | exact ERR1 | exact AEF1 | exact SCH | exact ALN
        | exact CFGB | lia | lia | rewrite Z.mul_1_r; lia | exact RLO | exact F1 ]. }
    intros [o d'] s' RNG' ms' POST.
    destruct POST as (LE & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & nb & NL & EMS & ED & EO
                      & HA2 & SO2 & BLK & AEF2 & MI2 & ST2 & RT2 & ERR2 & HP2).
    subst ms'.
    rewrite (ret_pc_even A_UW_RA_ZA ltac:(unfold A_UW_RA_ZA; lia) ltac:(unfold A_UW_RA_ZA; reflexivity)).
    pose proof (uwA_fp_le _ _ _ _ _ LE FPU) as FPU2.
    pose proof FPU2 as (F1' & F2' & F3' & F4' & F5' & F6').
    hide_ors.   (* r2 speed (   ): the post's disjunctions hidden from the heavy lias, as          's A_uwhookA *)
    (* what the hook keeps: client addresses at sp - 112 but its two counters *)
    assert (E12 : forall a, 0 <= a < 2 ^ 64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a -> ~ ZcHkStmtIA.zcXA a ->
                  eqonU m1 m2 a)
      by (intros a Ha Hc Hx; exact (HP2 a Ha Hc Hx)).
    assert (FR2 : uwA_frame sp m2 junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold uwA_frame in *. eapply rw_cells_eqonU; [exact FR1|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
      apply E12; [lia| left; lia| intros HX; apply zcXA_imgU in HX; lia]. }
    assert (INS2 : In (HB pS AS kS) (NL ++ LB)) by (apply in_or_app; right; exact INS).
    assert (SC2 : uw_blk m2 S wbits wsize whave wnext 0).
    { destruct SC1 as [SCa SCb]. split.
      - eapply rw_cells_eqonU; [exact SCa|]. intros a Ha. unfold uw_cells in Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply E12; [lia| right; right; left; exists (HB pS AS kS); cbn; split; [exact INS| lia]
                 | intros HX; apply zcXA_imgU in HX; lia].
      - eapply rw_cells_eqonU; [exact SCb|]. intros a Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply E12; [lia| right; right; left; exists (HB pS AS kS); cbn; split; [exact INS| lia]
                 | intros HX; apply zcXA_imgU in HX; lia]. }
    assert (SZS2 : shz0 psegs m2 (S + 68) 28)
      by (apply shz0_6468U; [exact G10| lia|];
          eapply (shz0_blkU _ _ _ _ _ _ _ _ _ _ HA2 INS2); [lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia]).
    (* the shadow of the stack below sp - 112: client addresses (the shadow of the stack) the frame write misses *)
    assert (ESH : forall a, shadow_of (sp - 112 - 4096) <= a < shadow_of (sp - 112 - 4096) + Z.of_nat (nshz (sp - 112 - 4096) 4096) ->
                  0 <= a < 2 ^ 64 /\ a < HIGHMEM_LO /\ SHB <= a
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a).
    { intros a Ha. destruct (shadow_back_rangeU (sp - 112 - 4096) 4096 a ltac:(lia) ltac:(lia)
                               ltac:(Z.div_mod_to_equations; lia) Ha) as (H1 & H2 & H3).
      split; [unfold SHB in *; lia|]. split; [unfold SHB, HIGHMEM_LO in *; lia|]. split; [exact H1|].
      right; right; right. exists (8 * (a - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF)).
      split; [| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.shad_unshad].
      left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in *. lia. }
    assert (SSZ2 : stk_shz0 psegs m2 (sp - 112) 4096).
    { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ|]. rewrite repeat_length. intros a Ha.
      destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc).
      apply (eqonU_trans m m1 m2 a); [apply E01; [exact Ha0| lia]| apply E12; [exact Ha0| exact Hc|]].
      intros HX. apply zcXA_imgU in HX. unfold SHB in Ha2. lia. }
    destruct o as [[b f]|].
    2:{ (* denied: NULL back, the window stays NULL, return 1 *)
      destruct EO as (-> & ->).
      apply (UWZ0 RNG' F fc sp lo pv S _ m2 e copy wbits wsize whave wnext junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
               x27 (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 a1 a2 a3 a4 a5 a6 a7 x20 x23 x25 x26 x27
               t3 t4 t5 t6 GEO FPU2 ST2 MI2 FR2 SC2 SZS2).
      intros m3 b1 b2 MU3 WM3 MI3 ST3 SC3 SZS3.
      assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (S + 88 <= a < S + 96) -> eqonU m2 m3 a).
      { intros a Ha Hn. eapply munch_eqonU; [exact MU3| exact WM3| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
      split; [exact LE|].
      exists t0, t1, t2, b1, b2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m3, [], [].
      split; [exact ED|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 [(S + 88, S + 96)] HA2 MU3 WM3).
        constructor; [| constructor]. right; left. exists (HB pS AS kS). cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]. split; [exact INS| lia]. }
      split; [exact SO2|].
      split; [eapply aef_cells_eqonU; [exact AEF2| intros a Ha; apply E23; lia]|].
      split; [exact MI3|].
      split; [exact (A_updwinF.rt_cellsA_munch _ _ _ _ RT2 MU3 ltac:(lia))|].
      split; [exact ST3|].
      split.
      { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ2|]. rewrite repeat_length. intros a Ha.
        destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc). apply E23; [exact Ha0|].
        unfold amem_rng in G11. unfold SHB, HIGHMEM_LO in G11, Ha1, Ha2. lia. }
      split.
      { (* zc: errno's cell, kept through za's write (it lies in the image) *)
        destruct ERR2 as (errv & ERRm2). exists errv. eapply rw_cells_eqonU; [exact ERRm2|]. intros a Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply E23; lia. }
      split.
      { intros a Ha Hc Hx Hs Hsh. apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|].
        - apply E01; [exact Ha|].
          eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | right; lia].
          intros b' Hb'. left.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb') as (_ & _ & B3).
          lia.
        - apply E12; [exact Ha| exact (client_monoU LB sp (sp - 112) a ltac:(lia) Hc)| exact Hx].
        - apply E23; [exact Ha| lia]. }
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact SC3]. }
    subst ws.
    (* granted: the block (HB p A (2 ^ wbits)) at the front, the window W = A (zc: the block itself) *)
    destruct EO as (Eb & p & A & Enb & ENL). subst nb NL.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr].
    assert (INN : In (HB p A (req_zc (2 ^ wbits) 1)) ([HB p A (req_zc (2 ^ wbits) 1)] ++ LB)) by (left; reflexivity).
    pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA2 INN) as (NK1 & NM16 & NIMG & NTOP & NBK & NRNG).
    destruct (BLK _ (or_introl eq_refl)) as ((body & BODY) & NRNG' & _).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr] in BODY, NRNG'.
    rewrite Z.mul_1_r in BODY.
    unfold ATOP_MAX, ATOP_MIN in *.
    rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)) in NK1, NTOP, NBK, NRNG, NRNG'.
    rewrite Z.mul_1_r in NK1, NTOP, NBK, NRNG, NRNG'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in NIMG.
    (* the new block is none of LB's *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA2) as ND.
    assert (NIN : ~ In (HB p A (req_zc (2 ^ wbits) 1)) LB) by (cbn [app] in ND; inversion ND; assumption).
    assert (DJN : forall b', In b' LB ->
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b' + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b' <= A
               \/ A + (2 ^ wbits) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b').
    { intros b' Hb'. assert (NE : HB p A (req_zc (2 ^ wbits) 1) <> b') by (intros E; apply NIN; rewrite E; exact Hb').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2 INN
                    (in_or_app _ _ _ (or_intror Hb')) NE) as D.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D.
      rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r in D. lia. }
    pose proof (DJN _ INS) as DJS.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJS.
    (* keep the disjunctions this branch rarely needs away from lia *)
    apply hideU_intro in DJS. apply hideU_intro in G8. apply hideU_intro in G13. apply hideU_intro in WS.
    apply hideU_intro in CPL. apply hideU_intro in NBK.
    (* zaW: state->window = W *)
    apply (UWZW RNG' F fc sp lo pv S _ m2 e copy wbits wsize whave wnext A
             (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 a1 a2 a3 a4 a5 a6 a7 x20 x23 x25 x26 x27 t3 t4 t5 t6
             GEO FPU2 ltac:(lia) SC2 SZS2).
    intros m3 c0 c2 MU3 WM3 SC3 SZS3.
    assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (S + 88 <= a < S + 96) -> eqonU m2 m3 a).
    { intros a Ha Hn. eapply munch_eqonU; [exact MU3| exact WM3| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
    assert (ST3 : stk psegs m3 lo (sp - 112)) by (eapply stk_eqonU; [exact ST2| intros a Ha; apply E23; lia]).
    assert (MI3 : mem_inv psegs m3) by (eapply mem_inv_munch1U; [exact MI2| exact MU3| lia]).
    assert (RT3 : rt_cellsA m3) by exact (A_updwinF.rt_cellsA_munch _ _ _ _ RT2 MU3 ltac:(lia)).
    assert (SSZ3 : stk_shz0 psegs m3 (sp - 112) 4096).
    { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ2|]. rewrite repeat_length. intros a Ha.
      destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc). apply E23; [exact Ha0|].
      unfold amem_rng in G11. unfold SHB, HIGHMEM_LO in G11, Ha1, Ha2. lia. }
    assert (FR3 : uwA_frame sp m3 junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold uwA_frame in *. eapply rw_cells_eqonU; [exact FR2|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply E23; lia. }
    assert (WB3 : rw_cells psegs m3 A [CB (Z.to_nat (2 ^ wbits)) body]).
    { eapply rw_cells_eqonU; [exact BODY|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      rewrite ?Nat.add_0_r in Ha. rewrite Z2Nat.id in Ha by lia. unfold hideU in DJS. apply E23; lia. }
    assert (SHW3 : shz0 psegs m3 A (2 ^ wbits)).
    { assert (A32 : A mod 8 = 0) by (clear - NM16; Z.div_mod_to_equations; lia).
      pose proof (shz0_blkU _ _ _ _ _ _ _ _ A (2 ^ wbits) HA2 INN ltac:(lia)
                    ltac:(rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia) A32 WM8 ltac:(lia)) as SH2.
      unfold shz0 in SH2 |- *. eapply u8ro_eqonU; [exact SH2|]. rewrite repeat_length. intros a Ha.
      assert (Hr : SHB <= a < HIGHMEM_LO).
      { clear - Ha NIMG NTOP AH WSZ. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
        change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
        unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
      apply E23; [unfold SHB, HIGHMEM_LO in Hr; lia|].
      clear - Hr G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
    assert (AW3 : asan_win m3 A (2 ^ wbits)).
    { eapply A_uwbodyF.asan_win_wmono; [| exact WM3].
      eapply (asan_win_blkU _ _ _ _ _ _ _ _ A (2 ^ wbits) HA2 INN); [lia| rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia| lia]. }
    assert (WSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG' A (2 ^ wbits))
      by (eapply (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ p A (req_zc (2 ^ wbits) 1) A (2 ^ wbits) HA2 INN);
          [lia| rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia| lia]).
    assert (RW3 : rng RNG' A (2 ^ wbits)) by (eapply ExecF.rng_sub'; [exact NRNG'| lia]).
    (* the copied bytes: in a block of LB (a heap block, or (zc) a live fake frame) *)
    assert (CPB : 0 < copy -> exists bC, In bC LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bC <= e - copy
                                         /\ e <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bC
                                                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bC
                                         /\ (e <= S + 68 \/ S + 96 <= e - copy)).
    { intros Hc. destruct (CPF Hc) as ([(pC & AC & kC & INC & C1 & C2) | ((cF & AF & kF & INF & FC1 & FC2 & _ & _) & _)] & C3).
      - exists (HB pC AC kC). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        split; [exact INC|]. split; [lia|]. split; [lia| exact C3].
      - exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cF) AF kF).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        split; [exact INF|]. split; [lia|]. split; [lia| exact C3]. }
    assert (BY3 : bytes_at psegs m3 (e - copy) dcb).
    { eapply bytes_at_eqonU; [exact BYC|]. intros a Ha. rewrite LC in Ha.
      destruct (CPB ltac:(lia)) as (bC & INC & C1 & C2 & C3).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INC)
        as (CIMG & _ & CTOP).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in CIMG.
      refine (proj1 (eqonU_trans m m2 m3 a (eqonU_trans m m1 m2 a _ _) _)).
      - unfold hideU in CPL. apply E01; lia.
      - apply E12; [lia| right; right; left; exists bC; split; [exact INC| lia]|].
        intros HX. apply zcXA_imgU in HX. lia.
      - apply E23; lia. }
    apply (UWF MC RNG' F fc sp lo pv S _ m3 e copy wbits wsize whave wnext A body dcb junk
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 c0 (Z_to_bv 64 A) c2 a3 a4 a5 a6 a7 x20 x23
             x25 x26 x27 t3 t4 t5 t6
             GEO FPU2 ST3 MI3 RT3 SSZ3 FR3 SC3 SZS3 WB3 BY3 LC ltac:(lia) WS WH WN CP CE EB ltac:(lia)
             ltac:(unfold SHB in *; lia)
             ltac:(clear - NBK WSZ; unfold hideU, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in NBK;
                   unfold amem_rng, SHB, HIGHMEM_LO; lia)
             ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; left; lia)
             ltac:(clear - DJS SA1 SA2; unfold hideU in DJS; lia)).
    - destruct (Z.eq_dec copy 0) as [C0|C0]; [left; exact C0| right].
      destruct (CPB ltac:(lia)) as (bC & INC & C1 & C2 & C3).
      destruct (DJN _ INC) as [D|D]; lia.
    - exact SHW3.
    - exact AW3.
    - exact RW3.
    - exact WSR.
    - exact CPL.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP].
    - intros Hc. destruct (CPF Hc) as ([(pC & AC & kC & INC & C1 & C2) | FKS] & C3).
      2:{ (* zc: a live fake frame: its shadow facts at m, kept (the shadow of a fake-frame byte is a client address,
             and updatewindow's own writes miss the shadow region) *)
        destruct FKS as ((cF & AF & kF & INF & FC1 & FC2 & FA64 & FK64) & SHZm & AWm & WSm).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INF)
          as (FIMG & _ & FTOP).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
          in FIMG, FTOP.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FIMG.
        assert (KSH : forall a, SHB <= a < HIGHMEM_LO ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a -> eqonU m m3 a).
        { intros a Ha Hcl. apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|].
          - apply E01; [unfold SHB, HIGHMEM_LO in Ha; lia|]. unfold HIGHMEM_LO in G4, Ha. lia.
          - apply E12; [unfold SHB, HIGHMEM_LO in Ha; lia| exact Hcl|].
            intros HX. apply zcXA_imgU in HX. unfold SHB in Ha. lia.
          - apply E23; [unfold SHB, HIGHMEM_LO in Ha; lia|]. clear - Ha G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
        split; [destruct AWm as (AMR & _); unfold amem_rng in *; lia|].
        split; [exact CPL|]. split; [exact C3|].
        split.
        { apply (ZcUwKitA.shz_keepZ m m3 (e - copy) copy ltac:(lia) Hc SHZm). intros a Ha.
          apply KSH; [exact (ZcUwKitA.sh_lowZ (e - copy) copy a ltac:(lia) Hc ltac:(lia) Ha)|].
          exact (ZcUwKitA.fk_sh_clientZ CI LB (sp - 112) cF AF kF (e - copy) copy a INF FC1 ltac:(lia) ltac:(lia) Hc Ha). }
        split.
        { apply (ZcUwKitA.asan_win_keep_fkZ m m3 CI LB (sp - 112) cF AF kF (e - copy) copy INF FA64 FK64 FC1 ltac:(lia) Hc
                   ltac:(lia) ltac:(lia) AWm). intros x Hx.
          apply KSH; [| exact (ZcUwKitA.fk_sh_client1Z CI LB (sp - 112) cF AF kF x INF Hx)].
          apply (ZcUwKitA.sh_lowZ x 1 (shadow_of x)); [lia | lia | lia |].
          rewrite ZcUwKitA.nshz_eqZ by lia. Z.to_euclidean_division_equations; lia. }
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP]|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact WSm]. }
      assert (INC2 : In (HB pC AC kC) ([HB p A (req_zc (2 ^ wbits) 1)] ++ LB)) by (apply in_or_app; right; exact INC).
      pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INC) as (CK1 & CM16 & CIMG & CTOP & CBK & CRNG).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in CBK, CIMG.
      split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|]. split; [exact CPL|]. split; [exact C3|].
      split.
      { pose proof (shz_blkU _ _ _ _ _ _ _ _ (e - copy) copy HA2 INC2 C1 ltac:(lia) Hc) as SH2.
        destruct SH2 as (r & RL & SH2). exists r. split; [exact RL|].
        eapply u8ro_eqonU; [exact SH2|]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        intros a Ha.
        assert (Hr : SHB <= a < HIGHMEM_LO).
        { pose proof (nshz_pos (e - copy) copy ltac:(lia) Hc) as NP.
          rewrite Nat.add_1_r, Nat.succ_pred_pos in Ha by lia.
          clear - Ha C1 C2 CTOP AH CIMG Hc CE. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
          change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
          unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
        apply E23; [unfold SHB, HIGHMEM_LO in Hr; lia|].
        clear - Hr G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
      split; [eapply A_uwbodyF.asan_win_wmono; [| exact WM3];
              eapply (asan_win_blkU _ _ _ _ _ _ _ _ (e - copy) copy HA2 INC2); lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP]|].
      eapply (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ pC AC kC (e - copy) copy HA2 INC2); lia.
    - intros m4 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 wh' wn' bs' UO MU4 WM4 MI4 RT4 ST4 SSZ4 SC4 WC4.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU4, SSZ4.
      assert (E34 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 112 - 4096 <= a < sp - 112) ->
                    ~ (shadow_of (sp - 112 - 4096) <= a < shadow_of (sp - 112)) -> ~ (S + 68 <= a < S + 96) ->
                    ~ (A <= a < A + (2 ^ wbits)) -> eqonU m3 m4 a).
      { intros a Ha H1 H2 H3 H4. eapply munch_eqonU; [exact MU4| exact WM4| exact Ha|].
        cbn [outside]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      split; [exact LE|].
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m4, [(b, (p, req_zc (2 ^ wbits) 1))], [HB p A (req_zc (2 ^ wbits) 1)].
      split; [exact ED|].
      split.
      { assert (HA3 : AHEAPa L RNG' (psa_m s') ([HB p A (req_zc (2 ^ wbits) 1)] ++ LB) m3).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 [(S + 88, S + 96)] HA2 MU3 WM3).
          constructor; [| constructor]. right; left. exists (HB pS AS kS).
          cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
          split; [exact INS2| lia]. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HA3 MU4 WM4).
        - constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]].
          + left. left. cbn [fst snd]. lia.
          + right; right. left. cbn [fst snd]. clear - G1 G3 ALO AL AH.
            unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
            rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          + right; left. exists (HB pS AS kS).
            cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
            split; [exact INS2| lia].
          + right; left. exists (HB p A (req_zc (2 ^ wbits) 1)).
            cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
            split; [exact INN| rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia]. }
      split; [exact SO2|].
      split.
      { eapply aef_cells_eqonU; [exact AEF2|]. intros a Ha. apply (eqonU_trans m2 m3 m4 a); [apply E23; lia|].
        apply E34; [lia| lia| clear - Ha G4; unfold HIGHMEM_LO in G4; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
                                change (2 ^ 3) with 8;
                                Z.div_mod_to_equations; lia| lia| lia]. }
      split; [exact MI4|]. split; [exact RT4|]. split; [exact ST4|]. split; [exact SSZ4|].
      split.
      { (* zc: errno's cell, kept through za's and from_win's writes (it lies in the image) *)
        destruct ERR2 as (errv & ERRm2). exists errv. eapply rw_cells_eqonU; [exact ERRm2|]. intros a Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply (eqonU_trans m2 m3 m4 a); [apply E23; lia|].
        apply E34; [lia| lia| clear - Ha EIMG G4; unfold HIGHMEM_LO in G4; unfold shadow_of, SHB;
                                rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                                Z.div_mod_to_equations; lia| lia| lia]. }
      split.
      { intros a Ha Hc Hx Hs Hsh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in Hsh.
        assert (NSTK : ~ (sp - 112 - 4096 <= a < sp)).
        { eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | right; lia].
          intros b' Hb'. left.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb') as (_ & _ & B3).
          lia. }
        assert (NWIN : ~ (A <= a < A + (2 ^ wbits))).
        { eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | clear - NBK WSZ;
                                                          unfold hideU, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in NBK;
                                                          unfold SHB, HIGHMEM_LO; lia].
          intros b' Hb'. destruct (DJN b' Hb'); [left| right]; lia. }
        apply (eqonU_trans m m3 m4 a); [apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|]|].
        - apply E01; [exact Ha| lia].
        - apply E12; [exact Ha| exact (client_monoU LB sp (sp - 112) a ltac:(lia) Hc)| exact Hx].
        - apply E23; [exact Ha| lia].
        - apply E34; [exact Ha| lia| | exact Hs| exact NWIN].
          intros Hr. apply Hsh. split; [lia|]. clear - Hr G3 G4. unfold HIGHMEM_LO in G4.
          unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold shadow_of in Hr. rewrite !Z.shiftr_div_pow2 in Hr by lia. change (2 ^ 3) with 8 in Hr.
          Z.div_mod_to_equations. lia. }
      split; [exact Eb|].
      exists p, A, wh', wn', body, bs'.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact UO|]. split; [reflexivity|].
      split; [exact SC4|].
      exact WC4.
  Qed.

End UwHookZ.

(** uw_hookA with the laid contracts: pc-inflate's A_updwinF / A_uwFromWinF / A_hookF and mmap-port's AsanCalleeR6a *)
Definition uw_hook_okZA {rc : runConstT} (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface)
    (RESV : list (Z * Z)) (garb : Z -> Z -> Z) :=
  uw_hookZA AI RESV garb A_updwinF.auwA_enter0_ok A_updwinF.auwA_za0_ok A_updwinF.auwA_zaW_ok
    A_uwFromWinF.auwA_from_win_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
    (ZcHookA.zc_zalloc_hookA_ok AI RESV garb).

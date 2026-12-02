(*                      (                         ;                   /       ;     , ICOPY's import chain): r2 edition
   D17b/DUA/Tr2/Zi/A_icTailB =           's e12x base (          the 11-15         D17b/DUA/Zi/A_icTailB.v through
   relabel_a1 + repath_a1) and                                           (     speed, proof text only): aicA_tail_ok's two
   window cases are the Section lemmas aicA_tail_t1 / t2 and the window continuation aicA_tail_win (statements = the
   goals' contexts as `Show` printed them, image numerals by AddrA names); `all:` chains one step per sentence; the
   window close's apply K one sentence per premise, its 14 footprint lias one per sentence
   (                             ), the no-window close's apply K one sentence per premise (                    );
   trcB (byte size by vm_compute) for the transports of C + 168's 7008-byte block and of S's and C's 7176-byte
   blocks; the window memcpy's eapply
   one sentence per entry (                    ).
   NO STATEMENT CHANGED (aicA_tail_ok : aicA_tail as 11-15). The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's board entry of       ):
   Orig/DUA/Zi/A_icTailB.v: inflateCopy's tail AS THE ORIGINAL IMAGE COMPILES IT (no patch 02), over my A_icStmt r0 /
   A_icF r0 / A_icF2 r0 and the mover's twin of A_icTailA (general in the registers). A PORT: the mover's twin
   b73300b6 with the hand changes of                                       WHAT DIFFERS FROM THE PATCHED TEXT:
   (1) the frame's slot 0(sp) is never written: `aicA_frame sp m (CB 8 jf)` (patched: C8 (wz pd));
   (2) the registers at memcpy(dest, source, 112)'s entry: s0 = C, s1 = S, s4 = W', s6 = SHB, s7 = dest,
       s10 = the shadow of S + 88 (patched: s0 = C, s2 = S, s5 = W', s7 = SHB, s11 = that shadow);
   (3) NO PATCH 02: the copy's distcode cell in the post is `rebase_dcA S C lc dc` (patched: rebaseA S C dc).
   The proof's lines are pc-inflate's but for the binders and the two walks' new argument (the slot's bytes).
   pc-inflate's header (its register list is the patched image's): *)
(* pc-inflate (ASan inflate API ring:        's ICOPY): inflateCopy's tail on the dsl ASan image as ONE machine
   piece, [aicA_tail]: from memcpy(dest, source, 112)'s entry to the return with Z_OK, over A_icF / A_icF2's walks and
   A_icTailA.mcpyA / mcpyA0 (three __asan_memcpy calls): dest := the source z_stream with state := C; the copy C := the
   source state with strm := pd, window := W', lencode / distcode rebased (A_icStmt.rebaseA), next moved by C - S; W' :=
   the source window's first whave bytes when there is one. Addresses through AddrA only.
   ZLIB 1.4 EDITION (            ,           ): the frame's slot holds dest; the state's cells are A_icwStmt's 1.4
   is_cellsA (whave at 76, window at 88); the window copy is memcpy(W', W, whave), whave = 0 allowed: the new window
   holds the source's first whave bytes, then what the block held; the registers at memcpy 1 are the 1.4 code's
   (s0 = C, s2 = S, s5 = W', s7 = SHB, s11 = the shadow of S + 88). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_rkKitA A_icStmt A_icF A_icF2 A_icwStmt A_icTailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(** the new window's length in the tail's store set: none when there is no window *)
Definition wlenA (W' wbits : Z) : Z := if W' =? 0 then 0 else 2 ^ wbits.

(** a window block: placement apart from the z_streams, the two states and the stack; footprint and shadow facts *)
Definition aicA_win (RNG : footprint) (m : mem) (lo pv pd S C X wbits : Z) : Prop :=
  0 < X /\ X mod 8 = 0 /\ amem_rng X (2 ^ wbits) /\ AddrA.img_hi <= X /\ X + 2 ^ wbits <= lo
  /\ (X + 2 ^ wbits <= pv \/ pv + 112 <= X) /\ (X + 2 ^ wbits <= pd \/ pd + 112 <= X)
  /\ (X + 2 ^ wbits <= S \/ S + 7176 <= X) /\ (X + 2 ^ wbits <= C \/ C + 7176 <= X)
  /\ shz psegs m X (2 ^ wbits) /\ Callee6a.asan_win m X (2 ^ wbits) /\ CalleeF6a.win_shad_rng RNG X (2 ^ wbits)
  /\ rng RNG X (2 ^ wbits).

(** carry a cell fact across a store that misses it (its new name: the old one with the memory's tag) *)
Local Ltac trc X m' MU WM tac := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [disjoint_from fst snd cells_size csize Nat.add]; simpl Z.of_nat;
          tac; repeat split; try exact I; lia]);
  clear X; rename Y into X end.
(** r2 (         ,     ): trc for a cell list whose sizes are closed (C + 168's 7008-byte block): its byte size by
    vm_compute, not by unary cbn / simpl *)
Local Ltac trcB X m' MU WM tac := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X in
  let z := eval vm_compute in (Z.of_nat (cells_size cs)) in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          replace (Z.of_nat (cells_size cs)) with z by (vm_compute; reflexivity);
          cbn [disjoint_from fst snd]; tac; repeat split; try exact I; lia]);
  clear X; rename Y into X end.
(** ... a zero shadow of a literal length *)
Local Ltac trs X m' MU tac := match type of X with shz0 ?sg _ ?P ?len =>
  let Y := fresh X in let k := eval vm_compute in (len / 8) in
  assert (Y : shz0 sg m' P len)
    by (eapply shz0_munchI; [exact X| exact MU| lia| assumption| reflexivity| lia|
          change (len / 8) with k; cbn [disjoint_from fst snd]; tac; repeat split; try exact I; lia]);
  clear X; rename Y into X end.
(** ... a window's shadow (addressable, its last granule partial when 2 ^ wbits < 8) *)
Local Ltac trsz X m' MU tac := match type of X with shz ?sg _ ?P ?len =>
  let Y := fresh X in
  assert (Y : shz sg m' P len)
    by (eapply A_uwbodyF.shz_munch; [lia| lia| exact X| exact MU|
          cbn [disjoint_from fst snd]; tac; repeat split; try exact I; lia]);
  clear X; rename Y into X end.
(** the return address of a call, as a pc *)
Local Ltac ret_lit := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k)
    by (symmetry; apply ret_pc_even; [unfold A_IC_RA_M1, A_IC_RA_M2, A_IC_RA_M3; lia| reflexivity]) end.

Section TailB.
Context {rc : runConstT}.

Definition aicA_tail : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S C W W' wbits whave : Z)
         (Q : machine_state -> Prop)
         (m : mem) (z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf : list byte) (zah zfh opq mode lc dc nx : Z)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd S -> aicA_blk RNG lo pv pd C ->
    (S + 7176 <= C \/ C + 7176 <= S) ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m -> rt_cellsA m ->
    stk_shz0 psegs m (sp - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK ->
    aicA_frame sp m (CB 8 jf) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m pv (zs_cellsA z0 S zah zfh opq z1) -> shz0 psegs m pv 112 ->
    Callee6a.asan_win m pv 112 -> CalleeF6a.win_shad_rng RNG pv 112 ->
    rw_cells psegs m pd [CB 112 pdj] -> shz0 psegs m pd 112 ->
    Callee6a.asan_win m pd 112 -> CalleeF6a.win_shad_rng RNG pd 112 ->
    rw_cells psegs m S (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5) -> shz0 psegs m S 7176 ->
    Callee6a.asan_win m S 7176 -> CalleeF6a.win_shad_rng RNG S 7176 ->
    rw_cells psegs m C [CB 7176 body] -> shz0 psegs m C 7176 ->
    Callee6a.asan_win m C 7176 -> CalleeF6a.win_shad_rng RNG C 7176 ->
    0 <= lc < 2 ^ 64 -> 0 <= dc < 2 ^ 64 -> S + 1384 <= nx <= S + 1384 + 5776 -> 0 <= W < 2 ^ 64 -> 0 <= W' < 2 ^ 64 ->
    (W' = 0 <-> W = 0) ->
    (W <> 0 -> 0 <= wbits <= 23 /\ 0 <= whave <= 2 ^ wbits /\ rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) wb]
               /\ aicA_win RNG m lo pv pd S C W wbits) ->
    (W' <> 0 -> rw_cells psegs m W' [CB (Z.to_nat (2 ^ wbits)) wbody] /\ aicA_win RNG m lo pv pd S C W' wbits
                /\ (W' + 2 ^ wbits <= W \/ W + 2 ^ wbits <= W')) ->
    (forall m' : mem,
       munch [(sp - 112 - 4096, sp); (shadow_of (sp - 112 - 4096), shadow_of (sp - 112 - 4096) + 512);
              (pd, pd + 112); (C, C + 7176); (W', W' + wlenA W' wbits)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       stk_shz0 psegs m' (sp - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK ->
       rw_cells psegs m' pd (zs_cellsA z0 C zah zfh opq z1) ->
       rw_cells psegs m' C
         (is_cellsA pd mode b1 wbits b2 whave b2' W' b3 (rebaseA S C lc) (rebase_dcA S C lc dc) b4 (C + (nx - S)) b5) ->
       (W' <> 0 -> rw_cells psegs m' W'
                     [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]) ->
       aicA_ret Q F fc sp m' 0 x1 gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    evtF psegs RNG Q
      (MS (mkR (wz A_IC_RA_M1) (wz (sp - 112)) gp tp y5 y6 y7 (wz C) (wz S) (wz pd) (wz pv) (wz 112)
               y13 y14 y15 y16 y17 y18 y19 (wz W') y21 (wz SHB) (wz pd) y24
               y25 (wz (shadow_of (S + 88))) y27 y28 y29 y30 y31)
          F (wz A_MEMCPY) fc None m (seg_rom psegs)).

  (* r2 (         ,     ): the window continuation (goal 2 at "no window"/"a window") of aicA_tail_ok, its context as `Show` printed it (                   ), image
     numerals by their AddrA names; the proof is the 11-15 text for this goal, one step per sentence where it can be *)
  Lemma aicA_tail_win :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' wbits whave : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf : list byte),
    forall (zah zfh opq mode lc dc nx : Z),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (GEO : aicA_geo sp lo pv pd),
    forall (FP : aicA_fp RNG sp pv pd),
    forall (BS : aicA_blk RNG lo pv pd S),
    forall (BC : aicA_blk RNG lo pv pd C),
    forall (SC : id (S + 7176 <= C ∨ C + 7176 <= S)),
    forall (ST : stk psegs m lo (sp - 112)),
    forall (MI : mem_inv psegs m),
    forall (RT : rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (sp - 112) 4096),
    forall (PDC : rw_cells psegs m pd [CB 112 pdj]),
    forall (AWD : Callee6a.asan_win m pd 112),
    forall (WSD : CalleeF6a.win_shad_rng RNG pd 112),
    forall (AWS : Callee6a.asan_win m S 7176),
    forall (WSS : CalleeF6a.win_shad_rng RNG S 7176),
    forall (AWC : Callee6a.asan_win m C 7176),
    forall (WSC : CalleeF6a.win_shad_rng RNG C 7176),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WR : 0 <= W < 2 ^ 64),
    forall (WR' : 0 <= W' < 2 ^ 64),
    forall (WEQ : W' = 0 ↔ W = 0),
    let SST : Z := shadow_of (sp - 112 - 4096) in
    forall (K : ∀ m' : mem, munch [(sp - 112 - 4096, sp); (SST, SST + 512); (pd, pd + 112); (C, C + 7176); (W', W' + wlenA W' wbits)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → stk_shz0 psegs m' (sp - 112) 4096 → rw_cells psegs m' pd (zs_cellsA z0 C zah zfh opq z1) → rw_cells psegs m' C (is_cellsA pd mode b1 wbits b2 whave b2' W' b3 (rebaseA S C lc) (rebase_dcA S C lc dc) b4 (C + (nx - S)) b5) → (W' ≠ 0 → rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]) → aicA_ret Q F fc sp m' 0 x1 gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (PI : AddrA.img_hi <= pv),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : id (0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47)),
    forall (PDA : id (pd + 112 <= lo ∨ sp <= pd)),
    forall (PDI : AddrA.img_hi <= pd),
    forall (PDV : id (pd + 112 <= pv ∨ pv + 112 <= pd)),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (RPDS : rng RNG (shadow_of pd) 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47)),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPV : id (pv + 112 <= S ∨ S + 7176 <= pv)),
    forall (SPD : id (pd + 112 <= S ∨ S + 7176 <= pd)),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : id (0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47)),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPV : id (pv + 112 <= C ∨ C + 7176 <= pv)),
    forall (CPD : id (pd + 112 <= C ∨ C + 7176 <= pd)),
    forall (RC : rng RNG C 7176),
    forall (RCS : rng RNG (shadow_of C) 897),
    forall (LO0 : 0 <= lo),
    forall (NSTK : Z.of_nat (nshz (sp - 112 - 4096) 4096) = 512),
    forall (ESTK : shadow_of (sp - 112) = SST + 512),
    forall (SKB1 : 2147450880 <= SST),
    forall (SKB2 : SST + 512 <= 17594333495296),
    forall (SHPK : id (shadow_of pv + 14 <= SST ∨ SST + 512 <= shadow_of pv)),
    forall (SHDK : id (shadow_of pd + 14 <= SST ∨ SST + 512 <= shadow_of pd)),
    forall (SHSK : id (shadow_of S + 897 <= SST ∨ SST + 512 <= shadow_of S)),
    forall (SHCK : id (shadow_of C + 897 <= SST ∨ SST + 512 <= shadow_of C)),
    forall (SBP : 2147450880 <= shadow_of pv ∧ shadow_of pv + 14 <= 17594333495296),
    forall (SBD : 2147450880 <= shadow_of pd ∧ shadow_of pd + 14 <= 17594333495296),
    forall (SBS : 2147450880 <= shadow_of S ∧ shadow_of S + 897 <= 17594333495296),
    forall (SBC : 2147450880 <= shadow_of C ∧ shadow_of C + 897 <= 17594333495296),
    forall (WPD : wr_at psegs m pd 112),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (SWF : cells_wf (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)),
    forall (ZWF : cells_wf (zs_cellsA z0 S zah zfh opq z1)),
    forall (W0 : W' ≠ 0),
    forall (WNZ : W ≠ 0),
    forall (WBR : 0 <= wbits <= 23),
    forall (WHR : 0 <= whave <= 2 ^ wbits),
    forall (WP0 : 0 < W),
    forall (W8 : W mod 8 = 0),
    forall (WM : id (0 <= W ∧ W + 2 ^ wbits <= 2147450880 ∨ 17594333495296 <= W ∧ W + 2 ^ wbits <= 2 ^ 47)),
    forall (WI : AddrA.img_hi <= W),
    forall (WLO : W + 2 ^ wbits <= lo),
    forall (WPV : id (W + 2 ^ wbits <= pv ∨ pv + 112 <= W)),
    forall (WDJ : id (W + 2 ^ wbits <= pd ∨ pd + 112 <= W)),
    forall (WSJ : id (W + 2 ^ wbits <= S ∨ S + 7176 <= W)),
    forall (WCC : id (W + 2 ^ wbits <= C ∨ C + 7176 <= W)),
    forall (AWW : Callee6a.asan_win m W (2 ^ wbits)),
    forall (WSW : CalleeF6a.win_shad_rng RNG W (2 ^ wbits)),
    forall (RW : rng RNG W (2 ^ wbits)),
    forall (VP0 : 0 < W'),
    forall (V8 : W' mod 8 = 0),
    forall (VM : id (0 <= W' ∧ W' + 2 ^ wbits <= 2147450880 ∨ 17594333495296 <= W' ∧ W' + 2 ^ wbits <= 2 ^ 47)),
    forall (VI : AddrA.img_hi <= W'),
    forall (VLO : W' + 2 ^ wbits <= lo),
    forall (VPV : id (W' + 2 ^ wbits <= pv ∨ pv + 112 <= W')),
    forall (VDJ : id (W' + 2 ^ wbits <= pd ∨ pd + 112 <= W')),
    forall (VSJ : id (W' + 2 ^ wbits <= S ∨ S + 7176 <= W')),
    forall (VCC : id (W' + 2 ^ wbits <= C ∨ C + 7176 <= W')),
    forall (AWV : Callee6a.asan_win m W' (2 ^ wbits)),
    forall (WSV : CalleeF6a.win_shad_rng RNG W' (2 ^ wbits)),
    forall (RV : rng RNG W' (2 ^ wbits)),
    forall (WVD : id (W' + 2 ^ wbits <= W ∨ W + 2 ^ wbits <= W')),
    forall (NB : 1 <= 2 ^ wbits <= 8388608),
    forall (WRR : 0 < W ∧ W + 2 ^ wbits <= 2 ^ 47),
    forall (VRR : 0 < W' ∧ W' + 2 ^ wbits <= 2 ^ 47),
    forall (SHWK : id (shadow_of W + Z.of_nat (nshz W (2 ^ wbits)) <= shadow_of (sp - 112 - 4096) ∨ shadow_of (sp - 112 - 4096) + 512 <= shadow_of W)),
    forall (SHVK : id (shadow_of W' + Z.of_nat (nshz W' (2 ^ wbits)) <= shadow_of (sp - 112 - 4096) ∨ shadow_of (sp - 112 - 4096) + 512 <= shadow_of W')),
    forall (SBW : 2147450880 <= shadow_of W ∧ shadow_of W + Z.of_nat (nshz W (2 ^ wbits)) <= 17594333495296),
    forall (SBV : 2147450880 <= shadow_of W' ∧ shadow_of W' + Z.of_nat (nshz W' (2 ^ wbits)) <= 17594333495296),
    forall (m1 : mem),
    forall (u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 : word),
    forall (SZ1 : stk_shz0 psegs m1 (sp - 112) 4096),
    forall (MI1 : mem_inv psegs m1),
    forall (ST1 : stk psegs m1 lo (sp - 112)),
    forall (MU1 : munch [(pd, pd + Z.of_nat 112); (sp - 112 - 4096, sp - 112 - 4096 + 4096); (SST, SST + 512)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (RT1 : rt_cellsA m1),
    forall (m2 : mem),
    forall (u0' u1' u2' v1' v2' v3' v4' v5' v6' v7' u3' u4' u5' u6' : word),
    forall (SZ2 : stk_shz0 psegs m2 (sp - 112) 4096),
    forall (MI2 : mem_inv psegs m2),
    forall (ST2 : stk psegs m2 lo (sp - 112)),
    forall (L7176 : cells_size (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5) = Z.to_nat 7176),
    forall (MU2 : munch [(C, C + 7176); (sp - 112 - 4096, sp - 112 - 4096 + 4096); (SST, SST + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (K0c : rw_cells psegs m2 C [C8 (wz pv)]),
    forall (K8c : rw_cells psegs m2 (C + 8) [C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2']),
    forall (K88c : rw_cells psegs m2 (C + 88) [C8 (wz W)]),
    forall (K96c : rw_cells psegs m2 (C + 96) [CB 24 b3]),
    forall (K120c : rw_cells psegs m2 (C + 120) [C8 (wz lc); C8 (wz dc)]),
    forall (K136c : rw_cells psegs m2 (C + 136) [CB 24 b4]),
    forall (K160c : rw_cells psegs m2 (C + 160) [C8 (wz nx)]),
    forall (K168c : rw_cells psegs m2 (C + 168) [CB ((7008)%nat) b5]),
    forall (FR : rw_cells psegs m2 (sp - 112) [CB 8 jf; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (Q0 : rw_cells psegs m2 S [C8 (wz pv)]),
    forall (Q8 : rw_cells psegs m2 (S + 8) [C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2]),
    forall (Q76 : rw_cells psegs m2 (S + 76) [C4 (wz whave)]),
    forall (Q80 : rw_cells psegs m2 (S + 80) [CB 8 b2']),
    forall (Q88 : rw_cells psegs m2 (S + 88) [C8 (wz W)]),
    forall (Q96 : rw_cells psegs m2 (S + 96) [CB 24 b3]),
    forall (Q120 : rw_cells psegs m2 (S + 120) [C8 (wz lc); C8 (wz dc)]),
    forall (Q136 : rw_cells psegs m2 (S + 136) [CB 24 b4]),
    forall (Q160 : rw_cells psegs m2 (S + 160) [C8 (wz nx)]),
    forall (Q168 : rw_cells psegs m2 (S + 168) [CB ((7008)%nat) b5]),
    forall (D0c : rw_cells psegs m2 pd [CB 56 z0]),
    forall (D56c : rw_cells psegs m2 (pd + 56) [C8 (wz S)]),
    forall (D64c : rw_cells psegs m2 (pd + 64) [C8 (wz zah); C8 (wz zfh); C8 (wz opq); CB 24 z1]),
    forall (SZS : shz0 psegs m2 S 7176),
    forall (SZC : shz0 psegs m2 C 7176),
    forall (SZD : shz0 psegs m2 pd 112),
    forall (WC : rw_cells psegs m2 W [CB (Z.to_nat (2 ^ wbits)) wb]),
    forall (VC : rw_cells psegs m2 W' [CB (Z.to_nat (2 ^ wbits)) wbody]),
    forall (SZW : shz psegs m2 W (2 ^ wbits)),
    forall (SZV : shz psegs m2 W' (2 ^ wbits)),
    forall (RT2 : rt_cellsA m2),
    forall (j0 : list byte),
    forall (K0b : rw_cells psegs m2 C [CB 8 j0]),
    forall (j88 : list byte),
    forall (K88b : rw_cells psegs m2 (C + 88) [CB 8 j88]),
    forall (j160 : list byte),
    forall (K160b : rw_cells psegs m2 (C + 160) [CB 8 j160]),
    forall (j56 : list byte),
    forall (D56b : rw_cells psegs m2 (pd + 56) [CB 8 j56]),
    W' ≠ 0 → ∀ (m' : mem) (a3 a4 a5 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m2 m' → wmono psegs m2 m' → mem_inv psegs m' → stk psegs m' lo (sp - 112) → aicA_frame sp m' (CB 8 jf) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 → rw_cells psegs m' C [C8 (wz pd)] → rw_cells psegs m' (C + 88) [CB 8 j88] → rw_cells psegs m' (C + 120) [C8 (wz (rebaseA S C lc)); C8 (wz (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (wz (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [CB 8 j56] → shz0 psegs m' S 7176 → shz0 psegs m' C 7176 → shz0 psegs m' pd 112 → evtF psegs RNG Q (MS (mkR (wz A_IC_RA_M3) (wz (sp - 112)) gp tp u0' u1' u2' (wz C) (wz S) (wz W') (wz W) (wz whave) a3 a4 a5 v6' v7' y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25 (wz (shadow_of (S + 88))) y27 u3' u4' u5' u6') F (wz A_MEMCPY) fc None m' (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' wbits whave Q m z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf zah zfh opq mode lc dc nx x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 GEO FP BS BC SC ST MI RT SZ0 PDC AWD WSD AWS WSS AWC WSC LCR DCR NXR WR WR' WEQ SST K LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPD RPDS S0 S8 SM SI SLO SPV SPD RS RSS CC0 CC8 CM CI CLO CPV CPD RC RCS LO0 NSTK ESTK SKB1 SKB2 SHPK SHDK SHSK SHCK SBP SBD SBS SBC WPD PVR PDR SR CR SWF ZWF W0 WNZ WBR WHR WP0 W8 WM WI WLO WPV WDJ WSJ WCC AWW WSW RW VP0 V8 VM VI VLO VPV VDJ VSJ VCC AWV WSV RV WVD NB WRR VRR SHWK SHVK SBW SBV m1 u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 SZ1 MI1 ST1 MU1 WM1 RT1 m2 u0' u1' u2' v1' v2' v3' v4' v5' v6' v7' u3' u4' u5' u6' SZ2 MI2 ST2 L7176 MU2 WM2 K0c K8c K88c K96c K120c K136c K160c K168c FR Q0 Q8 Q76 Q80 Q88 Q96 Q120 Q136 Q160 Q168 D0c D56c D64c SZS SZC SZD WC VC SZW SZV RT2 j0 K0b j88 K88b j160 K160b j56 D56b.
  (* ===== a window: memcpy(W', W, whave), then copy->window and dest->state ===== *)
  clear D56b K0b K88b K160b.
  intros _ m3 a3 a4 a5 MU3 WM3 MI3 ST3 FR3 C0' C88b CLD' C160' D56b SZS3 SZC3 SZD3.
  unfold aicA_frame in FR3. clear FR.
  assert (RT3 : rt_cellsA m3)
    by (apply (rt_cellsA_eq_on m2 m3 RT2); intros x Hx; apply MU3; cbn [outside]; repeat split; try exact I; lia).
  trc K8c m3 MU3 WM3 ltac:(unhide CPD). trc K96c m3 MU3 WM3 ltac:(unhide CPD). trc K136c m3 MU3 WM3 ltac:(unhide CPD).
  trcB K168c m3 MU3 WM3 ltac:(unhide CPD). trc D0c m3 MU3 WM3 ltac:(unhide CPD). trc D64c m3 MU3 WM3 ltac:(unhide CPD).
  trc WC m3 MU3 WM3 ltac:(unhide WCC). trc VC m3 MU3 WM3 ltac:(unhide VCC).
  trsz SZW m3 MU3 ltac:(unhide CM). trsz SZV m3 MU3 ltac:(unhide CM).
  assert (SZ3 : stk_shz0 psegs m3 (sp - 112) 4096)
    by (unfold stk_shz0 in SZ2 |- *; eapply shz0_munchI; [exact SZ2| exact MU3| lia| lia| reflexivity| lia|];
        change (4096 / 8) with 512; change (shadow_of (sp - 112 - 4096)) with SST; cbn [disjoint_from];
        unhide CM; repeat split; try exact I; lia).
  pose proof (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM1 WM2) WM3) as WM03.
  pose proof WC as [[WWF _] _]. cbn [cells_wf cell_wf] in WWF. destruct WWF as [LWB _].
  pose proof VC as [[VWF _] _]. cbn [cells_wf cell_wf] in VWF. destruct VWF as [LVB _].
  (* the first whave bytes of both windows, as cells of their own *)
  assert (NWL : (Z.to_nat whave <= Z.to_nat (2 ^ wbits))%nat) by lia.
  pose proof (rw_cells_split_CB psegs m3 W [] _ wb [] [Z.to_nat whave; (Z.to_nat (2 ^ wbits) - Z.to_nat whave)%nat] WC
                ltac:(cbn [sum_nat]; lia)) as WCs.
  cbn [mk_CB_cells app] in WCs.
  lazymatch type of WCs with rw_cells _ _ _ (CB _ ?x1 :: CB _ ?x2 :: _) => set (wbp := x1) in *; set (wbr := x2) in * end.
  pose proof (proj1 (Startup_kit.rw_cells_app psegs m3 W [CB (Z.to_nat whave) wbp]
                       [CB (Z.to_nat (2 ^ wbits) - Z.to_nat whave) wbr]) WCs) as [WCp _].
  pose proof (rw_cells_split_CB psegs m3 W' [] _ wbody [] [Z.to_nat whave; (Z.to_nat (2 ^ wbits) - Z.to_nat whave)%nat] VC
                ltac:(cbn [sum_nat]; lia)) as VCs.
  cbn [mk_CB_cells app] in VCs.
  lazymatch type of VCs with rw_cells _ _ _ (CB _ ?x1 :: CB _ ?x2 :: _) => set (vbp := x1) in *; set (vbr := x2) in * end.
  pose proof (proj1 (Startup_kit.rw_cells_app psegs m3 W' [CB (Z.to_nat whave) vbp]
                       [CB (Z.to_nat (2 ^ wbits) - Z.to_nat whave) vbr]) VCs) as [VCp VCr].
  cbn [cells_size csize] in VCr. rewrite Nat.add_0_r, Z2Nat.id in VCr by lia.
  assert (LWP : length wbp = Z.to_nat whave) by (unfold wbp; rewrite firstn_length; lia).
  pose proof (rdn_of_cellsI m3 W _ WCp) as RD3. cbn [cells_size csize cells_bytes cbytes] in RD3.
  rewrite Nat.add_0_r, app_nil_r in RD3.
  pose proof (A_zallocA.cells_mapped m3 W' _ VCp ltac:(lia)) as MW. cbn [cells_size csize] in MW.
  rewrite Nat.add_0_r, Z2Nat.id in MW by lia.
  replace (wz whave) with (wz (Z.of_nat (Z.to_nat whave))) by (rewrite Z2Nat.id by lia; reflexivity).
  (* r2 (         ,     ): the 11-15 `eapply (mcpyA0 ..); unfold ..; rewrite ..; [ 23 entries ]` (2.3 s u) as the eapply,
     the unfold / rewrite over all its goals, then one sentence per entry (last to first; the open 23rd is the walk's
     continuation) *)
  eapply (mcpyA0 RNG F fc (sp - 112) lo W' W (Z.to_nat whave) _ Q m3
            _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ RD3).
  all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; rewrite ?Z2Nat.id by lia.
  22: (intros WH0; split; [eapply A_uwbodyF.win_shad_rng_sub; [exact WSW| lia| lia| lia| lia]
                          | eapply A_uwbodyF.win_shad_rng_sub; [exact WSV| lia| lia| lia| lia]]).
  21: (eapply rng_sub; [exact RV| lia| lia]).
  20: (eapply rng_sub; [exact RW| lia| lia]).
  19: (eapply rng_sub; [exact RSTK| lia| lia]).
  18: exact RIMG.
  17: lia.
  16: lia.
  15: exact SZ3.
  14: lia.
  13: (unfold HIGHMEM_LO; lia).
  12: lia.
  11: exact LI.
  10: exact ST3.
  9: exact MI3.
  8: exact RT3.
  7: (intros WH0; split; [eapply A_uwbodyF.shz_sub; [exact SZW| lia| lia| lia| lia]|];
      split; [eapply A_uwbodyF.shz_sub; [exact SZV| lia| lia| lia| lia]|];
      split; [eapply A_uwbodyF.asan_win_sub; [exact (A_uwbodyF.asan_win_wmono m m3 W _ AWW WM03)| lia| lia| lia]
             | eapply A_uwbodyF.asan_win_sub; [exact (A_uwbodyF.asan_win_wmono m m3 W' _ AWV WM03)| lia| lia| lia]]).
  6: exact MW.
  5: (unhide WVD; lia).
  4: lia.
  3: lia.
  2: lia.
  1: lia.
  intros m4 u0'' u1'' u2'' v1'' v2'' v3'' v4'' v5'' v6'' v7'' u3'' u4'' u5'' u6'' AO4 SZ4 GR4 MI4 ST4; ret_lit.
  pose proof (mcpy_munchI m3 m4 (sp - 112) W' wbp ltac:(lia) ltac:(rewrite LWP, Z2Nat.id by lia; lia) AO4) as MU4.
  rewrite LWP, Z2Nat.id in MU4 by lia.
  unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU4. cbn [A_zallocA.fr_ivs] in MU4.
  rewrite NSTK in MU4. change (shadow_of (sp - 112 - 4096)) with SST in MU4.
  pose proof (ShadowKitA.wmono_grow psegs m3 m4 GR4) as WM4.
  assert (EB : cells_bytes [CB (Z.to_nat whave) wbp] = wbp) by (cbn; apply app_nil_r).
  rewrite <- EB in AO4.
  assert (VW4 : rw_cells psegs m4 W' [CB (Z.to_nat whave) wbp]).
  { eapply (cells_of_wbytesI (stk_out (sp - 112) 4096) m3 m4 W'); [| | | exact AO4| | exact GR4].
    - pose proof WCp as [[X _] _]. exact X.
    - destruct VCp as [_ X]. exact X.
    - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia.
    - intros i Hi. cbn [cells_size csize] in Hi. rewrite Nat.add_0_r in Hi. unfold stk_out. cbn [MemRel.in_franges].
      rewrite NSTK. change (shadow_of (sp - 112 - 4096)) with SST. unhide VM. lia. }
  trc VCr m4 MU4 WM4 ltac:(unhide VM).
  trc FR3 m4 MU4 WM4 ltac:(idtac). trc C0' m4 MU4 WM4 ltac:(unhide VCC; unhide CM).
  trc C88b m4 MU4 WM4 ltac:(unhide VCC; unhide CM). trc CLD' m4 MU4 WM4 ltac:(unhide VCC; unhide CM).
  trc C160' m4 MU4 WM4 ltac:(unhide VCC; unhide CM). trc K8c m4 MU4 WM4 ltac:(unhide VCC; unhide CM).
  trc K96c m4 MU4 WM4 ltac:(unhide VCC; unhide CM). trc K136c m4 MU4 WM4 ltac:(unhide VCC; unhide CM).
  trcB K168c m4 MU4 WM4 ltac:(unhide VCC; unhide CM). trc D56b m4 MU4 WM4 ltac:(unhide VDJ; unhide PDM; unhide PDA).
  trc D0c m4 MU4 WM4 ltac:(unhide VDJ; unhide PDM; unhide PDA).
  trc D64c m4 MU4 WM4 ltac:(unhide VDJ; unhide PDM; unhide PDA).
  trs SZC3 m4 MU4 ltac:(unhide VM; unhide SHCK). trs SZD3 m4 MU4 ltac:(unhide VM; unhide SHDK).
  (* back from the window's memcpy: copy->window := W', dest->state := C, Z_OK *)
  eapply (aicA_mc3_ok RNG F fc sp lo pv pd C W' Q m4 jf j88 j56);
    [ exact GEO | exact FP | exact BC | exact ST4 | exact MI4 | unfold aicA_frame; exact FR3
    | exact C88b | exact SZC3 | exact D56b | exact SZD3 | lia | ].
  intros m5 MU5 WM5 MI5 ST5 C88'' D56''.
  trc C0' m5 MU5 WM5 ltac:(unhide CPD). trc CLD' m5 MU5 WM5 ltac:(unhide CPD). trc C160' m5 MU5 WM5 ltac:(unhide CPD).
  trc K8c m5 MU5 WM5 ltac:(unhide CPD). trc K96c m5 MU5 WM5 ltac:(unhide CPD). trc K136c m5 MU5 WM5 ltac:(unhide CPD).
  trcB K168c m5 MU5 WM5 ltac:(unhide CPD). trc D0c m5 MU5 WM5 ltac:(unhide CPD). trc D64c m5 MU5 WM5 ltac:(unhide CPD).
  trc VW4 m5 MU5 WM5 ltac:(unhide VCC; unhide VDJ). trc VCr m5 MU5 WM5 ltac:(unhide VCC; unhide VDJ).
  assert (SZ5 : stk_shz0 psegs m5 (sp - 112) 4096)
    by (unfold stk_shz0 in SZ4 |- *; eapply shz0_munchI; [exact SZ4| exact MU5| lia| lia| reflexivity| lia|];
        change (4096 / 8) with 512; change (shadow_of (sp - 112 - 4096)) with SST; cbn [disjoint_from];
        unhide CM; unhide PDM; repeat split; try exact I; lia).
  (* the new window: the source's first whave bytes, then what the block held *)
  assert (VW5 : rw_cells psegs m5 W'
                  [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]).
  { assert (VA : rw_cells psegs m5 W' ([CB (Z.to_nat whave) wbp] ++ [CB (Z.to_nat (2 ^ wbits) - Z.to_nat whave) vbr])).
    { apply Startup_kit.rw_cells_app. split; [exact VW4|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact VCr. }
    pose proof (rw_cells_merge psegs m5 W' []
                  [CB (Z.to_nat whave) wbp; CB (Z.to_nat (2 ^ wbits) - Z.to_nat whave) vbr] [] VA) as M.
    cbn [app cells_size csize cells_bytes cbytes] in M.
    replace (Z.to_nat whave + (Z.to_nat (2 ^ wbits) - Z.to_nat whave + 0))%nat with (Z.to_nat (2 ^ wbits)) in M by lia.
    rewrite app_nil_r in M. unfold wbp, vbr in M.
    rewrite (firstn_all2 (skipn (Z.to_nat whave) wbody)) in M by (rewrite skipn_length; lia).
    exact M. }
  assert (WL : wlenA W' wbits = 2 ^ wbits) by (unfold wlenA; rewrite (proj2 (Z.eqb_neq W' 0) W0); reflexivity).
  rewrite WL in K.
  (* r2 (         ,     ): the 11-15 `apply K; [ .. ]` here (2.9 s u) as one sentence per premise (last to first), the
     footprint's 14 lias one per sentence *)
  apply K.
  8: (intros _; exact VW5).
  7: (apply is_cellsA_split; refine (conj C0' (conj K8c (conj C88'' (conj K96c (conj CLD' (conj K136c (conj C160' K168c)))))))).
  6: (apply zs_cellsA_split; exact (conj D0c (conj D56'' D64c))).
  5: exact SZ5.
  4: exact ST5.
  3: exact MI5.
  2: exact (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM03 WM4) WM5).
  eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans;
      [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]| eapply munch_weaken; [| exact MU3]]|
      eapply munch_weaken; [| exact MU4]]| eapply munch_weaken; [| exact MU5]];
    intros xx Hxx; cbn [outside app] in Hxx |- *; repeat split; try exact I.
  1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia.
  1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia.
  Qed.

  (* r2 (         ,     ): goal 1 (no window) at "memcpy(dest, source, 112)" of aicA_tail_ok, its context as `Show` printed it (                   ), image
     numerals by their AddrA names; the proof is the 11-15 text for this goal, one step per sentence where it can be *)
  Lemma aicA_tail_t1 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' wbits whave : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf : list byte),
    forall (zah zfh opq mode lc dc nx : Z),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (GEO : aicA_geo sp lo pv pd),
    forall (FP : aicA_fp RNG sp pv pd),
    forall (BS : aicA_blk RNG lo pv pd S),
    forall (BC : aicA_blk RNG lo pv pd C),
    forall (SC : id (S + 7176 <= C ∨ C + 7176 <= S)),
    forall (ST : stk psegs m lo (sp - 112)),
    forall (MI : mem_inv psegs m),
    forall (RT : rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (sp - 112) 4096),
    forall (FR : rw_cells psegs m (sp - 112) [CB 8 jf; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (ZSC : rw_cells psegs m pv (zs_cellsA z0 S zah zfh opq z1)),
    forall (SZP : shz0 psegs m pv 112),
    forall (AWP : Callee6a.asan_win m pv 112),
    forall (WSP : CalleeF6a.win_shad_rng RNG pv 112),
    forall (PDC : rw_cells psegs m pd [CB 112 pdj]),
    forall (SZD : shz0 psegs m pd 112),
    forall (AWD : Callee6a.asan_win m pd 112),
    forall (WSD : CalleeF6a.win_shad_rng RNG pd 112),
    forall (SSC : rw_cells psegs m S (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)),
    forall (SZS : shz0 psegs m S 7176),
    forall (AWS : Callee6a.asan_win m S 7176),
    forall (WSS : CalleeF6a.win_shad_rng RNG S 7176),
    forall (CBD : rw_cells psegs m C [CB ((7176)%nat) body]),
    forall (SZC : shz0 psegs m C 7176),
    forall (AWC : Callee6a.asan_win m C 7176),
    forall (WSC : CalleeF6a.win_shad_rng RNG C 7176),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WR : 0 <= W < 2 ^ 64),
    forall (WR' : 0 <= W' < 2 ^ 64),
    forall (WEQ : W' = 0 ↔ W = 0),
    let SST : Z := shadow_of (sp - 112 - 4096) in
    forall (K : ∀ m' : mem, munch [(sp - 112 - 4096, sp); (SST, SST + 512); (pd, pd + 112); (C, C + 7176); (W', W' + wlenA W' wbits)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → stk_shz0 psegs m' (sp - 112) 4096 → rw_cells psegs m' pd (zs_cellsA z0 C zah zfh opq z1) → rw_cells psegs m' C (is_cellsA pd mode b1 wbits b2 whave b2' W' b3 (rebaseA S C lc) (rebase_dcA S C lc dc) b4 (C + (nx - S)) b5) → (W' ≠ 0 → rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]) → aicA_ret Q F fc sp m' 0 x1 gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (PI : AddrA.img_hi <= pv),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : id (0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47)),
    forall (PDA : id (pd + 112 <= lo ∨ sp <= pd)),
    forall (PDI : AddrA.img_hi <= pd),
    forall (PDV : id (pd + 112 <= pv ∨ pv + 112 <= pd)),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPV : rng RNG pv 112),
    forall (RPVS : rng RNG (shadow_of pv) 14),
    forall (RPD : rng RNG pd 112),
    forall (RPDS : rng RNG (shadow_of pd) 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47)),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPV : id (pv + 112 <= S ∨ S + 7176 <= pv)),
    forall (SPD : id (pd + 112 <= S ∨ S + 7176 <= pd)),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : id (0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47)),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPV : id (pv + 112 <= C ∨ C + 7176 <= pv)),
    forall (CPD : id (pd + 112 <= C ∨ C + 7176 <= pd)),
    forall (RC : rng RNG C 7176),
    forall (RCS : rng RNG (shadow_of C) 897),
    forall (LO0 : 0 <= lo),
    forall (NSTK : Z.of_nat (nshz (sp - 112 - 4096) 4096) = 512),
    forall (ESTK : shadow_of (sp - 112) = SST + 512),
    forall (SKB1 : 2147450880 <= SST),
    forall (SKB2 : SST + 512 <= 17594333495296),
    forall (SHPK : id (shadow_of pv + 14 <= SST ∨ SST + 512 <= shadow_of pv)),
    forall (SHDK : id (shadow_of pd + 14 <= SST ∨ SST + 512 <= shadow_of pd)),
    forall (SHSK : id (shadow_of S + 897 <= SST ∨ SST + 512 <= shadow_of S)),
    forall (SHCK : id (shadow_of C + 897 <= SST ∨ SST + 512 <= shadow_of C)),
    forall (SBP : 2147450880 <= shadow_of pv ∧ shadow_of pv + 14 <= 17594333495296),
    forall (SBD : 2147450880 <= shadow_of pd ∧ shadow_of pd + 14 <= 17594333495296),
    forall (SBS : 2147450880 <= shadow_of S ∧ shadow_of S + 897 <= 17594333495296),
    forall (SBC : 2147450880 <= shadow_of C ∧ shadow_of C + 897 <= 17594333495296),
    forall (RD1 : rdn psegs m (wa pv) 112 = Some (cells_bytes (zs_cellsA z0 S zah zfh opq z1))),
    forall (WPD : wr_at psegs m pd 112),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (SWF : cells_wf (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)),
    forall (ZWF : cells_wf (zs_cellsA z0 S zah zfh opq z1)),
    forall (W0 : W' = 0),
    forall (WZ : W = 0),
    evtF psegs RNG Q (MS (mkR (wz A_IC_RA_M1) (wz (sp - 112)) gp tp y5 y6 y7 (wz C) (wz S) (wz pd) (wz pv) (wz 112) y13 y14 y15 y16 y17 y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25 (wz (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (wz A_MEMCPY) fc None m (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' wbits whave Q m z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf zah zfh opq mode lc dc nx x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 GEO FP BS BC SC ST MI RT SZ0 FR ZSC SZP AWP WSP PDC SZD AWD WSD SSC SZS AWS WSS CBD SZC AWC WSC LCR DCR NXR WR WR' WEQ SST K LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPV RPVS RPD RPDS S0 S8 SM SI SLO SPV SPD RS RSS CC0 CC8 CM CI CLO CPV CPD RC RCS LO0 NSTK ESTK SKB1 SKB2 SHPK SHDK SHSK SHCK SBP SBD SBS SBC RD1 WPD PVR PDR SR CR SWF ZWF W0 WZ.
  (* memcpy(dest, source, 112) *)
  eapply (mcpyA RNG F fc (sp - 112) lo pd pv 112%nat _ Q m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RD1); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; [ lia | lia | lia | lia | unhide PDV; lia | exact (A_zallocA.cells_mapped m pd _ PDC ltac:(lia)) | lia | apply shz0_shz; [lia| lia| exact SZP] | apply shz0_shz; [lia| lia| exact SZD] | exact AWP | exact AWD | exact RT | exact MI | exact ST | exact LI | lia | unfold HIGHMEM_LO; lia | lia | exact SZ0 | unhide PDA; lia | unhide PVA; lia | exact RIMG | eapply rng_sub; [exact RSTK| lia| lia] | exact RPV | exact RPD | exact WSP | exact WSD | ].
  intros m1 u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 AO1 SZ1 GR1 MI1 ST1. ret_lit.
  (* what memcpy wrote: dest; what it left: everything else the tail reads *)
  pose proof (mcpy_munchI m m1 (sp - 112) pd _ ltac:(lia) ltac:(rewrite (cells_bytes_length _ ZWF); cbn; lia) AO1) as MU1. rewrite (cells_bytes_length _ ZWF) in MU1. change (cells_size (zs_cellsA z0 S zah zfh opq z1)) with 112%nat in MU1. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1. cbn [A_zallocA.fr_ivs] in MU1. rewrite NSTK in MU1. simpl Z.of_nat in MU1; change (shadow_of (sp - 112 - 4096)) with SST in MU1; pose proof (ShadowKitA.wmono_grow psegs m m1 GR1) as WM1.
  assert (PDC1 : rw_cells psegs m1 pd (zs_cellsA z0 S zah zfh opq z1)) by (eapply (cells_of_wbytesI (stk_out (sp - 112) 4096) m m1 pd); [exact ZWF| exact WPD| cbn; lia| exact AO1| | exact GR1]; intros i Hi; unfold stk_out; cbn [MemRel.in_franges]; rewrite NSTK; change (shadow_of (sp - 112 - 4096)) with SST; cbn in Hi; unhide PDA; unhide PDM; lia).
  trc FR m1 MU1 WM1 ltac:(unhide PDA). trcB SSC m1 MU1 WM1 ltac:(unhide SPD; unhide SM); trcB CBD m1 MU1 WM1 ltac:(unhide CPD; unhide CM); trs SZS m1 MU1 ltac:(unhide PDM; unhide SHSK); trs SZC m1 MU1 ltac:(unhide PDM; unhide SHCK); trs SZD m1 MU1 ltac:(unhide PDM; unhide SHDK).
  (* r2 (         ): [another goal's sentence of the 11-15 text, not this lemma's] *)
  assert (RT1 : rt_cellsA m1) by (apply (rt_cellsA_eq_on m m1 RT); intros x Hx; apply MU1; cbn [outside]; repeat split; try exact I; lia).
  clear AO1 GR1 ZSC SZP AWP WSP RPV RPVS RD1.
  (* back in inflateCopy: lui ; addw a2 = 7176 ; mv a0,s0 ; mv a1,s1 ; jal __asan_memcpy *)
  apply aicA_mc1_ok.
  (* memcpy(copy, state, 7176) *)
  pose proof (rdn_of_cellsI m1 S _ SSC) as RD2. change (cells_size (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)) with (Z.to_nat 7176) in RD2. assert (WC1 : wr_at psegs m1 C 7176) by (destruct CBD as [_ X]; exact X).
  eapply (mcpyA RNG F fc (sp - 112) lo C S (Z.to_nat 7176) _ Q m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RD2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; rewrite ?Z2Nat.id by lia; [ lia | lia | lia | lia | unhide SC; lia | exact (A_zallocA.cells_mapped m1 C _ CBD ltac:(lia)) | lia | apply shz0_shz; [lia| lia| exact SZS] | apply shz0_shz; [lia| lia| exact SZC] | exact (A_uwbodyF.asan_win_wmono m m1 S 7176 AWS WM1) | exact (A_uwbodyF.asan_win_wmono m m1 C 7176 AWC WM1) | exact RT1 | exact MI1 | exact ST1 | exact LI | lia | unfold HIGHMEM_LO; lia | lia | exact SZ1 | lia | lia | exact RIMG | eapply rng_sub; [exact RSTK| lia| lia] | exact RS | exact RC | exact WSS | exact WSC | ].
  intros m2 u0' u1' u2' v1' v2' v3' v4' v5' v6' v7' u3' u4' u5' u6' AO2 SZ2 GR2 MI2 ST2. ret_lit.
  assert (L7176 : cells_size (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5) = Z.to_nat 7176) by reflexivity.
  pose proof (mcpy_munchI m1 m2 (sp - 112) C _ ltac:(lia) ltac:(rewrite (cells_bytes_length _ SWF), L7176, Z2Nat.id by lia; lia) AO2) as MU2. rewrite (cells_bytes_length _ SWF) in MU2. change (cells_size (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)) with (Z.to_nat 7176) in MU2. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU2. cbn [A_zallocA.fr_ivs] in MU2. rewrite NSTK in MU2. rewrite Z2Nat.id in MU2 by lia. change (shadow_of (sp - 112 - 4096)) with SST in MU2. pose proof (ShadowKitA.wmono_grow psegs m1 m2 GR2) as WM2.
  assert (CS2 : rw_cells psegs m2 C (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)) by (eapply (cells_of_wbytesI (stk_out (sp - 112) 4096) m1 m2 C); [exact SWF| rewrite L7176, Z2Nat.id by lia; exact WC1| rewrite L7176, Z2Nat.id by lia; lia| exact AO2| | exact GR2]; intros i Hi; unfold stk_out; cbn [MemRel.in_franges]; rewrite NSTK; change (shadow_of (sp - 112 - 4096)) with SST; rewrite L7176 in Hi; unhide CM; lia).
  trc FR m2 MU2 WM2 ltac:(idtac). trcB SSC m2 MU2 WM2 ltac:(unhide SC; unhide SM); trc PDC1 m2 MU2 WM2 ltac:(unhide CPD; unhide PDA; unhide PDM); trs SZS m2 MU2 ltac:(unhide CM; unhide SHSK); trs SZC m2 MU2 ltac:(unhide CM; unhide SHCK); trs SZD m2 MU2 ltac:(unhide CM; unhide SHDK).
  (* r2 (         ): [another goal's sentence of the 11-15 text, not this lemma's] *)
  assert (RT2 : rt_cellsA m2) by (apply (rt_cellsA_eq_on m1 m2 RT1); intros x Hx; apply MU2; cbn [outside]; repeat split; try exact I; lia).
  clear AO2 GR2 RD2 WC1 CBD.
  (* the cells the fix-ups read and write *)
  apply is_cellsA_split in SSC. destruct SSC as (Q0 & Q8 & Q88 & Q96 & Q120 & Q136 & Q160 & Q168).
  apply is_cellsA_split in CS2. destruct CS2 as (K0c & K8c & K88c & K96c & K120c & K136c & K160c & K168c).
  apply zs_cellsA_split in PDC1. destruct PDC1 as (D0c & D56c & D64c).
  destruct (c8_cbI _ _ _ K0c) as (j0 & K0b). destruct (c8_cbI _ _ _ K88c) as (j88 & K88b). destruct (c8_cbI _ _ _ K160c) as (j160 & K160b). destruct (c8_cbI _ _ _ D56c) as (j56 & D56b).
  (* the source's whave cell (S + 76) on its own *)
  change [C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'] with ([C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2] ++ [C4 (wz whave)] ++ [CB 8 b2']) in Q8. apply Startup_kit.rw_cells_app in Q8. destruct Q8 as [Q8 Q76]. apply Startup_kit.rw_cells_app in Q76. destruct Q76 as [Q76 Q80]. cbn [cells_size csize Nat.add] in Q76, Q80. replace (S + 8 + Z.of_nat 68) with (S + 76) in Q76, Q80 by lia. replace (S + 76 + Z.of_nat 4) with (S + 80) in Q80 by lia.
  (* back from memcpy(copy, state, 7176): the fix-ups *)
  eapply (aicA_mc2_ok RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m2 jf j0 j88 j160 j56); [ exact GEO | exact FP | exact BS | exact BC | unhide SC; exact SC | exact ST2 | exact MI2 | unfold aicA_frame; exact FR | exact Q120 | exact Q160 | exact SZS | exact K0b | exact K88b | exact K120c | exact K160b | exact SZC | exact D56b | exact SZD | exact LCR | exact DCR | exact NXR | exact WR' | intros HW; first [exfalso; exact (HW W0) | refine (conj Q76 (conj Q88 _)); lia] | | ].
  (* the two impossible continuations *)
  2: (intros HW; exfalso; exact (HW W0)).
  (* r2 (         ): [another goal's sentence of the 11-15 text, not this lemma's] *)
  (* ===== no window: back at the caller with Z_OK ===== *)
  intros _ m3 MU3 WM3 MI3 ST3 C0' C88' CLD' C160' D56'. subst W'. trc K8c m3 MU3 WM3 ltac:(unhide CPD). trc K96c m3 MU3 WM3 ltac:(unhide CPD). trc K136c m3 MU3 WM3 ltac:(unhide CPD). trcB K168c m3 MU3 WM3 ltac:(unhide CPD); trc D0c m3 MU3 WM3 ltac:(unhide CPD); trc D64c m3 MU3 WM3 ltac:(unhide CPD); (* r2 (         ,     ): the 11-15 `apply K; [ .. ]` here (2.0 s u) as one sentence per premise (last to first) *)
  apply K.
  8: (intros HW; exfalso; exact (HW eq_refl)).
  7: (apply is_cellsA_split; refine (conj C0' (conj K8c (conj C88' (conj K96c (conj CLD' (conj K136c (conj C160' K168c)))))))).
  6: (apply zs_cellsA_split; exact (conj D0c (conj D56' D64c))).
  5: (unfold stk_shz0 in SZ2 |- *; eapply shz0_munchI; [exact SZ2| exact MU3| lia| lia| reflexivity| lia|];
      change (4096 / 8) with 512; change (shadow_of (sp - 112 - 4096)) with SST; cbn [disjoint_from app];
      unhide CM; unhide PDM; repeat split; try exact I; lia).
  4: exact ST3.
  3: exact MI3.
  2: exact (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM1 WM2) WM3).
  eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]|
      eapply munch_weaken; [| exact MU3]];
    intros xx Hxx; unfold wlenA in Hxx; cbn [outside app Z.eqb] in Hxx |- *; repeat split; try exact I; lia.
  Qed.

  (* r2 (         ,     ): goal 2 (a window) at "memcpy(dest, source, 112)" of aicA_tail_ok, its context as `Show` printed it (                   ), image
     numerals by their AddrA names; the proof is the 11-15 text for this goal, one step per sentence where it can be *)
  Lemma aicA_tail_t2 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' wbits whave : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf : list byte),
    forall (zah zfh opq mode lc dc nx : Z),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (GEO : aicA_geo sp lo pv pd),
    forall (FP : aicA_fp RNG sp pv pd),
    forall (BS : aicA_blk RNG lo pv pd S),
    forall (BC : aicA_blk RNG lo pv pd C),
    forall (SC : id (S + 7176 <= C ∨ C + 7176 <= S)),
    forall (ST : stk psegs m lo (sp - 112)),
    forall (MI : mem_inv psegs m),
    forall (RT : rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (sp - 112) 4096),
    forall (FR : rw_cells psegs m (sp - 112) [CB 8 jf; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (ZSC : rw_cells psegs m pv (zs_cellsA z0 S zah zfh opq z1)),
    forall (SZP : shz0 psegs m pv 112),
    forall (AWP : Callee6a.asan_win m pv 112),
    forall (WSP : CalleeF6a.win_shad_rng RNG pv 112),
    forall (PDC : rw_cells psegs m pd [CB 112 pdj]),
    forall (SZD : shz0 psegs m pd 112),
    forall (AWD : Callee6a.asan_win m pd 112),
    forall (WSD : CalleeF6a.win_shad_rng RNG pd 112),
    forall (SSC : rw_cells psegs m S (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)),
    forall (SZS : shz0 psegs m S 7176),
    forall (AWS : Callee6a.asan_win m S 7176),
    forall (WSS : CalleeF6a.win_shad_rng RNG S 7176),
    forall (CBD : rw_cells psegs m C [CB ((7176)%nat) body]),
    forall (SZC : shz0 psegs m C 7176),
    forall (AWC : Callee6a.asan_win m C 7176),
    forall (WSC : CalleeF6a.win_shad_rng RNG C 7176),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WR : 0 <= W < 2 ^ 64),
    forall (WR' : 0 <= W' < 2 ^ 64),
    forall (WEQ : W' = 0 ↔ W = 0),
    let SST : Z := shadow_of (sp - 112 - 4096) in
    forall (K : ∀ m' : mem, munch [(sp - 112 - 4096, sp); (SST, SST + 512); (pd, pd + 112); (C, C + 7176); (W', W' + wlenA W' wbits)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → stk_shz0 psegs m' (sp - 112) 4096 → rw_cells psegs m' pd (zs_cellsA z0 C zah zfh opq z1) → rw_cells psegs m' C (is_cellsA pd mode b1 wbits b2 whave b2' W' b3 (rebaseA S C lc) (rebase_dcA S C lc dc) b4 (C + (nx - S)) b5) → (W' ≠ 0 → rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]) → aicA_ret Q F fc sp m' 0 x1 gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (PI : AddrA.img_hi <= pv),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : id (0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47)),
    forall (PDA : id (pd + 112 <= lo ∨ sp <= pd)),
    forall (PDI : AddrA.img_hi <= pd),
    forall (PDV : id (pd + 112 <= pv ∨ pv + 112 <= pd)),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPV : rng RNG pv 112),
    forall (RPVS : rng RNG (shadow_of pv) 14),
    forall (RPD : rng RNG pd 112),
    forall (RPDS : rng RNG (shadow_of pd) 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47)),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPV : id (pv + 112 <= S ∨ S + 7176 <= pv)),
    forall (SPD : id (pd + 112 <= S ∨ S + 7176 <= pd)),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : id (0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47)),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPV : id (pv + 112 <= C ∨ C + 7176 <= pv)),
    forall (CPD : id (pd + 112 <= C ∨ C + 7176 <= pd)),
    forall (RC : rng RNG C 7176),
    forall (RCS : rng RNG (shadow_of C) 897),
    forall (LO0 : 0 <= lo),
    forall (NSTK : Z.of_nat (nshz (sp - 112 - 4096) 4096) = 512),
    forall (ESTK : shadow_of (sp - 112) = SST + 512),
    forall (SKB1 : 2147450880 <= SST),
    forall (SKB2 : SST + 512 <= 17594333495296),
    forall (SHPK : id (shadow_of pv + 14 <= SST ∨ SST + 512 <= shadow_of pv)),
    forall (SHDK : id (shadow_of pd + 14 <= SST ∨ SST + 512 <= shadow_of pd)),
    forall (SHSK : id (shadow_of S + 897 <= SST ∨ SST + 512 <= shadow_of S)),
    forall (SHCK : id (shadow_of C + 897 <= SST ∨ SST + 512 <= shadow_of C)),
    forall (SBP : 2147450880 <= shadow_of pv ∧ shadow_of pv + 14 <= 17594333495296),
    forall (SBD : 2147450880 <= shadow_of pd ∧ shadow_of pd + 14 <= 17594333495296),
    forall (SBS : 2147450880 <= shadow_of S ∧ shadow_of S + 897 <= 17594333495296),
    forall (SBC : 2147450880 <= shadow_of C ∧ shadow_of C + 897 <= 17594333495296),
    forall (RD1 : rdn psegs m (wa pv) 112 = Some (cells_bytes (zs_cellsA z0 S zah zfh opq z1))),
    forall (WPD : wr_at psegs m pd 112),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (SWF : cells_wf (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)),
    forall (ZWF : cells_wf (zs_cellsA z0 S zah zfh opq z1)),
    forall (W0 : W' ≠ 0),
    forall (WNZ : W ≠ 0),
    forall (WBR : 0 <= wbits <= 23),
    forall (WHR : 0 <= whave <= 2 ^ wbits),
    forall (WC : rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) wb]),
    forall (WP0 : 0 < W),
    forall (W8 : W mod 8 = 0),
    forall (WM : id (0 <= W ∧ W + 2 ^ wbits <= 2147450880 ∨ 17594333495296 <= W ∧ W + 2 ^ wbits <= 2 ^ 47)),
    forall (WI : AddrA.img_hi <= W),
    forall (WLO : W + 2 ^ wbits <= lo),
    forall (WPV : id (W + 2 ^ wbits <= pv ∨ pv + 112 <= W)),
    forall (WDJ : id (W + 2 ^ wbits <= pd ∨ pd + 112 <= W)),
    forall (WSJ : id (W + 2 ^ wbits <= S ∨ S + 7176 <= W)),
    forall (WCC : id (W + 2 ^ wbits <= C ∨ C + 7176 <= W)),
    forall (SZW : shz psegs m W (2 ^ wbits)),
    forall (AWW : Callee6a.asan_win m W (2 ^ wbits)),
    forall (WSW : CalleeF6a.win_shad_rng RNG W (2 ^ wbits)),
    forall (RW : rng RNG W (2 ^ wbits)),
    forall (VC : rw_cells psegs m W' [CB (Z.to_nat (2 ^ wbits)) wbody]),
    forall (VP0 : 0 < W'),
    forall (V8 : W' mod 8 = 0),
    forall (VM : id (0 <= W' ∧ W' + 2 ^ wbits <= 2147450880 ∨ 17594333495296 <= W' ∧ W' + 2 ^ wbits <= 2 ^ 47)),
    forall (VI : AddrA.img_hi <= W'),
    forall (VLO : W' + 2 ^ wbits <= lo),
    forall (VPV : id (W' + 2 ^ wbits <= pv ∨ pv + 112 <= W')),
    forall (VDJ : id (W' + 2 ^ wbits <= pd ∨ pd + 112 <= W')),
    forall (VSJ : id (W' + 2 ^ wbits <= S ∨ S + 7176 <= W')),
    forall (VCC : id (W' + 2 ^ wbits <= C ∨ C + 7176 <= W')),
    forall (SZV : shz psegs m W' (2 ^ wbits)),
    forall (AWV : Callee6a.asan_win m W' (2 ^ wbits)),
    forall (WSV : CalleeF6a.win_shad_rng RNG W' (2 ^ wbits)),
    forall (RV : rng RNG W' (2 ^ wbits)),
    forall (WVD : id (W' + 2 ^ wbits <= W ∨ W + 2 ^ wbits <= W')),
    forall (NB : 1 <= 2 ^ wbits <= 8388608),
    forall (WRR : 0 < W ∧ W + 2 ^ wbits <= 2 ^ 47),
    forall (VRR : 0 < W' ∧ W' + 2 ^ wbits <= 2 ^ 47),
    forall (SHWK : id (shadow_of W + Z.of_nat (nshz W (2 ^ wbits)) <= shadow_of (sp - 112 - 4096) ∨ shadow_of (sp - 112 - 4096) + 512 <= shadow_of W)),
    forall (SHVK : id (shadow_of W' + Z.of_nat (nshz W' (2 ^ wbits)) <= shadow_of (sp - 112 - 4096) ∨ shadow_of (sp - 112 - 4096) + 512 <= shadow_of W')),
    forall (SBW : 2147450880 <= shadow_of W ∧ shadow_of W + Z.of_nat (nshz W (2 ^ wbits)) <= 17594333495296),
    forall (SBV : 2147450880 <= shadow_of W' ∧ shadow_of W' + Z.of_nat (nshz W' (2 ^ wbits)) <= 17594333495296),
    evtF psegs RNG Q (MS (mkR (wz A_IC_RA_M1) (wz (sp - 112)) gp tp y5 y6 y7 (wz C) (wz S) (wz pd) (wz pv) (wz 112) y13 y14 y15 y16 y17 y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25 (wz (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (wz A_MEMCPY) fc None m (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' wbits whave Q m z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf zah zfh opq mode lc dc nx x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 GEO FP BS BC SC ST MI RT SZ0 FR ZSC SZP AWP WSP PDC SZD AWD WSD SSC SZS AWS WSS CBD SZC AWC WSC LCR DCR NXR WR WR' WEQ SST K LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPV RPVS RPD RPDS S0 S8 SM SI SLO SPV SPD RS RSS CC0 CC8 CM CI CLO CPV CPD RC RCS LO0 NSTK ESTK SKB1 SKB2 SHPK SHDK SHSK SHCK SBP SBD SBS SBC RD1 WPD PVR PDR SR CR SWF ZWF W0 WNZ WBR WHR WC WP0 W8 WM WI WLO WPV WDJ WSJ WCC SZW AWW WSW RW VC VP0 V8 VM VI VLO VPV VDJ VSJ VCC SZV AWV WSV RV WVD NB WRR VRR SHWK SHVK SBW SBV.
  (* memcpy(dest, source, 112) *)
  eapply (mcpyA RNG F fc (sp - 112) lo pd pv 112%nat _ Q m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RD1); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; [ lia | lia | lia | lia | unhide PDV; lia | exact (A_zallocA.cells_mapped m pd _ PDC ltac:(lia)) | lia | apply shz0_shz; [lia| lia| exact SZP] | apply shz0_shz; [lia| lia| exact SZD] | exact AWP | exact AWD | exact RT | exact MI | exact ST | exact LI | lia | unfold HIGHMEM_LO; lia | lia | exact SZ0 | unhide PDA; lia | unhide PVA; lia | exact RIMG | eapply rng_sub; [exact RSTK| lia| lia] | exact RPV | exact RPD | exact WSP | exact WSD | ].
  intros m1 u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 AO1 SZ1 GR1 MI1 ST1. ret_lit.
  (* what memcpy wrote: dest; what it left: everything else the tail reads *)
  pose proof (mcpy_munchI m m1 (sp - 112) pd _ ltac:(lia) ltac:(rewrite (cells_bytes_length _ ZWF); cbn; lia) AO1) as MU1. rewrite (cells_bytes_length _ ZWF) in MU1. change (cells_size (zs_cellsA z0 S zah zfh opq z1)) with 112%nat in MU1. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1. cbn [A_zallocA.fr_ivs] in MU1. rewrite NSTK in MU1. simpl Z.of_nat in MU1; change (shadow_of (sp - 112 - 4096)) with SST in MU1; pose proof (ShadowKitA.wmono_grow psegs m m1 GR1) as WM1.
  assert (PDC1 : rw_cells psegs m1 pd (zs_cellsA z0 S zah zfh opq z1)) by (eapply (cells_of_wbytesI (stk_out (sp - 112) 4096) m m1 pd); [exact ZWF| exact WPD| cbn; lia| exact AO1| | exact GR1]; intros i Hi; unfold stk_out; cbn [MemRel.in_franges]; rewrite NSTK; change (shadow_of (sp - 112 - 4096)) with SST; cbn in Hi; unhide PDA; unhide PDM; lia).
  trc FR m1 MU1 WM1 ltac:(unhide PDA). trcB SSC m1 MU1 WM1 ltac:(unhide SPD; unhide SM); trcB CBD m1 MU1 WM1 ltac:(unhide CPD; unhide CM); trs SZS m1 MU1 ltac:(unhide PDM; unhide SHSK); trs SZC m1 MU1 ltac:(unhide PDM; unhide SHCK); trs SZD m1 MU1 ltac:(unhide PDM; unhide SHDK).
  trc WC m1 MU1 WM1 ltac:(unhide WDJ; unhide WM). trc VC m1 MU1 WM1 ltac:(unhide VDJ; unhide VM). trsz SZW m1 MU1 ltac:(unhide PDM; unhide SHWK). trsz SZV m1 MU1 ltac:(unhide PDM; unhide SHVK).
  assert (RT1 : rt_cellsA m1) by (apply (rt_cellsA_eq_on m m1 RT); intros x Hx; apply MU1; cbn [outside]; repeat split; try exact I; lia).
  clear AO1 GR1 ZSC SZP AWP WSP RPV RPVS RD1.
  (* back in inflateCopy: lui ; addw a2 = 7176 ; mv a0,s0 ; mv a1,s1 ; jal __asan_memcpy *)
  apply aicA_mc1_ok.
  (* memcpy(copy, state, 7176) *)
  pose proof (rdn_of_cellsI m1 S _ SSC) as RD2. change (cells_size (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)) with (Z.to_nat 7176) in RD2. assert (WC1 : wr_at psegs m1 C 7176) by (destruct CBD as [_ X]; exact X).
  eapply (mcpyA RNG F fc (sp - 112) lo C S (Z.to_nat 7176) _ Q m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RD2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; rewrite ?Z2Nat.id by lia; [ lia | lia | lia | lia | unhide SC; lia | exact (A_zallocA.cells_mapped m1 C _ CBD ltac:(lia)) | lia | apply shz0_shz; [lia| lia| exact SZS] | apply shz0_shz; [lia| lia| exact SZC] | exact (A_uwbodyF.asan_win_wmono m m1 S 7176 AWS WM1) | exact (A_uwbodyF.asan_win_wmono m m1 C 7176 AWC WM1) | exact RT1 | exact MI1 | exact ST1 | exact LI | lia | unfold HIGHMEM_LO; lia | lia | exact SZ1 | lia | lia | exact RIMG | eapply rng_sub; [exact RSTK| lia| lia] | exact RS | exact RC | exact WSS | exact WSC | ].
  intros m2 u0' u1' u2' v1' v2' v3' v4' v5' v6' v7' u3' u4' u5' u6' AO2 SZ2 GR2 MI2 ST2. ret_lit.
  assert (L7176 : cells_size (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5) = Z.to_nat 7176) by reflexivity.
  pose proof (mcpy_munchI m1 m2 (sp - 112) C _ ltac:(lia) ltac:(rewrite (cells_bytes_length _ SWF), L7176, Z2Nat.id by lia; lia) AO2) as MU2. rewrite (cells_bytes_length _ SWF) in MU2. change (cells_size (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)) with (Z.to_nat 7176) in MU2. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU2. cbn [A_zallocA.fr_ivs] in MU2. rewrite NSTK in MU2. rewrite Z2Nat.id in MU2 by lia. change (shadow_of (sp - 112 - 4096)) with SST in MU2. pose proof (ShadowKitA.wmono_grow psegs m1 m2 GR2) as WM2.
  assert (CS2 : rw_cells psegs m2 C (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)) by (eapply (cells_of_wbytesI (stk_out (sp - 112) 4096) m1 m2 C); [exact SWF| rewrite L7176, Z2Nat.id by lia; exact WC1| rewrite L7176, Z2Nat.id by lia; lia| exact AO2| | exact GR2]; intros i Hi; unfold stk_out; cbn [MemRel.in_franges]; rewrite NSTK; change (shadow_of (sp - 112 - 4096)) with SST; rewrite L7176 in Hi; unhide CM; lia).
  trc FR m2 MU2 WM2 ltac:(idtac). trcB SSC m2 MU2 WM2 ltac:(unhide SC; unhide SM); trc PDC1 m2 MU2 WM2 ltac:(unhide CPD; unhide PDA; unhide PDM); trs SZS m2 MU2 ltac:(unhide CM; unhide SHSK); trs SZC m2 MU2 ltac:(unhide CM; unhide SHCK); trs SZD m2 MU2 ltac:(unhide CM; unhide SHDK).
  trc WC m2 MU2 WM2 ltac:(unhide WCC; unhide WM). trc VC m2 MU2 WM2 ltac:(unhide VCC; unhide VM). trsz SZW m2 MU2 ltac:(unhide CM; unhide SHWK). trsz SZV m2 MU2 ltac:(unhide CM; unhide SHVK).
  assert (RT2 : rt_cellsA m2) by (apply (rt_cellsA_eq_on m1 m2 RT1); intros x Hx; apply MU2; cbn [outside]; repeat split; try exact I; lia).
  clear AO2 GR2 RD2 WC1 CBD.
  (* the cells the fix-ups read and write *)
  apply is_cellsA_split in SSC. destruct SSC as (Q0 & Q8 & Q88 & Q96 & Q120 & Q136 & Q160 & Q168).
  apply is_cellsA_split in CS2. destruct CS2 as (K0c & K8c & K88c & K96c & K120c & K136c & K160c & K168c).
  apply zs_cellsA_split in PDC1. destruct PDC1 as (D0c & D56c & D64c).
  destruct (c8_cbI _ _ _ K0c) as (j0 & K0b). destruct (c8_cbI _ _ _ K88c) as (j88 & K88b). destruct (c8_cbI _ _ _ K160c) as (j160 & K160b). destruct (c8_cbI _ _ _ D56c) as (j56 & D56b).
  (* the source's whave cell (S + 76) on its own *)
  change [C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'] with ([C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2] ++ [C4 (wz whave)] ++ [CB 8 b2']) in Q8. apply Startup_kit.rw_cells_app in Q8. destruct Q8 as [Q8 Q76]. apply Startup_kit.rw_cells_app in Q76. destruct Q76 as [Q76 Q80]. cbn [cells_size csize Nat.add] in Q76, Q80. replace (S + 8 + Z.of_nat 68) with (S + 76) in Q76, Q80 by lia. replace (S + 76 + Z.of_nat 4) with (S + 80) in Q80 by lia.
  (* back from memcpy(copy, state, 7176): the fix-ups *)
  eapply (aicA_mc2_ok RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m2 jf j0 j88 j160 j56); [ exact GEO | exact FP | exact BS | exact BC | unhide SC; exact SC | exact ST2 | exact MI2 | unfold aicA_frame; exact FR | exact Q120 | exact Q160 | exact SZS | exact K0b | exact K88b | exact K120c | exact K160b | exact SZC | exact D56b | exact SZD | exact LCR | exact DCR | exact NXR | exact WR' | intros HW; first [exfalso; exact (HW W0) | refine (conj Q76 (conj Q88 _)); lia] | | ].
  (* the two impossible continuations *)
  1: (intros HW; exfalso; exact (W0 HW)).
  exact (aicA_tail_win RNG F fc sp lo pv pd S C W W' wbits whave Q m z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf zah zfh opq mode lc dc nx x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 GEO FP BS BC SC ST MI RT SZ0 PDC AWD WSD AWS WSS AWC WSC LCR DCR NXR WR WR' WEQ K LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPD RPDS S0 S8 SM SI SLO SPV SPD RS RSS CC0 CC8 CM CI CLO CPV CPD RC RCS LO0 NSTK ESTK SKB1 SKB2 SHPK SHDK SHSK SHCK SBP SBD SBS SBC WPD PVR PDR SR CR SWF ZWF W0 WNZ WBR WHR WP0 W8 WM WI WLO WPV WDJ WSJ WCC AWW WSW RW VP0 V8 VM VI VLO VPV VDJ VSJ VCC AWV WSV RV WVD NB WRR VRR SHWK SHVK SBW SBV m1 u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 SZ1 MI1 ST1 MU1 WM1 RT1 m2 u0' u1' u2' v1' v2' v3' v4' v5' v6' v7' u3' u4' u5' u6' SZ2 MI2 ST2 L7176 MU2 WM2 K0c K8c K88c K96c K120c K136c K160c K168c FR Q0 Q8 Q76 Q80 Q88 Q96 Q120 Q136 Q160 Q168 D0c D56c D64c SZS SZC SZD WC VC SZW SZV RT2 j0 K0b j88 K88b j160 K160b j56 D56b).
  Qed.

Theorem aicA_tail_ok : aicA_tail.
Proof.
  unfold aicA_tail.
  intros RNG F fc sp lo pv pd S C W W' wbits whave Q m z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf zah zfh opq mode lc dc nx
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31
    GEO FP BS BC SC ST MI RT SZ0 FR ZSC SZP AWP WSP PDC SZD AWD WSD SSC SZS AWS WSS CBD SZC AWC WSC
    LCR DCR NXR WR WR' WEQ WINF WINF' K.
  pose proof GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  pose proof FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  pose proof BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  pose proof BC as (CC0 & CC8 & CM & CI & CLO & CPV & CPD & RC & RCS).
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, PDM, SM, CM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  (* the memcpy window's shadow, an atom with its 512 bytes; every data range's shadow apart from it *)
  destruct (shStkF 112 sp ltac:(lia) ltac:(reflexivity) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  pose proof (sh_apart_stkF 112 pv 112 sp ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 112 pd 112 sp ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PDA LO; lia)) as SHDK.
  pose proof (sh_apart_stkF 112 S 7176 sp ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SLO LO; lia)) as SHSK.
  pose proof (sh_apart_stkF 112 C 7176 sp ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - CLO LO; lia)) as SHCK.
  rewrite (A_dkitF.nshz_al pv 112) in SHPK by (first [assumption| reflexivity| lia]).
  rewrite (A_dkitF.nshz_al pd 112) in SHDK by (first [assumption| reflexivity| lia]).
  rewrite (A_dkitF.nshz_al S 7176) in SHSK by (first [assumption| reflexivity| lia]).
  rewrite (A_dkitF.nshz_al C 7176) in SHCK by (first [assumption| reflexivity| lia]).
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK, SHDK.
  change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK, SHCK.
  assert (SBP : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVM PV0; Z.div_mod_to_equations; lia).
  assert (SBD : 2147450880 <= shadow_of pd /\ shadow_of pd + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PDM PD0; Z.div_mod_to_equations; lia).
  assert (SBS : 2147450880 <= shadow_of S /\ shadow_of S + 897 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - SM S0; Z.div_mod_to_equations; lia).
  assert (SBC : 2147450880 <= shadow_of C /\ shadow_of C + 897 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - CM CC0; Z.div_mod_to_equations; lia).
  set (SST := shadow_of (sp - 112 - 4096)) in *.
  (* the source z_stream's bytes, read *)
  pose proof (rdn_of_cellsI m pv _ ZSC) as RD1. change (cells_size (zs_cellsA z0 S zah zfh opq z1)) with 112%nat in RD1.
  assert (WPD : wr_at psegs m pd 112) by (destruct PDC as [_ X]; exact X).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (CR : 0 < C /\ C + 7176 <= 2 ^ 47) by (clear - CC0 CM; lia).
  unfold aicA_frame in FR.
  pose proof SSC as [[SWF _] _]. pose proof ZSC as [[ZWF _] _].
  (* the disjunctions only where a step needs them: lia splits every one it sees *)
  hide PVM. hide PDM. hide SM. hide CM. hide PVA. hide PDA. hide PDV. hide SPV. hide SPD. hide CPV. hide CPD. hide SC.
  hide SHPK. hide SHDK. hide SHSK. hide SHCK.
  destruct (Z.eq_dec W' 0) as [W0|W0].
  1: (assert (WZ : W = 0) by (apply WEQ; exact W0); clear WINF WINF').
  2: (assert (WNZ : W <> 0) by (intros E; apply W0, WEQ, E);
      destruct (WINF WNZ) as (WBR & WHR & WC & WI); destruct (WINF' W0) as (VC & VI & WVD); clear WINF WINF';
      destruct WI as (WP0 & W8 & WM & WI & WLO & WPV & WDJ & WSJ & WCC & SZW & AWW & WSW & RW);
      destruct VI as (VP0 & V8 & VM & VI & VLO & VPV & VDJ & VSJ & VCC & SZV & AWV & WSV & RV);
      assert (NB : 1 <= 2 ^ wbits <= 8388608)
        by (split; [change 1 with (2 ^ 0)| change 8388608 with (2 ^ 23)]; apply Z.pow_le_mono_r; lia);
      unfold amem_rng, HIGHMEM_LO, SHB in WM, VM;
      assert (WRR : 0 < W /\ W + 2 ^ wbits <= 2 ^ 47) by (clear - WP0 WM; lia);
      assert (VRR : 0 < W' /\ W' + 2 ^ wbits <= 2 ^ 47) by (clear - VP0 VM; lia);
      pose proof (sh_apart_stkF 112 W (2 ^ wbits) sp ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                    ltac:(clear - WLO LO; lia)) as SHWK;
      pose proof (sh_apart_stkF 112 W' (2 ^ wbits) sp ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                    ltac:(clear - VLO LO; lia)) as SHVK;
      assert (SBW : 2147450880 <= shadow_of W /\ shadow_of W + Z.of_nat (nshz W (2 ^ wbits)) <= 17594333495296)
        by (unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            rewrite Z2Nat.id by (clear - WP0 NB; Z.div_mod_to_equations; lia); clear - WM WP0 NB; Z.div_mod_to_equations; lia);
      assert (SBV : 2147450880 <= shadow_of W' /\ shadow_of W' + Z.of_nat (nshz W' (2 ^ wbits)) <= 17594333495296)
        by (unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            rewrite Z2Nat.id by (clear - VP0 NB; Z.div_mod_to_equations; lia); clear - VM VP0 NB; Z.div_mod_to_equations; lia);
      hide WM; hide VM; hide WPV; hide WDJ; hide WSJ; hide WCC; hide VPV; hide VDJ; hide VSJ; hide VCC; hide WVD;
      hide SHWK; hide SHVK).
  (* r2 (         ,     ): each window case is its Section lemma aicA_tail_t<i> above (the 11-15 proof was one
     Qed of 3.1 s u) *)
  2: exact (aicA_tail_t2 RNG F fc sp lo pv pd S C W W' wbits whave Q m z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf zah zfh opq mode lc dc nx x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 GEO FP BS BC SC ST MI RT SZ0 FR ZSC SZP AWP WSP PDC SZD AWD WSD SSC SZS AWS WSS CBD SZC AWC WSC LCR DCR NXR WR WR' WEQ K LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPV RPVS RPD RPDS S0 S8 SM SI SLO SPV SPD RS RSS CC0 CC8 CM CI CLO CPV CPD RC RCS LO0 NSTK ESTK SKB1 SKB2 SHPK SHDK SHSK SHCK SBP SBD SBS SBC RD1 WPD PVR PDR SR CR SWF ZWF W0 WNZ WBR WHR WC WP0 W8 WM WI WLO WPV WDJ WSJ WCC SZW AWW WSW RW VC VP0 V8 VM VI VLO VPV VDJ VSJ VCC SZV AWV WSV RV WVD NB WRR VRR SHWK SHVK SBW SBV).
  1: exact (aicA_tail_t1 RNG F fc sp lo pv pd S C W W' wbits whave Q m z0 z1 pdj b1 b2 b2' b3 b4 b5 wb body wbody jf zah zfh opq mode lc dc nx x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp tp y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 GEO FP BS BC SC ST MI RT SZ0 FR ZSC SZP AWP WSP PDC SZD AWD WSD SSC SZS AWS WSS CBD SZC AWC WSC LCR DCR NXR WR WR' WEQ K LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PDV LI RIMG RSTK RPV RPVS RPD RPDS S0 S8 SM SI SLO SPV SPD RS RSS CC0 CC8 CM CI CLO CPV CPD RC RCS LO0 NSTK ESTK SKB1 SKB2 SHPK SHDK SHSK SHCK SBP SBD SBS SBC RD1 WPD PVR PDR SR CR SWF ZWF W0 WZ).
Qed.
End TailB.

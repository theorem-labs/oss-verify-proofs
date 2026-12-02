(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_icwStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_icwStmt. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's board entry of       ):
                            the mover's twin          with ONE change of statement (spec
                                       ): in [icopy_bytesA] the copy's distcode cell is
   `A_icStmt.rebase_dcA S NS lc dc` (the original moves distcode under lencode's test; the patched text had
   `A_icStmt.rebaseA S NS dc`). So LAYER 1 states what the original machine does, byte for byte, and NOTHING about
   when that equals the model's copy: LAYER 2 (A_icViewA) needs the both-or-neither fact of the two pointers for
   it (the model's to carry;       's statement). pc-inflate's header: *)
(* pc-inflate (ASan inflate API ring:        's ICOPY): inflateCopy on the set-16 dsl ASan image, LAYER 1 (the twin of
   DU/Zi/ZiCopyWalkU.copy_walkU): the whole call in BYTES, representation-free. One
   [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateApi2.inflateCopy_m hk st) d], post A_copyCS.copy_postA at a
   bytes view [icopy_bytesA] of the copy:
   - PRE:        's copy_call_stmtA premises (heap, D-state, stack, footprint, the destination's 112 bytes), with the
     source as the cells inflateCopy reads (the z_stream; the state's 7176 bytes, a grant of LBL; the window's
     1 << wbits bytes, a grant of LBL, when there is one);
   - POST, Z_OK: the copy's state grant NS holds the source's bytes with strm := pd, window := the new grant W', lencode
     := A_icStmt.rebaseA S NS of the source's, distcode := A_icStmt.rebase_dcA S NS lc dc (Orig/: NO PATCH 02: moved
     iff LENCODE lies in the source's codes[], the original's one test) and next moved by NS - S; W' holds the
     source window's bytes; pd holds the source z_stream's bytes with state := NS; the model's copy is the source with
     its two block ids replaced. Otherwise nothing is granted net.
   Layer 2 (srep_infA,        's ICOPY) follows from it.
   ZLIB 1.4 (            ,           , after s1's DU/Zi/ZiCopyWalkU): is_cellsA has the 1.4 layout and the whave cell;
   the new window holds the source window's first whave bytes (the window memcpy copies whave bytes, not 1 << wbits). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 Api14.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_icStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the stack inflateCopy uses below its entry sp: its frame (112) and a hook call below it. The zfree hook's free
    (AFREE_STACK,            8192) is the deepest; the zalloc hook's 4128 and __asan_memcpy's 4096-byte window fit
    below it *)
Definition ICOPY_STK_A : Z := 112 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.

(** the z_stream's 112 bytes as inflateCopy reads them: state (56), zalloc (64), zfree (72), opaque (80) *)
Definition zs_cellsA (z0 : list byte) (state za zf opq : Z) (z1 : list byte) : list cell :=
  [CB 56 z0; C8 (wz state); C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1].

(** the inflate_state's 7176 bytes as inflateCopy reads and writes them: strm (0), mode (8), wbits (68),
    whave (76), window (88), lencode (120), distcode (128), next (160); codes[] (1384 ..) lies in the last run
    (zlib 1.4: the cells of s1's DU/Zi/ZiCopyWalkU.is_cells) *)
Definition is_cellsA (strm mode : Z) (b1 : list byte) (wbits : Z) (b2 : list byte) (whave : Z) (b2' : list byte)
    (win : Z) (b3 : list byte)
    (lc dc : Z) (b4 : list byte) (nx : Z) (b5 : list byte) : list cell :=
  [C8 (wz strm); C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'; C8 (wz win); CB 24 b3;
   C8 (wz lc); C8 (wz dc); CB 24 b4; C8 (wz nx); CB 7008 b5].

(** the copy, in bytes (A_copyCS.copy_postA's srepS): its state grant NS (the block map's entry for its self id) holds
    the source state's bytes with strm := pd, window := W', the code pointers rebased; its window grant W' (when the
    model's copy has one) the source window's bytes; pd the source z_stream's bytes with state := NS *)
Definition icopy_bytesA (S W mode wbits whave lc dc nx opq : Z) (z0 z1 b1 b2 b2' b3 b4 b5 wb : list byte)
    (m : word -> option byte) (Lm : N -> option ablk3) (HA : Z -> option Z) (pd : Z) (z : zstrm) (dd : inflate_state)
    : Prop :=
  exists (blkS : ablk3) (NS W' : Z),
    Lm (is_self_blk dd) = Some blkS /\ NS = ab3_addr blkS + A_hookStmt.HOOK_HDR_A
    /\ NS + 7176 <= ab3_addr blkS + ab3_size blkS /\ (pd + 112 <= NS \/ NS + 7176 <= pd)
    /\ match is_window_blk dd with
       | Some bw => exists blkW, Lm bw = Some blkW /\ W' = ab3_addr blkW + A_hookStmt.HOOK_HDR_A
                    /\ W' + 2 ^ wbits <= ab3_addr blkW + ab3_size blkW
                    /\ (pd + 112 <= W' \/ W' + 2 ^ wbits <= pd) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)
       | None => W' = 0
       end
    /\ (W' = 0 <-> W = 0)
    /\ rw_cells psegs m NS
         (is_cellsA pd mode b1 wbits b2 whave b2' W' b3 (A_icStmt.rebaseA S NS lc) (A_icStmt.rebase_dcA S NS lc dc) b4
            (NS + (nx - S)) b5)
    /\ rw_cells psegs m pd (zs_cellsA z0 NS A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)
    (* zlib 1.4: the new window holds the source's first whave bytes; the rest is the grant's *)
    /\ (W' <> 0 -> exists wb', rw_cells psegs m W' [CB (Z.to_nat (2 ^ wbits)) wb']
                               /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).

(** what the model's copy keeps of the                    but its two block ids and, at zlib 1.4 with a window, the
    window's content (Api14.inflateCopy14_m: the source's first whave bytes over the new grant's own bytes g) *)
Definition icopy_keepA (st dd : inflate_state) : Prop :=
  exists bS ow, (ow = None <-> is_window_blk st = None)
    /\ ((ow = None /\ dd = iset_window_blk (iset_self_blk st bS) ow)
        \/ (exists wb g, ow = Some wb
              /\ dd = iset_window (iset_window_blk (iset_self_blk st bS) ow)
                        (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st)))).

(** the two cell lists, cut at every field (the flat form of s1's DU/Zi/ZiCopyWalkULem.zs_cells_split / is_cells_split):
    what the byte view (A_icViewA) opens and closes *)
Lemma zs_cellsA_flat : forall (m : word -> option byte) X z0 st za zf opq z1,
  rw_cells psegs m X (zs_cellsA z0 st za zf opq z1) <->
  rw_cells psegs m X [CB 56 z0] /\ rw_cells psegs m (X + 56) [C8 (wz st)]
  /\ rw_cells psegs m (X + 64) [C8 (wz za)] /\ rw_cells psegs m (X + 72) [C8 (wz zf)]
  /\ rw_cells psegs m (X + 80) [C8 (wz opq)] /\ rw_cells psegs m (X + 88) [CB 24 z1].
Proof.
  intros m X z0 st za zf opq z1. unfold zs_cellsA.
  change [CB 56 z0; C8 (wz st); C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1]
    with ([CB 56 z0] ++ [C8 (wz st)] ++ [C8 (wz za)] ++ [C8 (wz zf)] ++ [C8 (wz opq)] ++ [CB 24 z1]).
  (*                   speed split (proof only):        's `rewrite !Startup_kit.rw_cells_app` as one rewrite per
     sentence, then `rewrite ?..` for any left; the same proof state after *)
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite ?Startup_kit.rw_cells_app. rewrite <- !Z.add_assoc.
  repeat match goal with
         | |- context [X + ?k] => progress (let k' := eval vm_compute in k in change k with k')
         end.
  tauto.
Qed.

Lemma is_cellsA_flat : forall (m : word -> option byte) X strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
  rw_cells psegs m X (is_cellsA strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) <->
  rw_cells psegs m X [C8 (wz strm)] /\ rw_cells psegs m (X + 8) [C4 (wz mode)]
  /\ rw_cells psegs m (X + 12) [CB 56 b1] /\ rw_cells psegs m (X + 68) [C4 (wz wbits)]
  /\ rw_cells psegs m (X + 72) [CB 4 b2] /\ rw_cells psegs m (X + 76) [C4 (wz whave)]
  /\ rw_cells psegs m (X + 80) [CB 8 b2'] /\ rw_cells psegs m (X + 88) [C8 (wz win)]
  /\ rw_cells psegs m (X + 96) [CB 24 b3] /\ rw_cells psegs m (X + 120) [C8 (wz lc)]
  /\ rw_cells psegs m (X + 128) [C8 (wz dc)] /\ rw_cells psegs m (X + 136) [CB 24 b4]
  /\ rw_cells psegs m (X + 160) [C8 (wz nx)] /\ rw_cells psegs m (X + 168) [CB 7008 b5].
Proof.
  intros m X strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5. unfold is_cellsA.
  change [C8 (wz strm); C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'; C8 (wz win); CB 24 b3;
          C8 (wz lc); C8 (wz dc); CB 24 b4; C8 (wz nx); CB 7008 b5]
    with ([C8 (wz strm)] ++ [C4 (wz mode)] ++ [CB 56 b1] ++ [C4 (wz wbits)] ++ [CB 4 b2] ++ [C4 (wz whave)] ++ [CB 8 b2']
          ++ [C8 (wz win)] ++ [CB 24 b3] ++ [C8 (wz lc)] ++ [C8 (wz dc)] ++ [CB 24 b4] ++ [C8 (wz nx)] ++ [CB 7008 b5]).
  (*                   speed split (proof only):        's `rewrite !Startup_kit.rw_cells_app` as one rewrite per
     sentence (13 appends), then `rewrite ?..` for any left; the same proof state after *)
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite ?Startup_kit.rw_cells_app. rewrite <- !Z.add_assoc.
  repeat match goal with
         | |- context [X + ?k] => progress (let k' := eval vm_compute in k in change k with k')
         end.
  tauto.
Qed.

Section CopyWalkA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition copy_walkA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : word -> option byte)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv pd S W : Z) (z : zstrm) (st : inflate_state)
           (z0 z1 pdj b1 b2 b2' b3 b4 b5 wb : list byte) (opq mode wbits whave lc dc nx : Z),
      (* the heap,          's statics, the D-state the hooks read and bump (copy_call_stmtA's, two ticks) *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 2 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + ICOPY_STK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) ICOPY_STK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's traces: the hook's malloc, malloc's own, free's at inflateCopy's zfree call *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; A_icStmt.A_IC_RA_ZF]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      (* the source z_stream: its state S, dsl.c's hooks; inside a client block of LB *)
      rw_cells psegs m pv (zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1) ->
      0 < pv -> pv mod 8 = 0 -> shz0 psegs m pv 112 -> amem_rng pv 112 -> AddrA.img_hi <= pv ->
      (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> 0 <= opq < 2 ^ 64 ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      (* the source state: the payload of a 7176-byte grant of LBL *)
      rw_cells psegs m S (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5) -> shz0 psegs m S 7176 ->
      (exists p A n, In (p, A, n) LBL /\ S = A + A_hookStmt.HOOK_HDR_A /\ S + 7176 <= A + n) ->
      16180 <= mode <= 16211 -> 0 <= lc < 2 ^ 64 -> 0 <= dc < 2 ^ 64 -> S + 1384 <= nx <= S + 1384 + 5776 ->
      (* the source window, when the state has one: the payload of a 1 << wbits grant of LBL *)
      0 <= W < 2 ^ 64 ->
      (W <> 0 -> 0 <= wbits <= 23 /\ rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) wb] /\ shz psegs m W (2 ^ wbits)
                 /\ (W + 2 ^ wbits <= S \/ S + 7176 <= W)
                 /\ 0 <= whave <= 2 ^ wbits
                 /\ exists p A n, In (p, A, n) LBL /\ W = A + A_hookStmt.HOOK_HDR_A /\ W + 2 ^ wbits <= A + n) ->
      (* the destination: any 112 bytes of a client block of LB, apart from the stack, the source stream and state *)
      rw_cells psegs m pd [CB 112 pdj] -> pd mod 8 = 0 -> 0 < pd -> shz0 psegs m pd 112 ->
      amem_rng pd 112 -> AddrA.img_hi <= pd -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
      (exists b, In b LB /\ ab3_addr b <= pd /\ pd + 112 <= ab3_addr b + ab3_size b) ->
      (pd + 112 <= pv \/ pv + 112 <= pd) ->
      (* the footprint: the stack to the run's top, the image, the two z_streams, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
      rng RNG pd 112 -> rng RNG (shadow_of pd) (Z.of_nat (nshz pd 112)) ->
      rng RNG pv 112 -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)) ->
      (* the model state the bytes stand for (the fields inflateCopy reads) *)
      Inflate.inflateStateCheck st = false -> is_wbits st = wbits -> is_whave st = whave ->
      (W = 0 <-> is_window_blk st = None) ->
      (* zlib 1.4 (                 , board       ): the row is Api14.inflateCopy14_m (1.3.1: InflateApi2.inflateCopy_m) *)
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Api14.inflateCopy14_m hk st) d) s
        (A_copyCS.copy_postA AI (icopy_bytesA S W mode wbits whave lc dc nx opq z0 z1 b1 b2 b2' b3 b4 b5 wb) LibRepA.inf_blksA
           icopy_keepA 2 ICOPY_STK_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pd z st m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pd) (wz pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_icStmt.A_IC) fc None m (seg_rom psegs)).
End CopyWalkA.

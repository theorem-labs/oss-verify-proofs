(*               (row A_S02_R),             the r2 twin of the 11-15 ASan                    (       , replay-free), over
             's e6 edition (              +              + image bounds as layout names), 11-15 lemma names kept.
   FORCED by the r2 ASan code (             asan target_run 0x544 .. 0x834, by symbol plus offset):
   - the frame is ArmStmtA.aflo_cells (r2): the rep word is at 480 (cells 0..59 below it, 61..70 above; 11-15: 456);
     &V.pc is the word 272, &V.arena 496, the sizes + 16 are 392 / 304 / 408, the live caps 296 / 288 / 440 / 440
     against 512 (the A_ZCAP_ names), the sc_ bases 488 / 472 / 464 / 448 (p_target_run__514 / 51c / 524 / 52c + 4 / 28 / 52 / 76);
   - registers (ASpInv.lregsA = A_tr_J.lregs0 over FB): V is s10, the shadow base s6, s5 = 1 throughout; the config
     LENGTH comes in s4 ([CL], stored to V+48) and the config pointer from the frame (at_cfg, V+40), so fresh_vmcA takes
     CL; the FNV basis is the frame word 536; s3 = 8208 at the repeat head (hregsA), and each block reloads s3 with the
     next request before its memset returns (16400 after block 1, 32784 after blocks 2 and 3);
   - the first budget test is `bgeu` TAKEN to the allocation (+0x5cc); the others are `bltu` not taken, as in 11-15;
   - 19 V stores in the initialisation (11-15: 18); the malloc returns are SpineStmtA.A_TR_MALLOC_RAS (+0x5e4, +0x67c,
     +0x710, +0x7a8); tramp_alloc_count / tramp_alloc_raw_malloc are the 11-15                 /                      
   - the ihdr shadow literal of the 11-15 text is computed from AddrA.d_ihdr (no image or shadow address in the text).
   Original header follows. *)
(* s5,           , WITH ArmStmtA r4 (the conjunct `ac_sp F - 32 <= al_top`;             's ruling (A) on my note
   -2336): THE REAL FRAME's FOOTPRINT HERE IS 672 BYTES (`rng RNG S1 672`) WHERE THE EDITION BEFORE HAD 704: the frame's
   last 32 bytes can lie above al_top, and fpA's first clause gives no more. 5 place(s); nothing else differs
   from the edition before (                                ). By                                *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER TEXT r0: THE REPEAT
   INITIALISATION AND dsl_begin in the original's target_run (+ 0x53c .. + 0x818, [a1115] .. [a1115]), footprint form,
   cut at the four malloc calls (                     = j __interceptor_trampoline_malloc), on the pattern of
             's DUA/Sp/A_tr_R for the patched image (the lead tree's text; its five lemmas, restated):
     pre   + 0x53c  rep stored (456(s1)), __asan_memset(&V.pc, 0, 632), V's fields,                ,
                    __asan_memset(&ihdr, 0, 48), the first budget test, malloc(8208)        -> AMALLOC_SYM, ra [a1115]
     blk k          back from malloc: __asan_memset(A, 0, t), the header's two words through the shadow, V.arena /
                    V.live, sc_* := A + 16, the next budget test, malloc(t')               -> AMALLOC_SYM, ra = the next
     the fourth block ends at the first loop test (pc = 0 < prog_len ? LOOP : TD).
   WHAT DIFFERS FROM THE PATCHED WALK:
   - sp = s1 (the frame BASE): memset's stack window is [S1 - 4096, S1); the frame's 704 bytes lie above it;
   - the frame words are the CONTRACT's cells (ArmStmtA.aflo_cells, 71 words from s1): the walk takes the 57 words
     below the rep word (456), the rep word, and the 13 above it; no slot record. The words read: 272 (8208), 280
     (&V.pc), 288 / 312 / 320 / 336 / 344 / 352 / 360 (the run's inputs), 296 / 304 / 424 / 488 (the budget's
     constants), 376 (&ihdr), 400 (32784), 432 / 440 / 448 / 464 (the sc_* bases), 472 (&V.arena);
   - registers: s11 = V (patched s10), s4 = the config pointer (stored to V.cfg; patched read a slot), the config
     length comes from the frame word 336 (patched s8), s5 = 0x4010 is the second block's size, s3 holds the first /
     third / fourth size, s2 the block;
   - the budget tests are `bltu a0,a1` to the refusal (never taken: live + t <= 4 MiB);
   - the last test is `bltu a1,a0` to the loop head, falling through to `j` the teardown.
   A raw walk: it does not depend on the fragments' statements. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_J ASpCallee A_allocinjF A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit ASpKitB A_hclearA ASpPres A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module AS := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.

(*     (             ): after `eapply K` every premise is closed. `eassumption`, and also the non-linear match
   `H : ?G |- ?G` below, cost 10-50 s per block (measured 2 / 10 / 43 / 43 / 43 s at the five block ends); [sassum_ce]
   compares each hypothesis with the goal by constr_eq (syntactic) and closes the same premises in 0.005 s. [sassum]
   stays as a second pass on what is left (in blocks 1-3 it closes the VAT premise, 0.006 s), and the remaining
   premises go to the `all: first [...]` sentence as before *)
Local Ltac sassum := match goal with H : ?G |- ?G => exact H end.
Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.

Definition A_TR_REP0 : Z := AddrA.f_target_run + 0x544.
(** the four return addresses of the malloc calls (SpineStmtA.A_TR_MALLOC_RAS) *)
Definition A_TR_RM1 : Z := (addr! (AddrA.f_target_run + 0x5e4)).   Definition A_TR_RM2 : Z := (addr! (AddrA.f_target_run + 0x67c)).
Definition A_TR_RM3 : Z := (addr! (AddrA.f_target_run + 0x710)).   Definition A_TR_RM4 : Z := (addr! (AddrA.f_target_run + 0x7a8)).
Definition A_TR_RLOOP : Z := AddrA.f_target_run + 0x830.
Definition A_TR_RTD : Z := AddrA.f_target_run + 0x6094.

(** V as the repeat initialisation leaves it, before dsl_begin's allocations: the frame's run constants, r2: the config
    pointer from the frame word 328 (at_cfg) and the config length from s4 ([CL]), alloc_base from tramp_alloc_count *)
Definition fresh_vmcA (T : AS.atrsA) (CL ab : Z) : vmc :=
  VMC (AS.at_pay T) (AS.at_pay_len T) 0 0 0 (AS.at_cfg T) CL (AS.at_repeats T) (AS.at_terse T) (AS.at_step_max T)
      0 0 0 0 0 0 3 0 0 0 ab 0 0 A_FNV_BASIS (AS.at_seed T) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

(** any 648-byte chunk re-read as [16 bytes; 632 bytes] for the memset *)
Lemma v_region_splitA : forall m A cs, rw_cells psegs m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegs m A [CB 16 j0; CB 632 j1].
Proof.
  intros m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply rw_cells_recast; [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

(** what the initialisation writes: the rep word, V, ihdr, memset's stack window and its shadow *)
Definition rpre_ws (V S1 : Z) : list (Z * Z) :=
  [(S1 + 480, S1 + 488); (V, V + 648); (AddrA.d_ihdr, AddrA.d_ihdr + 48); (S1 - 4096, S1);
   (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096))].

(** what one block's walk writes: the block, V's arena / live, its sc_* static, memset's stack window and its shadow *)
Definition rblk_ws (A t V SC S1 : Z) : list (Z * Z) :=
  [(A, A + t); (V + 176, V + 192); (SC, SC + 8); (S1 - 4096, S1);
   (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096))].

Section TrR.
  Context {rc : runConstT}.
  Hypothesis MSETR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR.

  Lemma A_tr_Rpre : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB rep CL ab : Z)
      (T : AS.atrsA) (X : AS.ascrA)
      (r0 bits : word) (j0 j1 ih : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    (* the frame: the contract's low words around the rep word *)
    HIGHMEM_LO + 4096 <= S1 -> S1 + 704 <= 2^47 -> rng RNG S1 672 -> V = FB + 480 ->
    rw_cells psegs m S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m (S1 + 480) [C8 r0] ->
    rw_cells psegs m (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
    0 <= rep < 2^64 -> 0 <= AS.at_pay T < 2^64 -> 0 <= AS.at_pay_len T < 2^64 -> 0 <= CL < 2^64 ->
    0 <= AS.at_cfg T < 2^64 ->
    0 <= AS.at_repeats T < 2^31 -> 0 <= AS.at_terse T < 2^31 -> 0 <= AS.at_step_max T < 2^64 -> 0 <= AS.at_seed T < 2^64 ->
    0 <= ab < 2^31 ->
    (* V: 648 bytes of anything, zero shadow, its 64-aligned hull's shadow writable *)
    AddrA.img_hi <= V -> V + 648 <= S1 - 4096 -> V mod 8 = 0 -> amem_rng V 656 -> rng RNG V 648 ->
    rw_cells psegs m V [CB 16 j0; CB 632 j1] -> shz0 psegs m V 648 ->
    shw psegs m (AS.vhullA_lo V) (AS.vhullA_hi V - AS.vhullA_lo V) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG (V + 16) 632 ->
    (* ihdr, the     counter *)
    rw_cells psegs m AddrA.d_ihdr [CB 48 ih] -> shz0 psegs m AddrA.d_ihdr 48 ->
    shw psegs m AddrA.d_ihdr 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrA.d_ihdr 48 ->
    rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
    (* memset's environment *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    stk_shz0 psegs m S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       VAT psegs m' V (fresh_vmcA T CL ab) ->
       rw_cells psegs m' S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m' (S1 + 480) [C8 (Z_to_bv 64 rep)] ->
       rw_cells psegs m' (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
       rw_cells psegs m' AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
       rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
       munch (rpre_ws V S1) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk_shz0 psegs m' S1 4096 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM1) y5 y6 y7 (Z_to_bv 64 8208) y11 y12 y13 y14 y15 y16
                     y17 x18 (Z_to_bv 64 8208) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 rep) x11 x12 x13 x14 x15 x16
                                 x17 x18 (Z_to_bv 64 8208) (Z_to_bv 64 CL) x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_REP0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS RR P1 P2 P3 PCF P4 P5 P6 P7 AB VI VSP V8 AV RV VC SZV VHW WSV
      IHC SZI IHW WSI AEF RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + AS.A_V_OFF + 16 = V + 16) by (unfold AS.A_V_OFF; lia).
    assert (E176 : FB + AS.A_V_OFF + 176 = V + 176) by (unfold AS.A_V_OFF; lia).
    unfold AS.aflo_cells in SLP, SLS. cbn [firstn skipn map] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rpre_ws V S1) m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold rpre_ws, A_TR_REP0, A_TR_RM1, PAEF_BLOCK,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM in *.
    (* memset(V + 16, 632)'s premises, at m, then across the rep store *)
    apply (proj1 (Startup_kit.rw_cells_app psegs m V [CB 16 j0] [CB 632 j1])) in VC. destruct VC as [V0 V1].
    cbn [cells_size csize Nat.add] in V1. replace (V + Z.of_nat 16) with (V + 16) in V1 by lia.
    assert (SZ16 : shz psegs m (V + 16) 632).
    { apply shz0_shz; [lia| lia|]. eapply shz0_sub; [| | | | | exact SZV]; lia. }
    assert (AW16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m (V + 16) 632).
    { split; [clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in *; destruct AV as [AV|AV]; [left| right]; lia|].
      split; [lia|]. exists (AS.vhullA_lo V), (AS.vhullA_hi V).
      unfold AS.vhullA_lo, AS.vhullA_hi, VSIZE in *.
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs. exact VHW. }
    clear SZV VHW.
    pose proof (munch_refl [(S1 + 480, S1 + 488)] m) as MUs.
    (* r2 +0x544: sd a0,480(s1) ; li a2,632 ; ld a0,272(s1) ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (HAs : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem [(S1 + 480, S1 + 488)])
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem;
            apply Forall_cons; [cbn; unfold amem_rng, HIGHMEM_LO; right; lia| apply Forall_nil]);
      assert (SZ16k : shz psegs mk (V + 16) 632)
        by (eapply ASpKitB.shz_munch_band; [exact SZ16| exact MUs| exact HAs| lia| lia| lia]);
      assert (SZSk : stk_shz0 psegs mk S1 4096)
        by (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [exact SZS| exact MUs| exact HAs| lia| lia| lia]);
      assert (RTk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mk)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUs| exact WM|];
            intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.A_rt_pages in Hx;
            cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mk (S1 - 4096) 4096)
        by (intros x Hx; rewrite MUs; [apply MAPS; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AW16k : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win mk (V + 16) 632)
        by (destruct AW16 as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM]);
      assert (SZIk : shz0 psegs mk AddrA.d_ihdr 48)
        by (eapply ASpKit.shz0_munch_band; [exact SZI| exact MUs| exact HAs| lia| lia| lia])
    end.
    clear MUs HAs SZ16 SZS MAPS AW16.
    assert (SHL : AddrA.img_hi <= shadow_of (S1 - 4096))
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos (S1 - 4096) (2 ^ 3)); lia).
    (* memset's shadow window, and V, as lia sees them *)
    assert (SHW : 2201439137792 <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= 17594333495296).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= 2147450880 \/ 17594333495296 <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in AV; destruct AV as [AV|AV]; [left| right]; lia).
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 (V + 16) 0 632 j1).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZ16k| exact AW16k]
         | |- 0 < _ -> _ => intros _; exact WSV
         | |- rw_cells _ _ _ _ => exact V1
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTk
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RV| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    (* V: [16 bytes; 632 zeros] = the zero record over the old prog / prog_len *)
    assert (VZ : VAT psegs m1 V (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64))).
    { apply vzero_recastA. apply (proj2 (Startup_kit.rw_cells_app psegs m1 V [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
      split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (V + Z.of_nat 16) with (V + 16) by lia. exact PC. }
    clear V0 PC. unfold vzero_tail in VZ. vat_open VZ.
    pose proof (munch_refl [(V, V + 648)] m1) as MUv.
    (* r2 +0x558: ld 344 ; sd 0 ; ld 352 ; sd 8 ; ld 328 ; sd 40 ; sd s4,48 ; ld 280 ; sw 56 ; ld 320 ; sw 60 ; ld 312 ;
       sd 64 ; li 3 ; sw 116 ; ld 536 ; sd 160 ; ld 360 ; sd 168 (19: the config pointer from the frame, its length
       from s4, the FNV basis from the frame word 536) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    (* jal tramp_alloc_count *)
    zstep.
    eapply evtF_cut; [eapply (A_aef_count_spec RNG); [exact AEF| lia| exact RIMG]|].
    cbv beta. intros ms' ->.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* sw a0,140(s10) ; li a2,48 ; ld a0,376(s1) ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep. zstep.
    (* memset(&ihdr, 48)'s premises at the memory after V's stores *)
    assert (HAv : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem [(V, V + 648)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem.
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. unfold amem_rng, SHB, HIGHMEM_LO.
      destruct VR2 as [VR2|VR2]; [left| right]; lia. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZIk2 : shz psegs mk AddrA.d_ihdr 48)
        by (apply shz0_shz; [lia| lia|]; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpPres.shz0_munchA;
            [exact SZI| exact MU|];
            let s := eval vm_compute in (shadow_of AddrA.d_ihdr) in change (shadow_of AddrA.d_ihdr) with s;
            let k := eval vm_compute in (Z.of_nat (nshz AddrA.d_ihdr 48)) in change (Z.of_nat (nshz AddrA.d_ihdr 48)) with k;
            cbn [disjoint_from]; repeat split; lia);
      assert (SZSk2 : stk_shz0 psegs mk S1 4096)
        by (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [exact PC0| exact MUv| exact HAv| lia| lia| lia]);
      assert (RTk2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mk)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
            intros xx Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.A_rt_pages in Hx;
            cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mk (S1 - 4096) 4096)
        by (intros xx Hx; rewrite MUv; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AWIk2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win mk AddrA.d_ihdr 48)
        by (split; [unfold amem_rng, SHB; left; lia|]; split; [lia|];
            exists AddrA.d_ihdr, (AddrA.d_ihdr + 0x40); split; [reflexivity|]; split; [reflexivity|]; split; [lia|];
            split; [lia|];
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs; unfold shw in *;
            eapply wr_at_transport; [exact IHW| exact WM])
    end.
    clear SZ16k SZSk RTk MAPk AW16k SZIk MUv HAv PC0 POST.
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 AddrA.d_ihdr 0 48 ih).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZIk2| exact AWIk2]
         | |- 0 < _ -> _ => intros _; exact WSI
         | |- rw_cells _ _ _ _ => exact IHC
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTk2
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk2
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk2
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RIMG| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    (* r2 +0x5bc: ld a0,184(s10) ; ld a1,296(s1) (A_ZCAP_2010) ; add ; ld a1,512(s1) (A_ZCAP_CMP) ;
       bgeu (TAKEN: live 0 + 8208 is under the cap; r2's first test branches to the allocation) *)
    zstep. zstep. zstep. zstep. zstep. if_true.
    (* r2 +0x5dc: mv a0,s3 (s3 = 8208 from the repeat head) ; jal tramp_alloc_raw_malloc ; j __interceptor_trampoline_malloc *)
    zstep. zstep. zstep.
    eapply K; try sassum.
    all: first [ (unfold fresh_vmcA; vat_close; exact VZ)
               | match goal with H : rw_cells _ _ AddrA.d_ihdr [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) _)]
                                 |- _ => exact H end
               | (unfold AS.aflo_cells; cbn [firstn skipn map]; rewrite ?E16, ?E176; eassumption) ].
  Qed.

  (** block 1 (sc_in, 8192 + 16): from malloc's return (target_run+0x5e4) to the second malloc call *)
  Lemma A_tr_R1 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB CL A SA : Z)
      (T : AS.atrsA) (X : AS.ascrA)
      (c : vmc) (r w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 704 <= 2^47 -> rng RNG S1 672 -> V = FB + 480 ->
    rw_cells psegs m S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m (S1 + 480) [C8 r] ->
    rw_cells psegs m (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
    (* V *)
    AddrA.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegs m V c -> vmc_wf c -> mv_live c = 0 ->
    (* the block and its first two shadow bytes (SA, an atom) *)
    AddrA.img_hi <= A -> A + 8208 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 8216 ->
    (V + 648 <= A \/ A + 8208 <= V) ->
    rw_cells psegs m A [CB 8208 junk] -> shz psegs m A 8208 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m A 8208 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG A 8208 -> rng RNG A 8208 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegs m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
    (* sc_in *)
    rw_cells psegs m AddrA.d_sc_in [C8 w] ->
    (* memset's environment *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    stk_shz0 psegs m S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 8208)] ->
       rw_cells psegs m' (A + 16) [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))] ->
       VAT psegs m' V (set_arena c A 8208) ->
       rw_cells psegs m' AddrA.d_sc_in [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegs m' S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m' (S1 + 480) [C8 r] ->
       rw_cells psegs m' (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
       munch (rblk_ws A 8208 V AddrA.d_sc_in S1) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk_shz0 psegs m' S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM2) y5 y6 y7 (Z_to_bv 64 16400) y11 y12 y13 y14 y15 y16
                     y17 (Z_to_bv 64 (A + 16)) (Z_to_bv 64 16400) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM1) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13
                                 x14 x15 x16 x17 x18 (Z_to_bv 64 8208) (Z_to_bv 64 CL) x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_RM1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + AS.A_V_OFF + 16 = V + 16) by (unfold AS.A_V_OFF; lia).
    assert (E176 : FB + AS.A_V_OFF + 176 = V + 176) by (unfold AS.A_V_OFF; lia).
    unfold AS.aflo_cells in SLP, SLS. cbn [firstn skipn map] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_ws A 8208 V AddrA.d_sc_in S1) m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold rblk_ws, A_TR_RM1, A_TR_RM2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM in *.
    assert (SHW : 2201439137792 <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= 17594333495296).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= 2147450880 \/ 17594333495296 <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 8216 <= 2147450880 \/ 17594333495296 <= A /\ A + 8216 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng, SHB, HIGHMEM_LO in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB in SAL. clear AV AA.
    (* r2 +0x5e4: mv a2,s3 ; ld s3,304(s1) (16400, the next request) ; beqz a0 (A > 0) ; mv s2,a0 ; li a1,0 ;
       jal __asan_memset *)
    zstep. zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    (* __asan_memset(A, 0, 8208): V's cells ride across it; the block's shadow is carried by hand (hidden) *)
    vat_open V0. rewrite LIVE in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 8208 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegs W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (A_zallocA.zero_block_splitA m1 A 8192 ltac:(lia) H) as [BH BP]; clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_in, AddrA.d_sc_in + 8)] m1) as MU2.
    (* the block's shadow bytes against the stores, as the store tactic sees them *)
    assert (SAB : SA + 2 <= A \/ A + 8208 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
    (* srl a0,s2,3 ; add a0,a0,s6 ; lbu shadow(A) ; beqz (zero: taken) *)
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
    (* ld a0,496(s1) (&V.arena) ; ld a1,0(a0) : the old arena ; add a0,s2,8 ; sd a1,0(s2) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,s6 ; lbu shadow(A + 8) ; beqz (taken) *)
    zstep. zstep. shr3_lit A 8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. if_true.
    (* ld a1,392(s1) (8208) ; sd a1,8(s2) ; ld a0,184(s10) ; add ; sd s2,176(s10) ; sd a0,184(s10) ; add s2,s2,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* r2 +0x658: ld a0,184(s10) ; ld a1,288(s1) (A_ZCAP_4010) ; add ; ld a1,488(s1) (p_target_run__514) ;
       sd s2,4(a1) (sc_in) ; ld a1,512(s1) ; bltu (not taken) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false.
    (* mv a0,s3 (16400) ; jal tramp_alloc_raw_malloc ; j __interceptor_trampoline_malloc *)
    zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_in, AddrA.d_sc_in + 8)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd]; unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    eapply K.
    all: try sassum_ce.
    all: try sassum.
    all: first [ (vat_close; exact V0)
               | (unfold AS.aflo_cells; cbn [firstn skipn map]; rewrite ?E16, ?E176; eassumption)
               | (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [eassumption| exact MU2| exact HA2| lia| lia| lia])
               | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
               | idtac ].
  Qed.

  (** block 2 (sc_out, 16384 + 16; r2: its size is s3): from malloc's return (target_run+0x67c) to the third malloc call *)
  Lemma A_tr_R2 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB CL A SA : Z)
      (T : AS.atrsA) (X : AS.ascrA)
      (c : vmc) (r w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 704 <= 2^47 -> rng RNG S1 672 -> V = FB + 480 ->
    rw_cells psegs m S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m (S1 + 480) [C8 r] ->
    rw_cells psegs m (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
    AddrA.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegs m V c -> vmc_wf c -> mv_live c = 8208 ->
    AddrA.img_hi <= A -> A + 16400 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 16408 ->
    (V + 648 <= A \/ A + 16400 <= V) ->
    rw_cells psegs m A [CB 16400 junk] -> shz psegs m A 16400 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m A 16400 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG A 16400 -> rng RNG A 16400 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegs m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
    rw_cells psegs m AddrA.d_sc_out [C8 w] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    stk_shz0 psegs m S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 16400)] ->
       rw_cells psegs m' (A + 16) [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))] ->
       VAT psegs m' V (set_arena c A 24608) ->
       rw_cells psegs m' AddrA.d_sc_out [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegs m' S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m' (S1 + 480) [C8 r] ->
       rw_cells psegs m' (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
       munch (rblk_ws A 16400 V AddrA.d_sc_out S1) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk_shz0 psegs m' S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM3) y5 y6 y7 (Z_to_bv 64 32784) y11 y12 y13 y14 y15 y16
                     y17 (Z_to_bv 64 (A + 16)) (Z_to_bv 64 32784) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM2) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13
                                 x14 x15 x16 x17 x18 (Z_to_bv 64 16400) (Z_to_bv 64 CL) x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_RM2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + AS.A_V_OFF + 16 = V + 16) by (unfold AS.A_V_OFF; lia).
    assert (E176 : FB + AS.A_V_OFF + 176 = V + 176) by (unfold AS.A_V_OFF; lia).
    unfold AS.aflo_cells in SLP, SLS. cbn [firstn skipn map] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_ws A 16400 V AddrA.d_sc_out S1) m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold rblk_ws, A_TR_RM2, A_TR_RM3,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM in *.
    assert (SHW : 2201439137792 <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= 17594333495296).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= 2147450880 \/ 17594333495296 <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 16408 <= 2147450880 \/ 17594333495296 <= A /\ A + 16408 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng, SHB, HIGHMEM_LO in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB in SAL. clear AV AA.
    (* r2 +0x67c: beqz a0 (A > 0) ; mv s2,a0 ; li a1,0 ; mv a2,s3 ; jal __asan_memset *)
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V0. rewrite LIVE in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 16400 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegs W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (A_zallocA.zero_block_splitA m1 A 16384 ltac:(lia) H) as [BH BP]; clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_out, AddrA.d_sc_out + 8)] m1) as MU2.
    assert (SAB : SA + 2 <= A \/ A + 16400 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
    (* srl ; add ; lbu shadow(A) ; beqz (taken) *)
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
    (* ld a0,472(s1) ; ld a1,0(a0) ; add a0,s2,8 ; sd a1,0(s2) *)
    zstep. zstep. zstep. zstep.
    (* srl ; add ; lbu shadow(A + 8) ; beqz (taken) *)
    zstep. zstep. shr3_lit A 8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. if_true.
    (* sd s3,8(s2) ; ld a0,184(s10) ; add a0,a0,s3 ; sd s2,176(s10) ; sd a0,184(s10) ; add s2,s2,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* r2 +0x6e8: ld a0,184(s10) ; ld a1,440(s1) (A_ZCAP_8010) ; add ; ld a1,472(s1) (p_target_run__51c) ;
       sd s2,28(a1) (sc_out) ; ld a1,512(s1) ; bltu (not taken) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false.
    (* ld s3,408(s1) (32784) ; mv a0,s3 ; jal tramp_alloc_raw_malloc ; j __interceptor_trampoline_malloc *)
    zstep. zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_out, AddrA.d_sc_out + 8)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd]; unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    eapply K.
    all: try sassum_ce.
    all: try sassum.
    all: first [ (vat_close; exact V0)
               | (unfold AS.aflo_cells; cbn [firstn skipn map]; rewrite ?E16, ?E176; eassumption)
               | (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [eassumption| exact MU2| exact HA2| lia| lia| lia])
               | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
               | idtac ].
  Qed.

  (** block 3 (sc_dict, 32768 + 16; its size is s3): from malloc's return (target_run+0x710) to the fourth malloc call *)
  Lemma A_tr_R3 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB CL A SA : Z)
      (T : AS.atrsA) (X : AS.ascrA)
      (c : vmc) (r w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 704 <= 2^47 -> rng RNG S1 672 -> V = FB + 480 ->
    rw_cells psegs m S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m (S1 + 480) [C8 r] ->
    rw_cells psegs m (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
    AddrA.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegs m V c -> vmc_wf c -> mv_live c = 24608 ->
    AddrA.img_hi <= A -> A + 32784 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 32792 ->
    (V + 648 <= A \/ A + 32784 <= V) ->
    rw_cells psegs m A [CB 32784 junk] -> shz psegs m A 32784 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m A 32784 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG A 32784 -> rng RNG A 32784 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegs m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
    rw_cells psegs m AddrA.d_sc_dict [C8 w] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    stk_shz0 psegs m S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 32784)] ->
       rw_cells psegs m' (A + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
       VAT psegs m' V (set_arena c A 57392) ->
       rw_cells psegs m' AddrA.d_sc_dict [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegs m' S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m' (S1 + 480) [C8 r] ->
       rw_cells psegs m' (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
       munch (rblk_ws A 32784 V AddrA.d_sc_dict S1) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk_shz0 psegs m' S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM4) y5 y6 y7 (Z_to_bv 64 32784) y11 y12 y13 y14 y15 y16
                     y17 (Z_to_bv 64 (A + 16)) (Z_to_bv 64 32784) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM3) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13
                                 x14 x15 x16 x17 x18 (Z_to_bv 64 32784) (Z_to_bv 64 CL) x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_RM3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + AS.A_V_OFF + 16 = V + 16) by (unfold AS.A_V_OFF; lia).
    assert (E176 : FB + AS.A_V_OFF + 176 = V + 176) by (unfold AS.A_V_OFF; lia).
    unfold AS.aflo_cells in SLP, SLS. cbn [firstn skipn map] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_ws A 32784 V AddrA.d_sc_dict S1) m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold rblk_ws, A_TR_RM3, A_TR_RM4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM in *.
    assert (SHW : 2201439137792 <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= 17594333495296).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= 2147450880 \/ 17594333495296 <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 32792 <= 2147450880 \/ 17594333495296 <= A /\ A + 32792 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng, SHB, HIGHMEM_LO in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB in SAL. clear AV AA.
    (* beqz a0 (A > 0) ; mv s2,a0 ; li a1,0 ; mv a2,s3 ; jal __asan_memset *)
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V0. rewrite LIVE in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 32784 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegs W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (A_zallocA.zero_block_splitA m1 A 32768 ltac:(lia) H) as [BH BP]; clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_dict, AddrA.d_sc_dict + 8)] m1) as MU2.
    assert (SAB : SA + 2 <= A \/ A + 32784 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
    (* srl ; add ; lbu shadow(A) ; beqz (taken) *)
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
    (* ld a0,472(s1) ; ld a1,0(a0) ; add a0,s2,8 ; sd a1,0(s2) *)
    zstep. zstep. zstep. zstep.
    (* srl ; add ; lbu shadow(A + 8) ; beqz (taken) *)
    zstep. zstep. shr3_lit A 8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. if_true.
    (* ld a1,408(s1) (32784) ; sd a1,8(s2) ; ld a0,184(s10) ; add ; sd s2,176(s10) ; sd a0,184(s10) ; add s2,s2,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* r2 +0x780: ld a0,184(s10) ; ld a1,440(s1) (A_ZCAP_8010) ; add ; ld a1,464(s1) (p_target_run__524) ;
       sd s2,52(a1) (sc_dict) ; ld a1,512(s1) ; bltu (not taken) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false.
    (* ld s3,408(s1) ; mv a0,s3 ; jal tramp_alloc_raw_malloc ; j __interceptor_trampoline_malloc *)
    zstep. zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_dict, AddrA.d_sc_dict + 8)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd]; unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    eapply K.
    all: try sassum_ce.
    all: try sassum.
    all: first [ (vat_close; exact V0)
               | (unfold AS.aflo_cells; cbn [firstn skipn map]; rewrite ?E16, ?E176; eassumption)
               | (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [eassumption| exact MU2| exact HA2| lia| lia| lia])
               | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
               | idtac ].
  Qed.

  (** block 4 (sc_win, 32768 + 16): from malloc's return (target_run+0x7a8) to the first loop test (pc = 0 < prog_len: the
      loop head; else the teardown) *)
  Lemma A_tr_R4 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB CL A SA PL : Z)
      (T : AS.atrsA) (X : AS.ascrA)
      (c : vmc) (r w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 704 <= 2^47 -> rng RNG S1 672 -> V = FB + 480 ->
    rw_cells psegs m S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m (S1 + 480) [C8 r] ->
    rw_cells psegs m (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
    AddrA.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegs m V c -> vmc_wf c -> mv_live c = 57392 -> mv_pc c = 0 -> mv_prog_len c = PL ->
    AddrA.img_hi <= A -> A + 32784 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 32792 ->
    (V + 648 <= A \/ A + 32784 <= V) ->
    rw_cells psegs m A [CB 32784 junk] -> shz psegs m A 32784 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m A 32784 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG A 32784 -> rng RNG A 32784 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegs m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
    rw_cells psegs m AddrA.d_sc_win [C8 w] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    stk_shz0 psegs m S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 32784)] ->
       rw_cells psegs m' (A + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
       VAT psegs m' V (set_arena c A 90176) ->
       rw_cells psegs m' AddrA.d_sc_win [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegs m' S1 (firstn 60 (AS.aflo_cells FB T X)) -> rw_cells psegs m' (S1 + 480) [C8 r] ->
       rw_cells psegs m' (S1 + 488) (skipn 61 (AS.aflo_cells FB T X)) ->
       munch (rblk_ws A 32784 V AddrA.d_sc_win S1) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk_shz0 psegs m' S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16
                     y17 (Z_to_bv 64 (A + 16)) (Z_to_bv 64 32784) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 (if 0 <? PL then A_TR_RLOOP else A_TR_RTD)) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_RM4) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13
                                 x14 x15 x16 x17 x18 (Z_to_bv 64 32784) (Z_to_bv 64 CL) x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_RM4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE EPC EPL AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    pose proof (wf_prog_len c WFC) as RPL. unfold zu64 in RPL. rewrite EPL in RPL.
    assert (E16 : FB + AS.A_V_OFF + 16 = V + 16) by (unfold AS.A_V_OFF; lia).
    assert (E176 : FB + AS.A_V_OFF + 176 = V + 176) by (unfold AS.A_V_OFF; lia).
    unfold AS.aflo_cells in SLP, SLS. cbn [firstn skipn map] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_ws A 32784 V AddrA.d_sc_win S1) m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold rblk_ws, A_TR_RM4, A_TR_RLOOP, A_TR_RTD in *.
    assert (SHW : 2201439137792 <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= 17594333495296).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= 2147450880 \/ 17594333495296 <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 32792 <= 2147450880 \/ 17594333495296 <= A /\ A + 32792 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng, SHB, HIGHMEM_LO in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB in SAL. clear AV AA.
    (* beqz a0 (A > 0) ; mv s2,a0 ; li a1,0 ; mv a2,s3 ; jal __asan_memset *)
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V0. rewrite LIVE, EPC, EPL in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 32784 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegs W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (A_zallocA.zero_block_splitA m1 A 32768 ltac:(lia) H) as [BH BP]; clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_win, AddrA.d_sc_win + 8)] m1) as MU2.
    assert (SAB : SA + 2 <= A \/ A + 32784 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
    (* srl ; add ; lbu shadow(A) ; beqz (taken) *)
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
    (* ld a0,472(s1) ; ld a1,0(a0) ; add a0,s2,8 ; sd a1,0(s2) *)
    zstep. zstep. zstep. zstep.
    (* srl ; add ; lbu shadow(A + 8) ; beqz (taken) *)
    zstep. zstep. shr3_lit A 8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. if_true.
    (* ld a1,408(s1) (32784) ; sd a1,8(s2) ; ld a0,184(s10) ; add ; sd s2,176(s10) ; sd a0,184(s10) ; add s2,s2,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* r2 +0x818: ld a0,8(s10) ; ld a1,16(s10) ; ld a2,448(s1) (p_target_run__52c) ; sd s2,76(a2) (sc_win) ;
       bltu a1,a0 (pc = 0 < prog_len: the loop head +0x830; else `j` the teardown +0x6094) *)
    zstep. zstep. zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrA.d_sc_win, AddrA.d_sc_win + 8)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd]; unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    destruct (Z.eq_dec PL 0) as [E0|N0].
    - brF_f Br. clear Br.
      (* j the teardown *)
      zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
        replace pc with (Z_to_bv 64 (if 0 <? PL then AddrA.f_target_run + 0x830 else AddrA.f_target_run + 0x6094))
          by (rewrite E0; reflexivity) end.
      eapply K.
      all: try sassum_ce.
      all: try sassum.
      all: first [ (vat_close; rewrite EPC, EPL; exact V0)
                 | (unfold AS.aflo_cells; cbn [firstn skipn map]; rewrite ?E16, ?E176; eassumption)
                 | (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [eassumption| exact MU2| exact HA2| lia| lia| lia])
                 | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
                 | idtac ].
    - brF_t Br. clear Br.
      lazymatch goal with |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
        replace pc with (Z_to_bv 64 (if 0 <? PL then AddrA.f_target_run + 0x830 else AddrA.f_target_run + 0x6094))
          by (rewrite (proj2 (Z.ltb_lt 0 PL)) by lia; reflexivity) end.
      eapply K.
      all: try sassum_ce.
      all: try sassum.
      all: first [ (vat_close; rewrite EPC, EPL; exact V0)
                 | (unfold AS.aflo_cells; cbn [firstn skipn map]; rewrite ?E16, ?E176; eassumption)
                 | (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [eassumption| exact MU2| exact HA2| lia| lia| lia])
                 | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
                 | idtac ].
  Qed.
End TrR.

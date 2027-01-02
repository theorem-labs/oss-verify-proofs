(*                        (row A_S09_E,    ; api r2         , ASan pin         , lps         ):                            = the r2 ASan dsl_end walk, from           's            edition of the 11-15                                (0 replay lines). r2 code (target_run+0x60e8 .. memset's return target_run+0x611c): ld a0,448(s1) ; sd zero,76(a0) [sc_win] ; ld a0,464(s1) ; sd zero,52(a0) [sc_dict] ; ld a0,472(s1) ; sd zero,28(a0) [sc_out] ; ld a0,488(s1) ; sd zero,4(a0) [sc_in] ;           a0 = &ihdr ; li a2,48 ; li a1,0 ; jal __asan_memset (ASpCallee.memsetA_spec). r2 changes: the frame words (448 / 464 / 472 / 488; ASpFrame.sc_bases gives the +76 / +52 / +28 / +4 offsets), the image-range premise in its r2 form, lregs0 (GP SPE S1 V FB) of the r2 A_tr_J (        ). The proof text is otherwise the 11-15 one. *)
(* s5,           , WITH ArmStmtA r4 (the conjunct `ac_sp F - 32 <= al_top`;             's ruling (A) on my note
   -2336): THE REAL FRAME's FOOTPRINT HERE IS 672 BYTES (`rng RNG S1 672`) WHERE THE EDITION BEFORE HAD 704: the frame's
   last 32 bytes can lie above al_top, and fpA's first clause gives no more. 1 place(s); nothing else differs
   from the edition before (                                ). By                                *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER TEXT r0 DRAFT:           's
   DUA/Sp/A_tr_E0a (dsl_end inside target_run, raw walk, footprint form) PORTED TO THE ORIGINAL's CODE by the
   side-by-side map (                                                     , rows 2042 .. 2054: the same 13
   instructions and the memset call). No mover's twin of this text is in the round's tree. A raw walk: it does not
   depend on the fragments' statements.
   11-15 code (the 11-15 build's target_run + 0x6370): ld a0,432(s1) ; sd zero,-1948(a0) [sc_win] ; ld a0,440(s1) ; sd zero,-1972(a0)
     [sc_dict] ; ld a0,448(s1) ; sd zero,-1996(a0) [sc_out] ; ld a0,464(s1) ; sd zero,-2020(a0) [sc_in] ;
     auipc a0 ; add a0,a0,-1740 [&ihdr] ; li a2,48 ; li a1,0 ; jal __asan_memset (ASpCallee.memsetA_spec, the round's
     twin), returning to the arena release (+ 0x63a4).
   WHAT DIFFERS FROM THE PATCHED WALK: the four scratch bases are the frame words 432 / 440 / 448 and 464 (patched:
   280 .. 304, one run); the offsets from a base to its static; sp = s1 (the callee's stack lies under the frame
   base: the patched walk had a separate SP <= S1). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_J ASpCallee. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit ASpKitB A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_END0 : Z := AddrA.f_target_run + 0x60e8.
Definition A_TR_REL0 : Z := AddrA.f_target_run + 0x611c.

(** what dsl_end writes: the four statics, ihdr, memset's stack window and its shadow *)
Definition e0a_ws (sp : Z) : list (Z * Z) :=
  [(AddrA.d_sc_win, AddrA.d_sc_win + 8); (AddrA.d_sc_dict, AddrA.d_sc_dict + 8); (AddrA.d_sc_out, AddrA.d_sc_out + 8);
   (AddrA.d_sc_in, AddrA.d_sc_in + 8); (AddrA.d_ihdr, AddrA.d_ihdr + 48); (sp - 4096, sp);
   (shadow_of (sp - 4096), shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096))].

Section TrE0a.
  Context {rc : runConstT}.
  Hypothesis MSETR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR.

  Lemma A_tr_E0a : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (w1 w2 w3 w4 : word)
      (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    S1 + 704 <= 2^47 -> rng RNG S1 672 ->
    rw_cells psegs m (S1 + 448) [C8 (Z_to_bv 64 A_SCW_BASE)] -> rw_cells psegs m (S1 + 464) [C8 (Z_to_bv 64 A_SCD_BASE); C8 (Z_to_bv 64 A_SCO_BASE)] ->   (*             r2: frame words 448 / 464 / 472 *)
    rw_cells psegs m (S1 + 488) [C8 (Z_to_bv 64 A_SCI_BASE)] ->   (*             r2: frame word 488 *)
    rw_cells psegs m AddrA.d_sc_win [C8 w1] -> rw_cells psegs m AddrA.d_sc_dict [C8 w2] ->
    rw_cells psegs m AddrA.d_sc_out [C8 w3] -> rw_cells psegs m AddrA.d_sc_in [C8 w4] ->
    rw_cells psegs m AddrA.d_ihdr [CB 48 junk] -> shz psegs m AddrA.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m AddrA.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    HIGHMEM_LO <= S1 - 4096 -> stk_shz0 psegs m S1 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 - 4096) 4096 ->   (*             r2: the image range (                 ) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrA.d_ihdr 48 ->
    (forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' AddrA.d_sc_win [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' AddrA.d_sc_dict [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' AddrA.d_sc_out [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' AddrA.d_sc_in [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
       munch (e0a_ws S1) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk_shz0 psegs m' S1 4096 ->
       ExecF.evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 y28 y29 y30 y31)
             F (Z_to_bv 64 A_TR_REL0) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                       x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_END0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S1B RS SLW SLB SLI C1 C2 C3 C4 CI SZI AWI RT MI HSP SZS MAPS RIMG RSTK WSR K. unfold lregs0 in *.
    pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    pose proof sc_bases as (B1 & B2 & B3 & B4).
    pose proof (munch_refl (e0a_ws S1) m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(AddrA.d_sc_win, AddrA.d_sc_win + 8); (AddrA.d_sc_dict, AddrA.d_sc_dict + 8);
                            (AddrA.d_sc_out, AddrA.d_sc_out + 8); (AddrA.d_sc_in, AddrA.d_sc_in + 8)] m) as MUs.
    unfold e0a_ws, A_TR_END0, A_SCW_BASE, A_SCD_BASE, A_SCO_BASE, A_SCI_BASE in *.
    (* r2: ld a0,448(s1) ; sd zero,76(a0) ; ld a0,464(s1) ; sd zero,52(a0) ; ld a0,472(s1) ; sd zero,28(a0) ; ld a0,488(s1) ; sd zero,4(a0) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* auipc ; addi a0 = &ihdr ; li a2,48 ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep. zstep.
    (* memset's premises at the memory after the four stores *)
    assert (HAs : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem
                    [(AddrA.d_sc_win, AddrA.d_sc_win + 8); (AddrA.d_sc_dict, AddrA.d_sc_dict + 8);
                     (AddrA.d_sc_out, AddrA.d_sc_out + 8); (AddrA.d_sc_in, AddrA.d_sc_in + 8)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKit.win_amem.
      repeat (apply Forall_cons; [cbn [fst snd]; unfold amem_rng, SHB; lia|]). apply Forall_nil. }
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZIk : shz psegs mk AddrA.d_ihdr 48)
        by (eapply ASpKitB.shz_munch_band; [exact SZI| exact MUs| exact HAs| lia| lia| lia]);
      assert (SZSk : stk_shz0 psegs mk S1 4096)
        by (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [exact SZS| exact MUs| exact HAs| lia| lia| lia]);
      assert (RTk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mk)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUs| exact WM|];
            intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mk (S1 - 4096) 4096)
        by (intros x Hx; rewrite MUs; [apply MAPS; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AWIk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win mk AddrA.d_ihdr 48)
        by (destruct AWI as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM])
    end.
    clear MUs HAs.
    assert (SHL : AddrA.img_hi <= shadow_of (S1 - 4096))
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos (S1 - 4096) (2 ^ 3)); lia).
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 AddrA.d_ihdr 0 48 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZIk| exact AWIk]
         | |- 0 < _ -> _ => intros _; exact WSR
         | |- rw_cells _ _ _ _ => exact CI
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTk
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RIMG| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    eapply K; try eassumption.
    all: match goal with H : rw_cells _ _ _ [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) _)] |- _ => exact H end.
  Qed.
End TrE0a.

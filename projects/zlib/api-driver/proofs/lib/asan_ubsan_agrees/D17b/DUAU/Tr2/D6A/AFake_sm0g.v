(*                      (                     ,                    /       ; api r2         , ASAN+UBSAN pin
              , lps         ): D17b/DUAU/Tr2/D6A/AFake_sm0g.v = relabel_au r14 (                 , TOOLS         ) of the
   placed ASan                               (        , replay 0), byte for byte the tool's output below this comment. A piece of SmOcc6a's AU closure
   (stack_malloc_occ6a at the AU instance: SpineA SMALLOC / HSM0 / HSM3, C-SER HSM1).
   REVIEW lines decided: HEX 1: the shadow offset 0x7fff8000 and the shadow end, values: kept, one             row each.
   Complement check (             ;                    over the ASan r2, 11-15 and AU images): 0 hits. LAYOUT-LIT
   (                     ,                 's logic over AddrA / AddrAU): 0 SUSPECT. *)
(* reloc14 8e79c97e736cd197d068c423205745ee *)
(* mmap-port (A-RT, ASan line,           ): __asan_stack_malloc_0 for ANY fake-stack state. AFake_sm0's cspec covers
   the run whose first        slot is free (the caller had no live class-0 frame). The code        up to 16384 slots
   from the hint: it skips a slot whose flag is set, takes the first free one, and returns 0 if every slot is busy.
   This file proves that loop: the walk to the loop head is AFake_sm0's, the loop is an induction on the       
   left. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg RtCells AProto ABase F_tryinit F_aunwind F_tlsga F_m2s_b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit FsKit AFake_sm0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= solve_load_g.
Local Ltac solve_store ::= solve_store_g.

(* the       index: the hint register wraps at 2^64, and 2^14 divides 2^64 *)
Lemma land_mask_mod : forall x, 0 <= x -> Z.land (x mod 18446744073709551616) 16383 = Z.land x 16383.
Proof.
  intros x Hx. change 16383 with (Z.ones 14). rewrite !Z.land_ones by lia.
  symmetry. apply Znumtheory.Zmod_div_mod; [lia | lia | exists (2 ^ 50); reflexivity].
Qed.

(* the       counter (addw): Lib/SysStep's swrap32_small, restated to keep SysStep out of the cone *)
Lemma sm_swrap32_small : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
  rewrite Z.mod_small by lia. lia.
Qed.

Section CANSEC1. Context {rc : runConstT}.

(* the cells of slot pos that the loop reads (its flag) and the take path writes (frame words 3 and 7, its shadow) *)
Definition sm0_slots (m : amem) (fs : Z) : Prop :=
  forall pos, 0 <= pos < 16384 ->
    (exists b, rw_cells asegs m (fs + 4096 + pos) [C1 b])
    /\ (exists j, rw_cells asegs m (fs + 36864 + pos * 64 + 24) [C8 j])
    /\ (exists j, rw_cells asegs m (fs + 36864 + pos * 64 + 56) [C8 j])
    /\ (exists j, rw_cells asegs m (shad (fs + 36864 + pos * 64)) [C8 j]).

(* the first i        from hint h met a set flag (raw bytes, as AFAKE states its flags) *)
Definition sm0_busy (m : amem) (fs h i : Z) : Prop :=
  forall j, 0 <= j < i -> exists b, m (wa (fs + 4096 + Z.land (h + j) 16383)) = Some b /\ b <> Z_to_bv 8 0.

Definition sm0g_cpost (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (lo fs h : Z) (h1 h2 : word) (hs : list byte) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ ((exists i, 0 <= i < 16384 /\ sm0_busy m fs h i
          /\ a0 = Z_to_bv 64 (fs + 36864 + Z.land (h + i) 16383 * 64)
          /\ rw_cells asegs m (fs + 4096 + Z.land (h + i) 16383) [C1 (Z_to_bv 8 0)]
          /\ munch (sm0_W (bv_unsigned sp) fs (fs + 4096 + Z.land (h + i) 16383) (fs + 36864 + Z.land (h + i) 16383 * 64)) m m'
          /\ rw_cells asegs m' fs [C8 (Z_to_bv 64 (h + i + 1)); C8 h1; C8 h2; CB 64 hs]
          /\ rw_cells asegs m' (fs + 4096 + Z.land (h + i) 16383) [C1 (Z_to_bv 8 1)]
          /\ rw_cells asegs m' (fs + 36864 + Z.land (h + i) 16383 * 64 + 24) [C8 sp]
          /\ rw_cells asegs m' (fs + 36864 + Z.land (h + i) 16383 * 64 + 56) [C8 (Z_to_bv 64 (fs + 4096 + Z.land (h + i) 16383))]
          /\ rw_cells asegs m' (shad (fs + 36864 + Z.land (h + i) 16383 * 64)) [C8 (Z_to_bv 64 0)])
        \/ (a0 = Z_to_bv 64 0 /\ sm0_busy m fs h 16384
            /\ munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs, fs + 8)] m m'
            /\ rw_cells asegs m' fs [C8 (Z_to_bv 64 (h + 16384)); C8 h1; C8 h2; CB 64 hs])).

Lemma stack_malloc0g_cspec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (FR : bvmap 5 word) fc (m : amem) (lo ctx t B v fs h : Z) (h1 h2 : word) (hs : list byte),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 208 -> ATOP <= lo ->
  tp = Z_to_bv 64 ATP ->
  rt_inited m ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  tlsga_cells m t B v (Z_to_bv 64 fs) ->
  rt_shbase m -> rt_layout m ->
  0 < ctx -> ctx + 4096 <= ATOP -> 0 < t -> t + 4096 <= ATOP -> iclr B 4096 -> B + 4096 <= ATOP -> 0 < v < 2^64 ->
  ablk fs (fs + 11571200) -> fs + 11571200 <= ATOP -> fs mod 4096 = 0 ->
  rw_cells asegs m fs [C8 (Z_to_bv 64 h); C8 h1; C8 h2; CB 64 hs] -> 0 <= h < 2^64 ->
  rw_cells asegs m (fs + 88) [C8 (Z_to_bv 64 20)] -> rw_cells asegs m (fs + 96) [C1 (Z_to_bv 8 0)] ->
  sm0_slots m fs ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG B 4096 ->
  rng RNG fs 11571200 -> rng RNG (shad fs) (shlen 11571200) ->
  evtF asegs RNG (sm0g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h1 h2 hs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 ASTKMALLOC0) fc None m (seg_rom asegs)).
Proof.
  intros until hs.
  intros MI ST LO CEIL TP INI TI TK T88 TSD CT TC SHB LAY CX0 CX1 T0 T1 BLO BHI V
         FLO FHI FAL HNT HB LOG NGC SL
         RIMG RSTK RCTX RT RB RFS RSH.
  pose proof (ablk_lin _ _ FLO) as (FLOL & _ & _ & _). unfold AIMG_HI in FLOL.
  pose proof TC as TC0. destruct TC as (REAL & DESC & DTVP & DTV1 & G50 & CF & GB0 & VERB & G08 & DV & BD & (tb & te & T48)).
  pose proof (munch_refl [(bv_unsigned sp - 208, bv_unsigned sp); (fs, fs + 8)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold AIMG_HI, AREAL_TLSGA, AFSDESC, ATP, ADTV, GOT_CFLAGS, ACFLAGS, ACF137, AVERB, ADTLSV, ATSDI, ATSDK, ATP88, ATSD, ASTKMALLOC0 in *.
  lit_in DTVP; lit_in DTV1.
  carve_frame 32%nat ST.
  do 5 zstep.
  zstep.
  zstep. zstep.
  zstep.
  zstep.
  box RCTX; box RT; box RB.
  call_sp tlsga_icpt_spec;
    first [ exact MI | exact ST | exact TP | reflexivity | exact INI | exact TI | exact TK | exact T88 | exact TSD | exact CT
          | (unfold tlsga_cells; repeat lazymatch goal with |- _ /\ _ => split end; first [eassumption | do 2 eexists; eassumption])
          | exact RIMG | (unbox RCTX; exact RCTX) | (unbox RT; exact RT) | (unbox RB; exact RB) | exact BLO
          | lia | solve_rng | idtac ].
  unbox RCTX; unbox RT; unbox RB.
  rename POST into ST. unfold ATP.
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI2 end.
  zstep.
  zstep. if_cases Ka; zify_cond Ka; [exfalso; clear - Ka FLOL; lia|].
  zstep; rewrite zxb_lit by lia.
  zstep.
  zstep. if_cases Kb; zify_cond Kb; [| exfalso; clear - Kb; lia].
  zstep. zstep. zstep.
  zstep; lits.
  zstep. if_cases Kc; zify_cond Kc; [exfalso; clear - Kc; lia|].
  zstep. zstep.
  zstep.
  zstep. zstep. zstep. zstep.
  zstep. zstep.
  zstep. zstep.
  (* the loop head [a1115], after i         a0 =        left, a2 = h + i *)
  assert (LOOP : forall (d : nat) (i : Z) (a5' a6' a7' : word),
    d = Z.to_nat (16384 - i) -> 0 <= i < 16384 -> sm0_busy m fs h i ->
    evtF asegs RNG (sm0g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h1 h2 hs m)
      (MS (mkR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_0 + 0x24)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp x x0 x1 sp (Z_to_bv 64 fs)
               (Z_to_bv 64 (16384 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 16383)
               (Z_to_bv 64 (h + 16384)) a5' a6' a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12)
          FR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_0 + 0x84)) fc None x13 (seg_rom asegs))).
  { intros d. induction d as [|d IH]; intros i a5' a6' a7' HD HI BUSY; [lia|].
    zstep. zstep.
    rewrite (land_mask_mod (h + i)) by lia.
    remember (Z.land (h + i) 16383) as pos eqn:EPOS.
    assert (PB : 0 <= pos < 16384) by (subst pos; change 16383 with (Z.ones 14); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    destruct (SL pos PB) as ((fb & FB) & (j24 & J24) & (j56 & J56) & (sh0 & SH0)).
    remember (fs + 4096 + pos) as flag eqn:EFLAG.
    assert (FB' : rw_cells asegs x13 flag [C1 fb]).
    { eapply rw_cells_transport; [exact FB | exact MU | exact WM | cbn; lia]. }
    zstep.
    pose proof atop_range as ATR.
    zstep. if_cases Kd.
    { (* the flag is 0: take slot pos *)
      zify_cond Kd.
      assert (FB0 : fb = Z_to_bv 8 0).
      { apply bv_eq. rewrite Kd. reflexivity. }
      subst fb.
      remember (fs + 36864 + pos * 64) as F eqn:EF.
      assert (J24' : rw_cells asegs x13 (F + 24) [C8 j24]).
      { eapply rw_cells_transport; [subst F; exact J24 | exact MU | exact WM | cbn; lia]. }
      assert (J56' : rw_cells asegs x13 (F + 56) [C8 j56]).
      { eapply rw_cells_transport; [subst F; exact J56 | exact MU | exact WM | cbn; lia]. }
      assert (SHF : shad F = 0x7fff8000 + F / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      assert (SHD : shad F + 8 <= fs \/ fs + 11571200 <= shad F).
      { pose proof FLO as FLOB. unfold ablk, AIMG_HI, KLS in FLOB. rewrite SHF. subst F. clear - FLOB FHI PB ATR. lia. }
      assert (SHS : shad F + 8 <= bv_unsigned sp - 208).
      { rewrite SHF. clear - ATR CEIL LO FHI PB EF. Z.div_mod_to_equations. lia. }
      assert (SH0' : rw_cells asegs x13 (shad F) [C8 sh0]).
      { eapply rw_cells_transport; [subst F; exact SH0 | exact MU | exact WM | cbn; lia]. }
      assert (MU2 : munch (sm0_W (bv_unsigned sp) fs flag F) m x13).
      { eapply munch_weaken; [| exact MU]. intros y Hy. unfold sm0_W in Hy. cbn in Hy |- *. tauto. }
      clear MU. rename MU2 into MU. unfold sm0_W in MU.
      zstep. zstep. zstep.
      zstep.
      zstep.
      zstep.
      zstep. zstep.
      zstep.
      match goal with |- context [Z_to_bv 64 (fs + 36864 + Z.shiftl pos 6)] =>
        replace (fs + 36864 + Z.shiftl pos 6) with F by (rewrite Z.shiftl_mul_pow2 by lia; change (2^6) with 64; lia) end.
      zstep. zstep.
      zstep.
      zstep. call m2sb_spec;
        first [ eassumption
              | (pose proof FLO as FLOB; unfold ablk, AIMG_HI, KLS in FLOB; rewrite unsigned_lit by (atop_facts; lia); unfold KLOW, KHIGH, KEND;
                 destruct FLOB as [FLOB|FLOB]; [left|right]; atop_facts; clear - FLOB FHI EF PB; lia)
              | idtac ].
      rewrite unsigned_lit by lia.
      zstep. zstep. zstep.
      assert (RSF : rng RNG (shad F) 8).
      { eapply rng_sub'; [exact RSH|]. rewrite SHF. unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
        clear - FLOL FHI EF PB. Z.div_mod_to_equations. lia. }
      zstep.
      do 6 zstep.
      lazymatch goal with H : stk asegs _ lo _ |- _ => rename H into ST9 end.
      release_frame FR0 ST9 (bv_unsigned sp).
      apply evtF_done. unfold sm0g_cpost.
      do 16 eexists. split; [reflexivity|].
      split; [exact WM|]. split; [exact MI2|]. split; [exact ST9|].
      left. exists i. split; [lia|]. split; [exact BUSY|].
      rewrite <- EPOS. replace (fs + 4096 + pos) with flag by lia. replace (fs + 36864 + pos * 64) with F by lia.
      split; [reflexivity|]. split; [exact FB|]. split; [exact MU|]. split; [exact HNT|].
      split; [exact FB'|]. split; [exact J24'|]. split; [exact J56'|]. exact SH0'. }
    { (* the flag is set: next      , or none left *)
      zify_cond Kd.
      assert (BUSY' : sm0_busy m fs h (i + 1)).
      { intros j Hj. destruct (Z.eq_dec j i) as [->|NE]; [| apply BUSY; lia].
        exists fb. split; [| intros E; apply Kd; rewrite E; reflexivity].
        rewrite <- EPOS, <- EFLAG. apply (rw_C1_high m flag fb FB). lia. }
      zstep. zstep.
      rewrite sm_swrap32_small by lia.
      zstep. if_cases Ke; zify_cond Ke.
      { (*        left: back to the loop head *)
        replace (h + i + 1) with (h + (i + 1)) by lia.
        replace (16384 - i + -1) with (16384 - (i + 1)) by lia.
        try rewrite Z.mod_small in Ke by lia.
        eapply (IH (i + 1)); [lia | lia | exact BUSY']. }
      { (* every slot busy: the hint moves past them all, return 0 *)
        try rewrite Z.mod_small in Ke by lia.
        assert (I16 : i = 16383) by lia. subst i.
        zstep. zstep.
        do 6 zstep.
        lazymatch goal with H : stk asegs _ lo _ |- _ => rename H into ST9 end.
        lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI9 end.
        release_frame FR0 ST9 (bv_unsigned sp).
        apply evtF_done. unfold sm0g_cpost.
        do 16 eexists. split; [reflexivity|].
        split; [exact WM|]. split; [exact MI9|]. split; [exact ST9|].
        right. split; [reflexivity|]. split; [exact BUSY'|]. split; [exact MU| exact HNT]. } } }
  replace (Z_to_bv 64 h) with (Z_to_bv 64 (h + 0)) by (f_equal; lia).
  eapply (LOOP (Z.to_nat 16384) 0); [reflexivity | lia | intros j Hj; lia].
Qed.

End CANSEC1.

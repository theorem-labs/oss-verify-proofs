(*              published path D17b/DUAU/Tr2/Sp/A_tr_R.v (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R); generated from my src/AU_S02_R_walk.v by               (re-root from the private root only: Require lines, qualified names, file names in comments) *)
(*                        (api r2          ASAN+UBSAN, pin             asan-ubsan         , lps         ): THE MACHINE PIECES OF
   THE R SEGMENT (repeat initialisation + dsl_begin) on the r2 ASan+UBSan pin, for row AU_S02_R (               ; statement
                      = ASpFrags.frag_R_stmtA). Port of the 11-15 ASan+UBSan walk Both/DUA/Sp/A_tr_R.v (same lemma names,    ),
   in its form: LibA.ExecF.evtF over the footprint RNG, the register file of the AU vocabulary (ASpInv.lregsA over the context F,
   slot base s1 = ac_s1 F, V = V_A F in s10). r2 offsets (                     ; dis/au_target_run.dis):
     +0x534 rep -> slot 432 ; __asan_memset(slot 256 = V + 16, 0, 632)                               (A_tr_Rpre, open: the memset contract)
     +0x548 V's fields from the slots ; tramp_alloc_count ; alloc_base ; __asan_memset(ihdr, 0, 48)   (A_tr_Rpre, open)
     +0x5b0 dsl_zalloc(V, 8192)                                                                      (A_tr_Rpre's end)
     +0x5bc / +0x5d0 / +0x5e4 sc_in / sc_out / sc_dict := a0 through the base slots 440 / 424 / 416 (+1192 / +1216 / +1240);
            the next dsl_zalloc(V, 16384 / 32768 / 32768)                                            (A_tr_Rblk k = 1, 2, 3)
     +0x5f8 V.prog_len, V.pc ; sc_win := a0 through slot 408 (+1264) ; pc < prog_len -> +0x610 (A_TR_LOOP) else +0x3ae0 (A_TR_TD)
                                                                                                     (A_tr_R4)
   No sanitizer branch site in R on r2 (         ub 0, asan 0); the base-slot stores are to globals. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA ASpPres ASpKit ASpKitB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2 A_allocinj_count_spec_r2 A_allocinj_count_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrags.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the r2 pcs (11-15 names: A_tr_R.v:37-43) *)
Definition A_TR_RZ1 : Z := (addr! (AddrAU.f_target_run + 0x5bc)).   (** ra of dsl_zalloc(V, 8192) *)
Definition A_TR_RZ2 : Z := (addr! (AddrAU.f_target_run + 0x5d0)).   (** ra of dsl_zalloc(V, 16384) *)
Definition A_TR_RZ3 : Z := (addr! (AddrAU.f_target_run + 0x5e4)).   (** ra of the first dsl_zalloc(V, 32768) *)
Definition A_TR_RZ4 : Z := (addr! (AddrAU.f_target_run + 0x5f8)).   (** ra of the second dsl_zalloc(V, 32768) *)
Definition A_TR_ZALLOC : Z := AddrAU.f_dsl_zalloc.

(** V as the repeat initialisation leaves it, before dsl_begin's allocations (A_tr_R.v:47, r2: the config pointer comes from
    slot 288 = ta_cfg, not from s8; alloc_base from tramp_alloc_count) *)
Definition fresh_vmcA (s : trslotsA) (ab : Z) : vmc :=
  VMC (ta_pay s) (ta_pay_len s) 0 0 0 (ta_cfg s) (ta_cfg_len s) (ta_repeats s) (ta_terse s) (ta_step_max s)
      0 0 0 0 0 0 3 0 0 0 ab 0 0 (ta_fnvb s) (ta_rng s) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

(** any 648-byte chunk re-read as [16 bytes; 632 bytes] for the memset (A_tr_R.v:52, at DAUImg.psegs) *)
Lemma v_region_splitA : forall m A cs, rw_cells psegs m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegs m A [CB 16 j0; CB 632 j1].
Proof.
  intros m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply rw_cells_recast; [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

(** what the initialisation writes (A_tr_R.v:63, r2): the rep slot (s1 + 432), V, ihdr, memset's stack window and its shadow *)
Definition rpre_ws (V S1 SP : Z) : list (Z * Z) :=
  [(S1 + 432, S1 + 440); (V, V + 648); (AddrAU.d_ihdr, AddrAU.d_ihdr + 48); (SP - 4096, SP);
   (ShadowA.shadow_of (SP - 4096), ShadowA.shadow_of (SP - 4096) + Z.of_nat (ShadowA.nshz (SP - 4096) 4096))].

(** tramp_alloc_count (11-15                                          ): the placed AU site
                                            (proved there,                          ;       round l0bc) *)

(** the static a block's address goes to, by block number *)
Definition sc_of (k : Z) : Z := if k =? 1 then AddrAU.d_sc_in else if k =? 2 then AddrAU.d_sc_out else AddrAU.d_sc_dict.

Section TrR.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj ->
                    list Z -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> Prop.

  (** __asan_memset: the AU site (11-15 A_tr_R.v:69 took MSETR and applied ASpCallee.memsetA_spec; R3 /       the site's
      statement,                          3442b88d, placed in       l0bc) *)
  Hypothesis memsetA_spec_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.
  (**              (           ): ASpKit.shz0_munch_band, ASpKitB.shz_munch_band, ASpPres.shz0_munchA, used by their names;
      built over     copies of the published, unplaced texts (ASpPres         , ASpKit         , ASpKitB         ) until
            places them: PROVISIONAL until then (    ) *)

  (** the repeat head (A_tr_R.v:71, r2 target_run+0x534 .. +0x5b8): rep -> slot 432; __asan_memset(&V.pc, 0, 632); V's fields
      from the slots (r2: the config pointer from slot 288); tramp_alloc_count -> V.alloc_base; __asan_memset(&ihdr, 0, 48);
      dsl_zalloc(V, 8192). r2 slot runs (ASpFrame): run 3 at s1 + 240, run 4 at s1 + 368 with the rep slot (run 4's 9th)
      cut out. The ihdr's 64-byte hull is [d_ihdr, d_ihdr + 64) (d_ihdr is 64-aligned on r2; 11-15 wrote its own as a
      literal) *)
  Lemma A_tr_Rpre : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE rep ab : Z) (s : trslotsA)
      (r0 bits : word) (j0 j1 ih : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    (* the frame: the slot runs 3 and 4, the rep slot written *)
    HIGHMEM_LO + 4096 <= ac_sp F -> ac_sp F <= ac_s1 F -> ac_s1 F + 512 <= 2^47 -> rng RNG (ac_s1 F) 512 ->
    rw_cells psegs m (ac_s1 F + 240) (wcells (slotsA_run3 s)) ->
    rw_cells psegs m (ac_s1 F + 368) (firstn 8 (wcells (slotsA_run4 s))) -> rw_cells psegs m (ac_s1 F + 432) [C8 r0] ->
    rw_cells psegs m (ac_s1 F + 440) (skipn 9 (wcells (slotsA_run4 s))) ->
    ta_vpc s = V_A F + 16 -> ta_ihdr s = AddrAU.d_ihdr ->
    0 <= rep < 2^64 -> 0 <= ta_pay s < 2^64 -> 0 <= ta_pay_len s < 2^64 -> 0 <= ta_cfg s < 2^64 -> 0 <= ta_cfg_len s < 2^64 ->
    0 <= ta_repeats s < 2^31 -> 0 <= ta_terse s < 2^31 -> 0 <= ta_step_max s < 2^64 -> 0 <= ta_rng s < 2^64 ->
    0 <= ta_fnvb s < 2^64 -> 0 <= ab < 2^31 ->
    (* V: 648 bytes of anything, zero shadow, its 64-aligned hull's shadow writable *)
    AddrAU.img_hi <= V_A F -> V_A F + 648 <= ac_sp F - 4096 -> V_A F mod 8 = 0 -> amem_rng (V_A F) 656 -> rng RNG (V_A F) 648 ->
    rw_cells psegs m (V_A F) [CB 16 j0; CB 632 j1] -> shz0 psegs m (V_A F) 648 ->
    shw psegs m (vhullA_lo (V_A F)) (vhullA_hi (V_A F) - vhullA_lo (V_A F)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (V_A F + 16) 632 ->
    (* ihdr, the     counter *)
    rw_cells psegs m AddrAU.d_ihdr [CB 48 ih] -> shz0 psegs m AddrAU.d_ihdr 48 -> shw psegs m AddrAU.d_ihdr 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrAU.d_ihdr 48 ->
    rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
    (* memset's environment *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    stk_shz0 psegs m (ac_sp F) 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (ac_sp F - 4096) 4096 ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (ac_sp F - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       VAT psegs m' (V_A F) (fresh_vmcA s ab) ->
       rw_cells psegs m' (ac_s1 F + 240) (wcells (slotsA_run3 s)) ->
       rw_cells psegs m' (ac_s1 F + 368) (firstn 8 (wcells (slotsA_run4 s))) ->
       rw_cells psegs m' (ac_s1 F + 432) [C8 (Z_to_bv 64 rep)] ->
       rw_cells psegs m' (ac_s1 F + 440) (skipn 9 (wcells (slotsA_run4 s))) ->
       rw_cells psegs m' AddrAU.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
       rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
       munch (rpre_ws (V_A F) (ac_s1 F) (ac_sp F)) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk_shz0 psegs m' (ac_sp F) 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m' (ac_sp F - 4096) 4096 ->
       evtF psegs RNG Q
         (MS (lregsA F SPE (Z_to_bv 64 A_TR_RZ1) y5 y6 y7 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 8192) y12 y13 y14 y15 y16 y17
                     x18 x19 x20 x22 x25 y28 y29 y30 y31)
             FR (Z_to_bv 64 A_TR_ZALLOC) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 rep) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                         FR (Z_to_bv 64 ASpFrags.A_TR_REP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros HSP SS1 S1B RS SL3 SLP SLR SLS EVPC EIH RR P1 P2 P3 CL P4 P5 P6 P7 P8 AB VI VSP V8 AV RV VC SZV VHW WSV
      IHC SZI IHW WSI AEF RT MI SZS MAPS RIMG RSTK K.
    unfold lregsA in *.
    cbn [wcells slotsA_run3 slotsA_run4 firstn skipn map] in SL3, SLP, SLS. rewrite EVPC, EIH in SL3.
    pose proof (munch_refl (rpre_ws (V_A F) (ac_s1 F) (ac_sp F)) m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* rt_cellsA's munch lemma (r2: the whole rw image) excludes the ihdr window: the same windows without it *)
    pose proof (munch_refl [(ac_s1 F + 432, ac_s1 F + 440); (V_A F, V_A F + 648); (ac_sp F - 4096, ac_sp F);
                            (shadow_of (ac_sp F - 4096), shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096))] m)
      as MU2.
    unfold rpre_ws, ASpFrags.A_TR_REP, A_TR_RZ1, A_TR_ZALLOC, PAEF_BLOCK in *.
    (* memset(V + 16, 632)'s premises, at m, then across the rep store *)
    apply (proj1 (Startup_kit.rw_cells_app psegs m (V_A F) [CB 16 j0] [CB 632 j1])) in VC. destruct VC as [V0 V1].
    cbn [cells_size csize Nat.add] in V1. replace (V_A F + Z.of_nat 16) with (V_A F + 16) in V1 by lia.
    assert (SZ16 : shz psegs m (V_A F + 16) 632).
    { apply shz0_shz; [lia| lia|]. eapply shz0_sub; [| | | | | exact SZV]; lia. }
    assert (AW16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m (V_A F + 16) 632).
    { split; [clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in *; destruct AV as [AV|AV]; [left| right]; lia|].
      split; [lia|]. exists (vhullA_lo (V_A F)), (vhullA_hi (V_A F)).
      unfold vhullA_lo, vhullA_hi, VSIZE in *.
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. exact VHW. }
    clear SZV VHW.
    (* the bands, as lia sees them *)
    (* the stack's shadow window lies in HighMem's shadow: above every low address's shadow (d_ihdr's among them) *)
    assert (SHW : HIGHMEM_LO / 8 + SHB <= shadow_of (ac_sp F - 4096)
                  /\ shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) <= HIGHMEM_LO).
    { clear - HSP SS1 S1B. unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    let v := eval vm_compute in (HIGHMEM_LO / 8 + SHB) in change (HIGHMEM_LO / 8 + SHB) with v in SHW1.
    assert (VR2 : V_A F + 656 <= SHB \/ HIGHMEM_LO <= V_A F /\ V_A F + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in HSP, SHW2, VR2.
    pose proof (munch_refl [(ac_s1 F + 432, ac_s1 F + 440)] m) as MUs.
    (* sd a0,432(s1) ; li a2,632 ; ld a0,256(s1) ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (HAs : Forall (fun iv : Z * Z => amem_rng (fst iv) (snd iv - fst iv)) [(ac_s1 F + 432, ac_s1 F + 440)])
        by (constructor; [cbn; unfold amem_rng, HIGHMEM_LO; right; lia| constructor]);
      assert (SZ16k : shz psegs mk (V_A F + 16) 632)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.shz_munch_band; [exact SZ16| exact MUs| exact HAs| lia| lia| lia]);
      assert (SZSk : stk_shz0 psegs mk (ac_sp F) 4096)
        by (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shz0_munch_band; [exact SZS| exact MUs| exact HAs| lia| lia| lia]);
      assert (RTk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mk)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUs| exact WM|];
            intros x Hx; cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mk (ac_sp F - 4096) 4096)
        by (intros x Hx; rewrite MUs; [apply MAPS; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AW16k : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win mk (V_A F + 16) 632)
        by (destruct AW16 as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM])
    end.
    clear MUs HAs SZ16 SZS MAPS AW16.
    call (memsetA_spec_r2 RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (ac_sp F) (V_A F + 16) 0 632 j1).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZ16k| exact AW16k]
         | |- 0 < _ -> _ => intros _; exact WSV
         | |- rw_cells _ _ _ _ => exact V1
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTk
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RV| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    (* V: [16 bytes; 632 zeros] = the zero record over the old prog / prog_len *)
    assert (VZ : VAT psegs m1 (V_A F) (vzero_tail (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (firstn 8 j0))
                                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (skipn 8 j0))
                                                  (repeat (Z_to_bv 8 0) 64))).
    { apply vzero_recastA. apply (proj2 (Startup_kit.rw_cells_app psegs m1 (V_A F) [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
      split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (V_A F + Z.of_nat 16) with (V_A F + 16) by lia. exact PC. }
    clear V0 PC. unfold vzero_tail in VZ. vat_open VZ.
    pose proof (munch_refl [(V_A F, V_A F + 648)] m1) as MUv.
    (* ld 296 ; sd 0 ; ld 304 ; sd 8 ; ld 288 ; sd 40 ; ld 328 ; sd 48 ; ld 280 ; sw 56 ; ld 272 ; sw 60 ; ld 264 ; sd 64 ;
       li 3 ; sw 116 ; ld 472 ; sd 160 ; ld 312 ; sd 168 *)
    do 5 zstep. do 5 zstep. do 5 zstep. do 5 zstep.
    (* jal tramp_alloc_count *)
    zstep.
    eapply evtF_cut;
      [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_count_spec_r2_proof.A_aef_count_spec_r2_proof RNG);
       [exact AEF| lia| exact RIMG]|].
    cbv beta. intros ms' ->.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* sw a0,140(s10) ; li a2,48 ; ld a0,336(s1) ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep. zstep.
    (* memset(&ihdr, 48)'s premises at the memory after V's stores *)
    assert (HAv : Forall (fun iv : Z * Z => amem_rng (fst iv) (snd iv - fst iv)) [(V_A F, V_A F + 648)]).
    { constructor; [| constructor]. cbn [fst snd]. unfold amem_rng, SHB, HIGHMEM_LO.
      destruct VR2 as [VR2|VR2]; [left| right]; lia. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZIk2 : shz psegs mk AddrAU.d_ihdr 48)
        by (apply shz0_shz; [lia| lia|]; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact SZI| exact MU|];
            let v := eval vm_compute in (shadow_of AddrAU.d_ihdr) in change (shadow_of AddrAU.d_ihdr) with v;
            let w := eval vm_compute in (Z.of_nat (nshz AddrAU.d_ihdr 48)) in change (Z.of_nat (nshz AddrAU.d_ihdr 48)) with w;
            cbn [disjoint_from]; repeat split; lia);
      assert (SZSk2 : stk_shz0 psegs mk (ac_sp F) 4096)
        by (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shz0_munch_band; [exact PC0| exact MUv| exact HAv| lia| lia| lia]);
      assert (RTk2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mk)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU2| exact WM|];
            intros xx Hx; cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mk (ac_sp F - 4096) 4096)
        by (intros xx Hx; rewrite MUv; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AWIk2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win mk AddrAU.d_ihdr 48)
        by (split; [unfold amem_rng, SHB; left; lia|]; split; [lia|];
            exists AddrAU.d_ihdr, (AddrAU.d_ihdr + 64); split; [reflexivity|]; split; [reflexivity|]; split; [lia|];
            split; [lia|];
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs; unfold shw in *;
            eapply wr_at_transport; [exact IHW| exact WM])
    end.
    clear SZ16k SZSk RTk MAPk AW16k MUv MU2 HAv PC0 POST.
    call (memsetA_spec_r2 RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (ac_sp F) AddrAU.d_ihdr 0 48 ih).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZIk2| exact AWIk2]
         | |- 0 < _ -> _ => intros _; exact WSI
         | |- rw_cells _ _ _ _ => exact IHC
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTk2
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk2
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk2
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RIMG| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    (* lui a1,0x2 ; mv a0,s10 ; jal dsl_zalloc *)
    zstep. zstep. zstep.
    eapply K; try eassumption.
    all: first [ (unfold fresh_vmcA; vat_close; exact VZ)
               | lazymatch goal with |- rw_cells _ _ ?A [CB _ (repeat _ _)] =>
                   match goal with H : rw_cells _ _ A [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) _)] |- _ =>
                     exact H end end
               | (cbn [wcells slotsA_run3 slotsA_run4 firstn skipn map]; rewrite ?EVPC, ?EIH; eassumption) ].
  Qed.

  (** blocks 1 .. 3 (A_tr_R.v:247): back from dsl_zalloc with a0 = q (the block, or 0): the static sc_k := q through its base
      slot, then the next dsl_zalloc(V, n') *)
  Lemma A_tr_Rblk : forall (k : Z) (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE q : Z) (w : word)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 : word),
    k = 1 \/ k = 2 \/ k = 3 ->
    0 <= ac_s1 F -> ac_s1 F + 512 <= 2^47 -> rng RNG (ac_s1 F) 512 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rw_cells psegs m (ac_s1 F + 408) [C8 (Z_to_bv 64 A_SCW_BASE); C8 (Z_to_bv 64 A_SCD_BASE); C8 (Z_to_bv 64 A_SCO_BASE)] ->
    rw_cells psegs m (ac_s1 F + 440) [C8 (Z_to_bv 64 A_SCI_BASE)] ->
    rw_cells psegs m (sc_of k) [C8 w] -> mem_inv psegs m ->
    (forall (m' : word -> option byte),
       rw_cells psegs m' (sc_of k) [C8 (Z_to_bv 64 q)] ->
       munch [(sc_of k, sc_of k + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q
         (MS (lregsA F SPE (Z_to_bv 64 (if k =? 1 then A_TR_RZ2 else if k =? 2 then A_TR_RZ3 else A_TR_RZ4)) y5 y6 y7 (Z_to_bv 64 (V_A F))
                     (Z_to_bv 64 (if k =? 1 then 16384 else 32768)) y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31)
             FR (Z_to_bv 64 A_TR_ZALLOC) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregsA F SPE y1 y5 y6 y7 (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31)
                         FR (Z_to_bv 64 (if k =? 1 then A_TR_RZ1 else if k =? 2 then A_TR_RZ2 else A_TR_RZ3)) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros HK S10 S1B RS RIMG SLB SLI CW MI K. unfold lregsA in *.
    pose proof sc_bases as (B1 & B2 & B3 & B4).
    unfold sc_of, A_TR_RZ1, A_TR_RZ2, A_TR_RZ3, A_TR_RZ4, A_TR_ZALLOC, A_SCW_BASE, A_SCD_BASE, A_SCO_BASE, A_SCI_BASE in *.
    destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb] in *.
    all: lazymatch type of CW with rw_cells _ _ ?A _ => pose proof (munch_refl [(A, A + 8)] m) as MU end.
    all: pose proof (wmono_refl psegs m) as WM.
    (* ld a1,<slot>(s1) ; sd a0,<off>(a1) ; lui a1,<n'> ; mv a0,s10 ; jal dsl_zalloc *)
    all: zstep; zstep; zstep; zstep; zstep.
    all: eapply K; eassumption.
  Qed.

  (** block 4 (A_tr_R.v:284): back from the fourth dsl_zalloc: sc_win := q, and the first loop test on V's pc against prog_len *)
  Lemma A_tr_R4 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE q : Z) (v : vmc) (w : word)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 : word),
    0 <= ac_s1 F -> ac_s1 F + 512 <= 2^47 -> rng RNG (ac_s1 F) 512 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    AddrAU.img_hi <= V_A F -> V_A F + VSIZE <= 2^47 -> VAT psegs m (V_A F) v -> vmc_wf v -> rng RNG (V_A F) VSIZE ->
    rw_cells psegs m (ac_s1 F + 408) [C8 (Z_to_bv 64 A_SCW_BASE); C8 (Z_to_bv 64 A_SCD_BASE); C8 (Z_to_bv 64 A_SCO_BASE)] ->
    rw_cells psegs m AddrAU.d_sc_win [C8 w] -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (z13 : word),
       rw_cells psegs m' AddrAU.d_sc_win [C8 (Z_to_bv 64 q)] -> VAT psegs m' (V_A F) v ->
       munch [(AddrAU.d_sc_win, AddrAU.d_sc_win + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q
         (MS (lregsA F SPE y1 y5 y6 y7 (Z_to_bv 64 q) (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_pc v)) z13
                     y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31)
             FR (Z_to_bv 64 (if mv_pc v <? mv_prog_len v then ASpFrags.A_TR_LOOP else ASpFrags.A_TR_TD)) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregsA F SPE y1 y5 y6 y7 (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31)
                         FR (Z_to_bv 64 A_TR_RZ4) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros S10 S1B RS RIMG VI VS1 V0 WF RV SLB CW MI K. unfold lregsA in *. unfold VSIZE in *.
    pose proof sc_bases as (B1 & B2 & B3 & B4).
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. unfold zu64 in Rpc, Rpl.
    unfold A_TR_RZ4, ASpFrags.A_TR_LOOP, ASpFrags.A_TR_TD, A_SCW_BASE, A_SCD_BASE, A_SCO_BASE in *.
    pose proof (munch_refl [(AddrAU.d_sc_win, AddrAU.d_sc_win + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V0.
    (* ld a1,8(s10) ; ld a2,16(s10) ; ld a3,408(s1) ; sd a0,1264(a3) ; bltu a2,a1 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_prog_len v)) as [LT|GE].
    - brF_t Br. clear Br. eapply K; [eassumption| vat_close; exact V0| exact MU| exact WM| eassumption].
    - brF_f Br. clear Br. zstep. eapply K; [eassumption| vat_close; exact V0| exact MU| exact WM| eassumption].
  Qed.
End TrR.

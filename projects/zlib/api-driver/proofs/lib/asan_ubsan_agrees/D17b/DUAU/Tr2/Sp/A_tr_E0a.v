(*                        (row AU_S09_E,     ; module D17b.DUAU.Tr2.Sp.A_tr_E0a,               row 353; api r2         , ASAN+UBSAN pin          =                                  ,
   lps         ): the r2 ASan+UBSan dsl_end WALK of segment AU_S09_E's frag_E0a_stmtA (target_run+0x3b38 -> +0x3b6c), over the
   r2 AU vocabulary D17b/DUAU/Tr2/{ArmStmtA, ASpInv (lregsA), ASpFrame (A_SC*_BASE, sc_bases), ASpFrags (A_TR_END, A_TR_REL),
   ShadowA, StackA, LayoutA, D6A/{RtCellsA, Callee6a, CalleeF6a}, Sp/A_hclearA} (     ), the AU kit ports D17b/DUAU/Tr2/Sp/
   {ASpKit, ASpKitB} (           ,                    ; NOT yet published: this text waits for them) and the AU site
   sites/au/memsetA_spec_r2 (           ,         ; a Section Hypothesis, R3). Route: the 11-15 ASan+UBSan walk
         D17b/Both/DUA/Sp/A_tr_E0a.v (0 replay lines), same steps. The r2 AU code (read off the pin; symbol + offset):
     target_run+0x3b38  ld a0,408(s1) ; sd zero,1264(a0)   (sc_win := NULL: slot ta_scw, A_SCW_BASE + 1264 = d_sc_win)
     target_run+0x3b40  ld a0,416(s1) ; sd zero,1240(a0)   (sc_dict)
     target_run+0x3b48  ld a0,424(s1) ; sd zero,1216(a0)   (sc_out)
     target_run+0x3b50  ld a0,440(s1) ; sd zero,1192(a0)   (sc_in; slot 432 = ta_rep is skipped)
     target_run+0x3b58  auipc a0 ; add a0 (= d_ihdr) ; li a2,48 ; li a1,0 ; jal __asan_memset, ra target_run+0x3b6c (A_TR_REL)
   r2 changes against the 11-15 walk: the four scratch bases are slots 408, 416, 424, 440 (11-15 both: 264 .. 288, contiguous),
   stored through with the offsets 1264, 1240, 1216, 1192; the register file is lregsA (F : actxA); the image range is
   AddrAU.img_lo .. img_hi by name. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKit ASpKitB A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation actxA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA.
Local Notation ac_s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1.
Local Notation ac_sp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp.
Local Notation lregsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA.
Local Notation A_TR_END := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_END.
Local Notation A_TR_REL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_REL.

(** what dsl_end writes: the four scratch statics, ihdr, memset's stack window and its shadow (11-15 e0a_ws) *)
Definition e0a_wsA (SP : Z) : list (Z * Z) :=
  [(AddrAU.d_sc_win, AddrAU.d_sc_win + 8); (AddrAU.d_sc_dict, AddrAU.d_sc_dict + 8); (AddrAU.d_sc_out, AddrAU.d_sc_out + 8);
   (AddrAU.d_sc_in, AddrAU.d_sc_in + 8); (AddrAU.d_ihdr, AddrAU.d_ihdr + 48); (SP - 4096, SP);
   (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))].

Section TrE0a.
  Context {rc : runConstT}.
  Hypothesis MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.

  Lemma A_tr_E0a : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (rep w1 w2 w3 w4 : word)
      (junk : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ac_sp F <= ac_s1 F -> ac_s1 F + 504 <= 2^47 -> rng RNG (ac_s1 F) 504 ->
    rw_cells psegs m (ac_s1 F + 408)
      [C8 (Z_to_bv 64 A_SCW_BASE); C8 (Z_to_bv 64 A_SCD_BASE); C8 (Z_to_bv 64 A_SCO_BASE); C8 rep; C8 (Z_to_bv 64 A_SCI_BASE)] ->
    rw_cells psegs m AddrAU.d_sc_win [C8 w1] -> rw_cells psegs m AddrAU.d_sc_dict [C8 w2] ->
    rw_cells psegs m AddrAU.d_sc_out [C8 w3] -> rw_cells psegs m AddrAU.d_sc_in [C8 w4] ->
    rw_cells psegs m AddrAU.d_ihdr [CB 48 junk] -> shz psegs m AddrAU.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m AddrAU.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    HIGHMEM_LO <= ac_sp F - 4096 -> stk_shz0 psegs m (ac_sp F) 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (ac_sp F - 4096) 4096 ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (ac_sp F - 4096) 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrAU.d_ihdr 48 ->
    (forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' AddrAU.d_sc_win [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' AddrAU.d_sc_dict [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' AddrAU.d_sc_out [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' AddrAU.d_sc_in [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' AddrAU.d_ihdr [CB 48 (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 48)] ->
       munch (e0a_wsA (ac_sp F)) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk_shz0 psegs m' (ac_sp F) 4096 ->
       evtF psegs RNG Q (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31)
                           FR (Z_to_bv 64 A_TR_REL) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                         FR (Z_to_bv 64 A_TR_END) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SS1 S1B RS SLB C1 C2 C3 C4 CI SZI AWI RT MI HSP SZS MAPS RIMG RSTK WSR K. unfold lregsA in *.
    pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    pose proof sc_bases as (B1 & B2 & B3 & B4).
    pose proof (munch_refl (e0a_wsA (ac_sp F)) m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(AddrAU.d_sc_win, AddrAU.d_sc_win + 8); (AddrAU.d_sc_dict, AddrAU.d_sc_dict + 8);
                            (AddrAU.d_sc_out, AddrAU.d_sc_out + 8); (AddrAU.d_sc_in, AddrAU.d_sc_in + 8)] m) as MUs.
    unfold e0a_wsA, A_TR_END, A_TR_REL, A_SCW_BASE, A_SCD_BASE, A_SCO_BASE, A_SCI_BASE in *.
    (* ld a0,408(s1) ; sd zero,1264(a0) ; .. ; ld a0,440(s1) ; sd zero,1192(a0) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* auipc ; add a0 = &ihdr ; li a2,48 ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep. zstep.
    (* memset's premises at the memory after the four stores *)
    (* the step engine names the memory after the four stores m1 (MUs : munch .. m m1); one assert per sentence *)
    assert (HAs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_amem
                    [(AddrAU.d_sc_win, AddrAU.d_sc_win + 8); (AddrAU.d_sc_dict, AddrAU.d_sc_dict + 8);
                     (AddrAU.d_sc_out, AddrAU.d_sc_out + 8); (AddrAU.d_sc_in, AddrAU.d_sc_in + 8)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_amem.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; unfold amem_rng, SHB; lia. }
    assert (SZIk : shz psegs m1 AddrAU.d_ihdr 48)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.shz_munch_band; [exact SZI| exact MUs| exact HAs| lia| lia| lia]).
    assert (SZSk : stk_shz0 psegs m1 (ac_sp F) 4096)
      by (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shz0_munch_band;
          [exact SZS| exact MUs| exact HAs| lia| lia| lia]).
    assert (RTk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUs| exact WM|];
          intros x Hx; cbn [outside]; repeat split; try exact I; lia).
    assert (MAPk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m1 (ac_sp F - 4096) 4096)
      by (intros x Hx; rewrite MUs; [apply MAPS; exact Hx| cbn [outside]; repeat split; try exact I; lia]).
    assert (AWIk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m1 AddrAU.d_ihdr 48).
    { destruct AWI as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7). split; [exact A1|]. split; [exact A2|].
      exists RLO, RHI. repeat (split; [assumption|]).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
      eapply wr_at_transport; [exact A7| exact WM]. }
    clear MUs HAs.
    assert (SHL : AddrAU.img_hi <= shadow_of (ac_sp F - 4096))
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos (ac_sp F - 4096) (2 ^ 3)); lia).
    call (MSET RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (ac_sp F) AddrAU.d_ihdr 0 48 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZIk| exact AWIk]
         | |- 0 < _ -> _ => intros _; exact WSR
         | |- rw_cells _ _ _ _ => exact CI
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTk
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RIMG| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    eapply K; try eassumption.
    all: match goal with H : rw_cells _ _ _ [CB _ (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) _)] |- _ => exact H end.
  Qed.
End TrE0a.

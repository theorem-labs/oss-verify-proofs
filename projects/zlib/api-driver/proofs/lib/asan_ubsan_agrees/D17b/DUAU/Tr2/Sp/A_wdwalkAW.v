(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*        (                ), seat of             ,             the WALK part of the both twin of                   
   under the split by name: want_def's walk (my laid A_wdsegAW's segments) packaged at the stack level for the site
   proof A_wdsiteAW, RE-STATED on the both image in the shapes of b6's laid A_wantinfWA.v (want_inf has the same new
   shape). The non-walk part (the five choices' definitions, the frame, wd_retA) is A_wdwalkA.v.
   What the both code changes against the ASan text:
   - the create path CALLS new_stream(V) (ASan: dsl_zalloc(V, 112), then three inline hook stores): wd_missA ends at
     new_stream's entry, wd_nullA starts at its return, and the ASan text's wd_hooksA is NOT CARRIED (the hooks are
     new_stream's,        's A_newstreamSA);
   - the five choices are five dsl_u8 CALLS (ASan: inlined reads): wd_choiceA applies the callee's contract (seat
     s5's dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof) five times at sp - 96, so it takes the free stack, the separation of V and of the
     program from it, and the shadow base, and hands the free stack and the shadow base on, as b6's wi_choiceA does;
     it starts at new_stream's return with a0 = q, q <> 0;
   - wb is in s3 and the level in s4 (ASan: level in s3, wb in s4): wd_rcbadA, wd_putA;
   - UBSan tests hn's alignment before `*hn = n`: wd_hitNA and wd_putNA take hn mod 8 = 0 (as wdA_w2 / wdA_c4 do).
   [wd_enterA]: the prologue, at dsl_hget's entry (V, K_DEF, &n);
   [wd_hit0A] / [wd_hitNA]: dsl_hget found the slot: return its pointer, after *hn = n when hn != NULL;
   [wd_missA]: not found: at new_stream's entry (V);
   [wd_nullA]: new_stream refused: return 0;
   [wd_choiceA]: new_stream gave q: the five dsl_u8 calls, at deflateInit2_'s entry (q, level, 8, wb, ml, st,
     the version string, 112);
   (deflateInit2_ returned: A_wdsegAW.wdA_c2, at dsl_note's entry)
   [wd_rcbadA] / [wd_putA]: dsl_note returned; rc != Z_OK: return 0; rc = Z_OK: at dsl_hput's entry (V, 3, q, wb + 64);
   [wd_put0A] / [wd_putNA]: dsl_hput returned: return q, after *hn = n when hn != NULL. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.   (* image-free: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_wdsegA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_wdsegAW.
   (* dsl_u8_specA: the callee's statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
(* the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_wdwalkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.

(* the names of a dsl_u8 call's post, after the `call` tactic *)
Local Ltac wd_after V' PB' ST' SHB' SZV' SZP' MI' :=
  rename PC into V'; rename PC0 into PB'; rename PC1 into ST'; rename PC2 into SHB'; rename PC3 into SZV';
  rename POST into SZP';
  match goal with H : mem_inv psegs ?mm |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into MI' end.

Section WantDefW.
  Context {rc : runConstT}.
  Variables (RNG : footprint)
            (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis FSTK : rng RNG lo (sp - lo).

  (* the non-walk half's names at this section's variables (the split by name closed their section in A_wdwalkA) *)
  #[local] Abbreviation wd_frameW := (A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp).
  #[local] Abbreviation wd_retA :=
    (A_wdwalkA.wd_retA x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp lo).
  #[local] Abbreviation wd_frng := (A_wdwalkA.wd_frng RNG sp lo LO FSTK).
  #[local] Abbreviation wd_frame_n := (A_wdwalkA.wd_frame_n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp).
  #[local] Abbreviation wd_keep_above := (A_wdwalkA.wd_keep_above x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp lo).

  (** the epilogue from + 0x1dc: a0 = s1 ; the ten restores ; ret *)
  Lemma wd_epiA : forall (Q : machine_state -> Prop) (m : mem) (nloc : word) (res : Z)
      (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -96) -> wd_frameW m nloc ->
    wd_retA Q m res y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegs RNG Q (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 y8 (wz res) y10 y11 y12 y13 y14 y15 y16 y17
                              y18 y19 y20 y21 y22 y23 y24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz A_WD_RET) fc None m (seg_rom psegs)).
  Proof.
    intros Q m nloc res y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y28 y29 y30 y31
           ST [j0 FR] K.
    pose proof (@ATOP_lo rc) as AL.
    eapply (wdA_ret F fc sp Q RNG m j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24); [lia| lia| exact FR| exact wd_frng|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply K.
    pose proof (stk_release psegs m lo (sp + -96) _ ST FR ltac:(lia)) as X.
    unfold wd_frameA in X. cbn [cells_size csize Nat.add] in X. replace (sp + -96 + Z.of_nat 96) with sp in X by lia.
    exact X.
  Qed.

  (** [wd_enterA]: the prologue; at dsl_hget's entry with (V, K_DEF, &n), the local n zeroed *)
  Lemma wd_enterA : forall (Q : machine_state -> Prop) (m : mem)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m -> shbase_ok psegs m ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall (m' : mem),
       munch [(sp + -96, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -96) ->
       wd_frameW m' (wz 0) -> shbase_ok psegs m' ->
       evtF psegs RNG Q
         (MS (mkR (wz A_WD_RET_HGET) (wz (sp + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) (wz 3) (wz (sp + -88))
                  x13 x14 x15 x16 x17 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
             F (wz AddrAU.f_dsl_hget) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_WD) fc None m (seg_rom psegs)).
  Proof.
    intros Q m x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI SHB0 RIMG K.
    pose proof (@ATOP_lo rc) as AL.
    destruct (stk_carve psegs m lo sp 96 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 96) with 96 in ST1, FRj.
    replace (sp - 96) with (sp + -96) in ST1, FRj by lia.
    pose proof (rw_cells_split_CB psegs m (sp + -96) [] 96 junk [] [8%nat; 8%nat; 80%nat] FRj eq_refl) as FR3.
    cbn [app mk_CB_cells] in FR3.
    eapply (wdA_w1 F fc sp vA Q RNG m hn); [lia| lia| exact MI| exact SHB0| exact FR3| exact wd_frng| exact RIMG|].
    intros m' MU WM MI' SHB' FR' y10.
    apply K; try assumption.
    - eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - eexists. exact FR'.
  Qed.

  (** [wd_hit0A]: dsl_hget found the stream pv ; hn = NULL: return pv *)
  Lemma wd_hit0A : forall (Q : machine_state -> Prop) (m : mem) (pv : Z) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn = 0 -> 0 < pv < 2^64 ->
    stk psegs m lo (sp + -96) -> wd_frameW m nloc -> mem_inv psegs m ->
    wd_retA Q m pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_HGET)) fc None m (seg_rom psegs)).
  Proof.
    intros Q m pv nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 H0 PVR ST FW MI K.
    pose proof (@ATOP_lo rc) as AL. pose proof FW as [j0 FR].
    pose proof (wd_frame_n m j0 nloc FR) as NC. rewrite <- (MState.Z_to_bv_bv_unsigned nloc) in NC.
    pose proof (bv_unsigned_in_range 64 nloc) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64) with (2 ^ 64) in NR.
    eapply (wdA_w2 F fc sp vA Q RNG m pv hn (bv_unsigned nloc) (wz 0)); [lia| lia| lia| lia| exact MI| exact NC
      | exact wd_frng| intros _ HN; lia| intros E0; lia| | intros _ HN; lia].
    intros _ _. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

  (** [wd_hitNA]: dsl_hget found the stream pv ; hn != NULL: the alignment test of hn, *hn = n (its shadow check),
      return pv *)
  Lemma wd_hitNA : forall (Q : machine_state -> Prop) (m : mem) (pv : Z) (nloc hv : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn <> 0 -> 0 < pv < 2^64 -> sp <= hn -> hn + 8 <= 2 ^ 47 -> hn mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hv] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -96) -> wd_frameW m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(hn, hn + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 nloc] ->
       wd_retA Q m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HGET)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m pv nloc hv y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HN PVR HL HH H8 HC HS RH RS ST FW MI K.
    pose proof (@ATOP_lo rc) as AL. pose proof FW as [j0 FR].
    pose proof (wd_frame_n m j0 nloc FR) as NC. rewrite <- (MState.Z_to_bv_bv_unsigned nloc) in NC.
    pose proof (bv_unsigned_in_range 64 nloc) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64) with (2 ^ 64) in NR.
    assert (SHL : Z.shiftr hn 3 + SHB + 1 <= sp - 96).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    eapply (wdA_w2 F fc sp vA Q RNG m pv hn (bv_unsigned nloc) hv); [lia| lia| lia| lia| exact MI| exact NC
      | exact wd_frng| intros _ _; exact (conj HL (conj HH (conj H8 (conj HC (conj HS (conj RH (conj RS SHL)))))))
      | intros E0; lia| intros _ H0; lia| ].
    intros _ _ m' MU WM MI' HC' _ y10.
    destruct (wd_keep_above m m' nloc hn 8 ST FW MU WM HL) as [ST' FW'].
    eapply wd_epiA; [exact ST'| exact FW'|]. apply K; [exact MU| exact WM| exact MI'|].
    rewrite MState.Z_to_bv_bv_unsigned in HC'. exact HC'.
  Qed.

  (** [wd_missA]: dsl_hget found nothing: new_stream(V) *)
  Lemma wd_missA : forall (Q : machine_state -> Prop) (m : mem) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    wd_frameW m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NEW) (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz vA) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_new_stream) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HGET)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FW MI K.
    pose proof (@ATOP_lo rc) as AL. pose proof FW as [j0 FR].
    pose proof (wd_frame_n m j0 nloc FR) as NC. rewrite <- (MState.Z_to_bv_bv_unsigned nloc) in NC.
    pose proof (bv_unsigned_in_range 64 nloc) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64) with (2 ^ 64) in NR.
    eapply (wdA_w2 F fc sp vA Q RNG m 0 hn (bv_unsigned nloc) (wz 0)); [lia| lia| lia| lia| exact MI| exact NC
      | exact wd_frng| intros E0; lia| | intros E0; lia| intros E0; lia].
    intros _ y10. eapply wdA_w3. exact K.
  Qed.

  (** [wd_nullA]: new_stream refused (a0 = 0): s1 = 0 ; return 0 *)
  Lemma wd_nullA : forall (Q : machine_state -> Prop) (m : mem) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -96) -> wd_frameW m nloc ->
    wd_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NEW)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FW K.
    pose proof (@ATOP_lo rc) as AL.
    eapply (wdA_w4 F fc sp vA Q RNG m 0); [lia| | intros E0; lia].
    intros _. apply wdA_r0. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

  (** [wd_choiceA]: new_stream gave q: s1 = q ; the five dsl_u8 CALLS (the callee's contract, at sp - 96) with the
      choices' arithmetic between them (A_wdsegAW.wdA_u1 .. wdA_u5) ; deflateInit2_'s call (wdA_c1) *)
  Lemma wd_choiceA : forall (Q : machine_state -> Prop) (m : mem) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (P : list byte) (q : Z)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    0 < q < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v P -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -96) -> lo + 112 <= sp ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v))) ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 16, vA + 24); (sp + -96 - 16, sp + -96)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_v5 v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp + -96) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_DI) (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz q) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_lv v P)) (wz 8)
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_wb v P)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_ml v P)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_st v P)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__43) (wz 112)
                  (wz vA) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_wb v P)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_lv v P)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_ml v P)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wdA_st v P)) x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  x25 x26 x27 y28 y29 y30 y31)
             F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz q) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NEW)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m v P q y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           QR V PB MI PRE PLP ST LO112 SEPV SEPP SHB0 SZV SZP RV RP VIM FIMG FV FVS FP FPS K.
    assert (LO' : lo + 16 <= sp + -96) by lia.
    assert (SEPV' : sp + -96 <= vA \/ vA + VSIZE <= sp + -96 - 16) by (unfold VSIZE in SEPV |- *; lia).
    assert (FSTK' : rng RNG lo (sp + -96 - lo))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FSTK| lia]).
    pose proof (u8_pre_next vA v P PRE) as PRE1.
    pose proof (u8_pre_next vA _ P PRE1) as PRE2.
    pose proof (u8_pre_next vA _ P PRE2) as PRE3.
    pose proof (u8_pre_next vA _ P PRE3) as PRE4.
    pose proof (u8_val_range v P) as R1. pose proof (u8_val_range (vnx v) P) as R2.
    pose proof (u8_val_range (vnx (vnx v)) P) as R3. pose proof (u8_val_range (vnx (vnx (vnx v))) P) as R4.
    pose proof (u8_val_range (vnx (vnx (vnx (vnx v)))) P) as R5.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp + -96 - 16, sp + -96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* back from new_stream, q <> 0: s1 = q ; the first dsl_u8(V): the level *)
    eapply (wdA_w4 F fc sp vA Q RNG m q); [lia| intros E0; lia|]. intros _.
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -96) vA v P lo);
      [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO'| exact LOA| exact SEPV'| exact SEPP| exact PLP| exact SHB0
      | exact SZV| exact SZP| exact RV| exact RP| exact VIM|].
    wd_after V1 PB1 ST1 SHB1 SZV1 SZP1 MI1.
    eapply (wdA_u1 F fc sp vA Q RNG _ (u8_val v P)); [exact R1|]. intros w11 w12.
    (* the second: the window base's choice *)
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -96) vA (vnx v) P lo);
      [exact V1| exact PB1| exact MI1| exact PRE1| exact ST1| exact LO'| exact LOA| exact SEPV'| exact SEPP| exact PLP
      | exact SHB1| exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    wd_after V2 PB2 ST2 SHB2 SZV2 SZP2 MI2.
    eapply (wdA_u2 F fc sp vA Q RNG _ (u8_val (vnx v) P)); [exact R2|].
    (* the third: the wrap, and the window bits *)
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -96) vA (vnx (vnx v)) P lo);
      [exact V2| exact PB2| exact MI2| exact PRE2| exact ST2| exact LO'| exact LOA| exact SEPV'| exact SEPP| exact PLP
      | exact SHB2| exact SZV2| exact SZP2| exact RV| exact RP| exact VIM|].
    wd_after V3 PB3 ST3 SHB3 SZV3 SZP3 MI3.
    pose proof (Z.mod_pos_bound (u8_val (vnx v) P) 8 ltac:(lia)) as BS.
    eapply (wdA_u3 F fc sp vA Q RNG _ (u8_val (vnx (vnx v)) P) (u8_val (vnx v) P mod 8) (u8_val v P mod 11));
      [exact R3| exact BS| exact MI3| exact FIMG|]. intros t11 t12.
    (* the fourth: memLevel *)
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -96) vA (vnx (vnx (vnx v))) P lo);
      [exact V3| exact PB3| exact MI3| exact PRE3| exact ST3| exact LO'| exact LOA| exact SEPV'| exact SEPP| exact PLP
      | exact SHB3| exact SZV3| exact SZP3| exact RV| exact RP| exact VIM|].
    wd_after V4 PB4 ST4 SHB4 SZV4 SZP4 MI4.
    eapply (wdA_u4 F fc sp vA Q RNG _ (u8_val (vnx (vnx (vnx v))) P)); [exact R4|]. intros r11 r12.
    (* the fifth: strategy *)
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -96) vA (vnx (vnx (vnx (vnx v)))) P lo);
      [exact V4| exact PB4| exact MI4| exact PRE4| exact ST4| exact LO'| exact LOA| exact SEPV'| exact SEPP| exact PLP
      | exact SHB4| exact SZV4| exact SZP4| exact RV| exact RP| exact VIM|].
    wd_after V5 PB5 ST5 SHB5 SZV5 SZP5 MI5.
    pose proof (Z.mod_pos_bound (u8_val (vnx (vnx (vnx v))) P) 9 ltac:(lia)) as MLR.
    eapply (wdA_u5 F fc sp Q RNG _ (u8_val (vnx (vnx (vnx (vnx v)))) P) (u8_val (vnx (vnx (vnx v))) P mod 9 + 1));
      [exact R5| lia|]. intros s10 s11 s12.
    (* deflateInit2_'s call *)
    (*      (         , proof-only): the four wdA_* forms are rewritten in K to the walk's terms by closed equations
       (E1-E4, abstract reflexivity), so neither the eapply nor the Qed converts the wdA_* forms against the walk's terms
       (Qed 7-13.7 s u -> under 0.5 s u); 11-15: apply (wdA_c1 .. (wdA_lv v P) (wdA_wb v P) (wdA_ml v P) (wdA_st v P)) *)
    assert (E1 : wdA_lv v P = u8_val v P mod 11 - 1) by (abstract reflexivity).
    assert (E2 : wdA_wb v P = wbA (u8_val (vnx v) P mod 8) (u8_val (vnx (vnx v)) P mod 3)) by (abstract reflexivity).
    assert (E3 : wdA_ml v P = u8_val (vnx (vnx (vnx v))) P mod 9 + 1) by (abstract reflexivity).
    assert (E4 : wdA_st v P = u8_val (vnx (vnx (vnx (vnx v)))) P mod 5) by (abstract reflexivity).
    rewrite E1, E2, E3, E4 in K.
    eapply (wdA_c1 F fc sp vA Q RNG _ q).
    eapply K; [exact MU| exact WM| exact MI5| exact V5| exact PB5| exact ST5| exact SHB5| exact SZV5| exact SZP5].
  Qed.

  (** [wd_rcbadA]: dsl_note returned, rc != Z_OK: s1 = 0 ; return 0 *)
  Lemma wd_rcbadA : forall (Q : machine_state -> Prop) (m : mem) (q wb : Z) (r nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y28 y29 y30 y31 : word),
    bv_unsigned r <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -96) -> wd_frameW m nloc ->
    wd_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) y20 y21 y22 r (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NOTE)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q wb r nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y28 y29 y30 y31 RN ST FW K.
    pose proof (bv_unsigned_in_range 64 r) as RR. unfold bv_modulus in RR. change (2 ^ Z.of_N 64) with (2 ^ 64) in RR.
    rewrite <- (MState.Z_to_bv_bv_unsigned r).
    eapply (wdA_c3 F fc sp vA Q RNG m q wb (bv_unsigned r)); [lia| intros E0; lia|].
    intros _. apply wdA_r0. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

  (** [wd_putA]: dsl_note returned, rc = Z_OK: s3 = wb + 64 ; dsl_hput(V, K_DEF, q, s3) *)
  Lemma wd_putA : forall (Q : machine_state -> Prop) (m : mem) (q wb : Z)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HPUT) (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz 3) (wz q) (wz (wb + 64))
               y14 y15 y16 y17 (wz vA) (wz (wb + 64)) y20 y21 y22 (wz 0) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) y20 y21 y22 (wz 0) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NOTE)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q wb y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y28 y29 y30 y31 K.
    eapply (wdA_c3 F fc sp vA Q RNG m q wb 0); [lia| intros _; exact K| intros E0; lia].
  Qed.

  (** [wd_put0A]: dsl_hput returned ; hn = NULL: return q *)
  Lemma wd_put0A : forall (Q : machine_state -> Prop) (m : mem) (q n : Z) (nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 : word),
    hn = 0 ->
    stk psegs m lo (sp + -96) -> wd_frameW m nloc -> mem_inv psegs m ->
    wd_retA Q m q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 y21 y22 y23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_HPUT)) fc None m (seg_rom psegs)).
  Proof.
    intros Q m q n nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 H0 ST FW MI K.
    pose proof (@ATOP_lo rc) as AL.
    eapply (wdA_c4 F fc sp vA Q RNG m hn n (wz 0)); [unfold zu64 in Hhn; lia| lia| lia| exact MI| intros HN; lia| | intros HN; lia].
    intros _. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

  (** [wd_putNA]: dsl_hput returned ; hn != NULL: the alignment test of hn, *hn = n (its shadow check), return q *)
  Lemma wd_putNA : forall (Q : machine_state -> Prop) (m : mem) (q n : Z) (nloc hv : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 : word),
    hn <> 0 -> sp <= hn -> hn + 8 <= 2 ^ 47 -> hn mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hv] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -96) -> wd_frameW m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(hn, hn + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] ->
       wd_retA Q m' q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 y21 y22 y23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 y28 y29 y30 y31)
          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HPUT)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q n nloc hv y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31
           HN HL HH H8 HC HS RH RS ST FW MI K.
    pose proof (@ATOP_lo rc) as AL.
    assert (SHL : Z.shiftr hn 3 + SHB + 1 <= sp - 96).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    eapply (wdA_c4 F fc sp vA Q RNG m hn n hv); [unfold zu64 in Hhn; lia| lia| lia| exact MI
      | intros _; exact (conj HL (conj HH (conj H8 (conj HC (conj HS (conj RH (conj RS SHL)))))))| intros H0; lia| ].
    intros _ m' MU WM MI' HC' w10.
    destruct (wd_keep_above m m' nloc hn 8 ST FW MU WM HL) as [ST' FW'].
    eapply wd_epiA; [exact ST'| exact FW'|]. apply K; assumption.
  Qed.
End WantDefW.

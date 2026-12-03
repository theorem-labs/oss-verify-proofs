(*                      (                     ,                    /       ; api r2         , ASAN+UBSAN pin
              , lps         ): D17b/DUAU/Tr2/D6A/Sm6a_0.v = relabel_au r14 (                 , TOOLS         ) of the
   placed ASan                           (        , replay 0), byte for byte the tool's output below this comment. A piece of SmOcc6a's AU closure
   (stack_malloc_occ6a at the AU instance: SpineA SMALLOC / HSM0 / HSM3, C-SER HSM1).
   REVIEW lines decided: DEC 3: FakeStack layout VALUES (stack_size_log 20: class bases 0x9000 + c * 2^20, spans c * 2^20, their
   shadow / 8 forms, the whole FakeStack's shadow length), the same runtime layout on both pins: kept, one
               row each (the DUA rows' reason).
   Complement check (             ;                    over the ASan r2, 11-15 and AU images): 0 hits. LAYOUT-LIT
   (                     ,                 's logic over AddrA / AddrAU): 0 SUSPECT. *)
(*                      (claim               ,                 grant       ; api r2         , ASan pin         , lps
   7706b902): DRAFT of D17b/DUA/Tr2/D6A/Sm6a_0.v = THE r2 PORT of         D17b/D6A/Sm6a_0.v (166 lines, replay count 0).
                  nothing to map;               16 import lines, 17 qualified names. Literals kept: 2147450880 (= r2
   ShadowA.SHB, the shadow base), 11571200 /         (= r2 AFake_iface.FAKESZ and its shadow length), 17592186044416 (= 2^47
   / 8). Waits on AFake_sm0 / AFake_arep / AInstance (           ) and D6A/AFake_sm0gP (C3, FREE). *)
(* reloc14 fdf471ddb969efdfe60c911fff14f7d7 *)
(* mmap-port (A-RT, ASan line,           ): D6A/FrameA.stack_malloc_run6a for class 0 over the heap instance
   (AsanW/AHeapP.AHEAP_P AsanW/AInstance.AHI), bridged once from the evt proof AFake_sm0gP.stack_malloc_0_gP through
          's register-form bridge AUB21/RegsEqv0. The evt run uses the full footprint (FrameA has none); the caller's
   footprint goes back into the heap predicate at the end (arng does not read memory). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AImg AFake_iface AFake_sm0 AFake_arep AHeapP AInstance FsKit ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm0gP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AFI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module AHP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AHeapP.
Module AIN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.
Module G0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm0gP.
Module RE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21.RegsEqv0.

(* ret_ok (a jalr target with bit 0 clear) is a fixed point of the kits' ret_pc (       's AUB21/CkBridgeA) *)
Lemma sm_ret_pc_of_ret_ok : forall ra : word, ret_ok ra -> MState.ret_pc ra = ra.
Proof.
  intros ra H. unfold ret_ok, v_jalr, jalr_tgtZ in H. rewrite Z.add_0_r in H.
  pose proof (bv_unsigned_in_range 64 ra) as B. change (bv_modulus 64) with (2 ^ 64) in B.
  assert (L : Z.land (bv_unsigned ra) (-2) = bv_unsigned ra).
  { apply (f_equal bv_unsigned) in H. rewrite Z_to_bv_unsigned in H.
    assert (R0 : 0 <= Z.land (bv_unsigned ra) (-2)) by (apply Z.land_nonneg; lia).
    assert (R : Z.land (bv_unsigned ra) (-2) < 2 ^ 64).
    { apply Z_bounded_by_bits; [lia | exact R0 |].
      intros k Hk. rewrite Z.land_spec, (Z_testbit_high 64 (bv_unsigned ra) k) by lia. reflexivity. }
    rewrite bv_wrap_small in H; [exact H|]. unfold bv_modulus. lia. }
  assert (E : Z.testbit (bv_unsigned ra) 0 = false).
  { rewrite <- L, Z.land_spec. change (Z.testbit (-2) 0) with false. apply Bool.andb_false_r. }
  assert (M : bv_unsigned ra mod 2 = 0).
  { pose proof (Z.bit0_mod (bv_unsigned ra)) as T. rewrite E in T. cbn [Z.b2z] in T. lia. }
  rewrite <- (MState.Z_to_bv_bv_unsigned ra). apply MState.ret_pc_even; [exact B | exact M].
Qed.

(* the stack window FrameA maps is a kit stack range *)
Lemma sm_mapped_stk : forall m a n, mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 ->
  Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m a (a + n).
Proof.
  intros m a n H H0 H1. split; [lia|]. split; [lia|]. intros x Hx.
  assert (Hm : m (Mem.wa x) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  destruct (m (Mem.wa x)) as [b|] eqn:E; [|contradiction].
  split; [unfold wview; rewrite E; discriminate|]. exists b. unfold Mem.mrd. rewrite E. reflexivity.
Qed.

Definition FPALL : ExecF.footprint := fun _ _ => True.

Lemma sm_getr_nz0 : forall (regs : bvmap 5 word) (r : reg), is_x0 r = false -> getr regs r = reg_get regs r.
Proof. intros regs r H. unfold getr. change (bv_eqb r 0%bv) with (is_x0 r). rewrite H. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : runConstT}.

Theorem stack_malloc_run6a_0 : stack_malloc_run6a (AHP.AHEAP_P AIN.AHI) 0.
Proof.
  intros L RNG st LB m regs sp n ra Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn Hra R1 R2 R4 R10.
  (* AIN.AHI is AH adepot_iface AQUAR ASEC_of by definition (AIN.AHI_eq) *)
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold SM_STK in *.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  (* the evt run on the full footprint *)
  assert (AHPF : AHP.AHEAP_P AIN.AHI
                   L FPALL st LB m).
  { split; [exact ALO|]. split; [eapply AHP.arng_mono; [|exact ARNG]; intros b j _; exact I|]. split; [exact REP | exact HFK]. }
  pose proof AHPF as (_ & ARF & _).
  destruct ARF as (A1 & _ & _ & _ & _ & _ & A7 & A8 & A9 & _).
  pose proof (G0.stack_malloc_0_gP _ _ _ AIN.AHI_laws L FPALL
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) m st LB (sp - 4096) AHPF MI) as K.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (sp - 4096) (bv_unsigned (reg_get regs 2))).
  { rewrite BSP. replace sp with (sp - 4096 + 4096) at 2 by lia. apply sm_mapped_stk; [exact MAP | lia | lia]. }
  specialize (K STK ltac:(lia) ltac:(rewrite BSP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia)
                ltac:(rewrite BSP; lia)).
  specialize (K ltac:(rewrite R4; apply bv_eq; reflexivity)).
  specialize (K ltac:(split; [lia|]; split; [lia|]; intros; exact I) A1 (conj A7 (conj A8 A9))).
  (* the Part D start state is equivalent to the kit's *)
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_sm0.ASTKMALLOC0) m
                (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)) as E0.
  destruct (RE.evtF_eqv0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs _ _ _ _ K E0) as (ms1 & ms2 & Q & RUN & E1).
  unfold G0.sm0g_postP in Q.
  destruct Q as (F & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & WM & GROW & MUB & FKK & BR).
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite sm_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
  (* layout facts for the shadow windows *)
  pose proof HFK as (GE & _). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x) by (intros; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
  exists (ms_regs ms2), m', F.
  split.
  { replace (zw (A_STKMALLOC 0)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_sm0.ASTKMALLOC0) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !sm_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite BSP. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (sp - 4096) / 8 + 2147450880 + ((sp - 4096 + 4096 - 1) / 8 - (sp - 4096) / 8 + 1) <= sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : ABase.al_fake L / 8 + 1446400 <= (ABase.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (ABase.al_fake L + 11571200) / 8 <= (sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((sp - 4096) / 8) <= sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  destruct BR as [(F0 & AH' & _) | (FP & F64 & FAB & AH' & FRM & SH')].
  - left. split; [exact F0|]. destruct AH' as (ALO' & _ & REP' & HFK'). exact (conj ALO' (conj ARNG (conj REP' HFK'))).
  - right. split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
    split; [destruct AH' as (ALO' & _ & REP' & HFK'); exact (conj ALO' (conj ARNG (conj REP' HFK')))|].
    assert (N8 : nshz F (AFI.fk_fsize 0) = 8%nat).
    { unfold nshz, AFI.fk_fsize. change (2 ^ (6 + 0)) with 64. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    destruct SH' as [[SWF SBA] SWR].
    split.
    { unfold shz0. rewrite N8, <- SHE.
      replace (repeat (Z_to_bv 8 0) 8) with (cells_bytes [C8 (Z_to_bv 64 0)]) by (vm_compute; reflexivity). exact SBA. }
    split.
    { unfold shw. rewrite N8, <- SHE. exact SWR. }
    exact FRM.
Qed.

End FXG.

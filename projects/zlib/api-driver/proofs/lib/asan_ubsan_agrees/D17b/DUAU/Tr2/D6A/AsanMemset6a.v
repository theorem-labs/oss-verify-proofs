(*                        (api r2         , ASAN+UBSAN pin         , lps         ),              D17b/DUAU/Tr2/D6A/AsanMemset6a, ported
   from the 11-15 ASan+UBSan text D17b/Both/D6A/AsanMemset6a.v (            unreplayed edition, md5                                 ) by                    
   module paths (                       path rule) and 3 image addresses relabelled to D17b/DUAU/AddrAU symbol +
   offset (the walked runtime functions are BYTECMP-equal to the 11-15 build). *)
(* reloc14 25429e44b73b73b10ba6a24d3280bd4c *)
(* mmap-port (A-RT, ASan line,           ): Callee6a r3's asan_memset_run6a (the instrumented code's __asan_memset),
   bridged once from the evt walks D6A/AMemsetW (amemset_spec for n > 0, amemset0_spec for n = 0) through        's
   register-form bridge AUB21/RegsEqv0, as D6A/Sm6a_0 does for stack_malloc. The premises turn into the kit's: the
   cells by CellBridge (MemRel.cell -> ro_cells), the range by its mapping (rw_cells of its current bytes), shz into
   the kit's per-granule unpoisoned, and the window into a 64-aligned one inside 2^47. Growth of the memory map comes
   from the msteps run (IK/MstepsGrows). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AMemsetW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module RE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21.RegsEqv0.
Module AI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.
Module MG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.MstepsGrows.
Module AW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AMemsetW.
Module AE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.

(* ret_ok (a jalr target with bit 0 clear) is a fixed point of the kits' ret_pc (as D6A/Sm6a_0's) *)
Lemma am_ret_pc_of_ret_ok : forall ra : word, ret_ok ra -> MState.ret_pc ra = ra.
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

(* a mapped window is a kit stack range *)
Lemma am_mapped_stk : forall m a n, mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 -> Frame.stk AI.asegs m a (a + n).
Proof.
  intros m a n H H0 H1. split; [lia|]. split; [lia|]. intros x Hx.
  assert (Hm : m (Mem.wa x) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  destruct (m (Mem.wa x)) as [b|] eqn:E; [|contradiction].
  split; [unfold wview; rewrite E; discriminate|]. exists b. unfold Mem.mrd. rewrite E. reflexivity.
Qed.

(* a mapped range is an rw_cells range of its current bytes *)
Lemma am_rwc_of_mapped : forall m a n, mapped m a n -> 0 <= a -> 0 <= n -> a + n <= 2 ^ 64 ->
  exists bs, Step.rw_cells AI.asegs m a [CB (Z.to_nat n) bs].
Proof.
  intros m a n H H0 Hn H1.
  set (f := fun i : nat => match m (Mem.wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  assert (HS : forall i : nat, (i < Z.to_nat n)%nat -> m (Mem.wa (a + Z.of_nat i)) = Some (f i)).
  { intros i Hi. subst f. cbv beta.
    assert (Hm : m (Mem.wa (a + Z.of_nat i)) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
    destruct (m (Mem.wa (a + Z.of_nat i))); [reflexivity | contradiction]. }
  exists (map f (seq 0 (Z.to_nat n))). split.
  - split; [cbn [cells_wf cell_wf]; rewrite length_map, length_seq; tauto|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. rewrite length_map, length_seq. split; [lia|].
    intros i Hi. rewrite nth_error_map, nth_error_seq.
    replace (i <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. rewrite Nat.add_0_l.
    unfold Mem.mrd. rewrite (HS i Hi). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia|]. split; [lia|].
    intros i Hi. pose proof (HS (Z.to_nat i) ltac:(lia)) as E. rewrite Z2Nat.id in E by lia.
    unfold wview. rewrite E. discriminate.
Qed.

Lemma am_cell_ro_C1 : forall m a v, MemRel.cell s6a_segs m a 1 v -> 0 <= a -> a + 1 <= 2 ^ 64 -> 0 <= v < 256 ->
  Step.ro_cells AI.asegs m a [C1 (Z_to_bv 8 v)].
Proof.
  intros m a v H Ha Hb Hv. apply CBr.cell_ov in H. change (Z_to_bv 64 a) with (Mem.wa a) in H.
  unfold Step.ro_cells, cells_at. split; [cbn; tauto|].
  cbn [cells_bytes cbytes app].
  apply CBr.ov_bytes_at; [exact Ha | cbn [length]; lia |]. exact H.
Qed.

(* ShadowA's shz is the kit's per-granule unpoisoned (the shadow lies above the image, so its reads are the map's) *)
Section RC. Context {rc : runConstT}.
Lemma am_unpoisoned_of_shz : forall m P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 60 ->
  shz s6a_segs m P len -> SH.unpoisoned m P (P + len).
Proof.
  intros m P len HP Hl HT H. split; [lia|]. split; [lia|]. intros G _ G1 G2.
  set (x := Z.min (8 * G + 7) (P + len - 1)).
  assert (Hx : P <= x < P + len) by (subst x; lia).
  assert (Gx : 8 * G <= x <= 8 * G + 7) by (subst x; lia).
  destruct (shz_read s6a_segs m P len x HP Hl HT H Hx) as (k & Hrd & Hok).
  assert (SX : shadow_of x = AE.ASHOFF + G).
  { unfold shadow_of, SHB, AE.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (x / 8 = G) by (symmetry; apply Z.div_unique with (r := x - 8 * G); lia). lia. }
  rewrite SX in Hrd. change s6a_segs with AI.asegs in Hrd.
  rewrite (SH.mrd_no_image AI.asegs m (AE.ASHOFF + G) (AE.ASHOFF + G + 1) (AE.ASHOFF + G)) in Hrd
    by (try (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.RtCells.no_image_asan); unfold AE.ASHOFF; lia).
  exists (Z_to_bv 8 k). split; [exact Hrd|].
  unfold addr_ok in Hok. unfold SH.gran_ok. rewrite SH.sval_lit by lia.
  destruct Hok as [-> | (K1 & K2)]; [left; reflexivity | right].
  assert (XM : x mod 8 = x - 8 * G) by (symmetry; apply Z.mod_unique with (q := G); lia).
  subst x. split; [|lia]. lia.
Qed.
End RC.

(* asan_win's window, cut to a 64-aligned one inside 2^47, as the kit's walk takes it *)
Lemma am_win : forall m P n, 0 <= P -> 0 < n -> P + n + 8 <= 2 ^ 47 ->
  (exists RLO RHI, RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ RLO <= P /\ P + n <= RHI /\ shw s6a_segs m RLO (RHI - RLO)) ->
  (64 * (P / 64) <= P /\ P + n <= 64 * ((P + n + 63) / 64) /\ (64 * (P / 64)) mod 64 = 0
   /\ (64 * ((P + n + 63) / 64)) mod 64 = 0 /\ 0 <= 64 * (P / 64) /\ 64 * ((P + n + 63) / 64) <= SH.KEND)
  /\ Mem.wr_at AI.asegs m (AE.shad (64 * (P / 64))) (AE.shad (64 * ((P + n + 63) / 64)) - AE.shad (64 * (P / 64))).
Proof.
  intros m P n HP Hn HT (RLO & RHI & M1 & M2 & L1 & L2 & W).
  set (q := P / 64). set (c := (P + n + 63) / 64).
  assert (Q : 64 * q <= P < 64 * q + 64) by (subst q; Z.div_mod_to_equations; lia).
  assert (C : 64 * c <= P + n + 63 < 64 * c + 64) by (subst c; Z.div_mod_to_equations; lia).
  set (r1 := RLO / 64). set (r2 := RHI / 64).
  assert (E1 : RLO = 64 * r1) by (subst r1; Z.div_mod_to_equations; lia).
  assert (E2 : RHI = 64 * r2) by (subst r2; Z.div_mod_to_equations; lia).
  assert (Lq : r1 <= q) by lia. assert (Lc : c <= r2) by lia.
  split.
  { split; [lia|]. split; [lia|]. rewrite !(Z.mul_comm 64), !Z.mod_mul by lia.
    split; [reflexivity|]. split; [reflexivity|]. unfold SH.KEND. lia. }
  unfold shw, nshz in W. change s6a_segs with AI.asegs in W.
  apply (SH.wr_at_sub AI.asegs m _ _ _ _ W); unfold AE.shad, AE.ASHOFF, shadow_of, SHB;
    rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8.
  - rewrite E1. replace (64 * r1) with (r1 * 8 * 8) by lia. replace (64 * q) with (q * 8 * 8) by lia.
    rewrite !Z.div_mul by lia. lia.
  - rewrite E1, E2. replace (64 * q) with (q * 8 * 8) by lia. replace (64 * c) with (c * 8 * 8) by lia.
    replace (64 * r1) with (r1 * 8 * 8) by lia. rewrite !Z.div_mul by lia.
    replace (r1 * 8 * 8 + (64 * r2 - r1 * 8 * 8) - 1) with ((r2 * 8 - 1) * 8 + 7) by lia.
    rewrite Z.div_add_l by lia. change (7 / 8) with 0. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma am_app_blk : forall P n, 0 <= n -> amem_rng P (n + 8) -> SH.app_blk P (P + n).
Proof. intros P n Hn H. unfold amem_rng, SHB, HIGHMEM_LO in H. unfold SH.app_blk, SH.KLOW, SH.KHIGH, SH.KEND. lia. Qed.

Definition AFPALL : ExecF.footprint := fun _ _ => True.

Lemma am_rng_all : forall lo len, 0 <= lo -> lo + len <= 2 ^ 64 -> ExecF.rng AFPALL lo len.
Proof. intros lo len H0 H1. split; [lia|]. split; [lia|]. intros; exact I. Qed.

Lemma am_getr_nz0 : forall (regs : bvmap 5 word) (r : reg), is_x0 r = false -> getr regs r = reg_get regs r.
Proof. intros regs r H. unfold getr. change (bv_eqb r 0%bv) with (is_x0 r). rewrite H. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : runConstT}.

Theorem asan_memset_run6a_ok : asan_memset_run6a.
Proof.
  intros mem regs dst c n ra sp H0 Hn Hdn Hc MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEP Hra R1 R2 R10 R11 R12.
  destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & _ & RM4) & (LG1 & LG2)).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  assert (BD : bv_unsigned (reg_get regs 10) = dst) by (rewrite R10; change (zw dst) with (Mem.wa dst); apply Mem.wa_unsigned; lia).
  assert (BC : bv_unsigned (reg_get regs 11) = c) by (rewrite R11; change (zw c) with (Mem.wa c); apply Mem.wa_unsigned; lia).
  assert (BN : bv_unsigned (reg_get regs 12) = n) by (rewrite R12; change (zw n) with (Mem.wa n); apply Mem.wa_unsigned; lia).
  assert (STK : Frame.stk AI.asegs mem (sp - 4096) sp).
  { replace sp with (sp - 4096 + 4096) at 2 by lia. apply am_mapped_stk; [exact MAPS | lia | lia]. }
  destruct (am_rwc_of_mapped mem dst n MAPD H0 Hn ltac:(lia)) as (junk & DST).
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as FG1.
  pose proof (am_cell_ro_C1 mem _ _ RM2 ltac:(lia) ltac:(lia) ltac:(lia)) as FG2.
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM4 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with AI.asegs in *.
  (* the evt run, on the full footprint *)
  assert (K : ExecF.evtF AI.asegs AFPALL
      (AW.amemset_post (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
         (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
         (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
         (@fp_regs fx) (@fp_csr fx) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12) (sp - 4096) mem)
      (MState.MS (Frame.mkR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
               (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
               (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
               (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
               (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
               (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31))
          (@fp_regs fx) (Z_to_bv 64 AddrAU.f___asan_memset) (@fp_csr fx) None mem
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs))).
  { destruct (Z.eq_dec n 0) as [N0 | NP].
    - eapply AW.amemset0_spec; rewrite ?BSP, ?BD, ?BN;
        first [ exact MI | exact STK | exact FG1 | exact FG2 | exact REAL | exact DST | exact N0
              | apply am_rng_all; lia | unfold SH.KHIGH; lia | lia ].
    - destruct (SHZW ltac:(lia)) as (SHZ & AMR & NSZ & WIN).
      destruct (am_win mem dst n H0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia) WIN) as (R2W & WR2).
      eapply (AW.amemset_spec AFPALL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ junk
                (64 * (dst / 64)) (64 * ((dst + n + 63) / 64))); rewrite ?BSP, ?BD, ?BN;
        first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact FG1 | exact FG2 | exact REAL
              | exact DST | exact R2W | exact WR2
              | apply am_app_blk; [lia | exact AMR]
              | apply am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia | exact SHZ]
              | apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia
              | unfold SH.KHIGH; lia | lia ]. }
  (* the Part D start state is equivalent to the kit's *)
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 AddrAU.f___asan_memset) mem
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs)) as E0.
  destruct (RE.evtF_eqv0 AI.asegs _ _ _ _ K E0) as (ms1 & ms2 & Q & RUN & E1).
  unfold AW.amemset_post in Q.
  destruct Q as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MUB & WM & MI' & ST' & RW').
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite am_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
  assert (RUN' : msteps s6a_segs (mkst regs (zw A6A_ASAN_MEMSET) mem s6a_rom) (mkst (ms_regs ms2) ra m' s6a_rom)).
  { replace (zw A6A_ASAN_MEMSET) with (Z_to_bv 64 AddrAU.f___asan_memset) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs).
    change s6a_segs with AI.asegs. rewrite <- EQ. exact RUN. }
  pose proof (MG.msteps_mem_grows _ _ _ RUN') as GROW. cbn [ms_mem mkst] in GROW.
  exists (ms_regs ms2), m'.
  split; [exact RUN'|].
  split; [rewrite <- (ER 10%bv eq_refl), <- R10; reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !am_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  rewrite BD, BN, BSP in *. rewrite BC in RW'.
  split.
  { (* filled *)
    intros x Hx. destruct RW' as [[_ (_ & _ & BA)] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
    specialize (BA (Z.to_nat (bv_unsigned x - dst))). rewrite repeat_length in BA.
    specialize (BA ltac:(lia)). rewrite nth_error_repeat in BA by lia.
    replace (dst + Z.of_nat (Z.to_nat (bv_unsigned x - dst))) with (bv_unsigned x) in BA by lia.
    rewrite MState.Z_to_bv_bv_unsigned in BA.
    assert (Hm : m' x <> None) by (apply GROW, MAPD; exact Hx).
    unfold Mem.mrd in BA. destruct (m' x) as [b|]; [|contradiction]. rewrite BA. reflexivity. }
  split.
  { (* only the range and the stack window change *)
    intros x Hx. apply MUB. cbn [Frame.outside]. unfold stk_out in Hx. cbn [in_franges] in Hx.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { (* the stack window's shadow stays zero *)
    unfold stk_shz0, shz0 in SZ0 |- *.
    apply (Frame.munch_weaken _ ([(sp - 2224, sp)] ++ (if Z.eq_dec n 0 then [] else [(dst, dst + n)]))) in MUB.
    2:{ unfold Frame.sub_fp. intros y Hy. destruct (Z.eq_dec n 0); cbn [app Frame.outside] in Hy |- *; intuition lia. }
    eapply Arr.u8ro_transport; [exact SZ0 | exact MUB |].
    rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    destruct (Z.eq_dec n 0) as [N0 | NP]; cbn [app Frame.disjoint_from].
    - split; [|exact I]. Z.div_mod_to_equations; lia.
    - destruct (SHZW ltac:(lia)) as (_ & AMR & _). unfold amem_rng, SHB, HIGHMEM_LO in AMR.
      split; [Z.div_mod_to_equations; lia|]. split; [|exact I]. Z.div_mod_to_equations; lia. }
  split; [exact GROW|].
  exact MI'.
Qed.

End FXG.

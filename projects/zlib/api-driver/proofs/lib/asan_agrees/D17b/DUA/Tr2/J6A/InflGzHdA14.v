(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA14.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD over the relation, part 6: the gzip header (wrap & 2 and
   hold = 0x8b1f): frame 496 := next (ihd_t0_gz), wbits := 15 when 0 (ihd_g1_w0 / ihd_g1_wn), crc32(0, Z_NULL, 0)
   (gz_crcnull_callA), check := 0 and hbuf := 1f 8b (ihd_g2), crc32(0, hbuf, 2) (gz_crc_callA, with the crc tables'
   shadow of the T-form), check := that and mode := FLAGS (ihd_g3), INITBITS; the model by U's InflGzHd1.hd_gz.
   zlib 1.4 (mmap-port           ): InflGzHdA7's 1.4 registers (ra links both calls, s4 = left across them, s6 =
   &check; ihd_g3 reloads t5 from frame 448: premise C456, conjunct B22); InflA_LlLib in place of InflA_ClR11a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzHd1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               speed fix (proof only;      step 3 text-local,     ): LiaFastL ed.4 for every lia of this text; and
   lia_h17 = lia with the disjunctive hypotheses hidden first (plain lia as the fallback) in the slow LXA sweeps below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; lia) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section P6.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** a gzip wrap: 2, 3, 6 or 7 *)
  Lemma wrap_gz : forall wrap, 0 < wrap < 8 -> Z.land wrap 2 <> 0 -> wrap = 2 \/ wrap = 3 \/ wrap = 6 \/ wrap = 7.
  Proof.
    intros wrap Hw W2.
    assert (E : wrap = 1 \/ wrap = 2 \/ wrap = 3 \/ wrap = 4 \/ wrap = 5 \/ wrap = 6 \/ wrap = 7) by lia_h17.
    destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]]; first [lia_h17 | exfalso; apply W2; reflexivity].
  Qed.

  (** the gzip exit's state keeps LXA *)
  Lemma LXA_hgz : forall s c r r', LXA v (mkW s c r) -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 ->
    ir_in r' = ir_in r -> ir_ret r' = ir_ret r ->
    LXA v (mkW (iset_mode (InflGzHd1.hd_gz s) FLAGS) c r').
  Proof.
    intros s c r r' HX Hw W2 Ei Er.
    pose proof (wrap_gz (is_wrap s) Hw W2) as Wg.
    unfold LXA in *. cbn [w_s w_c w_r] in *. unfold InflGzHd1.hd_gz.
    destruct HX as (X1 & (X2a & X2b) & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
      cbn [iset_mode iset_check iset_wbits is_wrap is_wbits is_mode is_flags is_havedict is_back ic_msg].
    - split; [right; exact Wg|].
      split; [split; [right; lia_h17 | destruct X2b as [W|(W1 & _)]; [left; exact W | lia_h17]]|].
      split; [unfold live_modeA, FLAGS, SYNC; lia_h17|].
      split; [destruct X4 as [F|[(F & _)|[(F & _)|(_ & F)]]];
              [left; exact F | right; right; right; split; [exact Wg | lia_h17]
              | right; right; right; split; [exact Wg | lia_h17]   (*            branch 2's closer (the same F), not a bare lia_h17 over the whole disjunction *)
              | right; right; right; split; [exact Wg | exact F]]|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [unfold bk_okA, FLAGS, LENEXT, DIST; split; intros E; discriminate E | intros _; exact Wg].
    - split; [right; exact Wg|].
      split; [split; [destruct X2a as [(W0 & _)|W]; [lia_h17 | right; exact W] | exact X2b]|].
      split; [unfold live_modeA, FLAGS, SYNC; lia_h17|].
      split; [destruct X4 as [F|[(F & _)|[(F & _)|(_ & F)]]];
              [left; exact F | right; right; right; split; [exact Wg | lia_h17]
              | right; right; right; split; [exact Wg | lia_h17]   (*            branch 2's closer (the same F), not a bare lia_h17 over the whole disjunction *)
              | right; right; right; split; [exact Wg | exact F]]|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [unfold bk_okA, FLAGS, LENEXT, DIST; split; intros E; discriminate E | intros _; exact Wg].
  Qed.

  (** crc32(0, 1f 8b) is the model's *)
  Lemma gz_c1 : forall d : list byte, d = Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139 ->
    icrc32_upd 0 (map (fun b : byte => bv_unsigned b) d)
    = icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)].
  Proof. intros d ->. unfold icrc32_init. f_equal; vm_compute; reflexivity. Qed.

  (** the gzip header *)
  Lemma hd_gzP : forall s c r r1 R M R1,
    ck_tabs_shz0 M -> ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 ->
    ir_hold r1 = 35615 ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M
           (ARun tt (mkW (iset_mode (InflGzHd1.hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof using C FP.
    intros s c r r1 R M R1 T HE Hw W2 Hg MS1 HH Ep Eo Er Ei El.
    pose proof HE as (HM & HX & _ & C504 & _).
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    assert (Hput : 0 <= ir_put r <= NO) by lia_h17.
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia_h17.
    pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er Hput) as HM1. cbn [wset_r] in HM1.
    pose proof (la_map_f _ _ _ HM) as MF0. unfold mapped in MF0.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    (* frame 496 := next, the gzip test *)
    destruct (ihd_t0_gz M R1 FA (is_wrap s) (I0 + ir_next r1) (ir_hold r1) F9 G12 G21 G26 HFA Hw ltac:(lia_h17) Hh64
                ltac:(intros y Hy; apply MF0; lia_h17) RNG FpF W2 Hg) as (R2 & MS2 & FR2).
    pose proof (ck_tabs_w v C M (FA + 496) (Z_to_le_bytes 8 (I0 + ir_next r1)) T ltac:(lia_h17) ltac:(cbn; lia_h17)
                  ltac:(intros x Hx; cbn in Hx; left; lia_h17)) as T1.
    set (M1 := wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
    pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
    pose proof (isl_wbits s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM1)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    pose proof (ia_fs v _ _ 24 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C40.
    pose proof (la_map_S _ _ _ HM1) as MS. unfold mapped in MS.
    (* wbits := 15 when 0, crc32(0, Z_NULL, 0)'s call *)
    assert (G1W : exists R3 M2, mstepsF s6a_segs RNG (mkst R2 (zw ihd_G) M1 s6a_rom) (mkst R3 (zw ihd_CRC) M2 s6a_rom)
       /\ getr R3 1 = zw (addr! (AddrA.f_inflate + 0x1328)) /\ getr R3 10 = zw 0 /\ getr R3 11 = zw 0
       /\ getr R3 12 = zw 0 /\ getr R3 20 = zw (ir_left r1)
       /\ (forall q, reg_in q [1; 10; 11; 12; 13; 20]%bv = false -> getr R3 q = getr R2 q)
       /\ LMEMA v (mkW (if is_wbits s =? 0 then iset_wbits s 15 else s) c r1) M2
       /\ MFRAMEA v (ir_put r) (ir_put r) M1 M2 /\ ck_tabs_shz0 M2).
    { destruct (Z.eqb_spec (is_wbits s) 0) as [Hw0|Hw0].
      - destruct (ihd_g1_w0 M1 R2 FA S (is_wbits s) (ir_left r1) ltac:(iaA_keepr; exact F9)
                    ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G30) HFA HS HSa ltac:(lia_h17) ltac:(lia_h17) AmS Zs1
                    C40 C56 ltac:(intros y Hy; apply MS; lia_h17) RNG FpF FpS FpSs Hw0)
          as (R3 & MS3 & D1 & D10 & D11 & D12 & D21 & FR3).
        pose proof (lmemA_upd_wbitsA v C (mkW s c r1) M1 15 HM1 Hput1) as K1. cbn [wset_s w_s] in K1.
        exists R3. eexists. split; [exact MS3|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact D21|].
        split; [exact FR3|]. split; [exact K1|].
        split; [apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; right; right; left; lia_h17]|].
        exact (ck_tabs_w v C M1 (S + 68) (Z_to_le_bytes 4 15) T1 ltac:(lia_h17) ltac:(cbn; lia_h17)
                 ltac:(intros x Hx; cbn in Hx; right; right; right; lia_h17)).
      - destruct (ihd_g1_wn M1 R2 FA S (is_wbits s) (ir_left r1) ltac:(iaA_keepr; exact F9)
                    ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G30) HFA HS HSa ltac:(lia_h17) ltac:(lia_h17) AmS Zs1
                    C40 C56 RNG FpF FpS FpSs Hw0)
          as (R3 & MS3 & D1 & D10 & D11 & D12 & D21 & FR3).
        exists R3, M1. split; [exact MS3|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact D21|].
        split; [exact FR3|]. split; [exact HM1|]. split; [apply MFRAMEA_refl | exact T1]. }
    destruct G1W as (R3 & M2 & MS3 & D1 & D10 & D11 & D12 & D21 & FR3 & HM2 & MF2 & T2).
    set (s1 := if is_wbits s =? 0 then iset_wbits s 15 else s) in HM2.
    (* crc32(0, Z_NULL, 0) *)
    destruct (gz_crcnull_callA v C RNG FP (mkW s1 c r1) R3 M2 (addr! (AddrA.f_inflate + 0x1328)) HM2 Hput1
                ltac:(apply ret_ok_even; reflexivity) D1 ltac:(iaA_keepr; exact F2) D11)
      as (R4 & M3 & MS4 & E10 & E2 & FR4 & HM3 & MF3 & T3f).
    pose proof (T3f T2) as T3.
    (* check := 0, hbuf := 1f 8b, the call *)
    pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
    pose proof (ia_fs v _ _ 56 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C56'.
    pose proof (ia_fs v _ _ 392 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
    pose proof (la_map_N _ _ _ HM3) as MN3. unfold mapped, IA_NFR in MN3.
    destruct (ihd_g2 M3 R4 FA S NF 0 ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) E10 HFA HFAa HS HSa
                ltac:(lia_h17) CN3 ltac:(lia_h17) DS DNS ltac:(lia_h17) AmS Am_N Zs3 C56' C416
                ltac:(intros y Hy; apply MS3'; lia_h17) ltac:(intros y Hy; apply MN3; lia_h17) RNG FpF FpS FpSs Rnf)
      as (R5 & MS5 & H1 & H10 & H11 & H12 & H26 & H19 & FR5).
    pose proof (lmemA_upd_check v (mkW s1 c r1) M3 icrc32_init C HM3 Hput1) as K1. cbn [wset_s w_s] in K1.
    pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 31) K1 ltac:(lia_h17) ltac:(cbn; lia_h17) Hput1) as K2.
    pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 139) K2 ltac:(lia_h17) ltac:(cbn; lia_h17) Hput1) as K3.
    set (M4 := wbytes (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 icrc32_init)) (zw (NF + 32))
                              (Z_to_le_bytes 1 31)) (zw (NF + 33)) (Z_to_le_bytes 1 139)) in K3.
    assert (T4 : ck_tabs_shz0 M4).
    { unfold M4.
      apply (ck_tabs_w v C); [| lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17].
      apply (ck_tabs_w v C); [| lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17].
      apply (ck_tabs_w v C); [exact T3 | lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; right; right; lia_h17]. }
    assert (Hrdn : rdn s6a_segs M4 (zw (NF + 32)) 2 = Some (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139)).
    { apply rdn2_cellsA; [lia_h17 | lia_h17 | |].
      - unfold M4. apply cell_write_other; [apply cell_write_same; [lia_h17 | cbn; lia_h17] | lia_h17 | cbn; lia_h17 | lia_h17 | cbn; lia_h17
                                           | left; cbn; lia_h17].
      - unfold M4. replace (NF + 32 + 1) with (NF + 33) by lia_h17. apply cell_write_same; [lia_h17 | cbn; lia_h17]. }
    destruct (gz_crc_callA v C RNG FP (mkW (iset_check s1 icrc32_init) c r1) R5 M4
                (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139) (addr! (AddrA.f_inflate + 0x1360)) 0 T4 K3 Hput1
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia_h17) ltac:(cbn; lia_h17) Hrdn H1
                ltac:(iaA_keepr; exact F2) H10 H11 H12)
      as (R6 & M5 & MS6 & A10 & A2 & FR6 & HM5 & MF5 & T5).
    rewrite (gz_c1 _ eq_refl) in A10.
    set (c1 := icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) in A10.
    assert (Hc1 : 0 <= c1 < 2 ^ 64).
    { unfold c1. apply InflateInvRun.icrc32_upd_range. vm_compute. repeat constructor; discriminate. }
    (* check := c1, mode := FLAGS, INITBITS, the dispatch *)
    pose proof (la_sh _ _ _ HM5) as (Zs5 & _).
    pose proof (ia_fs v _ _ 408 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C424.
    pose proof (ia_fs v _ _ 416 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ _ 456 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fs v _ _ 448 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C456.
    rewrite (ShadowSym.shadow_of_div (S + 8)) in C456.
    pose proof (ia_fs v _ _ 464 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ _ 480 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 472 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM5) as MS5'. unfold mapped in MS5'.
    destruct (ihd_g3 M5 R6 FA S FK c1 (ir_left r1) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) A10
                ltac:(iaA_keepr; exact H19) ltac:(iaA_keepr; exact H26)
                ltac:(iaA_keepr; exact D21) HFA HS HSa (ia_FK _ C) Hc1 ltac:(lia_h17) DS AmS Zs5
                C424 C432 C440 C456 C472 C480 C488 ltac:(intros y Hy; apply MS5'; lia_h17) RNG FpF FpS FpSs)
      as (R7 & MS7 & B10 & B7 & B29 & B28 & B31 & B30 & B26 & B19 & B22 & FR7).
    (* the model side *)
    pose proof (lmemA_upd_check v (mkW (iset_check s1 icrc32_init) c r1) M5 c1 C HM5 Hput1) as K4.
    cbn [wset_s w_s] in K4.
    pose proof (lmemA_upd_mode v _ _ FLAGS C K4 Hput1) as K5. cbn [wset_s w_s] in K5.
    pose proof (lmemA_rset v _ (irset_bits (irset_hold r1 0) 0) _ K5 eq_refl eq_refl eq_refl eq_refl) as K6.
    cbn [wset_r] in K6.
    pose proof (LXA_hgz s c r (irset_bits (irset_hold r1 0) 0) HX Hw W2 ltac:(cbn; exact Ei) ltac:(cbn; exact Er))
      as HX6.
    apply (hd_disp v C RNG FP (mkW s c r) (mkW (iset_mode (InflGzHd1.hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0))
             R M R7 (wbytes (wbytes M5 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (zw (S + 8)) (Z_to_le_bytes 4 16181))).
    - rewrite ihd_A_eq.
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                 (mstepsF_trans s6a_segs RNG _ _ _ MS5 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS7)))))).
    - exact K6.
    - exact HX6.
    - apply (LFIXA_rest v R1 R7 HF); first [assumption | (iaA_keepr; reflexivity) | (iaA_keepr; assumption)].
    - cbn [w_r ir_have irset_bits irset_hold]. iaA_keepr. exact G24.
    - exact B26.
    - exact B19.
    - exact B30.
    - cbn [w_s is_mode iset_mode]. unfold HEAD, FLAGS, MEM. lia_h17.
    - cbn [w_r ir_put irset_bits irset_hold]. lia_h17.
    - cbn [w_r ir_next irset_bits irset_hold]. lia_h17.
    - unfold same_blocksA, InflGzHd1.hd_gz. cbn [w_s].
      destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
        cbn [iset_mode iset_check iset_wbits is_self_blk is_window_blk is_wbits];
        (split; [reflexivity|]); (split; [reflexivity|]); [rewrite Hz; lia_h17 | reflexivity].
    - cbn [w_r ir_put irset_bits irset_hold]. exact Ep.
    - cbn [w_r]. subst M1.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| exact (MF5 (ir_put r))].
      unfold M4.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| exact (MF3 (ir_put r))].
      eapply MFRAMEA_trans; [| exact MF2].
      apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; left; lia_h17].
  Qed.
End P6.
End FXG.

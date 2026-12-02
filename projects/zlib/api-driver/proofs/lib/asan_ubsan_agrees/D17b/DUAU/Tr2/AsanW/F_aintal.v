(*                      (                       , owner;                                   ;                    /       ; api
   r2         , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_aintal.v =               r10 (                         ,
   TOOLS         ) of the placed DUA r2 text                               (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 44 (STOP-CHECK), decided by hand: REVIEW-HEX x41 are offsets +0x8 .. +0x81008 into the static __sanitizer internal_alloc_placeholder (symbol + offset forms; the walk's memsets check them against the AU code); REVIEW-SIZE x2 are distances of two offsets of that one symbol (8 and 16 bytes), sizes by construction; REVIEW-GOT AddrAU.a__ZN11__sanitizer18internal_allocatorEv_1 is the AU .got cell holding &PageSizeCached (.got + 0x40 on AU, by content:                                     ). The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                        (                  ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/F_aintal.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/F_aintal.v (0 replay
   lines), with r2 names for what the relabel got wrong or left (                             , pairs in my asanw/):
   - relabel blind spot (b), SIZES it had made into code addresses: the placeholder extent         (was UnwindSlow + 0x188)
     = addr! (AddrAU.dz_<internal_alloc_placeholder> - 16) (the symbol is        bytes in both builds,                  , as
     AQConst's AIA_SIZE); the first-level map         (was StackAddressDescription::Print + 0x470) = addr! AIA_MAP1_LEN
     (AQConst); the tail         (was GlobalAddressDescription::Print + 0x1d0) = addr! ((placeholder +        ) -
     (placeholder +        ));
   - the decimal 11-15 sum        +        = placeholder +         (       was the 11-15 placeholder address);
   - the .got cell of &PageSizeCached = internal_allocator()'s own slot AddrAU.a__ZN11__sanitizer18internal_allocatorEv_1
     (the same alias name in the 11-15 AddrA); the end of the internal_allocator_initialized flag word = addr!
     (AddrAU.d_<internal_allocator_initialized> + 4) (11-15          + 4).
   Then                  (every other symbol + offset written addr! (..)) and                  (`do 6/7/8 step|zstep.` ->
   runs of <= 4), and a local norm_lit_sums after unfolding AQConst's AIA_MAP1 (a sum). Code offsets: UnwindSlow, StackAddressDescription::Print, GlobalAddressDescription::Print and
   __sanitizer_internal_memset are "equal" in                      Same names. *)
(* reloc14 79b5ed0d36904206fe796a5d65b2937f *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF StrwF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* r2 (           ): AQConst's AIA_MAP1 is a symbol + offset sum; after unfolding it, evaluate every literal + literal sum in
   the hypotheses so the walk's loads and stk splits match (the 11-15 names were single literals). *)
Local Ltac poslit p := lazymatch p with xH => idtac | xO ?q => poslit q | xI ?q => poslit q end.
Local Ltac zlit x := lazymatch x with Z0 => idtac | Zpos ?p => poslit p | Zneg ?p => poslit p end.
Local Ltac norm_lit_sums :=
  repeat match goal with
  | H : context [Z.add ?x ?y] |- _ => zlit x; zlit y; let v := eval vm_compute in (Z.add x y) in change (Z.add x y) with v in H
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition imemset_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a4 a5 a6 a7 : word) (A n : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3' t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(A, A + n)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].

Section IMemset.
  Variables (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem).
  Hypothesis MI0 : mem_inv asegs m.
  Hypothesis AB : bv_unsigned a0 + bv_unsigned a2 < 2^64 /\ 0 < bv_unsigned a2.
  Hypothesis RR : rng RNG (bv_unsigned a0) (bv_unsigned a2).

  Notation A := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation W := [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z.
  Notation POST := (imemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a4 a5 a6 a7 (bv_unsigned a0) (bv_unsigned a2) m).
  Notation ST pc mm x11 x12 x13 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 x12 x13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).

  Ltac with_arr tac :=
    lazymatch goal with
    | ARR : u8arr ?segs ?m ?A ?bs, FIL : filled ?cb ?bs _, LEN : length ?bs = _ |- _ => tac segs ARR FIL LEN A cb
    end.
  (* [comment removed for export] *)
  Ltac fin_with cover :=
    zstep;
    with_arr ltac:(fun segs ARR FIL LEN A cb =>
      let E := fresh "E" in
      pose proof (filled_all _ _ _ FIL ltac:(cover)) as E;
      rewrite LEN in E; rewrite E in ARR;
      apply rw_cells_of_u8arr in ARR; rewrite repeat_length in ARR);
    unfold imemset_post; finish; subst; assumption.

  (* [comment removed for export] *)
  Lemma imemset_bloop : forall (K : nat) (i : Z) (m1 : amem) (bs : list byte) (Q : Z -> Prop),
    Z.to_nat (n - i) = K ->
    u8arr asegs m1 A bs -> filled (Z_to_bv 8 0) bs Q -> length bs = Z.to_nat n ->
    mem_inv asegs m1 -> munch W m m1 -> wmono asegs m m1 ->
    (forall j, 0 <= j < i -> Q j) -> 0 <= i < n ->
    forall x13, x13 = Z_to_bv 64 (A + i) ->
    evtF asegs RNG POST (ST (addr! (AddrAU.f___sanitizer_internal_memset + 0x18)) m1 (Z_to_bv 64 0) (Z_to_bv 64 (A + n)) x13).
  Proof using AB RR.
    pose proof (bv_unsigned_in_range 64 a0) as R0. unfold bv_modulus in R0. cbn in R0.
    induction K as [K IH] using lt_wf_ind; intros i m1 bs Q HK ARR FIL LEN MI MU WM HQ Hi x13 ->.
    mst i 1%nat ltac:(reflexivity).
    zstep. zstep. if_cases KK; zify_cond KK.
    - (* [comment removed for export] *)
      eapply (IH (Z.to_nat (n - (i + 1))) ltac:(lia) (i + 1) _ _ _ eq_refl ARR FIL LEN MI MU WM); [|lia|f_equal; lia].
      intros j Hj. destruct (Z_lt_le_dec j i); [left; apply HQ; lia| right; lia].
    - zstep. fin_with ltac:(intros j Hj; destruct (Z_lt_le_dec j i); [left; apply HQ; lia| right; lia]).
  Qed.

  (* [comment removed for export] *)
  Lemma imemset_wloop : forall (K : nat) (i : Z) (m1 : amem) (bs : list byte) (Q : Z -> Prop),
    Z.to_nat (n - i) = K ->
    u8arr asegs m1 A bs -> filled (Z_to_bv 8 0) bs Q -> length bs = Z.to_nat n ->
    mem_inv asegs m1 -> munch W m m1 -> wmono asegs m m1 ->
    (forall j, 0 <= j < i -> Q j) -> 0 <= i < n -> (exists q, i = 16 * q) -> (exists q, n = 16 * q) ->
    forall x13, x13 = Z_to_bv 64 (A + i) ->
    evtF asegs RNG POST (ST (addr! (AddrAU.f___sanitizer_internal_memset + 0x4c)) m1 (Z_to_bv 64 0) (Z_to_bv 64 (A + n)) x13).
  Proof using AB RR.
    pose proof (bv_unsigned_in_range 64 a0) as R0. unfold bv_modulus in R0. cbn in R0.
    induction K as [K IH] using lt_wf_ind; intros i m1 bs Q HK ARR FIL LEN MI MU WM HQ Hi [qi Hqi] [qn Hqn] x13 ->.
    mst i 8%nat ltac:(reflexivity).
    mst (i + 8)%Z 8%nat ltac:(reflexivity).
    zstep. zstep. if_cases KK; zify_cond KK.
    - eapply (IH (Z.to_nat (n - (i + 16))) ltac:(lia) (i + 16) _ _ _ eq_refl ARR FIL LEN MI MU WM); [|lia| exists (qi + 1); lia| exists qn; lia| f_equal; lia].
      intros j Hj. destruct (Z_lt_le_dec j i); [left; left; apply HQ; lia|]. destruct (Z_lt_le_dec j (i + 8)); [left; right; lia| right; lia].
    - fin_with ltac:(intros j Hj; destruct (Z_lt_le_dec j i); [left; left; apply HQ; lia|];
                      destruct (Z_lt_le_dec j (i + 8)); [left; right; lia| right; lia]).
  Qed.

  Lemma imemset_body : forall junk,
    rw_cells asegs m A [CB (Z.to_nat n) junk] ->
    evtF asegs RNG POST (ST AddrAU.f___sanitizer_internal_memset m (Z_to_bv 64 0) a2 a3).
  Proof using AB MI0 RR.
    intros junk DST. pose proof MI0 as MI.
    pose proof (bv_unsigned_in_range 64 a0) as R0. unfold bv_modulus in R0. cbn in R0.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as ARR.
    pose proof (rw_cells_CB_length _ _ _ _ _ DST) as LEN.
    pose proof (filled_init (Z_to_bv 8 0) junk) as FIL.
    zstep. zstep.
    zstep. if_cases K0; zify_cond K0.
    - (* [comment removed for export] *)
      zstep. if_cases K1; zify_cond K1; [exfalso; lia|].
      do 7 zstep. zstep.
      assert (HA : A mod 16 = 0 /\ n mod 16 = 0).
      { rewrite Z.land_lor_distr_l in K0. apply Z.lor_eq_0_iff in K0. destruct K0 as [Kn KA].
        change 15 with (Z.ones 4) in Kn, KA. rewrite Z.land_ones in Kn, KA by lia. change (2^4) with 16 in Kn, KA. lia. }
      eapply (imemset_wloop (Z.to_nat (n - 0)) 0 m _ _ eq_refl ARR FIL LEN MI MU WM); [intros j Hj; lia| lia| exists 0; lia| exists (n / 16); lia| symmetry; apply Z_to_bv_plus0].
    - (* [comment removed for export] *)
      zstep. if_cases K1; zify_cond K1; [exfalso; lia|].
      zstep. zstep.
      eapply (imemset_bloop (Z.to_nat (n - 0)) 0 m _ _ eq_refl ARR FIL LEN MI MU WM); [intros j Hj; lia| lia| symmetry; apply Z_to_bv_plus0].
  Qed.
End IMemset.

Lemma imemset_spec : forall (A n : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (junk : list byte),
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 n -> 0 <= A -> 0 < n -> A + n < 2^64 ->
  rw_cells asegs m A [CB (Z.to_nat n) junk] ->
  mem_inv asegs m ->
  rng RNG A n ->
  evtF asegs RNG (imemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a4 a5 a6 a7 A n m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f___sanitizer_internal_memset) fc None m (seg_rom asegs)).
Proof.
  intros until junk. intros -> -> -> HA Hn HAn DST MI RR.
  pose proof (imemset_body RNG ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m MI) as H.
  rewrite !unsigned_lit in H by lia. apply (H ltac:(lia) RR junk DST).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ia_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a7 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=   (* [comment removed for export] *)
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16))); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ stk asegs m' AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16)))
    /\ (forall j, 0 <= j < 32768 -> bytes_at asegs m' ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) + 8 * j) (le8 (Z_to_bv 64 0))).

Lemma internal_allocator_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ia : bool) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv asegs m ->
  rw_cells asegs m AIA_FLAG [C1 (Z_to_bv 8 (if ia then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  stk asegs m AIA_BASE (AIA_BASE + AIA_SIZE) ->
  (ia = true -> forall j, 0 <= j < AIA_MAP1_LEN / 8 -> bytes_at asegs m (AIA_MAP1 + 8 * j) (le8 (Z_to_bv 64 0))) ->
  rw_cells asegs m AddrAU.a__ZN11__sanitizer18internal_allocatorEv_1 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)] -> rw_cells asegs m AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ia_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a7 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer18internal_allocatorEv) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI FL IA Z2 PG1 PG2 RIMG RSTK.
  unfold AIA_FLAG, AIA_BASE, AIA_SIZE, AIA_MAP1, AIA_MAP1_LEN in *.
  norm_lit_sums.
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 48%nat ST.
  do 4 step. do 2 step.                                   (* [comment removed for export] *)
  step. zstep.                                 (* [comment removed for export] *)
  destruct ia.
  - (* [comment removed for export] *)
    lstep. step. step. if_lit.                 (* [comment removed for export] *)
    step. zstep.                               (* [comment removed for export] *)
    do 4 step. do 3 step.                                 (* [comment removed for export] *)
    release_frame FR ST (bv_unsigned sp).
    unfold ia_post. finish.
    + eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros q Hq; lia.
    + intros j Hj. pose proof (Z2 eq_refl j ltac:(lia)) as B. eapply bytes_at_agree; [exact B|].
      intros i Hi. apply MU. cbn [outside]. rewrite length_le8 in Hi. rewrite wa_unsigned by lia. lia.
  - (* [comment removed for export] *)
    apply (munch_weaken _ [(bv_unsigned sp - 48, bv_unsigned sp); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16))); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4)]%Z) in MU.
    2:{ unfold sub_fp; cbn [outside]; intros q Hq; lia. }
    clear Z2.
    lstep. step. step. if_lit.                 (* [comment removed for export] *)
    do 4 zstep. do 4 zstep.                                (* [comment removed for export] *)
    apply (rw_C1x4_to_C4 _ _ 0 0 ltac:(lia) ltac:(lia)) in FL. change (0 + 256 * 0) with 0 in FL.
    amo_step. lits.                            (* [comment removed for export] *)
    do 4 zstep.                                (* [comment removed for export] *)
    amo_step.                                  (* [comment removed for export] *)
    step. if_lit.                              (* [comment removed for export] *)
    zstep. zstep. step. if_lit.                (* [comment removed for export] *)
    apply (rw_C4_to_C1x4 _ _ 0 1 ltac:(lia) ltac:(lia)) in FL.
    lstep. step. if_lit.                       (* [comment removed for export] *)
    step. step. zstep. zstep. zstep. step. step.   (* [comment removed for export] *)
    (* [comment removed for export] *)
    carve_frame 40%nat IA.
    step. call (imemset_spec (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008)) 40); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact FR0| assumption|].
    rename POST into Z1.
    (* [comment removed for export] *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split asegs mm AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008))) IA ltac:(lia)) as [IA0 IA1] end.
    clear IA.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_cb mm AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) IA0 ltac:(lia)) as [junk1 FR1] end.
    clear IA0. change (Z.to_nat ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) - AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE)) with 8%nat in FR1.
    step.
    (* [comment removed for export] *)
    step. step. step. step.                    (* [comment removed for export] *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split asegs mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40008)) ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008))) IA1 ltac:(lia)) as [IA2 IA3] end.
    clear IA1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_cb mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40008)) IA2 ltac:(lia)) as [junk2 DST2] end.
    clear IA2. change ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40008)) - (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8))) with (addr! AIA_MAP1_LEN) in DST2.
    step. call (imemset_spec (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) (addr! AIA_MAP1_LEN)); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact DST2| assumption|].
    rename POST into Z2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (MAP : forall j, 0 <= j < 32768 -> bytes_at asegs mm ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) + 8 * j) (le8 (Z_to_bv 64 0)))
        by (intros j Hj; apply (cb_zero_le8 _ _ _ _ Z2); lia);
      pose proof (stk_of_cb mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) (addr! AIA_MAP1_LEN) _ Z2 ltac:(lia)) as IA2 end.
    clear Z2. box MAP. snapshot [((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40040)), (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008))); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, (addr! (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4)))]%Z MUm WMm.
    (* [comment removed for export] *)
    zstep. zstep. step. step. step.            (* [comment removed for export] *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split asegs mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40008)) (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40040)) ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008))) IA3 ltac:(lia)) as [IAg IA4];
      destruct (stk_split asegs mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40040)) (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008))) IA4 ltac:(lia)) as [IA5 IA6];
      destruct (stk_cb mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40040)) (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) IA5 ltac:(lia)) as [junk3 DST3] end.
    clear IA3 IA4 IA5. change ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) - (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40040))) with 0xd80 in DST3.
    step. call (imemset_spec (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40040)) 0xd80); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact DST3| assumption|].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => pose proof (stk_of_cb mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40040)) 0xd80 _ POST ltac:(lia)) as IA5 end.
    clear POST.
    (* [comment removed for export] *)
    step. zstep. zstep. zstep. step.           (* [comment removed for export] *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_cb mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008))) IA6 ltac:(lia)) as [junk4 DST4] end.
    clear IA6. change ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008)) - (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0))) with (addr! ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008)) - (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)))) in DST4.
    step. call (imemset_spec (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) (addr! ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008)) - (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0))))); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact DST4| assumption|].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => pose proof (stk_of_cb mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) (addr! ((AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008) - (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0))) _ POST ltac:(lia)) as IA6 end.
    clear POST.
    (* [comment removed for export] *)
    step. step. step. step. if_lit.            (* [comment removed for export] *)
    zstep. zstep. zstep. step.                 (* [comment removed for export] *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split asegs mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dd0)) ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) + (addr! ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81008)) - (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0))))) IA6 ltac:(lia)) as [IA7 IA8];
      destruct (stk_cb mm (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)) (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dd0)) IA7 ltac:(lia)) as [junk5 FR5] end.
    clear IA6 IA7. change (Z.to_nat ((addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dd0)) - (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x40dc0)))) with 16%nat in FR5.
    step. step.                                (* [comment removed for export] *)
    step. step.                                (* [comment removed for export] *)
    step. step.                                (* [comment removed for export] *)
    step. zstep.                               (* [comment removed for export] *)
    do 4 step. do 3 step.                                 (* [comment removed for export] *)
    release_frame FR ST (bv_unsigned sp).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (stk_of_rw_cells asegs mm _ _ FR1) as Q0; cbn [cells_size csize Nat.add] in Q0;
      pose proof (stk_of_rw_cells asegs mm _ _ FR5) as Q5; cbn [cells_size csize Nat.add] in Q5;
      pose proof (stk_of_cb mm _ _ _ Z1 ltac:(lia)) as Q1 end.
    assert (IA : stk asegs m1 AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16)))).
    { eapply stk_merge3; [exact Q0| exact IA2| | lia| lia].
      eapply stk_merge3; [exact IAg| exact IA5| | lia| lia].
      eapply stk_merge3; [exact Q5| exact IA8| exact Q1| lia| lia]. }
    unfold ia_post. finish.
    intros j Hj. unbox MAP. eapply bytes_at_agree; [apply (MAP j); lia|].
    intros i Hi. apply MUm. cbn [outside]. rewrite length_le8 in Hi. rewrite wa_unsigned by lia. lia.
Qed.
End CANSEC1.

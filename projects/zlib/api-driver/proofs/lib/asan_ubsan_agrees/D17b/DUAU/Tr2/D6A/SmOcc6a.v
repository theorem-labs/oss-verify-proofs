(*                      (                     ,                    /       ; api r2         , ASAN+UBSAN pin
              , lps         ): D17b/DUAU/Tr2/D6A/SmOcc6a.v = relabel_au r14 (                 , TOOLS         ) of the
   placed ASan                            (        , replay 0), byte for byte the tool's output below this comment. A piece of SmOcc6a's AU closure
   (stack_malloc_occ6a at the AU instance: SpineA SMALLOC / HSM0 / HSM3, C-SER HSM1).
   REVIEW lines decided: DEC 9: FakeStack layout VALUES (stack_size_log 20: class bases 0x9000 + c * 2^20, spans c * 2^20, their
   shadow / 8 forms, the whole FakeStack's shadow length), the same runtime layout on both pins: kept, one
               row each (the DUA rows' reason).
   Complement check (             ;                    over the ASan r2, 11-15 and AU images): 0 hits. LAYOUT-LIT
   (                     ,                 's logic over AddrA / AddrAU): 0 SUSPECT. *)
(* reloc14 3360ecd31be82ee0c0275a2e280e6fc8 *)
(* mmap-port (A-RT, ASan line,           ): D6A/FrameOccA.stack_malloc_occ6a for every class the dsl ASan image calls
   (0, 1, 2, 3, 5), over the heap instance (AsanW/AHeapP.AHEAP_P AsanW/AInstance.AHI). Each is the kit lemma
   AFake_sm<c>gP.stack_malloc_<c>_gP at the caller's footprint: its F = 0 branch says every frame of the class is live,
   which a free slot refutes; its frame branch gives FrameA r9's post as the bridges Sm6a_<c> derive it. Plus
   sm_free_of_count for the callers: fewer live frames of the class than it has slots gives a free slot. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AImg AFake_iface AFake_sm0 AFake_arep ARep AHeapP AInstance ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA Sm6a_0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm1g AFake_sm2g AFake_sm3g AFake_sm5g.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm0gP AFake_sm1gP AFake_sm2gP AFake_sm3gP AFake_sm5gP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AFI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module AHP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AHeapP.
Module AIN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.
Module AE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.
Module XF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.

Lemma ablock_eq_dec : forall x y : AB.ablock, {x = y} + {x <> y}.
Proof. decide equality; try apply Z.eq_dec. decide equality; first [apply N.eq_dec | apply Z.eq_dec]. Qed.

(* the live fake frames of class c in a block list *)
Definition fk_count (c : Z) (LB : list AB.ablock) : nat :=
  length (List.filter (fun b => match AB.ab_kind b with AB.ABFake c' => Z.eqb c' c | AB.ABHeap _ => false end) LB).

Lemma sm_free_of_count : forall L LB c, 0 <= c -> Z.of_nat (fk_count c LB) < AFI.fk_nframes c -> sm_free L LB c.
Proof.
  intros L LB c Hc Hn.
  set (N := Z.to_nat (AFI.fk_nframes c)).
  assert (NN : Z.of_nat N = AFI.fk_nframes c)
    by (subst N; rewrite Z2Nat.id; [reflexivity | unfold AFI.fk_nframes; apply Z.pow_nonneg; lia]).
  set (fr := fun k : nat => AB.mkABlock (AB.ABFake c) (AFI.fk_frame L c (Z.of_nat k)) (AFI.fk_fsize c)).
  destruct (List.Forall_dec (fun k => In (fr k) LB) (fun k => List.in_dec ablock_eq_dec (fr k) LB) (List.seq 0 N))
    as [ALL | NALL].
  - exfalso.
    assert (INJ : forall k1 k2, fr k1 = fr k2 -> k1 = k2).
    { intros k1 k2 E. unfold fr in E. injection E as E. unfold AFI.fk_frame in E.
      pose proof (AFI.fk_fsize_pos c Hc) as SP. apply Nat2Z.inj. nia. }
    assert (ND : List.NoDup (List.map fr (List.seq 0 N))).
    { apply Finite.Injective_map_NoDup; [exact INJ | apply List.seq_NoDup]. }
    assert (INC : List.incl (List.map fr (List.seq 0 N))
                    (List.filter (fun b => match AB.ab_kind b with AB.ABFake c' => Z.eqb c' c | AB.ABHeap _ => false end) LB)).
    { intros b Hb. apply List.in_map_iff in Hb as (k & <- & Hk). apply List.filter_In. split.
      - rewrite List.Forall_forall in ALL. exact (ALL k Hk).
      - cbn. apply Z.eqb_refl. }
    pose proof (List.NoDup_incl_length ND INC) as LEN. rewrite List.length_map, List.length_seq in LEN.
    unfold fk_count in Hn. lia.
  - apply List.neg_Forall_Exists_neg in NALL; [| intros k; exact (List.in_dec ablock_eq_dec (fr k) LB)].
    apply List.Exists_exists in NALL as (k & Hk & NI). apply List.in_seq in Hk.
    exists (Z.of_nat k). split; [lia | exact NI].
Qed.

(* the F = 0 branch of the kit posts, against a free slot *)
Lemma sm_free_contra : forall L LB c, sm_free L LB c ->
  (forall pos, 0 <= pos < AFI.fk_nframes c -> In (AB.mkABlock (AB.ABFake c) (AFI.fk_frame L c pos) (AFI.fk_fsize c)) LB) ->
  False.
Proof. intros L LB c (pos & Hp & NI) ALL. exact (NI (ALL pos Hp)). Qed.

Section FXG.
Context {rc : runConstT}.

(* one class: the kit lemma KIT (entry ADDR) at the caller's footprint, then FrameA r9's frame branch from the kit's
   (frame size SIZE, NSH shadow bytes), as Sm6a_<c> derives it *)
Local Ltac occ_class C KIT ADDR SIZE NSH :=
  unfold stack_malloc_occ6a;
  intros L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc n lo Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn A0 TP LOLE RLO RIMG RF FREE;
  pose proof AHP0 as (ALO & ARNG & REP & HFK);
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3);
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR;
  unfold FrameA.SM_STK in *;
  pose proof (bv_unsigned_in_range 64 sp) as SPR; unfold bv_modulus in SPR; change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR;
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (bv_unsigned sp - 4096) (bv_unsigned sp))
    by (replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia;
        apply Sm6a_0.sm_mapped_stk; [exact MAP | lia | lia]);
  replace (Z_to_bv 64 (FrameA.A_STKMALLOC C)) with (Z_to_bv 64 ADDR) by (apply bv_eq; reflexivity);
  eapply XF.evtF_mono;
  [ apply (KIT _ _ _ AIN.AHI_laws L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc m st LB (bv_unsigned sp - 4096) AHP0 MI STK);
    [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia | lia
    | rewrite TP; apply bv_eq; reflexivity
    | eapply XF.rng_sub'; [exact RLO | lia] | exact RIMG | exact RF ]
  | cbv beta; intros ms' PO;
    destruct PO as (F & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m'
                    & EQ & MI' & ST' & WM & GROW & MUB & FKK & BR);
    destruct BR as [(F0 & _ & ALL) | (FP & F64 & FAB & AH' & FRM & SH')];
    [ exfalso; exact (sm_free_contra L LB _ FREE ALL) | ];
    pose proof HFK as (GE & _);
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE;
    destruct GE as (G1 & G2 & G3 & _);
    unfold AB.ablk, AB.KLS in G2;
    assert (SHE : forall x, AE.shad x = shadow_of x) by (intros; unfold AE.shad, AE.ASHOFF, shadow_of, SHB; lia);
    unfold smocc_post, FrameA.SM_STK; exists F, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m';
    split; [exact EQ|];
    split;
    [ intros x Hx; apply MUB; cbn [Frame.outside]; unfold FrameA.fake_out, stk_out in Hx; cbn [app in_franges] in Hx;
      rewrite !SHE; unfold AFI.FAKESZ in *; change (AE.shlen 11571200) with 1446400;
      repeat split; try exact I; intro; apply Hx; lia |];
    split;
    [ intros a Ha Hf; apply FKK; [exact Ha|]; destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|];
      right; exists a'; split; [exact IF| rewrite SHE; reflexivity] |];
    split; [exact GROW|];
    split;
    [ unfold stk_shz0, shz0 in SHZ |- *; eapply Arr.u8ro_transport; [exact SHZ | exact MUB |];
      rewrite repeat_length; cbn [Frame.disjoint_from]; rewrite !SHE; unfold shadow_of, SHB, nshz, AFI.FAKESZ in *;
      change (AE.shlen 11571200) with 1446400;
      rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia);
      assert (SPD : (bv_unsigned sp - 4096) / 8 + 2147450880 + ((bv_unsigned sp - 4096 + 4096 - 1) / 8
                      - (bv_unsigned sp - 4096) / 8 + 1) <= bv_unsigned sp / 8 + 2147450881)
        by (Z.div_mod_to_equations; lia);
      assert (FSD : AB.al_fake L / 8 + 1446400 <= (AB.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia);
      assert (FS8 : (AB.al_fake L + 11571200) / 8 <= (bv_unsigned sp - 4096) / 8) by (apply Z.div_le_mono; lia);
      assert (SP8 : bv_unsigned sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia);
      assert (SPL : 8 * ((bv_unsigned sp - 4096) / 8) <= bv_unsigned sp - 4096) by (apply Z.mul_div_le; lia);
      change (2 ^ 47 / 8) with 17592186044416 in SP8;
      unfold AB.AIMG_HI in G2;
      repeat split; try exact I; lia |];
    split; [exact MI'|];
    split; [exact FP|]; split; [exact F64|]; split; [exact FAB|];
    (* the frame in the fake region: its block is live in the new list (AFAKE, afake_lb) *)
    pose proof AH' as (_ & _ & _ & HFK');
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in HFK';
    pose proof (AFI.afake_lb L _ m' C F SIZE HFK' (or_introl eq_refl)) as (_ & _ & _ & _ & FR1 & FR2 & _);
    change (AFI.fk_fsize C) with SIZE;
    split; [lia|]; split; [lia|];
    split; [exact AH'|];
    assert (N8 : nshz F SIZE = NSH)
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
    destruct SH' as [[SWF SBA] SWR];
    split;
    [ unfold shz0; change (AFI.fk_fsize C) with SIZE; rewrite N8, <- SHE;
      lazymatch type of SBA with context [cells_bytes ?CS] =>
        replace (repeat (Z_to_bv 8 0) NSH) with (cells_bytes CS) by (vm_compute; reflexivity) end;
      exact SBA |];
    split; [ unfold shw; change (AFI.fk_fsize C) with SIZE; rewrite N8, <- SHE; exact SWR |];
    exact FRM ].

Theorem stack_malloc_occ6a_0 : stack_malloc_occ6a (AHP.AHEAP_P AIN.AHI) 0.
Proof.
  (*           r2 speed (    ): occ_class with C = 0, KIT = AFake_sm0gP.stack_malloc_0_gP, ADDR = AFake_sm0.ASTKMALLOC0,
     SIZE = 64, NSH = 8, written out one step per sentence (the one-sentence call took 1.98 s u in       's l0bx build) *)
  unfold stack_malloc_occ6a.
  intros L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc n lo Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn A0 TP LOLE RLO RIMG RF FREE.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold FrameA.SM_STK in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (bv_unsigned sp - 4096) (bv_unsigned sp))
    by (replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia;
        apply Sm6a_0.sm_mapped_stk; [exact MAP | lia | lia]).
  replace (Z_to_bv 64 (FrameA.A_STKMALLOC 0)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_sm0.ASTKMALLOC0) by (apply bv_eq; reflexivity).
  eapply XF.evtF_mono.
  { apply (AFake_sm0gP.stack_malloc_0_gP _ _ _ AIN.AHI_laws L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc m st LB (bv_unsigned sp - 4096) AHP0 MI STK);
    [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia | lia
    | rewrite TP; apply bv_eq; reflexivity
    | eapply XF.rng_sub'; [exact RLO | lia] | exact RIMG | exact RF ]. }
  cbv beta. intros ms' PO.
  destruct PO as (F & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m'
                  & EQ & MI' & ST' & WM & GROW & MUB & FKK & BR).
  destruct BR as [(F0 & _ & ALL) | (FP & F64 & FAB & AH' & FRM & SH')].
  { exfalso. exact (sm_free_contra L LB _ FREE ALL). }
  pose proof HFK as (GE & _).
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, AE.shad x = shadow_of x) by (intros; unfold AE.shad, AE.ASHOFF, shadow_of, SHB; lia).
  unfold smocc_post, FrameA.SM_STK. exists F, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
  split; [exact EQ|].
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold FrameA.fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (AE.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (AE.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (bv_unsigned sp - 4096) / 8 + 2147450880 + ((bv_unsigned sp - 4096 + 4096 - 1) / 8
                    - (bv_unsigned sp - 4096) / 8 + 1) <= bv_unsigned sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : AB.al_fake L / 8 + 1446400 <= (AB.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (AB.al_fake L + 11571200) / 8 <= (bv_unsigned sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : bv_unsigned sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((bv_unsigned sp - 4096) / 8) <= bv_unsigned sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
  pose proof AH' as (_ & _ & _ & HFK').
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in HFK'.
  pose proof (AFI.afake_lb L _ m' 0 F 64 HFK' (or_introl eq_refl)) as (_ & _ & _ & _ & FR1 & FR2 & _).
  change (AFI.fk_fsize 0) with 64.
  split; [lia|]. split; [lia|].
  split; [exact AH'|].
  assert (N8 : nshz F 64 = 8%nat)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct SH' as [[SWF SBA] SWR].
  split.
  { unfold shz0. change (AFI.fk_fsize 0) with 64. rewrite N8, <- SHE.
    lazymatch type of SBA with context [cells_bytes ?CS] =>
      replace (repeat (Z_to_bv 8 0) 8%nat) with (cells_bytes CS) by (vm_compute; reflexivity) end.
    exact SBA. }
  split; [ unfold shw; change (AFI.fk_fsize 0) with 64; rewrite N8, <- SHE; exact SWR |].
  exact FRM.
Qed.

Theorem stack_malloc_occ6a_1 : stack_malloc_occ6a (AHP.AHEAP_P AIN.AHI) 1.
Proof. occ_class constr:(1) AFake_sm1gP.stack_malloc_1_gP AFake_sm1g.ASTKMALLOC1 constr:(128) constr:(16%nat). Qed.

Theorem stack_malloc_occ6a_2 : stack_malloc_occ6a (AHP.AHEAP_P AIN.AHI) 2.
Proof. occ_class constr:(2) AFake_sm2gP.stack_malloc_2_gP AFake_sm2g.ASTKMALLOC2 constr:(256) constr:(32%nat). Qed.

Theorem stack_malloc_occ6a_3 : stack_malloc_occ6a (AHP.AHEAP_P AIN.AHI) 3.
Proof. occ_class constr:(3) AFake_sm3gP.stack_malloc_3_gP AFake_sm3g.ASTKMALLOC3 constr:(512) constr:(64%nat). Qed.

Theorem stack_malloc_occ6a_5 : stack_malloc_occ6a (AHP.AHEAP_P AIN.AHI) 5.
Proof.
  (*           r2 speed (    ): occ_class with C = 5, KIT = AFake_sm5gP.stack_malloc_5_gP, ADDR = AFake_sm5g.ASTKMALLOC5,
     SIZE = 2048, NSH = 256, written out one step per sentence (the one-sentence call took 3.52 s u) *)
  unfold stack_malloc_occ6a.
  intros L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc n lo Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn A0 TP LOLE RLO RIMG RF FREE.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold FrameA.SM_STK in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (bv_unsigned sp - 4096) (bv_unsigned sp))
    by (replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia;
        apply Sm6a_0.sm_mapped_stk; [exact MAP | lia | lia]).
  replace (Z_to_bv 64 (FrameA.A_STKMALLOC 5)) with (Z_to_bv 64 AFake_sm5g.ASTKMALLOC5) by (apply bv_eq; reflexivity).
  eapply XF.evtF_mono.
  { apply (AFake_sm5gP.stack_malloc_5_gP _ _ _ AIN.AHI_laws L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc m st LB (bv_unsigned sp - 4096) AHP0 MI STK);
    [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia | lia
    | rewrite TP; apply bv_eq; reflexivity
    | eapply XF.rng_sub'; [exact RLO | lia] | exact RIMG | exact RF ]. }
  cbv beta. intros ms' PO.
  destruct PO as (F & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m'
                  & EQ & MI' & ST' & WM & GROW & MUB & FKK & BR).
  destruct BR as [(F0 & _ & ALL) | (FP & F64 & FAB & AH' & FRM & SH')].
  { exfalso. exact (sm_free_contra L LB _ FREE ALL). }
  pose proof HFK as (GE & _).
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, AE.shad x = shadow_of x) by (intros; unfold AE.shad, AE.ASHOFF, shadow_of, SHB; lia).
  unfold smocc_post, FrameA.SM_STK. exists F, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
  split; [exact EQ|].
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold FrameA.fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (AE.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (AE.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (bv_unsigned sp - 4096) / 8 + 2147450880 + ((bv_unsigned sp - 4096 + 4096 - 1) / 8
                    - (bv_unsigned sp - 4096) / 8 + 1) <= bv_unsigned sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : AB.al_fake L / 8 + 1446400 <= (AB.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (AB.al_fake L + 11571200) / 8 <= (bv_unsigned sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : bv_unsigned sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((bv_unsigned sp - 4096) / 8) <= bv_unsigned sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
  pose proof AH' as (_ & _ & _ & HFK').
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in HFK'.
  pose proof (AFI.afake_lb L _ m' 5 F 2048 HFK' (or_introl eq_refl)) as (_ & _ & _ & _ & FR1 & FR2 & _).
  change (AFI.fk_fsize 5) with 2048.
  split; [lia|]. split; [lia|].
  split; [exact AH'|].
  assert (N8 : nshz F 2048 = 256%nat)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct SH' as [[SWF SBA] SWR].
  split.
  { unfold shz0. change (AFI.fk_fsize 5) with 2048. rewrite N8, <- SHE.
    lazymatch type of SBA with context [cells_bytes ?CS] =>
      replace (repeat (Z_to_bv 8 0) 256%nat) with (cells_bytes CS) by (vm_compute; reflexivity) end.
    exact SBA. }
  split; [ unfold shw; change (AFI.fk_fsize 5) with 2048; rewrite N8, <- SHE; exact SWR |].
  exact FRM.
Qed.

(* every class the image calls (         's rider 1) *)
Theorem stack_malloc_occ6a_holds : forall c, FrameA.stkm_class c -> stack_malloc_occ6a (AHP.AHEAP_P AIN.AHI) c.
Proof.
  intros c [-> | [-> | [-> | [-> | ->]]]];
    [exact stack_malloc_occ6a_0 | exact stack_malloc_occ6a_1 | exact stack_malloc_occ6a_2
    | exact stack_malloc_occ6a_3 | exact stack_malloc_occ6a_5].
Qed.

End FXG.

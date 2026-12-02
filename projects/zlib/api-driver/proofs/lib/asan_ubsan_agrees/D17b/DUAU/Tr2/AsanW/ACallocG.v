(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/ACallocG.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                               md5
                                     paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: REVIEW-DEC: values, kept: 1048576 (the node region's length), 65536 (a 64 KiB length; its image-low uses are AddrAU.img_lo, fix 3), 262144 / 262143 (the 2^18 mapping granularity and its mask).
   Hand fixes: none.
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(*                               (                     ,           's W8-mallocS bundle; api r2 ASan): D17b/DUA/Tr2/AsanW/ACallocG.v.
   The 11-15         D17b/AsanW/ACallocG.v stores its three proofs as replay text. Its Definitions and statements were
   taken from a replay-free view (                      ;                      ) and kept word for word, relabelled
   (              +             ; the instance word as addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)). Every proof is
   RE-PROVED from the r2 code: rng_fp_leG by rng's definition; calloc_read_gen from ARepKit.kit_cache_pop, AREP's
   instance and thread cells and ALayout; calloc_arep_gen composes F_acache4's walks (calloc_hit_gen; calloc_pre_gen
   to the Refill call, ARefillP.arefillP, calloc_popj_gen) with ARepExt.AREP_frame_ext and ITreeAU2.implF_evtF.
   New helper arefill_W_above (Refill's footprint lies below ATOP). No replay text, no donor text.
   Symbol plus offset only. *)
(* reloc14 63b09a061c956aa859c98426d9df41e7 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import MM_syscalls WStr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepExt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARefill_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARefillP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_acache. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_acache2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_acache3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_acache4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Lemma rng_fp_leG : forall RNG RNG' lo n, fp_le RNG RNG' -> rng RNG lo n -> rng RNG' lo n.
Proof.
  intros RNG RNG' lo n HLE (A & B & Hr). split; [exact A|]. split; [exact B|].
  intros b j Hb Hj. apply HLE, Hr; assumption.
Qed.

(* [comment removed for export] *)
End CANSEC1.
Notation CALLOC_STACK := 1584 (only parsing).
Notation calloc_W L st c sp :=
  ([(sp - CALLOC_STACK, sp);
    (al_t L + 208, al_t L + 3168);
    (AINSTANCE, AINSTANCE + 728);
    (aregion_info L c, aregion_info L c + 128);
    (aregion L c + c_mapped_user (get_cls st c), aregion L c + K_REGION);
    (shad (aregion L c + c_mapped_user (get_cls st c)), shad (aregion L c) + shlen K_REGION)]%Z) (only parsing).

Section CANSEC2. Context {rc : runConstT}.
(*             (r2 re-proof): every piece of Refill's footprint lies below ATOP, so a stack range at or above the callee's
   sp is outside it (the caller's saved-register frame across the Refill call). *)
Lemma arefill_W_above : forall L st c sp A k, alayout_ok L -> 1 <= c <= 30 ->
  ATOP <= sp -> sp <= A -> 0 <= k -> disjoint_from (arefill_W L st c sp) A k.
Proof.
  intros L st c sp A k ALO HC AS SA K0.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  cbn [disjoint_from].
  unfold aregion_info, aregion, shad, shlen, ASHOFF, K_REGION, ARI_STRIDE, AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *.
  rewrite !Z.shiftr_div_pow2 by lia.
  repeat split; right; Z.div_mod_to_equations; lia.
Qed.

Section Calloc.
Variable H : aholes.
Hypothesis HL : ahole_laws H.

(* [comment removed for export] *)
Definition calloc_retG (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : astate) (X : aconc) (c lo : Z) (m : amem)
    (st_pre : astate) (X_pre : aconc) (RNG1 : footprint) (m_pre : amem) (cnt k : Z) (ms1 : machine_state) : Prop :=
     fp_le RNG RNG1 /\ AREP H L st_pre X_pre m_pre /\ arng L RNG1 st_pre
  /\ c_count (get_cls st_pre c) = cnt /\ 0 < cnt
  /\ nth_error (xc_cache (x_cls X_pre c)) (Z.to_nat (cnt - 1)) = Some k /\ busy_of X_pre c k = None /\ 0 <= k < ndist st_pre c
  /\ x_busy X_pre = x_busy X
  /\ a_live st_pre = a_live st /\ a_next st_pre = a_next st /\ a_qloc st_pre = a_qloc st /\ a_qloc_bytes st_pre = a_qloc_bytes st
  /\ a_qglob st_pre = a_qglob st /\ a_qglob_bytes st_pre = a_qglob_bytes st /\ a_nsec st_pre = a_nsec st /\ a_nres st_pre = a_nres st
  /\ munch (calloc_W L st c (bv_unsigned sp)) m m_pre /\ wmono asegs m m_pre /\ mem_inv asegs m_pre
  /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 (stj' : word),
       ms1 = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (aslot_addr L c k)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (ret_pc ra) fc None m1 (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (acache_addr L c, acache_addr L c + 4); (al_t L + 2784, al_t L + 2792)]%Z m_pre m1
    /\ wmono asegs m_pre m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (bv_unsigned sp)
    /\ rw_cells asegs m1 (acache_addr L c) [C4 (Z_to_bv 64 (cnt - 1)); C4 (Z_to_bv 64 (max_count st_pre c)); C8 (Z_to_bv 64 (size_of_class c))]
    /\ rw_cells asegs m1 (al_t L + 2784) [C8 stj'].

(* [comment removed for export] *)
Lemma calloc_read_gen : forall L st X m c cnt,
  alayout_ok L -> AREP H L st X m -> 1 <= c <= 30 -> c_count (get_cls st c) = cnt -> 0 < cnt ->
  exists k chunks stj,
       nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k /\ busy_of X c k = None /\ 0 <= k < ndist st c
    /\ rw_cells asegs m (al_t L + 208 + c * 80) [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 (max_count st c)); C8 (Z_to_bv 64 (size_of_class c))]
    /\ u32arr asegs m (al_t L + 208 + c * 80 + 16) chunks /\ length chunks = 16%nat
    /\ nth_error chunks (Z.to_nat (cnt - 1)) = Some (Z_to_bv 64 (acompact c k)) /\ bv_unsigned (Z_to_bv 64 (acompact c k)) < 2^32
    /\ aslot_addr L c k = al_space_beg L + c * 2^32 + 16 * bv_unsigned (Z_to_bv 64 (acompact c k))
    /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]
    /\ rw_cells asegs m (al_t L + 2784) [C8 stj]
    /\ cnt <= 16
    /\ iclr (al_t L) 4096 /\ al_t L + 4096 <= ATOP /\ al_t L mod 4096 = 0 /\ 0 <= al_space_beg L < 2^47.
Proof.
  intros L st X m c cnt ALO AR HC CNT POS.
  assert (HC' : 1 <= c < K_NUM_CLASSES) by (unfold K_NUM_CLASSES; lia).
  destruct (kit_cache_pop H L st X m c cnt AR HC' CNT POS) as (kk & chunks & NK & NB & KR & CR & CH & LCH & NCH & _).
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & _).
  destruct THR as (T0c & T40 & CACHES & CSTATS & _).
  destruct INST as (I32 & _).
  destruct (CACHES c HC') as [tail (_ & _ & LEN)].
  destruct WF as (SBE & PAE & SAL & SLO & SHI & PERC & _).
  pose proof (PERC c HC') as PC. cbv zeta in PC.
  destruct PC as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & _).
  pose proof (cls_facts c HC) as (S1 & S2 & _).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  (* the stats word: the third 8 bytes of the 32-byte junk block at al_t + 2768 *)
  destruct (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(lia) ltac:(lia)) as [_ ST16].
  destruct (junk_split m (al_t L + 2768 + 16) 8 8 ST16 ltac:(lia) ltac:(lia)) as [ST8 _].
  destruct (c8_of_junk m _ ST8) as [stj STJ].
  replace (al_t L + 2768 + 16) with (al_t L + 2784) in STJ by lia.
  (* the compacted index: k * (S / 16) with (k + 1) * S <= allocated <= mapped <= K_FREEARR_OFF *)
  pose proof (Z.div_mod (size_of_class c) 16 ltac:(lia)) as DM.
  assert (SQ : size_of_class c = 16 * (size_of_class c / 16)) by lia.
  assert (KS : (kk + 1) * size_of_class c <= c_allocated_user (get_cls st c)).
  { pose proof KR as KR'. unfold ndist in KR'.
    pose proof (Z.mul_div_le (c_allocated_user (get_cls st c)) (size_of_class c) ltac:(lia)) as MD.
    pose proof (Z.mul_le_mono_nonneg_r (kk + 1) (c_allocated_user (get_cls st c) / size_of_class c) (size_of_class c)
                  ltac:(lia) ltac:(lia)) as M2.
    lia. }
  assert (AC : 0 <= acompact c kk < 2^32).
  { unfold acompact. destruct A2 as [A2a _]. unfold K_FREEARR_OFF in A2a. rewrite SQ in KS.
    assert (0 <= kk * (size_of_class c / 16)) by (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  exists kk, chunks, stj.
  rewrite (unsigned_lit (acompact c kk)) by lia.
  split; [exact NK|]. split; [exact NB|]. split; [exact KR|].
  split; [exact CR|]. split; [exact CH|]. split; [exact LCH|]. split; [exact NCH|].
  split; [lia|].
  split. { unfold aslot_addr, aregion, acompact, K_REGION. rewrite SQ at 1. ring. }
  split; [exact I32|]. split; [exact STJ|].
  split; [lia|].
  split; [exact TL4|]. split; [exact TL2|]. split; [exact TL3|]. exact SP4.
Qed.

Theorem calloc_arep_gen : forall {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (X : aconc) (c lo size : Z),
  alayout_ok L -> arng L RNG st -> AREP H L st X m -> mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - CALLOC_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (al_t L + 208) -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  16 <= size <= 65536 -> size mod 8 = 0 -> class_id size = c ->
  rng RNG lo (bv_unsigned sp - lo) ->
  (forall st_pre X_pre RNG1 m_pre cnt kk ms1,
     calloc_retG L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st X c lo m st_pre X_pre RNG1 m_pre cnt kk ms1 ->
     implS asegs RNG1 (aembed ATOP (k (apop c st_pre) true)) (epostF Q) ms1) ->
  implS asegs RNG (aembed ATOP (cache_alloc st c k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm) fc None m (seg_rom asegs)).
Proof using HL.
  intros R k Q L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st X c lo size
         ALO ARNG AR MI ST CEIL LO TP Ha0 Ha1 Ha2 Ha3 SZ M8 HC RSTK KONT.
  pose proof (class_facts size ltac:(lia)) as CF. cbv zeta in CF. rewrite HC in CF. destruct CF as (C1 & _).
  assert (HC' : 1 <= c < K_NUM_CLASSES) by (unfold K_NUM_CLASSES; lia).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof ARNG as ARNG0. destruct ARNG0 as (RIMG & RT4 & _).
  word_range sp SPR.
  rewrite cache_alloc_unfold.
  destruct (0 <? c_count (get_cls st c)) eqn:CNTP.
  - (* cache hit: F_acache4.calloc_hit_gen from the Allocate entry to the return *)
    apply Z.ltb_lt in CNTP.
    destruct (calloc_read_gen L st X m c (c_count (get_cls st c)) ALO AR C1 eq_refl CNTP)
      as (kk & chunks & stj & NK & NB & KR & CR & CH & LCH & NCH & IXB & SLOT & SB & STJ & C16 & TI & TA & TM & SBR).
    eapply implF_evtF.
    { exact (calloc_hit_gen RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m (al_t L) size c (c_count (get_cls st c)) (al_space_beg L) lo
               (Z_to_bv 64 (max_count st c)) (Z_to_bv 64 (size_of_class c)) stj chunks (Z_to_bv 64 (acompact c kk))
               ST CEIL ltac:(lia) MI Ha0 Ha1 Ha2 Ha3 SZ M8 HC SB CR CH LCH ltac:(lia) NCH IXB STJ TI TA TM SBR RIMG RSTK RT4). }
    intros ms' HP. unfold cache_hit_post in HP.
    destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU1 & WM1 & MI1 & ST1 & CR1 & [stj' STJ1]).
    rewrite <- SLOT.
    apply (KONT st X RNG m (c_count (get_cls st c)) kk).
    unfold calloc_retG.
    split; [intros ? ? Hb; exact Hb|]. split; [exact AR|]. split; [exact ARNG|]. split; [reflexivity|]. split; [exact CNTP|].
    split; [exact NK|]. split; [exact NB|]. split; [exact KR|].
    do 9 (split; [reflexivity|]).
    split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', stj'.
    split; [reflexivity|]. split; [replace (al_t L + 2792) with (al_t L + 2784 + 8) by lia; exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|].
    split; [exact CR1|]. exact STJ1.
  - (* cache empty: F_acache4.calloc_pre_gen to the Refill call, ARefillP.arefillP, then calloc_popj_gen *)
    apply Z.ltb_ge in CNTP.
    pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & _).
    destruct THR as (T0c & T40 & CACHES & _).
    destruct WF as (_ & _ & _ & _ & _ & PERC & _).
    pose proof (PERC c HC') as PC. cbv zeta in PC. destruct PC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CNTB & _).
    assert (CNT0 : c_count (get_cls st c) = 0) by lia.
    destruct (CACHES c HC') as [tail (CRc & _ & _)]. rewrite CNT0 in CRc.
    eapply implF_evtF.
    { exact (calloc_pre_gen RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m (al_t L) size c lo (Z_to_bv 64 (max_count st c)) (Z_to_bv 64 (if a_cinit st then size_of_class c else 0))
               ST CEIL ltac:(lia) MI Ha0 Ha1 Ha2 Ha3 SZ M8 HC CRc TL4 TL2 RIMG RSTK RT4). }
    intros ms1 HP. unfold calloc_pre_post in HP.
    destruct HP as (t0p & t1p & t2p & a4p & a5p & a6p & a7p & t3p & t4p & t5p & t6p & mp & -> & MUp & WMp & MIp & STp & FRp).
    assert (SP48 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit by lia; lia).
    assert (ARp : AREP H L st X mp).
    { eapply AREP_frame_ext;
        first [ exact HL | exact ALO | exact AR | exact MUp | exact WMp
              | (apply Forall_cons; [| apply Forall_nil]; cbv beta; cbn [fst snd]; intros _; right; right; left; lia) ]. }
    assert (RF : refill_stmt H) by (first [exact (arefillP H HL) | exact (arefillP H)]).
    unfold refill_stmt in RF.
    eapply RF; clear RF.
    all: try lazymatch goal with
         | |- alayout_ok _ => exact ALO
         | |- arng _ _ _ => exact ARNG
         | |- AREP _ _ _ _ _ => exact ARp
         | |- mem_inv _ _ => exact MIp
         | |- stk _ _ _ _ => rewrite SP48; exact STp
         | |- _ <= _ - _ => rewrite SP48; lia
         | |- _ <= _ => exact CEIL
         | |- _ = Z_to_bv 64 ATP => exact TP
         | |- @eq word _ _ => reflexivity
         | |- 1 <= _ < _ => exact HC'
         | |- c_count _ = _ => exact CNT0
         | |- rng _ _ _ => rewrite SP48; eapply rng_sub'; [exact RSTK| lia]
         end.
    intros st_r X' RNG' ms2 RR. unfold refill_ret in RR.
    destruct RR as (FPLE & t0r & t1r & t2r & a1r & a2r & a3r & a4r & a5r & a6r & a7r & t3r & t4r & t5r & t6r & mr & -> & MUr & WMr & MIr & STr
                    & ARr & ARNGr & CIr & CNTr & HALF & XB & XO & LV & NX & QL & QLB & QG & QGB & NS & NR & OTH).
    assert (CP : 0 < c_count (get_cls st_r c)) by lia.
    destruct (calloc_read_gen L st_r X' mr c (c_count (get_cls st_r c)) ALO ARr C1 eq_refl CP)
      as (kk & chunks & stj & NK & NB & KR & CR & CH & LCH & NCH & IXB & SLOT & SB & STJ & C16 & TI & TA & TM & SBR).
    (* the caller's saved registers survive Refill: they sit above its sp *)
    assert (FRr : rw_cells asegs mr (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_transport; [exact FRp | exact MUr | exact WMr |].
      apply arefill_W_above; [exact ALO | exact C1 | lia | lia | lia]. }
    rewrite SP48 in STr.
    pose proof ARNGr as ARNG1. destruct ARNG1 as (RIMGr & RTr & _).
    pose proof (rng_fp_leG RNG RNG' lo (bv_unsigned sp - lo) FPLE RSTK) as RSTKr.
    replace (ret_pc (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm + 0x2b0)))
      with (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm + 0x2b0)) : word)
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    eapply implF_evtF.
    { exact (calloc_popj_gen RNG' sp gp tp t0r t1r t2r a1r a2r a3r a4r a5r a6r a7r s5 s6 s7 s8 s9 s10 s11 t3r t4r t5r t6r
               ra s0 s1 s2 s3 s4 (Z_to_bv 64 1) F fc mr (al_t L) c (c_count (get_cls st_r c)) (al_space_beg L) lo
               (Z_to_bv 64 (max_count st_r c)) (Z_to_bv 64 (size_of_class c)) stj chunks (Z_to_bv 64 (acompact c kk))
               STr CEIL ltac:(lia) MIr ltac:(rewrite unsigned_lit by lia; lia) C1 FRr SB CR CH LCH ltac:(lia) NCH IXB STJ TI TA TM SBR
               RIMGr RSTKr RTr). }
    intros ms' HP. unfold cache_hit_post in HP.
    destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU1 & WM1 & MI1 & ST1 & CR1 & [stj' STJ1]).
    rewrite <- SLOT.
    apply (KONT st_r X' RNG' mr (c_count (get_cls st_r c)) kk).
    unfold calloc_retG.
    split; [exact FPLE|]. split; [exact ARr|]. split; [exact ARNGr|]. split; [reflexivity|]. split; [exact CP|].
    split; [exact NK|]. split; [exact NB|]. split; [exact KR|].
    split; [exact XB|]. split; [exact LV|]. split; [exact NX|]. split; [exact QL|]. split; [exact QLB|].
    split; [exact QG|]. split; [exact QGB|]. split; [exact NS|]. split; [exact NR|].
    split.
    { eapply munch_trans; [eapply munch_weaken; [| exact MUp] | eapply munch_weaken; [| exact MUr]].
      - unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & _). split; [lia | exact I].
      - unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & _).
        rewrite SP48. repeat split; try assumption; lia. }
    split; [eapply wmono_trans; [exact WMp | exact WMr]|].
    split; [exact MIr|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', stj'.
    split; [reflexivity|]. split; [replace (al_t L + 2792) with (al_t L + 2784 + 8) by lia; exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|].
    split; [exact CR1|]. exact STJ1.
Qed.
End Calloc.
End CANSEC2.

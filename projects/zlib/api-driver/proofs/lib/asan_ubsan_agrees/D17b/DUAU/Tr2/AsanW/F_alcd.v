(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/F_alcd.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                             md5
   3e5a41ad2d68f44fe575efc63bab501a: paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: none (r14 printed no REVIEW line).
   Hand fixes: (1) FrameShA (not ported to AU) re-pointed to the placed AU                , AU's     home of the same shad_div: 1 Require, 3 qualified uses.
   EDITION 2 (speed only; supersedes my         ): the dispatch sentence `19: try first [.. | solve_rng ].` (2.142 s u,
   an ENGINE row) names the covering rng hypothesis RTT before solve_rng (`apply (rng_sub' RNG _ _ _ _ RTT); reglia`;
          0.027 s u, solve_rng 2.065 s u), as the DUA row's hint asked (                  ); solve_rng stays the fallback.
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(*               (                     ): r2 port of D17b/AsanW/F_alcd. The         /       text has replay proofs (12 lines, counted by grep -c only, never opened), so the proofs come from the unreplayed DONOR                                                           md5                                  (replay-marker grep count 0;                  ), whose statements equal the       text's (                   0 differing statement lines, the       replay lines masked); relabel_a1 + repath_a1; every proof rebuilt on r2. *)
(* reloc14 b8918755304eecf8f7a615a6b8e7931d *)
(* mmap-port (the reuse walks,          ; r6,          ): W6, SizeClassAllocator64LocalCache::Deallocate with
   DrainHalfMax, against ARecycleS.lcd_stmtA (r6: its continuation also given lcd_retB, items (o), (o'), (v)), with W7
   (rta_stmtA) as ReturnToAllocator's contract. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecycleS F_aensure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.   (*               (   , as ARefillP): shad_div, which 11-15 took from ARepFrame *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*               (    (2), proof only): lia without the context's disjunctions and mod / div facts, else plain lia (the same
   assertion; used only inside `by` proofs, so the proof state after each sentence is unchanged) *)
Local Ltac lia_lean :=
  first [ (repeat match goal with
                  | H : _ \/ _ |- _ => clear H
                  | H : context [Z.modulo] |- _ => clear H
                  | H : context [Z.div] |- _ => clear H
                  end); lia
        | lia ].

Section CANSEC1. Context {rc : runConstT}.


Lemma max_cached_range : forall c, 1 <= c < 32 -> 2 <= max_cached c <= 16.
Proof. intros c Hc. unfold max_cached. lia. Qed.

Lemma size_class_facts : forall c, 1 <= c < 32 -> 0 < size_of_class c /\ size_of_class c mod 16 = 0.
Proof.
  intros c Hc. unfold size_of_class. destruct (Z.leb_spec c 16); [lia|]. destruct (c =? 31); [lia|].
  assert (CC : c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26
               \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
  repeat destruct CC as [CC|CC]; rewrite CC; vm_compute; split; reflexivity.
Qed.

Lemma upd_at_len : forall {T} (l t : list T) y x, upd (l ++ y :: t) (length l) x = l ++ x :: t.
Proof. induction l as [|z l IH]; intros t y x; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma upd_at_len' : forall {T} (l t : list T) y x n, n = length l -> upd (l ++ y :: t) n x = l ++ x :: t.
Proof. intros T l t y x n ->. apply upd_at_len. Qed.

(** ensure_free_array's state touches only the class's mapped free-array size *)
Lemma ensure_st_keep : forall st c nf,
     c_count (get_cls (ensure_st st c nf) c) = c_count (get_cls st c)
  /\ c_num_freed (get_cls (ensure_st st c nf) c) = c_num_freed (get_cls st c)
  /\ a_cinit (ensure_st st c nf) = a_cinit st
  /\ c_mapped_user (get_cls (ensure_st st c nf) c) = c_mapped_user (get_cls st c)
  /\ c_allocated_user (get_cls (ensure_st st c nf) c) = c_allocated_user (get_cls st c).
Proof.
  intros st c nf. unfold ensure_st. destruct (_ <=? _); [repeat split|].
  rewrite get_cls_put_cls_eq. repeat split.
Qed.

(** ensure_ret's two cases are ensure_st *)
Lemma ensure_case_st : forall st c nf new st2 (RNG RNG' : footprint) (P : Prop),
  ((4 * nf <= c_mapped_free_array (get_cls st c) /\ new = c_mapped_free_array (get_cls st c) /\ st2 = st /\ RNG' = RNG)
   \/ (c_mapped_free_array (get_cls st c) < 4 * nf /\ new = rup (4 * nf) K_FREEARR_MAP
       /\ st2 = put_cls c (cls_set_mapped_free_array new (get_cls st c)) st /\ P)) ->
  st2 = ensure_st st c nf.
Proof.
  intros st c nf new st2 RNG RNG' P [(H1 & _ & -> & _) | (H1 & -> & -> & _)].
  - rewrite ensure_st_have by lia. reflexivity.
  - rewrite ensure_st_grow by lia. rewrite (Z.mul_comm nf 4). reflexivity.
Qed.

(** F_agetfrom.u32arr_skipn and ARefillP.u32arr_firstn, copied *)
Lemma u32arr_skipnL : forall m A ws k, u32arr asegs m A ws -> (k <= length ws)%nat ->
  u32arr asegs m (A + 4 * Z.of_nat k) (skipn k ws).
Proof.
  intros m A ws k [[B0 [B1 B]] [W0 [W1 W]]] K. rewrite u32s_length in B1.
  split.
  - split; [lia|]. split; [rewrite u32s_length, length_skipn; lia|].
    intros i Hi. rewrite u32s_length, length_skipn in Hi.
    specialize (B (4 * k + i)%nat ltac:(rewrite u32s_length; lia)).
    replace (A + Z.of_nat (4 * k + i)) with (A + 4 * Z.of_nat k + Z.of_nat i) in B by lia. rewrite B.
    rewrite <- (firstn_skipn k ws) at 1. rewrite u32s_app, nth_error_app2 by (rewrite u32s_length, length_firstn; lia).
    rewrite u32s_length, length_firstn. f_equal. lia.
  - split; [lia|]. split; [rewrite length_skipn; lia|].
    intros i Hi. rewrite length_skipn in Hi. specialize (W (4 * Z.of_nat k + i) ltac:(lia)).
    replace (A + (4 * Z.of_nat k + i)) with (A + 4 * Z.of_nat k + i) in W by lia. exact W.
Qed.
Lemma u32arr_firstnL : forall m A ws k, u32arr asegs m A ws -> (k <= length ws)%nat -> u32arr asegs m A (firstn k ws).
Proof.
  intros m A ws k [[B0 [B1 B]] [W0 [W1 W]]] K. rewrite u32s_length in B1. split.
  - split; [lia|]. split; [rewrite u32s_length, length_firstn; lia|].
    intros i Hi. rewrite u32s_length, length_firstn in Hi.
    rewrite <- (firstn_skipn k ws) in B. specialize (B i ltac:(rewrite u32s_length, length_app, length_firstn, length_skipn; lia)).
    rewrite u32s_app, nth_error_app1 in B by (rewrite u32s_length, length_firstn; lia). exact B.
  - split; [lia|]. split; [rewrite length_firstn; lia|]. intros i Hi. rewrite length_firstn in Hi. apply W. lia.
Qed.

(* a raw cell list crosses a munch, its separation by [solver] (F_aqcr's trc) *)
Local Ltac trc M WMx H solver :=
  let mc := lazymatch type of M with munch _ _ ?x => x end in
  let A := lazymatch type of H with rw_cells _ _ ?a _ => a end in
  let cs := lazymatch type of H with rw_cells _ _ _ ?c => c end in
  let H' := fresh H in
  assert (H' : rw_cells asegs mc A cs) by (eapply cells_frame; [exact H| exact M| exact WMx| solver]);
  clear H; rename H' into H.

(* F_adealloc's astore, for a u32 array *)
Local Ltac astore32 ST4 i :=
  lazymatch type of ST4 with u32arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u32arr_store_ok asegs mm A ws i (wa (A + 4 * i)) ST4 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le4 ?v)) _) =>
      let S2 := fresh "CH" in
      pose proof (u32arr_write asegs mm A ws i v ST4 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 4 * i)%Z with E in S2 by lia;
      clear ST4; store_done; try clear SOK; rename S2 into ST4
    end
  end.

(** Deallocate's common tail ([a1115] .. ret): the chunk's compact pointer stored at the cache's count, the count up by
    one, the cache's allocated-bytes stat down by the class size (amoadd), the frame popped *)
Lemma lcd_tail : forall RNG (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (xra x9 x18 x19 x20 a5 a6 a7 : word) (F : bvmap 5 word) fc (m : amem) (lo CA T0 SB AB c ki cnt mc : Z)
    (CL : list word) (stj : word),
  stk asegs m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 -> mem_inv asegs m ->
  rw_cells asegs m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells asegs m (AINSTANCE + 32) [C8 (Z_to_bv 64 SB)] ->
  rw_cells asegs m CA [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 mc); C8 (Z_to_bv 64 (size_of_class c))] ->
  u32arr asegs m (CA + 16) CL -> length CL = 16%nat -> 0 <= cnt < 16 -> 0 <= mc < 2^31 ->
  rw_cells asegs m (T0 + 2576) [C8 stj] ->
  CA = T0 + c * 80 -> T0 mod 8 = 0 -> 4096 <= T0 -> T0 + 3888 <= ATOP ->
  AB = SB + c * 4294967296 + ki * size_of_class c -> 1 <= c < 32 -> 0 <= ki ->
  ki * size_of_class c + size_of_class c <= 3758096384 -> size_of_class c mod 16 = 0 -> 0 < size_of_class c ->
  17594333495296 <= SB -> SB + 137438953472 + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG T0 3888 ->
  (forall (m' : amem) (stj' a0' a1' a2' a3' a4' : word),
      munch [(bv_unsigned sp - 48, bv_unsigned sp); (CA, CA + 4); (CA + 16 + 4 * cnt, CA + 20 + 4 * cnt);
             (T0 + 2576, T0 + 2584)] m m' ->
      wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
      rw_cells asegs m' CA [C4 (Z_to_bv 64 (cnt + 1)); C4 (Z_to_bv 64 mc); C8 (Z_to_bv 64 (size_of_class c))] ->
      u32arr asegs m' (CA + 16) (upd CL (Z.to_nat cnt) (Z_to_bv 64 (acompact c ki))) ->
      rw_cells asegs m' (T0 + 2576) [C8 stj'] ->
      Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG Q
    (MS (mkR xra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 CA) x9 (Z_to_bv 64 T0) (Z_to_bv 64 AINSTANCE)
             (Z_to_bv 64 c) (Z_to_bv 64 AB) (Z_to_bv 64 cnt) a5 a6 a7 x18 x19 x20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv + 0x44)) fc None m (seg_rom asegs)).
Proof.
  intros until stj. intros ST CEIL LO MI FR ISB AC1 AC2 LCL CNT MCB STJ ECA T08 T0L T0H EAB CR KI KS S16 SPOS SP1 SP2
    RIMG RSTK RT0 KONT. unfold AINSTANCE in *.
  match type of ISB with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in ISB end.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (CA, CA + 4); (CA + 16 + 4 * cnt, CA + 20 + 4 * cnt);
                          (T0 + 2576, T0 + 2584)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
  assert (KX : 0 <= ki * size_of_class c) by (clear - KI SPOS; nia).
  assert (AMOT : amo_aligned AD (Z_to_bv 64 (T0 + 2576)) = true)
    by (apply amo_alignedD_intro; [lia| clear - T08; lia]).
  step. clear ISB.                             (* ld a1,32(a1): the space beginning *)
  step.                                        (* sll a2,a2,32 *)
  setreg 12 (Z_to_bv 64 (c * 4294967296)) ltac:(rewrite unsigned_lit by lia; f_equal; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  step.                                        (* sub a3,a3,a2 *)
  setreg 13 (Z_to_bv 64 (AB - c * 4294967296)) ltac:(rewrite !unsigned_lit by lia; reflexivity).
  step.                                        (* sll a2,a4,32 *)
  setreg 12 (Z_to_bv 64 (cnt * 4294967296)) ltac:(rewrite unsigned_lit by lia; f_equal; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  step.                                        (* add a4,a4,1 *)
  step.                                        (* sub a3,a3,a1 *)
  setreg 13 (Z_to_bv 64 (ki * size_of_class c)) ltac:(rewrite !unsigned_lit by lia; f_equal; lia).
  step.                                        (* ld a1,8(s0): the class size *)
  step.                                        (* add a0,a0,2047 *)
  step.                                        (* srl a2,a2,30 *)
  setreg 12 (Z_to_bv 64 (4 * cnt)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftr_div_pow2 by lia; f_equal;
    change (2 ^ 30) with 1073741824; replace (cnt * 4294967296) with (4 * cnt * 1073741824) by ring;
    rewrite Z.div_mul by lia; reflexivity).
  step.                                        (* add a0,a0,529 *)
  step.                                        (* add a2,s0,a2 *)
  step.                                        (* srl a3,a3,4 *)
  setreg 13 (Z_to_bv 64 (acompact c ki)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftr_div_pow2 by lia; f_equal;
    unfold acompact; change (2 ^ 4) with 16; pose proof S16 as S16';
    apply (proj1 (Z.mod_divide _ 16 ltac:(lia))) in S16'; destruct S16' as [s Hs]; rewrite Hs;
    replace (ki * (s * 16)) with (ki * s * 16) by ring; rewrite !Z.div_mul by lia; reflexivity).
  step.                                        (* sw a4,0(s0): the count *)
  astore32 AC2 cnt.                            (* sw a3,16(a2): the chunk *)
  step.                                        (* neg a1,a1 *)
  amo_stepA AMOT.                              (* amoadd.d zero,a1,(a0): the stat *)
  do 6 step.                                   (* the callee-saved reloads *)
  step.                                        (* add sp,sp,48 *)
  step.                                        (* ret *)
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. eapply KONT; eassumption.
Qed.

Section W6.
  Hypothesis RTA : ARecycleS.rta_stmtA.

  (** W6 against ARecycleS r5's lcd_stmtA (r5 took the premises of mmap-port's FINAL list: lcd_pre's thread block
      page-aligned, for Deallocate's amoadd.d on the stat word, and the slot below the free array, for the compact
      pointer) *)
  Theorem lcd_spec : ARecycleS.lcd_stmtA.
  Proof.
    unfold ARecycleS.lcd_stmtA. intros until sj.
    intros KFO ST CEIL LO MI TP E0 E1 E2 E3 KI PRE RSTK KONT.
    subst a0 a1 a2 a3 tp. unfold ARecycleS.LCD_STK, ARecycleS.RTA_STK in LO.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    unfold ARecycleS.lcd_pre in PRE. cbv zeta in PRE.
    destruct PRE as (CI & CR & ACC & LCC & MC0 & MCB & STJ & M3 & REG & FA & LFR & USJ & LSJ & AZ & SBE & MFA1 & NFM & MFA2 & MFA3
                     & SP1 & SP2 & SP3 & CX1 & CX2 & TT1 & TT2 & D1 & D2 & D3 & RIMG & RCTX & RTT & RRI & RFA & AIC & TIC & TAL).
    pose proof ACC as (tail & AC1 & AC2 & AC3).
    pose proof STJ as [stj STJ0].
    pose proof M3 as (PCc & RCc & TIc & TKc & T88 & TSD & CTc & ISB & IREL & ISE & IPRE).
    clear PCc RCc TIc TKc T88 TSD CTc IREL ISE IPRE.
    box D1. box D2. box D3.
    unfold max_count in *. rewrite CI in AC1, MC0, MCB, MFA3.
    unfold K_NUM_CLASSES in CR.
    pose proof (max_cached_range c CR) as MCR.
    unfold AINSTANCE, AIMG_HI, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, ATP88, ATSD in *.
    unfold acache_addr in AC1, AC2, STJ0 |- *. rewrite Z.mul_0_l, Z.add_0_r in STJ0.
    pose proof TIC as T4096. unfold iclr in T4096. destruct T4096 as [T4096 _].
    (* the class's PerClass record CA, its chunk array CL (16 words) *)
    remember (al_t L + 208 + c * 80) as CA eqn:ECA.
    assert (LCL : length (map (fun k0 => Z_to_bv 64 (acompact c k0)) (xc_cache (x_cls X c)) ++ tail) = 16%nat)
      by (rewrite length_app, length_map; exact AC3).
    remember (map (fun k0 => Z_to_bv 64 (acompact c k0)) (xc_cache (x_cls X c)) ++ tail) as CL eqn:ECL.
    pose proof (size_class_facts c CR) as (SPOS & S16).
    assert (KS : ki * size_of_class c + size_of_class c <= 3758096384) by (unfold K_FREEARR_OFF in KFO; lia).
    assert (EAB : aslot_addr L c ki = al_space_beg L + c * 4294967296 + ki * size_of_class c)
      by (unfold aslot_addr, aregion, K_REGION; reflexivity).
    word_range sp SPR.
    iprefix.
    pose proof (munch_refl [(bv_unsigned sp - 1136, bv_unsigned sp); (CA, CA + 80); (al_t L + 208 + 2576, al_t L + 208 + 2584)] m) as MU0.
    pose proof (wmono_refl asegs m) as WM0.
    carve_frame 48%nat ST.
    step. step. step. step. step. step. step.   (*               (   ): the donor's do 7 step as 7 sentences *)
    step. if_cases K0; zify_cond K0. { exfalso. lia. }        (* beqz a2 *)
    step. step. if_cases K1; zify_cond K1. { exfalso. lia. }  (* li a4,32; bgeu a2,a4 *)
    step. step. step.                                         (* li a4,80; mul s0; add s0,a0,s0 *)
    setreg 8 (Z_to_bv 64 CA) ltac:(rewrite unsigned_lit by lia; f_equal; lia).
    lstep.                                                    (* lw a5,4(s0): max_count *)
    step. if_cases K2; zify_cond K2. { exfalso. lia. }        (* beqz a5 *)
    lstep.                                                    (* lw a4,0(s0): count *)
    step. if_cases K3; zify_cond K3.                          (* beq a4,a5 *)
    2: { (* the cache has room: Deallocate's tail at once *)
      assert (CNT : 0 <= c_count (get_cls st c) < 16) by lia.
      setreg 10 (Z_to_bv 64 (al_t L + 208)) ltac:(f_equal; lia).
      eapply lcd_tail;
        [exact ST| exact CEIL| lia| exact MI| exact FR| exact ISB| exact AC1| exact AC2| exact LCL| exact CNT| lia
        | exact STJ0| lia| clear - TAL; lia| lia| lia| exact EAB| lia| lia| exact KS| exact S16| exact SPOS| exact SP1
        | exact SP2| exact RIMG| exact RSTK| solve_rng| ].
      intros m' stj' a0' a1' a2' a3' a4' MUt WMt MIt STt AC1' AC2' STJ'.
      cbv beta.
      (* the model: the cache has room *)
      assert (CDE : cache_dealloc st c k = k (put_cls c (cls_set_count (c_count (get_cls st c) + 1) (get_cls st c)) st)).
      { unfold cache_dealloc, init_cache, max_count. cbv zeta. repeat (rewrite CI; cbv beta iota).
        rewrite (proj2 (Z.eqb_neq _ _) K3). reflexivity. }
      rewrite CDE.
      set (st' := put_cls c (cls_set_count (c_count (get_cls st c) + 1) (get_cls st c)) st).
      assert (GC : get_cls st' c = cls_set_count (c_count (get_cls st c) + 1) (get_cls st c))
        by (unfold st'; apply get_cls_put_cls_eq).
      assert (CIn : a_cinit st' = true) by exact CI.
      (* the whole footprint, m -> m' *)
      assert (MUA : munch [(bv_unsigned sp - 1136, bv_unsigned sp); (CA, CA + 80);
                           (al_t L + 208 + 2576, al_t L + 208 + 2584)] m m').
      { eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUt]].
        intros xq (O1 & O2 & O3 & _). refine (conj _ (conj _ (conj _ (conj O3 I)))); clear - O1 O2 CNT; lia. }
      assert (WMA : wmono asegs m m') by (eapply wmono_trans; [exact WM0| exact WMt]).
      unbox D1. unbox D2. unbox D3.
      eapply KONT with (X' := ARecycleS.x_cache_set X c (xc_cache (x_cls X c) ++ [ki])).
      - apply fp_le_refl.
      - unfold st', AsanCtrlSt.cache_dealloc_st, init_cache, max_count. cbv zeta. repeat (rewrite CI; cbv beta iota).
        rewrite (proj2 (Z.eqb_neq _ _) K3). reflexivity.
      - unfold ARecycleS.lcd_ret. cbv zeta. split.
        { left. unfold max_count. rewrite CI. split; [lia| reflexivity]. }
        split; [| split].
        + (* the cache record and its chunk array *)
          unfold acache_cells. cbv zeta. unfold ARecycleS.x_cache_set. cbn [x_cls]. rewrite Z.eqb_refl. cbn [xc_cache].
          destruct tail as [|y tail0]; [exfalso; cbn [length] in AC3; lia|].
          exists tail0. rewrite GC. cbn [c_count cls_set_count]. unfold max_count. rewrite CIn.
          unfold acache_addr. rewrite <- ECA. split; [exact AC1'| split].
          * rewrite ECL in AC2'.
            replace (Z.to_nat (c_count (get_cls st c)))
              with (length (map (fun k0 => Z_to_bv 64 (acompact c k0)) (xc_cache (x_cls X c)))) in AC2'
              by (rewrite length_map; lia).
            rewrite upd_at_len in AC2'. rewrite map_app. cbn [map]. rewrite <- app_assoc. exact AC2'.
          * rewrite length_app. cbn [length] in AC3 |- *. lia.
        + (* the region info, untouched *)
          eapply (aregion_cells_frame L _ m m' MUA WMA st st' c REG); try (rewrite GC; reflexivity).
          unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE. change (2^37) with 137438953472. cbn [disjoint_from].
          clear - D3 ECA CNT CR SP2 CEIL LO TT2 T4096; lia.
        + (* the free array, untouched *)
          unfold afreearray in FA |- *. cbv zeta in FA |- *.
          unfold ARecycleS.x_cache_set. cbn [x_cls]. rewrite Z.eqb_refl. cbn [xc_free].
          rewrite GC. cbn [c_num_freed c_mapped_free_array cls_set_count].
          destruct FA as (FAa & FAb & FAc).
          assert (FA0 : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384)
            by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; reflexivity).
          assert (FSB : shad (afreearr L c) + shlen K_FREEARR_MAX <= 17594333495296 /\ 2147450880 <= shad (afreearr L c))
            by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div, FA0; unfold K_FREEARR_MAX, ASHOFF; clear - SP2 ATHI CR SP1;
                Z.div_mod_to_equations; lia).
          assert (SMX : shlen (c_mapped_free_array (get_cls st c)) <= shlen K_FREEARR_MAX)
            by (rewrite !shlen_div; apply Z.div_le_mono; lia).
          unfold sclr, KLS in TT1.
          split; [| split].
          * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact FAa| exact MUA| exact WMA|]. rewrite length_map, LFR. cbn [disjoint_from].
            rewrite FA0. unfold K_FREEARR_MAX in *. clear - D3 ECA CNT CR SP2 CEIL LO TT2 T4096 MFA3 MC0 MCR LFR; lia.
          * eapply junk_frame; [exact FAb| exact MUA| exact WMA|]. intros _. cbn [disjoint_from].
            rewrite FA0. unfold K_FREEARR_MAX in *. clear - D3 ECA CNT CR SP2 CEIL LO TT2 T4096 MFA1 LFR; lia.
          * eapply junk_frame; [exact FAc| exact MUA| exact WMA|]. intros _. cbn [disjoint_from].
            clear - TT1 FSB SMX ECA CNT CR SP1 SP2 CEIL LO TT2 T4096; lia.
      - (* lcd_retB: nothing grew *)
        unfold ARecycleS.lcd_retB. cbv zeta. rewrite GC. cbn [c_mapped_free_array cls_set_count].
        assert (FA0 : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384)
          by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; reflexivity).
        assert (FSB : shad (afreearr L c) + shlen K_FREEARR_MAX <= 17594333495296 /\ 2147450880 <= shad (afreearr L c))
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div, FA0; unfold K_FREEARR_MAX, ASHOFF; clear - SP2 ATHI CR SP1;
              Z.div_mod_to_equations; lia).
        assert (AFM8 : afreearr L c mod 8 = 0) by (rewrite FA0; clear - SP3; lia).
        assert (MF8 : c_mapped_free_array (get_cls st c) mod 8 = 0) by (unfold K_FREEARR_MAP in MFA2; clear - MFA2; lia).
        assert (SMX : shlen (c_mapped_free_array (get_cls st c)) <= shlen K_FREEARR_MAX)
          by (rewrite !shlen_div; apply Z.div_le_mono; lia).
        unfold sclr, KLS in TT1.
        split; [left; reflexivity|]. split.
        + eapply azero_frame; [exact AZ| exact MUA| exact WMA|]. intros _.
          rewrite (shad_add_shlen _ _ AFM8).
          assert (AZE2 : shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))
                         = shlen K_FREEARR_MAX - shlen (c_mapped_free_array (get_cls st c)))
            by (rewrite !shlen_div; unfold K_FREEARR_MAX; clear - MF8; Z.div_mod_to_equations; lia).
          rewrite AZE2. cbn [disjoint_from].
          assert (0 <= shlen (c_mapped_free_array (get_cls st c))) by (rewrite shlen_div; apply Z.div_pos; lia).
          clear - TT1 FSB SMX ECA CNT CR SP1 SP2 CEIL LO TT2 T4096 H; lia.
        + exists sj. split; [| exact LSJ].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact USJ| exact MUt| exact WMt|]. rewrite LSJ. change (8 * Z.of_nat 46) with 368.
          cbn [disjoint_from]. clear - ECA CNT CR CEIL LO TT2; lia.
      - (* the footprint inside W6's *)
        eapply munch_weaken; [| exact MUA].
        intros xq OK. unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr in OK.
        destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
        refine (conj _ (conj _ (conj _ I))); clear - O1 O2 O3 ECA CNT CR; lia.
      - exact WMA.
      - exact MIt.
      - exact STt.
      - eapply (F_aensure.m3_cells_frame L m m' _ M3 MUA WMA).
        unfold iclr, AIMG_HI, AIMG_LO in TIC.
        repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI, AIMG_LO; split; clear - D1 TIC AIC CX2 CEIL LO ECA CNT CR TT2 T4096; lia|]).
        apply Forall_nil. }
    (* the cache is full: DrainHalfMax first *)
    do 7 step.                                                (* the argument shuffle *)
    step.                                                     (* jal DrainHalfMax *)
    carve_frame 64%nat ST.
    do 3 step.                                                (* add sp,-64; sd ra,56; sd zero,40 *)
    step.                                                     (* sd zero,48 *)
    lstep.                                                    (* lw a6,0(a1): the count, = max *)
    lstep.                                                    (* lwu a5,4(a1): max *)
    step.                                                     (* sd a2,8(sp): the mapper's allocator *)
    do 3 step.                                                (* sd zero,16 / 24 / 32 *)
    step.                                                     (* srl a5,a5,1 *)
    setreg 15 (Z_to_bv 64 (max_cached c / 2)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    step. step.                                               (* sll a4,a6,32; srl a4,a4,32 *)
    setreg 14 (Z_to_bv 64 (c_count (get_cls st c))) ltac:(rewrite (unsigned_lit (c_count _)) by lia;
      rewrite Z.shiftl_mul_pow2 by lia; change (2^32) with 4294967296; rewrite unsigned_lit by lia;
      rewrite Z.shiftr_div_pow2 by lia; change (2^32) with 4294967296; rewrite Z.div_mul by lia; reflexivity).
    step. if_cases K4; zify_cond K4. { exfalso. lia. }        (* bltu a6,a5 *)
    step.                                                     (* sub a4,a4,a5 *)
    setreg 14 (Z_to_bv 64 (c_count (get_cls st c) - max_cached c / 2)) ltac:(rewrite !unsigned_lit by lia; reflexivity).
    step.                                                     (* add a0,a0,2047 *)
    step.                                                     (* sw a4,0(a1): the count less half *)
    step.                                                     (* add a6,a0,513: the cache's stats *)
    step.                                                     (* sll a4,a4,2 *)
    setreg 14 (Z_to_bv 64 (4 * (c_count (get_cls st c) - max_cached c / 2))) ltac:(rewrite unsigned_lit by lia;
      rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
    step. step.                                               (* add a1,a1,a4; add a4,a1,16: the drained chunks *)
    step. step. step.                                         (* add a1,sp,8; mv a0,a2; mv a2,a6 *)
    step.                                                     (* jal ReturnToAllocator *)
    ihere.
    (* the model: half the cache to the free array, through ensure_free_array *)
    set (kD := fun (st2 : astate) (ok : bool) => if negb ok then aundef_ USpin (k st2) else
           k (put_cls c (cls_set_count (c_count (get_cls st2 c) - max_cached c / 2 + 1)
                           (cls_set_num_freed (c_num_freed (get_cls st2 c) + max_cached c / 2) (get_cls st2 c))) st2)).
    assert (CDE : cache_dealloc st c k = ensure_free_array st c (c_num_freed (get_cls st c) + max_cached c / 2) kD).
    { unfold cache_dealloc, init_cache, max_count. cbv zeta. repeat (rewrite CI; cbv beta iota).
      rewrite (proj2 (Z.eqb_eq _ _) K3). reflexivity. }
    rewrite CDE.
    (* the drained chunks: the cache's upper half *)
    set (d := c_count (get_cls st c) - max_cached c / 2).
    set (ks := skipn (Z.to_nat d) (xc_cache (x_cls X c))).
    assert (LKS : Z.of_nat (length ks) = max_cached c / 2) by (unfold ks, d; rewrite length_skipn; lia).
    unbox D1. unbox D2. unbox D3.
    lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (U32KS : u32arr asegs mm (CA + 4 * d + 16) (map (fun k0 => Z_to_bv 64 (acompact c k0)) ks))
        by (pose proof (u32arr_skipnL _ _ _ (Z.to_nat d) AC2 ltac:(lia)) as U1;
            rewrite ECL, skipn_app, length_map in U1;
            replace (Z.to_nat d - length (xc_cache (x_cls X c)))%nat with 0%nat in U1 by lia;
            rewrite skipn_O, skipn_map in U1; fold ks in U1;
            pose proof (u32arr_firstnL _ _ _ (length (map (fun k0 => Z_to_bv 64 (acompact c k0)) ks)) U1
                          ltac:(rewrite length_app; lia)) as U2;
            rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all in U2;
            replace (CA + 16 + 4 * Z.of_nat (Z.to_nat d)) with (CA + 4 * d + 16) in U2 by lia; exact U2);
      assert (M3' : F_aensure.m3_cells L mm)
        by (eapply (F_aensure.m3_cells_frame L m mm _ M3 MU0 WM0);
            unfold iclr, AIMG_HI, AIMG_LO in TIC;
            repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI, AIMG_LO; split;
              clear - D1 TIC AIC CX2 CEIL LO ECA CR TT2 T4096; lia|]);
            apply Forall_nil);
      assert (REG' : aregion_cells L st mm c)
        by (eapply (aregion_cells_frame L _ m mm MU0 WM0 st st c REG); try reflexivity;
            unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; cbn [disjoint_from];
            clear - D3 ECA CR SP2 CEIL LO TT2 T4096; lia);
      assert (FA0 : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384)
        by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; reflexivity);
      assert (FSB : shad (afreearr L c) + shlen K_FREEARR_MAX <= 17594333495296 /\ 2147450880 <= shad (afreearr L c))
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div, FA0; unfold K_FREEARR_MAX, ASHOFF; clear - SP2 ATHI CR SP1;
            Z.div_mod_to_equations; lia);
      assert (SMX : shlen (c_mapped_free_array (get_cls st c)) <= shlen K_FREEARR_MAX)
        by (rewrite !shlen_div; apply Z.div_le_mono; lia);
      assert (FA' : afreearray L st X mm c)
        by (unfold afreearray in FA |- *; cbv zeta in FA |- *; destruct FA as (FAa & FAb & FAc);
            unfold sclr, KLS in TT1;
            split; [| split];
            [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact FAa| exact MU0| exact WM0|]; rewrite length_map, LFR; cbn [disjoint_from];
              rewrite FA0; unfold K_FREEARR_MAX in *; clear - D3 ECA CR SP2 CEIL LO TT2 T4096 MFA3 MC0 MCR LFR; lia
            | eapply junk_frame; [exact FAb| exact MU0| exact WM0|]; intros _; cbn [disjoint_from];
              rewrite FA0; unfold K_FREEARR_MAX in *; clear - D3 ECA CR SP2 CEIL LO TT2 T4096 MFA1 LFR; lia
            | eapply junk_frame; [exact FAc| exact MU0| exact WM0|]; intros _; cbn [disjoint_from];
              clear - TT1 FSB SMX ECA CR SP1 SP2 CEIL LO TT2 T4096; lia ]);
      assert (AFM8 : afreearr L c mod 8 = 0) by (rewrite FA0; clear - SP3; lia);
      assert (MF8 : c_mapped_free_array (get_cls st c) mod 8 = 0) by (unfold K_FREEARR_MAP in MFA2; clear - MFA2; lia);
      assert (AZ' : azero mm (shad (afreearr L c + c_mapped_free_array (get_cls st c)))
                             (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))))
        by (eapply azero_frame; [exact AZ| exact MU0| exact WM0|]; intros _;
            rewrite (shad_add_shlen _ _ AFM8);
            assert (AZE2 : shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))
                           = shlen K_FREEARR_MAX - shlen (c_mapped_free_array (get_cls st c)))
              by (rewrite !shlen_div; unfold K_FREEARR_MAX; clear - MF8; Z.div_mod_to_equations; lia);
            rewrite AZE2; cbn [disjoint_from]; unfold sclr, KLS in TT1;
            assert (0 <= shlen (c_mapped_free_array (get_cls st c))) by (rewrite shlen_div; apply Z.div_pos; lia);
            clear - TT1 FSB SMX ECA CR SP1 SP2 CEIL LO TT2 T4096 H; lia)
    end.
    rewrite <- LKS.
    eapply (RTA RNG R kD Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ L st X c lo
              (CA + 4 * d + 16) ks sj).
    (*               (   , proof only): the one `first` over all goals in two sentences, the alternatives in the same order *)
    all: try first [ exact ST | exact CEIL | exact MI | reflexivity | exact M3' | exact REG' | exact FA' | exact LFR
                   | exact U32KS | exact USJ | exact LSJ | exact AZ' | exact SBE | exact MFA1 | exact MFA2 | exact SP1 ].
    all: try first [ exact SP3 | exact CX1 | exact CX2 | exact TT1 | exact TT2 | exact D1 | exact D2 | exact D3 ].
    (*               (   , proof only): the dispatch over the 22 open goals one goal per sentence, last goal first *)
    22: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    21: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    20: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    (*           (ed.2, speed only): goal 19 is rng RNG (CA + 4 * d + 16) (4 * Z.of_nat (length ks)), covered by RTT;
       solve_rng tried RSTK, RFA and RRI first (one failing reglia each, ~0.67 s u), so RTT is named before it *)
    19: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM
                  | (apply (rng_sub' RNG _ _ _ _ RTT); reglia) | solve_rng ].
    18: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    17: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    16: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    15: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    14: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    13: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    12: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    11: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    10: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    9: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    8: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    7: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    6: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    5: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    4: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    3: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    2: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    1: try first [ exact RIMG | exact RCTX | exact RTT | exact RRI | exact RFA | exact TIC | exact NFM | solve_rng ].
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;
              first [ (rewrite unsigned_lit by lia;
                       match goal with H : stk asegs _ ?l ?x |- stk asegs _ ?l ?y => replace y with x by lia; exact H end)
                    | (unfold d in *; rewrite ?unsigned_lit by lia; rewrite ?LKS, ?FA0;
                       unfold ARecycleS.RTA_STK, aregion_info, ARI_STRIDE, K_SPACE_SIZE, K_SPACE_EXTRA, K_NUM_CLASSES,
                         AIMG_HI, K_FREEARR_MAX in *;
                       change (2^37) with 137438953472 in *;
                       clear - D3 ECA CR SP2 CEIL LO TT2 T4096 MFA3 MCR K3 AIC LFR SPR; lia)
                    | (unfold d in *; rewrite ?LKS; unfold sclr, KLS in TT1;
                       clear - TT1 FSB ECA CR MCR K3 MC0 MCB T4096; lia) ]).
    (* back from ReturnToAllocator *)
    intros st2 RNG' m' y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 RR.
    unfold kD. cbv beta iota. cbn [negb].
    unfold ARecycleS.rta_ret in RR. cbv zeta in RR.
    destruct RR as (m0 & mE & MU0R & WM0R & ENS & MUR & WMR & MIR & STR & REGR & FAR & M3R).
    unfold F_aensure.ensure_ret in ENS. cbv zeta in ENS.
    destruct ENS as (FPL & new & sj' & ECASE & NEWB & NEWL & NEWM & MUE & WME & MIE & STE & RGE & USJE & LSJE & AZE & M3E).
    rewrite (unsigned_lit (bv_unsigned sp + -112)) in MU0R, MUE, MUR, STR by lia.
    rewrite (unsigned_lit (bv_unsigned sp + -112 - 128)) in MUE by lia.
    unfold sclr, KLS in TT1.
    assert (SHE : 2147450880 <= shad (afreearr L c + c_mapped_free_array (get_cls st c))
                  /\ shad (afreearr L c + c_mapped_free_array (get_cls st c)) + shlen (new - c_mapped_free_array (get_cls st c))
                     <= 17594333495296).
    { rewrite (shad_add_shlen _ _ AFM8).
      assert (E2 : shlen (new - c_mapped_free_array (get_cls st c)) = shlen new - shlen (c_mapped_free_array (get_cls st c)))
        by (rewrite !shlen_div; unfold K_FREEARR_MAP in NEWM; clear - MF8 NEWM; Z.div_mod_to_equations; lia).
      assert (E3 : shlen new <= shlen K_FREEARR_MAX) by (rewrite !shlen_div; apply Z.div_le_mono; lia).
      assert (E4 : 0 <= shlen (c_mapped_free_array (get_cls st c))) by (rewrite shlen_div; apply Z.div_pos; lia).
      rewrite E2. clear - FSB E3 E4. lia. }
    (* the cells the rest reads cross ensure's and ReturnToAllocator's writes *)
    assert (NFP : 0 <= c_num_freed (get_cls st c)) by lia. rewrite FA0 in MUE, MUR, SHE.
    Local Ltac sepR := cbn [disjoint_from cells_size csize Nat.add];
      unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE, ARecycleS.RTA_STK, K_FREEARR_MAX in *;
      change (2^37) with 137438953472 in *.
    (* arec6b (x): W7's frame and the region mutex's word, m -> m0, before EnsureFreeArraySpace *)
    trc MU0R WM0R FR0 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    trc MU0R WM0R FR ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    trc MU0R WM0R AC1 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    trc MU0R WM0R STJ0 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    assert (AC20 : u32arr asegs m0 (CA + 16) CL)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact AC2| exact MU0R| exact WM0R|]; rewrite LCL; change (Z.of_nat 16) with 16;
          sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    clear AC2. rename AC20 into AC2.
    trc MUE WME FR0 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 NEWB NEWL MFA1 SHE SPR; lia).
    trc MUR WMR FR0 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    trc MUE WME FR ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 NEWB NEWL MFA1 SHE SPR; lia).
    trc MUR WMR FR ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    trc MUE WME AC1 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 NEWB NEWL MFA1 SHE SPR; lia).
    trc MUR WMR AC1 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    trc MUE WME STJ0 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 NEWB NEWL MFA1 SHE SPR; lia).
    trc MUR WMR STJ0 ltac:(sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    assert (AC2E : u32arr asegs mE (CA + 16) CL)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact AC2| exact MUE| exact WME|]; rewrite LCL; change (Z.of_nat 16) with 16;
          sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 NEWB NEWL MFA1 SHE SPR; lia).
    assert (AC2R : u32arr asegs m' (CA + 16) CL)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact AC2E| exact MUR| exact WMR|]; rewrite LCL; change (Z.of_nat 16) with 16;
          sepR; clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia).
    clear AC2 AC2E. rename AC2R into AC2.
    pose proof M3R as (PCr & RCr & TIr & TKr & T88r & TSDr & CTr & ISBr & IRELr & ISEr & IPREr).
    clear PCr RCr TIr TKr T88r TSDr CTr IRELr ISEr IPREr ISB. rename ISBr into ISB.
    (* DrainHalfMax's tail: the mapper's destructor, UnmapOrDie(0, 0) *)
    iprefix.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    pose proof (munch_refl [(bv_unsigned sp - 1136, bv_unsigned sp); (CA, CA + 80);
                            (al_t L + 208 + 2576, al_t L + 208 + 2584)] m') as MU1.
    pose proof (wmono_refl asegs m') as WM1.
    cbv delta [mkR].
    pose proof (rng_fp_le _ _ _ _ FPL RSTK) as RSTKr. pose proof (rng_fp_le _ _ _ _ FPL RIMG) as RIMGr.
    pose proof (rng_fp_le _ _ _ _ FPL RTT) as RTTr.
    box MUE. box MUR. box WME. box WMR.

    lstep. lstep.                                             (* ld a0,32(sp); ld a1,40(sp): the mapper's buffer *)
    step.                                                     (* li a2,0 *)
    step.                                                     (* jal UnmapOrDie *)
    carve_frame 48%nat STR.
    step. step. step. step. step.                             (* add sp,-48; sd ra / s0 / s1 / s2 *)
    step. if_lit.                                             (* beqz a0: the buffer is null *)
    do 4 step.                                                (* the reloads *)
    step. step.                                               (* add sp,48; ret *)
    release_frame FR1 STR (bv_unsigned sp + -112).
    step. step. step.                                         (* ld ra,56(sp); add sp,64; ret *)
    release_frame FR0 STR (bv_unsigned sp + -48).
    do 4 step.                                                (* back in Deallocate: the argument restore *)
    lstep.                                                    (* lw a4,0(s0): the count less half *)
    step.                                                     (*         *)
    setreg 10 (Z_to_bv 64 (al_t L + 208)) ltac:(f_equal; lia).
    assert (CNT' : 0 <= c_count (get_cls st c) - max_cached c / 2 < 16) by lia_lean.
    eapply lcd_tail;
      [exact STR| exact CEIL| lia| exact MIR| exact FR| exact ISB| exact AC1| exact AC2| exact LCL| exact CNT'| lia
      | exact STJ0| lia| clear - TAL; lia| lia| lia| exact EAB| lia| lia| exact KS| exact S16| exact SPOS| exact SP1
      | exact SP2| exact RIMGr| exact RSTKr| solve_rng| ].
    intros mF stjF b0 b1 b2 b3 b4 MUt WMt MIt STt AC1' AC2' STJ'.
    cbv beta.
    (* the model's state: st2 is ensure_st's *)
    pose proof (ensure_case_st _ _ _ _ _ _ _ _ ECASE) as EST2.
    rewrite LKS in EST2.
    pose proof (ensure_st_keep st c (c_num_freed (get_cls st c) + max_cached c / 2)) as (EK1 & EK2 & EK3 & EK4 & EK5).
    rewrite <- EST2 in EK1, EK2, EK3, EK4, EK5.
    set (st' := put_cls c (cls_set_count (c_count (get_cls st2 c) - max_cached c / 2 + 1)
                  (cls_set_num_freed (c_num_freed (get_cls st2 c) + max_cached c / 2) (get_cls st2 c))) st2).
    assert (GC : get_cls st' c = cls_set_count (c_count (get_cls st2 c) - max_cached c / 2 + 1)
                  (cls_set_num_freed (c_num_freed (get_cls st2 c) + max_cached c / 2) (get_cls st2 c)))
      by (unfold st'; apply get_cls_put_cls_eq).
    assert (CIn : a_cinit st' = true) by (unfold st'; cbn; rewrite EK3; exact CI).
    (* the footprint after W7: MU1 (UnmapOrDie's frame) then the tail's *)
    unbox MUE. unbox MUR. unbox WME. unbox WMR.
    assert (MUF : munch [(bv_unsigned sp - 1136, bv_unsigned sp); (CA, CA + 80);
                         (al_t L + 208 + 2576, al_t L + 208 + 2584)] m' mF).
    { eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MUt]].
      intros xq (O1 & O2 & O3 & _). refine (conj _ (conj _ (conj _ (conj O3 I)))); clear - O1 O2 CNT'; lia. }
    assert (WMF : wmono asegs m' mF) by (eapply wmono_trans; [exact WM1| exact WMt]).
    (* the free array's size after ensure, and its shadow inside the class's free-array shadow *)
    assert (NEWE : c_mapped_free_array (get_cls st2 c) = new).
    { destruct ECASE as [(_ & -> & -> & _) | (_ & -> & -> & _)]; [reflexivity| rewrite get_cls_put_cls_eq; reflexivity]. }
    assert (SHS1 : shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st c))
                   = shad (al_space_beg L + c * 4294967296 + 3758096384) + shlen (c_mapped_free_array (get_cls st c)))
      by (apply shad_add_shlen; rewrite <- FA0; exact AFM8).
    assert (SHS2 : shlen (new - c_mapped_free_array (get_cls st c)) = shlen new - shlen (c_mapped_free_array (get_cls st c)))
      by (rewrite !shlen_div; unfold K_FREEARR_MAP in NEWM; clear - MF8 NEWM; Z.div_mod_to_equations; lia).
    assert (SHS3 : shlen new <= shlen K_FREEARR_MAX) by (rewrite !shlen_div; apply Z.div_le_mono; lia).
    assert (SHS4 : 0 <= shlen (c_mapped_free_array (get_cls st c))) by (rewrite shlen_div; apply Z.div_pos; lia).
    eapply KONT with (X' := ARecycleS.x_cache_set (ARecycleS.x_free_app X c ks) c
                              (firstn (Z.to_nat d) (xc_cache (x_cls X c)) ++ [ki])).
    - exact FPL.
    - unfold st', AsanCtrlSt.cache_dealloc_st, init_cache, max_count. cbv zeta. repeat (rewrite CI; cbv beta iota).
      rewrite (proj2 (Z.eqb_eq _ _) K3). rewrite <- EST2. reflexivity.
    - unfold ARecycleS.lcd_ret. cbv zeta. split.
      { right. unfold max_count. rewrite CI. split; [exact K3| reflexivity]. }
      split; [| split].
      + (* the cache: the lower half, then the chunk *)
        unfold acache_cells. cbv zeta. unfold ARecycleS.x_cache_set. cbn [x_cls]. rewrite Z.eqb_refl. cbn [xc_cache].
        assert (SPL : exists x rest, ks = x :: rest).
        { assert (LK0 : (0 < length ks)%nat) by (clear - LKS MCR; lia). clearbody ks.   (*                   (2): the two facts it reads *) destruct ks as [|x rest]; [cbn in LK0; lia| eauto]. }
        destruct SPL as (x & rest & EKS).
        assert (XS : xc_cache (x_cls X c) = firstn (Z.to_nat d) (xc_cache (x_cls X c)) ++ x :: rest)
          by (rewrite <- EKS; unfold ks; symmetry; apply firstn_skipn).
        assert (LFD : length (firstn (Z.to_nat d) (xc_cache (x_cls X c))) = Z.to_nat d)
          by (rewrite length_firstn; lia).
        exists (map (fun k0 => Z_to_bv 64 (acompact c k0)) rest ++ tail).
        rewrite GC. cbn [c_count cls_set_count cls_set_num_freed]. rewrite EK1. unfold max_count. rewrite CIn.
        unfold acache_addr. rewrite <- ECA. split; [exact AC1'| split].
        * rewrite ECL in AC2'. rewrite XS in AC2' at 1. rewrite map_app in AC2'. rewrite <- app_assoc in AC2'.
          cbn [map app] in AC2'.
          assert (IDX : Z.to_nat d
                        = length (map (fun k0 => Z_to_bv 64 (acompact c k0)) (firstn (Z.to_nat d) (xc_cache (x_cls X c)))))
            by (rewrite length_map; symmetry; exact LFD).
          rewrite (upd_at_len' _ _ _ _ _ IDX) in AC2'.
          rewrite map_app. cbn [map]. rewrite <- app_assoc. cbn [app]. exact AC2'.
        * rewrite XS in AC3. rewrite !length_app in AC3. rewrite !length_app. rewrite length_map. cbn [length] in AC3 |- *. clear - AC3. lia.
      + (* the region info, as W7 left it *)
        eapply (aregion_cells_frame L _ m' mF MUF WMF _ st' c REGR).
        * rewrite GC. rewrite get_cls_put_cls_eq. cbn. lia.
        * rewrite GC. rewrite get_cls_put_cls_eq. reflexivity.
        * rewrite GC. rewrite get_cls_put_cls_eq. reflexivity.
        * rewrite GC. rewrite get_cls_put_cls_eq. reflexivity.
        * unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE. change (2^37) with 137438953472. cbn [disjoint_from].
          clear - D3 ECA CR SP2 CEIL LO TT2 T4096; lia.
      + (* the free array, as W7 left it *)
        eapply (afreearray_frame L _ m' mF MUF WMF _ st' _ _ c FAR).
        * rewrite GC. rewrite get_cls_put_cls_eq. cbn. lia.
        * rewrite GC. rewrite get_cls_put_cls_eq. reflexivity.
        * unfold ARecycleS.x_cache_set. cbn [x_cls]. rewrite Z.eqb_refl. reflexivity.
        * unfold ARecycleS.x_free_app. cbn [x_cls]. rewrite Z.eqb_refl. cbn [xc_free].
          rewrite length_app, Nat2Z.inj_add, LFR, get_cls_put_cls_eq. reflexivity.
        * rewrite get_cls_put_cls_eq. cbn. lia.
        * rewrite get_cls_put_cls_eq. cbn. rewrite NEWE, FA0. cbn [disjoint_from]. unfold K_FREEARR_MAX in *.
          clear - D3 ECA CR SP2 CEIL LO TT2 T4096 NEWB; lia.
        * rewrite get_cls_put_cls_eq. cbn. rewrite NEWE. lia.
        * rewrite get_cls_put_cls_eq. cbn. rewrite NEWE. cbn [disjoint_from].
          clear - TT1 FSB SHS3 ECA CR SP1 SP2 CEIL LO TT2 T4096; lia.
    - (* lcd_retB: the free array as ensure_ret left it *)
      unfold ARecycleS.lcd_retB. cbv zeta. rewrite GC. cbn [c_mapped_free_array cls_set_count cls_set_num_freed].
      rewrite NEWE.
      assert (NEW8 : new mod 8 = 0) by (unfold K_FREEARR_MAP in NEWM; clear - NEWM; Z.div_mod_to_equations; lia).
      split; [| split].
      + destruct ECASE as [(_ & EN & _ & _) | (_ & _ & _ & _ & _ & RA & RS & BW)]; [left; exact EN| right].
        exact (conj RA (conj RS BW)).
      + assert (AZT : shad (afreearr L c + new) + shlen (K_FREEARR_MAX - new) <= 17594333495296
                      /\ 2147450880 <= shad (afreearr L c + new)).
        { rewrite (shad_add_shlen _ _ AFM8).
          assert (E2 : shlen (K_FREEARR_MAX - new) = shlen K_FREEARR_MAX - shlen new)
            by (rewrite !shlen_div; unfold K_FREEARR_MAX; clear - NEW8; Z.div_mod_to_equations; lia).
          assert (E4 : 0 <= shlen new) by (rewrite shlen_div; apply Z.div_pos; lia).
          rewrite E2. clear - FSB SHS3 E4. lia. }
        eapply azero_frame; [| exact MUF| exact WMF|].
        * eapply azero_frame; [exact AZE| exact MUR| exact WMR|]. intros _. sepR.
          clear - AZT D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia.
        * intros _. cbn [disjoint_from]. clear - AZT TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096; lia.
      + exists sj'. split; [| exact LSJE].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [| exact MUF| exact WMF|].
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact USJE| exact MUR| exact WMR|]. rewrite LSJE. change (8 * Z.of_nat 46) with 368.
          sepR. clear - D3 TT1 ECA CR SP1 SP2 CEIL LO TT2 T4096 LKS MCR MFA3 NFP SPR; lia.
        * rewrite LSJE. change (8 * Z.of_nat 46) with 368. cbn [disjoint_from].
          clear - ECA CR CEIL LO TT2; lia.
    - (* the footprint: the frames and the count, ensure's, ReturnToAllocator's, UnmapOrDie's and the tail's *)
      eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans;
        [eapply munch_weaken; [| exact MU0] | eapply munch_weaken; [| exact MU0R]]
        | eapply munch_weaken; [| exact MUE]] | eapply munch_weaken; [| exact MUR]]
        | eapply munch_weaken; [| exact MUF]].
      + intros xq OK. unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr in OK.
        destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
        refine (conj _ (conj _ (conj _ I))); clear - O1 O2 O3 ECA; lia.
      + intros xq OK. unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr in OK.
        destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
        unfold aregion_info, ARI_STRIDE in O4 |- *.
        refine (conj _ (conj _ I)); [clear - O1; lia| clear - O4; lia].
      + intros xq OK. unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr in OK.
        destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _). rewrite FA0 in O5, O6.
        unfold aregion_info, ARI_STRIDE in O4 |- *.
        refine (conj _ (conj _ (conj _ (conj O7 (conj _ I))))).
        * clear - O1 SPR. lia.
        * unfold K_FREEARR_MAX in *. clear - O5 NEWB MFA1. lia.
        * rewrite SHS1, SHS2. clear - O6 SHS3 SHS4. lia.
        * clear - O4. lia.
      + intros xq OK. unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr in OK.
        destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _). rewrite FA0 in O5.
        refine (conj _ (conj O4 (conj _ I))).
        * unfold ARecycleS.RTA_STK. clear - O1 SPR. lia.
        * unfold K_FREEARR_MAX in *. rewrite LKS. clear - O5 MFA3 MCR NFP. lia.
      + intros xq OK. unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr in OK.
        destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
        refine (conj _ (conj _ (conj _ I))); clear - O1 O2 O3 ECA; lia.
    - eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM0| exact WM0R]
                                                                  | exact WME]| exact WMR]| exact WMF].
    - exact MIt.
    - exact STt.
    - eapply (F_aensure.m3_cells_frame L m' mF _ M3R MUF WMF).
      unfold iclr, AIMG_HI, AIMG_LO in TIC.
      repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI, AIMG_LO; split;
        clear - D1 TIC AIC CX2 CEIL LO ECA CR TT2 T4096; lia|]).
      apply Forall_nil.
  Qed.
End W6.
End CANSEC1.

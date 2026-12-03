(*         (Part D,           ): the plain K_DEF serializer head, segment 1 (set-15 PLAIN image; H_serkd1's twin): from
   dsl_serialize's entry (kind 3) to + 0x28c: the tag 'D' (inline: one byte, or the flag at the cap), n, the z_stream counters,
   data_type and msg. What it appends is H_serkd1.kd_out1 (one model).
                         (edition sr6): RE-WALKED on the             plain image: a 48-byte frame with 4 saves (ra s0 s1 s2);
   kind 3 branches to + 0xcc, which zeroes the three locals (pending at 12(sp), bits at 8(sp), dict_len at 4(sp)); the tag
   at + 0xe0 (fold + 0x270 with the prime computed inline, cap + 0xe4); the fields from + 0x294; the segment ends at
   + 0x31c (after dsl_ser_str). s3 / s4 are not used by the r2 path. *)
(*                     (helper of           inside its claim                    ; base =          's Tr2 draft         ):
        /      SPLIT of pkd_s1 (one 2.70 s Qed) at two dsl_ser_u32 returns into named continuation lemmas: pkd_fa
   (dsl_serialize+0x2a0 .. +0x2f4: total_in, total_out, adler) and pkd_fb (+0x2f4 .. +0x31c: data_type, msg). The statement of
   pkd_s1 is unchanged; its proof walks the prologue, the tag and n, then applies pkd_fa, which applies pkd_fb. Each cut
   lemma takes the representation [zsrep m0 pv S z] at the segment's entry memory m0 and the footprint so far
   (munch [(lo, SPF); (A, A + 20)] m0 m), so the continuation K is pkd_s1's word for word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtHrepP.   (*                /      re-point *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes H_serstr H_serkit.   (*            H_sergz H_serkinfB H_serkd1 dropped (DU-red on r2) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import P_zmisc P_serraw P_seru32 P_serstr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_zmsgstr.   (*                           re-point (           , with          's kit chain): the Tr2 twin's names in the proofs only, zmsgP_str -> zmsgPr2_str (x2), zmsg_slackP -> zmsg_slackP_r2 (x1); statements unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_serkKT.   (*                     's kit in place of P_sergz / P_serkK *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.   (*            the head's output is ZSerPub.ser_zhead 68 (= the 11-15 H_serkd1.kd_out1) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the tag 'D' (+ 0xe0 .. + 0x294): beqz a1 (a1 = count >> 22); at the cap li a0,1 ; sw a0,16(s0) ; j + 0x294, else the
    inline fold at + 0x270 (ld a1,0(s0) ; li a3,1 ; addi a0,1 ; slli a3,40 ; addi a3,435 ; xori a1,68 ; mul ; sd ; sd) *)
Lemma pkd_tag : forall (A : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> mem_inv psegs m -> pscells m A s ->
  evt psegs (ptag_post x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
               x24 x25 x26 x27 x28 x29 x30 x31 F fc (addr! (AddrP.f_dsl_serialize + 0x294)) A s [68] m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)))
             (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s) ≫ 22)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
             x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0xe0))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros A8 A0 AB MI SC. unfold pscells in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  pose proof (H_serbytes.fnv64_range (firstn (Z.to_nat 4194304) s)) as RH.
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL, RH |- *.
  pose proof (munch_refl [(A, A + 20)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  (* beqz a1 *)
  zstep.
  destruct (Z.eq_dec (zlength acc) 4194304) as [CEQ|CL].
  - br_f_by B1 sh22. try clear B1.
    (* li a0,1 ; sw a0,16(s0) ; j + 0x294 *)
    zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|]. pbyte_cap s acc 68 EACC.
  - br_t_by B1 sh22. try clear B1.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|]. pbyte_fold s acc 68 EACC ltac:(reflexivity).
Qed.

(**           S's cells (unfolded [pscells]) re-associated to the right, for a cut lemma's [pscells] premise *)
Local Ltac psc_assoc :=
  unfold pscells; match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
    rewrite <- ?app_assoc in H; exact H end.

Section PKD1.
  Context {rc : runConstT}.

  (**          cut 2 (dsl_serialize + 0x2f4 .. + 0x31c): data_type (lw s2,88(s1) ; mv ; mv ; jal ; srai 31 ; mv ; jal), then msg
      (ld a1,48(s1) ; mv a0,s0 ; jal dsl_ser_str) *)
  Lemma pkd_fb : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m0 m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r18 r28 r29 r30 r31 : word) (j4 : list byte),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 ->
    pscells m A (s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n ++ DslState.ser_u64 (zs_total_in z)
                 ++ DslState.ser_u64 (zs_total_out z) ++ DslState.ser_u64 (zs_adler z)) ->
    rw_cells psegs m (SPF + -48) [CB 4 j4; C4 z64; C4 z64; C4 z64; C8 x18; C8 x9; C8 x8; C8 x1] ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m0 pv S z ->
    munch [(lo, SPF); (A, A + 20)] m0 m -> wmono psegs m0 m ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 : list byte),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [CB 4 j4; C4 z64; C4 z64; C4 z64; C8 x18; C8 x9; C8 x8; C8 x1] ->
       pscells m' A (s ++ ZSerPub.ser_zhead 68 n z) -> munch [(lo, SPF); (A, A + 20)] m0 m' -> wmono psegs m0 m' ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x31c))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR r1 (Z_to_bv 64 (SPF + -48)) x3 x4 r5 r6 r7 (Z_to_bv 64 A) (Z_to_bv 64 pv) r10 r11 r12 r13 r14 r15 r16 r17
               r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r28 r29 r30 r31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x2f4))) fc None m (seg_rom psegs)).
  Proof.
    intros until j4. intros MI ST CE LOSP A16 SPH A8 ASP AV SC FR P0 P8 PVLO ZS MUA WMA K.
    unfold pscells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & (ni & ai & no & ao & rs & Z_ni & Z_ai & Z_no & Z_ao & Z_rs)
                    & ZR_ti & ZR_to & ZR_ad & ZR_dt).
    pxkd m0 m MUA WMA.
    assert (MAR : 0 <= ma < lo).
    { destruct (Z.eq_dec ma 0) as [->|NM]; [lia|].
      pose proof (zmsgPr2_str m _ ma MI ZMA NM) as (_ & _ & _ & _ & EPR & _). lia. }
    (* data_type: lw s2,88(s1) ; mv ; mv ; jal ; srai 31 ; mv ; jal *)
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x304. zstep. zstep. zstep. pu32d (SPF + -48) 0x310. pi64fd (zs_data_type z).
    (* msg: ld a1,48(s1) ; mv a0,s0 ; jal dsl_ser_str *)
    zstep. zstep. zstep.
    match goal with MIc : mem_inv psegs ?mc |- _ =>
    eapply evt_cut;
    [ eapply (p_dsl_ser_str_spec (SPF + -48) lo A ma _ (to_bytes (zmsg (zs_msg z))) (to_bytes (zmsg_slackP_r2 (zs_msg z))) mc);
      [exact MIc| eassumption| lia| exact AL64| reflexivity| exact A8| exact A0| exact AB64| lia| psc_exactd| lia| ] | ] end.
    { intros PN.
      match goal with MIc : mem_inv psegs ?mc |- bytes_at psegs ?mc _ _ /\ _ =>
        destruct (zmsgPr2_str mc (zs_msg z) ma MIc ZMA PN) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB) end.
      split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
      split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
      split; [lia| left; lia]. }
    intros msg' POm.
    destruct POm as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mqm & -> & MUm & WMm & MIm & STm & SCm).
    unfold pscells in SCm. rewrite (pmsg_fold mqm z ma MIm ZMA) in SCm.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + 0x31c))) by (cbn; lia).
    match type of MUm with munch _ ?mo _ => pxkd mo mqm MUm WMm end. pmaccd MUm WMm.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR1 end.
    eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
    unfold pscells, ZSerPub.ser_zhead. rewrite <- !app_assoc in SCm. exact SCm.
  Qed.

  (**          cut 1 (dsl_serialize + 0x2a0 .. + 0x2f4): total_in, total_out, adler (ld s2,off(s1) ; sext.w ; mv ; jal ;
      srai 32 ; mv ; jal, each) *)
  Lemma pkd_fa : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m0 m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r18 r28 r29 r30 r31 : word) (j4 : list byte),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 ->
    pscells m A (s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n) ->
    rw_cells psegs m (SPF + -48) [CB 4 j4; C4 z64; C4 z64; C4 z64; C8 x18; C8 x9; C8 x8; C8 x1] ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m0 pv S z ->
    munch [(lo, SPF); (A, A + 20)] m0 m -> wmono psegs m0 m ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 : list byte),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [CB 4 j4; C4 z64; C4 z64; C4 z64; C8 x18; C8 x9; C8 x8; C8 x1] ->
       pscells m' A (s ++ ZSerPub.ser_zhead 68 n z) -> munch [(lo, SPF); (A, A + 20)] m0 m' -> wmono psegs m0 m' ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x31c))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR r1 (Z_to_bv 64 (SPF + -48)) x3 x4 r5 r6 r7 (Z_to_bv 64 A) (Z_to_bv 64 pv) r10 r11 r12 r13 r14 r15 r16 r17
               r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r28 r29 r30 r31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x2a0))) fc None m (seg_rom psegs)).
  Proof.
    intros until j4. intros MI ST CE LOSP A16 SPH A8 ASP AV SC FR P0 P8 PVLO ZS MUA WMA K.
    unfold pscells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    pose proof ZS as ZS0.
    destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & (ni & ai & no & ao & rs & Z_ni & Z_ai & Z_no & Z_ao & Z_rs)
                    & ZR_ti & ZR_to & ZR_ad & ZR_dt).
    pxkd m0 m MUA WMA.
    (* total_in, total_out, adler: ld s2,off(s1) ; sext.w ; mv ; jal ; srai 32 ; mv ; jal *)
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x2b0. zstep. zstep. zstep. pu32d (SPF + -48) 0x2bc. pu64fd (zs_total_in z).
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x2cc. zstep. zstep. zstep. pu32d (SPF + -48) 0x2d8. pu64fd (zs_total_out z).
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x2e8. zstep. zstep. zstep. pu32d (SPF + -48) 0x2f4. pu64fd (zs_adler z).
    eapply pkd_fb; first [eassumption| psc_assoc| exact ZS0| exact K].
  Qed.

  Lemma pkd_s1 : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> pscells m A s ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m pv S z -> 0 <= n < 2^64 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 : list byte),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [CB 4 j4; C4 z64; C4 z64; C4 z64; C8 x18; C8 x9; C8 x8; C8 x1] ->
       pscells m' A (s ++ ZSerPub.ser_zhead 68 n z) -> munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x31c))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_SERIALIZE') fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH RA A8 ASP AV SC P0 P8 PVLO ZS NR K.
    unfold pscells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
    destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
    unfold P_DSL_SERIALIZE'.
    (* prologue: addi sp,-48 ; sd ra s0 s1 s2 ; mv s0,a3 ; addi a3,a0,-1 ; li a4,2 ; mv s1,a1 ; bltu a3,a4 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
    (* li a1,3 ; beq a0,a1 (kind 3: taken, to + 0xcc) *)
    zstep. zstep. br_t B0. try clear B0.
    (* ld a0,8(s0) ; sw zero,12(sp) ; sw zero,8(sp) ; srli a1,a0,22 ; sw zero,4(sp) *)
    zstep. zstep. zstep. zstep. zstep.
    subst acc.
    (* ==== the tag 'D' (pkd_tag) ==== *)
    eapply evt_cut; [eapply pkd_tag; [exact A8| exact A0| exact AB64| eassumption| unfold pscells; psc_exactd]|].
    pblkd.
    replace (map bv_unsigned [Z_to_bv 8 68]) with (DslState.ser_tag 68) in * by reflexivity.
    (* n: sext.w a1,a2 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. pu32d (SPF + -48) 0x2a0. pw32d.
    (*           the rest of the head is pkd_fa (+ 0x2a0 .. + 0x2f4), then pkd_fb (+ 0x2f4 .. + 0x31c) *)
    eapply pkd_fa; first [eassumption| psc_assoc| exact ZS| exact K].
  Qed.
End PKD1.

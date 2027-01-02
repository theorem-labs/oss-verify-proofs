(*                      (                          ; api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_serki1T.v =           's
   r2 walk D17b/DP/Sp/P_serki1.v sr3          (published, never built: its imports are red on r2) with its imports cut to
   r2-green modules. The walk is unchanged:
   - Require: the DU helpers H_sergz / H_serkinfB / H_serki1 and the plain P_sergz / P_serkK dropped (red on r2: they walk the
     11-15 UBSan image / the 11-15 gz header); the shared kit D17b/DP/Tr2/Sp/P_serkKT (P_serkK + P_sergz's inline-byte
     tactics) and D17b/DslSpec/ZSerPub added;
   - the segment's output H_serki1.ki_out1 n z is stated as ZSerPub.ser_zhead 73 n z (the same expression, ZSerPub l.24-26),
     in pki_s1's continuation and its last line.
   Symbol plus offset as in the base (AddrP.f_dsl_serialize + ..). (T suffix: kept apart from the D17b/DP/Sp base name.)
   ---- the base's header: ----
           (Part D,           ): the plain K_INF serializer head, segment 1 (set-15 PLAIN image; H_serki1's twin): from
   dsl_serialize's entry (kind 4) to + 0x1c4: the tag 'I' (inline: one byte, or the flag at the cap), n, the z_stream counters,
   data_type and msg. What it appends is H_serki1.ki_out1 (one model).
                         (edition sr3): RE-WALKED on the             plain image: a 48-byte frame with 4 saves (ra s0 s1 s2);
   the kind-4 entry zeroes dict_len at 12(sp); the tag at + 0x44 (fold + 0x108 with the prime computed inline, cap + 0x48);
   the fields from + 0x12c; the segment ends at + 0x1b4 (after dsl_ser_str). s3 / s4 are not used by the r2 path. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtHrepP.   (*                       (   ): the Tr2/Sp twins, not the 11-15 D17b/DP ones *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes H_serstr H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import P_zmisc P_serraw P_seru32 P_serstr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_zmsgstr.   (*                       (   ): the        twin, not the 11-15            one *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_serkKT.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the tag 'I' (+ 0x44 .. + 0x12c): beqz a1 (a1 = count >> 22); at the cap li a0,1 ; sw a0,16(s0) ; j + 0x12c, else the
    inline fold at + 0x108 (ld a1,0(s0) ; li a3,1 ; addi a0,1 ; slli a3,40 ; addi a3,435 ; xori a1,73 ; mul ; sd ; sd) *)
Lemma pki_tag : forall (A : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> mem_inv psegs m -> pscells m A s ->
  evt psegs (ptag_post x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
               x24 x25 x26 x27 x28 x29 x30 x31 F fc (addr! (AddrP.f_dsl_serialize + 0x12c)) A s [73] m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)))
             (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s) ≫ 22)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
             x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x44))) fc None m (seg_rom psegs)).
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
    (* li a0,1 ; sw a0,16(s0) ; j + 0x12c *)
    zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|]. pbyte_cap s acc 73 EACC.
  - br_t_by B1 sh22. try clear B1.
    (* ld a1,0(s0) ; li a3,1 ; addi a0,1 ; slli a3,40 ; addi a3,435 ; xori a1,73 ; mul a1,a3 ; sd a1,0(s0) ; sd a0,8(s0) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|]. pbyte_fold s acc 73 EACC ltac:(reflexivity).
Qed.

Section PKI1.
  Context {rc : runConstT}.

  (*               (3): pki_s1 from total_out on (total_out, adler, data_type, msg) as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  Lemma pki_s1_tail :
      forall (Q : machine_state → Prop),
      forall (SPF lo A pv n S : Z),
      forall (z : zstrm),
      forall (s : list Z),
      forall (m : mem),
      forall (F : bvmap 5 word),
      forall (fc : bv 32),
      forall (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      forall (m0 : mem),
      forall (CE : ATOP <= lo),
      forall (LOSP : lo + 16384 + 64 <= SPF),
      forall (A16 : SPF mod 16 = 0),
      forall (SPH : SPF + 1200 <= 2 ^ 47),
      forall (RA : bv_unsigned x1 mod 2 = 0),
      forall (A8 : A mod 8 = 0),
      forall (ASP : SPF <= A),
      forall (AV : A + 20 <= SPF + 448),
      forall (P0 : 0 < pv),
      forall (P8 : pv mod 8 = 0),
      forall (PVLO : pv + 112 <= lo),
      forall (ma : Z),
      forall (ZMA : zmsgP (zs_msg z) = Some ma),
      forall (ni ai no ao rs : word),
      forall (ZR_ti : 0 <= zs_total_in z < 2 ^ 64),
      forall (ZR_to : 0 <= zs_total_out z < 2 ^ 64),
      forall (ZR_ad : 0 <= zs_adler z < 2 ^ 64),
      forall (ZR_dt : - 2 ^ 31 <= zs_data_type z < 2 ^ 31 ∧ 0 < pv ∧ pv mod 8 = 0 ∧ pv + 2 ^ 8 <= 2 ^ 64),
      forall (NR : 0 <= n < 2 ^ 64),
      forall (K : ∀ (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j12 : list byte), mem_inv psegs m' → stk psegs m' lo (SPF + -48) → rw_cells psegs m' (SPF + -48) [CB 12 j12; C4 z64; C8 x18; C8 x9; C8 x8; C8 x1] → pscells m' A (s ++ ZSerPub.ser_zhead 73 n z) → munch [(lo, SPF); (A, A + 20)] m m' → wmono psegs m m' → evt psegs Q (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv) y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x1b4))) fc None m' (seg_rom psegs))),
      forall (LO0 : 0 <= lo),
      forall (AL64 : (SPF + -48) mod 16 = 0),
      forall (A0 : 0 < A),
      forall (AB64 : A + 24 <= 2 ^ 64),
      forall (MAR : 0 <= ma < lo),
      forall (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304),
      forall (junk : list byte),
      forall (x x0 x2 : word),
      forall (mk : mem),
      forall (x10 x11 x12 x13 x32 x33 x34 x35 x36 x37 : word),
      forall (mk0 : mem),
      forall (x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 : word),
      forall (mk1 : mem),
      forall (x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 : word),
      forall (mk2 : mem),
      forall (MI : mem_inv psegs mk2),
      forall (ST : stk psegs mk2 lo (SPF + -48)),
      forall (SC : rw_cells psegs mk2 A [C8 (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) (((s ++ [73]) ++ DslState.ser_u32 n) ++ DslState.ser_u64 (zs_total_in z))))); C8 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) (((s ++ [73]) ++ DslState.ser_u32 n) ++ DslState.ser_u64 (zs_total_in z))))); C4 (Z_to_bv 64 (if zlength (((s ++ [73]) ++ DslState.ser_u32 n) ++ DslState.ser_u64 (zs_total_in z)) <=? 4194304 then 0 else 1))]),
      forall (RC14 : rw_cells psegs mk2 (pv + 56) [C8 (Z_to_bv 64 S)]),
      forall (RC13 : rw_cells psegs mk2 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrP.f_fa_zalloc_hook))]),
      forall (RC12 : rw_cells psegs mk2 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrP.f_fa_zfree_hook))]),
      forall (RC11 : rw_cells psegs mk2 (pv + 80) [C8 z64]),
      forall (RC10 : rw_cells psegs mk2 (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z))]),
      forall (RC9 : rw_cells psegs mk2 (pv + 40) [C8 (Z_to_bv 64 (zs_total_out z))]),
      forall (RC8 : rw_cells psegs mk2 (pv + 88) [C4 (Z_to_bv 64 (zs_data_type z))]),
      forall (RC7 : rw_cells psegs mk2 (pv + 96) [C8 (Z_to_bv 64 (zs_adler z))]),
      forall (RC6 : rw_cells psegs mk2 (pv + 48) [C8 (Z_to_bv 64 ma)]),
      forall (RC5 : rw_cells psegs mk2 (pv + 0) [C8 ni]),
      forall (RC4 : rw_cells psegs mk2 (pv + 8) [C4 ai]),
      forall (RC3 : rw_cells psegs mk2 (pv + 24) [C8 no]),
      forall (RC2 : rw_cells psegs mk2 (pv + 32) [C4 ao]),
      forall (RC1 : rw_cells psegs mk2 (pv + 104) [C8 rs]),
      forall (RC0 : rw_cells psegs mk2 (SPF + -48) [CB 12 (firstn 12 (firstn 16 (firstn 24 (firstn 32 (firstn 40 junk))))); C4 z64; C8 x18; C8 x9; C8 x8; C8 x1]),
      forall (MUA : munch [(lo, SPF); (A, A + 20)] m mk2),
      forall (WMA : wmono psegs m mk2),
      evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x154))) (Z_to_bv 64 (SPF + -48)) x3 x4 x48 x49 x50 (Z_to_bv 64 A) (Z_to_bv 64 pv) (Z_to_bv 64 A) x51 x52 x53 x54 x55 x56 x57 (Z_to_bv 64 (zs_total_in z)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x154))) fc None mk2 (seg_rom psegs)).
  Proof.
    intros Q SPF lo A pv n S z s m F fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m0 CE LOSP A16 SPH RA A8 ASP AV P0 P8 PVLO ma ZMA ni ai no ao rs ZR_ti ZR_to ZR_ad ZR_dt NR K LO0 AL64 A0 AB64 MAR ACL junk x x0 x2 mk x10 x11 x12 x13 x32 x33 x34 x35 x36 x37 mk0 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 mk1 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 mk2 MI ST SC RC14 RC13 RC12 RC11 RC10 RC9 RC8 RC7 RC6 RC5 RC4 RC3 RC2 RC1 RC0 MUA WMA.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x164. zstep. zstep. zstep. pu32d (SPF + -48) 0x170. pu64fd (zs_total_out z).
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x180. zstep. zstep. zstep. pu32d (SPF + -48) 0x18c. pu64fd (zs_adler z).
    (* data_type: lw s2,88(s1) ; mv ; mv ; jal ; srai 31 ; mv ; jal *)
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x19c. zstep. zstep. zstep. pu32d (SPF + -48) 0x1a8. pi64fd (zs_data_type z).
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
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + 0x1b4))) by (cbn; lia).
    match type of MUm with munch _ ?mo _ => pxkd mo mqm MUm WMm end. pmaccd MUm WMm.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR1 end.
    eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
    unfold pscells, ZSerPub.ser_zhead. rewrite <- !app_assoc in SCm. exact SCm.
  Qed.

  Lemma pki_s1 : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> pscells m A s ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m pv S z -> 0 <= n < 2^64 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j12 : list byte),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [CB 12 j12; C4 z64; C8 x18; C8 x9; C8 x8; C8 x1] ->
       pscells m' A (s ++ ZSerPub.ser_zhead 73 n z) -> munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x1b4))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_SERIALIZE') fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH RA A8 ASP AV SC P0 P8 PVLO ZS NR K.
    unfold pscells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & (ni & ai & no & ao & rs & Z_ni & Z_ai & Z_no & Z_ao & Z_rs)
                    & ZR_ti & ZR_to & ZR_ad & ZR_dt).
    assert (MAR : 0 <= ma < lo).
    { destruct (Z.eq_dec ma 0) as [->|NM]; [lia|].
      pose proof (zmsgPr2_str m _ ma MI ZMA NM) as (_ & _ & _ & _ & EPR & _). lia. }
    assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
    destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
    unfold P_DSL_SERIALIZE'.
    (* prologue: addi sp,-48 ; sd ra s0 s1 s2 ; mv s0,a3 ; addi a3,a0,-1 ; li a4,2 ; mv s1,a1 ; bltu a3,a4 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
    (* li a1,3 ; beq a0,a1 ; li a1,4 ; bne a0,a1 *)
    zstep. zstep. br_f B0. try clear B0. zstep. zstep. br_f B0. try clear B0.
    (* ld a0,8(s0) ; srli a1,a0,22 ; sw zero,12(sp) *)
    zstep. zstep. zstep.
    subst acc.
    (* ==== the tag 'I' (pki_tag) ==== *)
    eapply evt_cut; [eapply pki_tag; [exact A8| exact A0| exact AB64| eassumption| unfold pscells; psc_exactd]|].
    pblkd.
    replace (map bv_unsigned [Z_to_bv 8 73]) with (DslState.ser_tag 73) in * by reflexivity.
    (* n: sext.w a1,a2 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. pu32d (SPF + -48) 0x138. pw32d.
    (* total_in, total_out, adler: ld s2,off(s1) ; sext.w ; mv ; jal ; srai 32 ; mv ; jal *)
    zstep. zstep. zstep. zstep. pu32d (SPF + -48) 0x148. zstep. zstep. zstep. pu32d (SPF + -48) 0x154. pu64fd (zs_total_in z).
       (*               (3): this branch is pki_s1_tail (above) *)
       exact (pki_s1_tail Q SPF lo A pv n S z s m F fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m0 CE LOSP A16 SPH RA A8 ASP AV P0 P8 PVLO ma ZMA ni ai no ao rs ZR_ti ZR_to ZR_ad ZR_dt NR K LO0 AL64 A0 AB64 MAR ACL junk x x0 x2 mk x10 x11 x12 x13 x32 x33 x34 x35 x36 x37 mk0 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 mk1 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 mk2 MI ST SC RC14 RC13 RC12 RC11 RC10 RC9 RC8 RC7 RC6 RC5 RC4 RC3 RC2 RC1 RC0 MUA WMA).
  Qed.
End PKI1.

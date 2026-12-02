(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_dkitF A_diStmtS A_dikitFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_di7FS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac dlia_l := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.LiaTuning.dlia.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

Definition adiZ_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (lv wb ml strat VER vk msg st : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 48) (adi_strm msg st 0 0 0) -> shz0 psegsAS m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 ->

    -2^31 <= lv < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= strat < 2^31 ->
    Deflate.di_bad lv 8 wb ml strat = false ->
    AddrAS.img_lo <= VER < AddrAS.img_hi -> bytes_at psegsAS m VER [Z_to_bv 8 49] ->
    u8ro psegsAS m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (j0 j8 j16 j24 j32 : list byte) (t2 a6 a7 : word),
       munch [(sp - 176, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rt_cellsA m' -> stk psegsAS m' lo (sp - 176) ->
       adiA_frame sp m' (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (C8 (Z_to_bv 64 strat))
         (C8 (Z_to_bv 64 (Deflate.di_level lv))) (C8 (Z_to_bv 64 ml)) (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 48) (adi_strm 0 st AddrAS.f_zcalloc AddrAS.f_zcfree 0) -> shz0 psegsAS m' pv 112 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DI_RA_S) (Z_to_bv 64 (sp - 176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 0) t2
                  (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 DI_SIZE)
                  (Z_to_bv 64 AddrAS.f_zcalloc) (Z_to_bv 64 ml) (Z_to_bv 64 strat) a6 a7
                  x18 (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (Deflate.di_wrap wb))
                  (Z_to_bv 64 (Deflate.di_wb wb)) x23 (Z_to_bv 64 (shadow_of (pv + 80))) x25 (Z_to_bv 64 SHB)
                  (Z_to_bv 64 (shadow_of (pv + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f_zcalloc) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 lv) (Z_to_bv 64 8)
               (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DI) fc None m (seg_rom psegsAS)).

Lemma adiZ_enter_tail0 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (lv wb ml strat VER vk msg st : Z),
    forall (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (LO : lo + 176 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp + -176),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : 0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47),
    forall (PVA : pv + 112 <= lo ∨ sp <= pv),
    forall (PI : AddrAS.img_hi <= pv),
    forall (LI : AddrAS.img_hi <= lo),
    forall (RIMG : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)),
    forall (RSTK : rng RNG (sp + -176) 176),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (m0 : mem),
    forall (MI : mem_inv psegsAS m0),
    forall (RT : rt_cellsA m),
    forall (ZS : rw_cells psegsAS m0 (pv + 48) [C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
    forall (SZP : u8ro psegsAS m0 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (MSG : 0 <= msg < 2 ^ 64),
    forall (STR : 0 <= st < 2 ^ 64),
    forall (LR : - 2 ^ 31 <= lv < 2 ^ 31),
    forall (WR : - 2 ^ 31 <= wb < 2 ^ 31),
    forall (MR : - 2 ^ 31 <= ml < 2 ^ 31),
    forall (SR : - 2 ^ 31 <= strat < 2 ^ 31),
    forall (DB : Deflate.di_bad lv 8 wb ml strat = false),
    forall (VR : AddrAS.img_lo <= VER < AddrAS.img_hi),
    forall (VB : bytes_at psegsAS m0 VER [Z_to_bv 8 49]),
    forall (SVV : Z),
    forall (VSH : u8ro psegsAS m0 SVV [Z_to_bv 8 vk]),
    forall (VOK : addr_ok VER vk),
    forall (VKR : 0 <= vk < 256),
    forall (RV : rng RNG VER 1),
    forall (RVS : rng RNG SVV 1),
    forall (K : ∀ (m' : mem) (j0 j8 j16 j24 j32 : list byte) (t2 a6 a7 : word), munch [(sp + -176, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m' → wmono psegsAS m m' → mem_inv psegsAS m' → rt_cellsA m' → stk psegsAS m' lo (sp + -176) → rw_cells psegsAS m' (sp + -176) [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 (Z_to_bv 64 strat); C8 (Z_to_bv 64 (Deflate.di_level lv)); C8 (Z_to_bv 64 ml); C8 (Z_to_bv 64 pv); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] → rw_cells psegsAS m' (pv + 48) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 (AddrAS.f_zcalloc + 0x0)); C8 (Z_to_bv 64 (AddrAS.f_zcfree + 0x0)); C8 (Z_to_bv 64 0)] → shz0 psegsAS m' pv 112 → evtF psegsAS RNG Q (MS (mkR (Z_to_bv 64 ((AddrAS.f_deflateInit2_ + 0x0) + 448)) (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 0) t2 (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968) (Z_to_bv 64 (AddrAS.f_zcalloc + 0x0)) (Z_to_bv 64 ml) (Z_to_bv 64 strat) a6 a7 x18 (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb wb)) x23 (Z_to_bv 64 (shadow_of (pv + 80))) x25 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 48))) x28 x29 x30 x31) F (Z_to_bv 64 (AddrAS.f_zcalloc + 0x0)) fc None m' (seg_rom psegsAS))),
    forall (MLR : 1 <= ml <= 9),
    forall (STRR : 0 <= strat <= 4),
    forall (DLR : 0 <= Deflate.di_level lv <= 9),
    forall (DWR : 8 <= Deflate.di_wb wb <= 15),
    forall (W15 : -15 <= wb),
    forall (W8 : Deflate.di_wb wb = 8 → Deflate.di_wrap wb = 1),
    forall (GOT : rw_cells psegsAS m0 AddrAS.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 (AddrAS.d___asan_shadow_memory_dynamic_address + 0x0))]),
    forall (SHV : rw_cells psegsAS m0 (AddrAS.d___asan_shadow_memory_dynamic_address + 0x0) [C8 (Z_to_bv 64 2147450880)]),
    forall (LO0 : 0 <= lo),
    forall (SPR : 0 <= sp <= 2 ^ 47),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SPS : 0 <= SVP ∧ SVP + 14 <= sp + -176),
    forall (SVR : 0 <= SVV ∧ SVV + 1 <= sp + -176),
    forall (SPA : SVP + 14 <= pv ∨ pv + 112 <= SVP),
    forall (SVA : SVV + 1 <= pv ∨ pv + 112 <= SVV),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVV : id (SVV = VER ≫ 3 + 2147450880)),
    forall (MU : munch [(sp + -176, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m0),
    forall (WM : wmono psegsAS m m0),
    forall (ST : stk psegsAS m0 lo (sp + -176)),
    forall (junk : list byte),
    forall (FR : rw_cells psegsAS m0 (sp + -176) [CB 8 (sl junk 0 8); CB 8 (sl junk 8 8); CB 8 (sl junk 16 8); CB 8 (sl junk 24 8); CB 8 (sl junk 32 8); CB 8 (sl junk 40 8); CB 8 (sl junk 48 8); CB 8 (sl junk 56 8); CB 8 (sl junk 64 8); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (RDV : ov_read_bytes psegsAS m0 (wa SVV) 1 = Some [Z_to_bv 8 vk]),
    forall (RDB : ov_read_bytes psegsAS m0 (wa VER) 1 = Some [Z_to_bv 8 49]),
    forall (t1' t2' : word),
    evtF psegsAS RNG Q (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1' t2' x8 x9 (Z_to_bv 64 (-6)) (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112) x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2147450880) x27 x28 x29 x30 x31) F (Z_to_bv 64 ((AddrAS.f_deflateInit2_ + 0x0) + 96)) fc None m0 (seg_rom psegsAS)).
Proof.
  intros RNG F fc sp lo pv Q m lv wb ml strat VER vk msg st x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI LI RIMG RSTK RPV SVP RPVS m0 MI RT ZS SZP MSG STR LR WR MR SR DB VR VB SVV VSH VOK VKR RV RVS K MLR STRR DLR DWR W15 W8 GOT SHV LO0 SPR PVR SPS SVR SPA SVA HN14 ESVP ESVV MU WM ST junk FR RDV RDB t1' t2'.

    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. brF_f K2. clear K2.

    sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
    zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_f K3. clear K3.

    sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. zstep.

    zstep.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL : forall (f : Z) (a7' : word), (f = 0 \/ f = 1) -> (Deflate.di_wb wb = 8 -> f = 1) ->
        evtF psegsAS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 0) t2' (Z_to_bv 64 (pv + 48))
                   (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (Deflate.di_level lv)) (Z_to_bv 64 8)
                   (Z_to_bv 64 (Deflate.di_wb wb)) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 f) a7'
                   x18 (Z_to_bv 64 (SVP + 8)) x20 (Z_to_bv 64 (Deflate.di_wrap wb)) x22 x23 x24 x25
                   (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6)) x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAS.f_deflateInit2_ + 0x140)) fc None M1 (seg_rom psegsAS)))
    end.
    { intros f a7' FV F8.

      zstep. zstep. brF_f K4. clear K4. zstep. zstep. if_false.

      zstep. rewrite swrap_id32 by lia. zstep. zstep. lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
        destruct c eqn:K5; [ exfalso; exact (A_di7FS.wrap10_ok2 ml MLR K5) | ] end. clear K5.

      zstep. zstep. zstep. rewrite (land_m8 _ DWR). if_false.

      destruct (Z.eq_dec (Deflate.di_wb wb) 8) as [E8|E8];
      [ rewrite (F8 E8); zstep; zstep; zstep; zstep;
        replace (Z.b2z (0 <? Deflate.di_wb wb + -8)) with 0 by (rewrite E8; reflexivity); if_false
      | zstep; zstep; zstep; zstep;
        replace (Z.b2z (0 <? Deflate.di_wb wb + -8)) with 1
          by (destruct (Z.ltb_spec 0 (Deflate.di_wb wb + -8)); [reflexivity | lia]);
        destruct FV as [-> | ->]; if_false ].

      - sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. rewrite ?ret_pc_even by lia.
        replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegsAS mm pv 112) by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP); assert (RT1 : rt_cellsA mm) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]; intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; dlia_l) end).
        eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
      - sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. rewrite ?ret_pc_even by lia.
        replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegsAS mm pv 112) by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP); assert (RT1 : rt_cellsA mm) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]; intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; dlia_l) end).
        eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
      - sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. rewrite ?ret_pc_even by lia.
        replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegsAS mm pv 112) by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP); assert (RT1 : rt_cellsA mm) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]; intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; dlia_l) end).
        eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]. }

    unfold Deflate.di_level, Deflate.di_wrap, Deflate.di_wb, ZIface.Z_DEFAULT_COMPRESSION in TAIL, DLR, DWR, W8.
    destruct (Z.eq_dec lv (-1)) as [->|L1].
    -
      zstep. if_false. zstep.
      rewrite Z.eqb_refl in TAIL, DLR. cbv beta iota in TAIL, DLR.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      +
        zstep. brF_t K7. clear K7.
        zstep. zstep. brF_f K8. clear K8. zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep. brF_t K9. clear K9.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
        eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        *
          brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
        *
          brF_t K8. clear K8. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [right; reflexivity | intros; reflexivity].
    - zstep. brF_t K6. clear K6.
      rewrite (proj2 (Z.eqb_neq lv (-1)) L1) in TAIL, DLR. cbv beta iota in TAIL, DLR.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      + zstep. brF_t K7. clear K7.
        zstep. zstep. brF_f K8. clear K8. zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep. brF_t K9. clear K9.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
        eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        * brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
        * brF_t K8. clear K8. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [right; reflexivity | intros; reflexivity].
Qed.

Lemma adiZ_enter_ok : adiZ_enter.
Proof.
  unfold adiZ_enter.
  intros RNG F fc sp lo pv Q m lv wb ml strat VER vk msg st
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MSG STR LR WR MR SR DB VR VB VSH VOK VKR RV RVS K.
  destruct (adi_ok_facts _ _ _ _ DB) as (MLR & STRR & DLR & DWR & W15 & W8).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
  unfold A_DI, A_DI_RA_S, DI_SIZE, adiA_frame, adi_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH. unfold SHB in SZP, RPVS, RVS, VSH, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 176)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 176)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  pose proof (munch_refl [(sp - 176, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.

  zstep. carve_frame 176%nat ST. apply adi_frame_split in FR. unfold adi_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f K0. clear K0.

  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegsAS mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegsAS mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegsAS mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegsAS mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (A_flag.sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL0 : forall t1' t2' : word,
      evtF psegsAS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1' t2' x8 x9 (Z_to_bv 64 (-6)) (Z_to_bv 64 lv)
                 (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
                 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2147450880) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAS.f_deflateInit2_ + 0x60)) fc None M0 (seg_rom psegsAS)))
  end.
  { intros t1' t2'.
    exact (adiZ_enter_tail0 RNG F fc sp lo pv Q m lv wb ml strat VER vk msg st x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI LI RIMG RSTK RPV SVP RPVS m0 MI RT ZS SZP MSG STR LR WR MR SR DB VR VB SVV VSH VOK VKR RV RVS K MLR STRR DLR DWR W15 W8 GOT SHV LO0 SPR PVR SPS SVR SPA SVA HN14 ESVP ESVV MU WM ST junk FR RDV RDB t1' t2'). }

  destruct VOK as [V0|(V1 & V2)].
  - subst vk. zstep. if_false. apply TAIL0.
  - zstep. brF_t K0. clear K0. zstep.
    zstep. replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8.
    brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia). clear K0.
    apply TAIL0.
Qed.

Definition adiZ_bad : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (lv wb ml strat VER vk msg st : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adiA_geo sp lo pv -> adiA_fp RNG sp pv ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 48) (adi_strm msg st 0 0 0) -> shz0 psegsAS m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 ->
    -2^31 <= lv < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= strat < 2^31 ->
    Deflate.di_bad lv 8 wb ml strat = true ->
    AddrAS.img_lo <= VER < AddrAS.img_hi -> bytes_at psegsAS m VER [Z_to_bv 8 49] ->
    u8ro psegsAS m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (t1 t2 a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 176, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rt_cellsA m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (pv + 48) (adi_strm 0 st AddrAS.f_zcalloc AddrAS.f_zcfree 0) -> shz0 psegsAS m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 (Z_to_bv 64 pv) t1 t2 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 lv) (Z_to_bv 64 8)
               (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DI) fc None m (seg_rom psegsAS)).

Lemma adiZ_bad_ok : adiZ_bad.
Proof.
  unfold adiZ_bad.
  intros RNG F fc sp lo pv Q m lv wb ml strat VER vk msg st
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MSG STR LR WR MR SR DB VR VB VSH VOK VKR RV RVS K.
  pose proof (A_di7FS.adi_bad_facts _ _ _ _ DB) as BADF. clear DB.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
  unfold A_DI, adiA_frame, adi_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH. unfold SHB in SZP, RPVS, RVS, VSH, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 176)
    by (clear - PVR SPL; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 176)
    by (clear - VR SPL; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (clear - PVR PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (clear - VR PVR PVM PI; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  pose proof (munch_refl [(sp - 176, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

  zstep. carve_frame 176%nat ST. apply adi_frame_split in FR. unfold adi_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f K0. clear K0.

  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegsAS mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegsAS mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegsAS mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegsAS mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (A_flag.sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL0 : forall t1' t2' : word,
      evtF psegsAS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1' t2' x8 x9 (Z_to_bv 64 (-6)) (Z_to_bv 64 lv)
                 (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
                 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2147450880) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAS.f_deflateInit2_ + 0x60)) fc None M0 (seg_rom psegsAS)))
  end.
  { intros t1' t2'.
    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. brF_f K2. clear K2.

    sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
    zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_f K3. clear K3.

    sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. zstep.

    zstep.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAILE : forall (t1'' a1' a2' a3' a4' a5' a6' a7' s5' : word),
        evtF psegsAS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1'' t2' (Z_to_bv 64 (pv + 48))
                   (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7'
                   x18 (Z_to_bv 64 (SVP + 8)) x20 s5' x22 x23 x24 x25 (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6))
                   x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAS.f_deflateInit2_ + 0x638)) fc None M1 (seg_rom psegsAS)))
    end.
    { intros t1'' a1' a2' a3' a4' a5' a6' a7' s5'.
      do 14 zstep. release_frame FR ST sp. zstep. apply evtF_done.
      try (match goal with |- context [Z_to_bv 64 (?a + 176)] => replace (a + 176) with sp by lia end).
      lazymatch goal with |- Q (MS _ _ _ _ _ ?mm _) =>
        assert (SZP1 : shz0 psegsAS mm pv 112)
          by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
              change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
        assert (RT1 : rt_cellsA mm)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
              intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; dlia_l)
      end.
      eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact ZS | exact SZP1]. }

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAILC : forall (lvp w f wr : Z) (a7' : word), (f = 0 \/ f = 1) -> -2^31 <= lvp < 2^31 -> 0 <= w < 2^31 ->
        ~ (0 <= lvp <= 9 /\ 1 <= ml <= 9 /\ 8 <= w <= 15 /\ (w = 8 -> f = 1)) ->
        evtF psegsAS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 0) t2' (Z_to_bv 64 (pv + 48))
                   (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (-2)) (Z_to_bv 64 lvp) (Z_to_bv 64 8)
                   (Z_to_bv 64 w) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 f) a7'
                   x18 (Z_to_bv 64 (SVP + 8)) x20 (Z_to_bv 64 wr) x22 x23 x24 x25
                   (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6)) x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAS.f_deflateInit2_ + 0x140)) fc None M1 (seg_rom psegsAS)))
    end.
    { intros lvp w f wr a7' FV LPR WRG NOK.

      zstep. zstep.
      assert (LD : (0 <= lvp <= 9) \/ ~ (0 <= lvp <= 9)) by lia.
      destruct LD as [LOK|LBAD].
      2: { brF_t_by K4 ltac:(clear - K4 LBAD LPR; destruct (Z_lt_le_dec lvp 0); Z.div_mod_to_equations; lia). clear K4. apply TAILE. }
      brF_f K4. clear K4. zstep. zstep. if_false.

      zstep.
      assert (MD : (1 <= ml <= 9) \/ ~ (1 <= ml <= 9)) by lia.
      destruct MD as [MOK|MBAD].
      2: {
           zstep. zstep.
           lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
             destruct c eqn:K5; [ | exfalso; exact (A_di7FS.wrap10_bad ml MR MBAD K5) ] end.
           clear K5. apply TAILE. }
      rewrite swrap_id32 by lia. zstep. zstep. lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
        destruct c eqn:K5; [ exfalso; exact (A_di7FS.wrap10_ok ml MOK K5) | ] end. clear K5.

      zstep. zstep. zstep.
      assert (WD : (8 <= w <= 15) \/ ~ (8 <= w <= 15)) by lia.
      destruct WD as [WOK|WBAD].
      2: { rewrite (A_di7FS.land_m8_gen w ltac:(lia)).
           lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
             destruct c eqn:K6; [ | exfalso; exact (A_di7FS.w8_bad w WRG WBAD K6) ] end.
           clear K6. apply TAILE. }
      rewrite (land_m8 _ WOK). if_false.

      destruct (Z.eq_dec w 8) as [E8|E8].
      - destruct FV as [F0|F1].
        + subst f. zstep. zstep. zstep. zstep.
          replace (Z.b2z (0 <? w + -8)) with 0 by (rewrite E8; reflexivity). if_true. apply TAILE.
        + exfalso. apply NOK. repeat split; lia.
      - exfalso. apply NOK. repeat split; try lia. }

    unfold Deflate.di_level, Deflate.di_wrap, Deflate.di_wb, ZIface.Z_DEFAULT_COMPRESSION in BADF.
    destruct (Z.eq_dec lv (-1)) as [->|L1].
    - zstep. if_false. zstep.
      rewrite Z.eqb_refl in BADF. cbv beta iota in BADF.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      +
        zstep. brF_t K7. clear K7. zstep. zstep.
        assert (WD : wb < -15 \/ -15 <= wb) by lia.
        destruct WD as [WB|WB].
        { brF_t_by K8 ltac:(clear - K8 WB WR; Z.div_mod_to_equations; lia). clear K8. apply TAILE. }
        brF_f_by K8 ltac:(clear - K8 WB WN WR; Z.div_mod_to_equations; lia). clear K8.
        zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in BADF. cbv beta iota in BADF.
        assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
        destruct SD as [SOK|SBAD].
        *
          brF_t K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
          intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
        *
          brF_f_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. zstep. apply TAILE.
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        *
          brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE.
        *
          brF_t K8. clear K8. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [right; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE.
    - zstep. brF_t K6. clear K6.
      rewrite (proj2 (Z.eqb_neq lv (-1)) L1) in BADF. cbv beta iota in BADF.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      + zstep. brF_t K7. clear K7. zstep. zstep.
        assert (WD : wb < -15 \/ -15 <= wb) by lia.
        destruct WD as [WB|WB].
        { brF_t_by K8 ltac:(clear - K8 WB WR; Z.div_mod_to_equations; lia). clear K8. apply TAILE. }
        brF_f_by K8 ltac:(clear - K8 WB WN WR; Z.div_mod_to_equations; lia). clear K8.
        zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in BADF. cbv beta iota in BADF.
        assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
        destruct SD as [SOK|SBAD].
        * brF_t K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
          intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
        * brF_f_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. zstep. apply TAILE.
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        * brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE.
        * brF_t K8. clear K8. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [right; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE. }
  destruct VOK as [V0|(V1 & V2)].
  - subst vk. zstep. if_false. apply TAIL0.
  - zstep. brF_t K0. clear K0. zstep.
    zstep. replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8.
    brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia). clear K0.
    apply TAIL0.
Qed.

End Walk.

(*                     (                          ;                  ;              v3, for A_A00 / A_A13): r2 ASan twin (pin
   f60a4cf2) of the 11-15 D6A/AIStrlenW, module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AIStrlenW. Text =           
   relabel/e7 edition (replay count 0) with the rules of                                    (the two rodata words named by their
   auipc results; comment placeholders by symbol + offset). Imports: D6A.AStrlenW (                 ), AsanW.F_tryinit (        ),
   AsanW.F_rip (                  ). Symbol + offset only. *)
(* reloc14 8359610952af375ece5321d12a018443 *)
(* mmap-port (A-RT, ASan line,           ): the walk of the program's strlen call on the r2 ASan image,
   __interceptor_trampoline_strlen (+0x0, `j`) into ___interceptor_strlen (+0x0 .. +0x290), in the u2h-s16 kit's evt
   form. asan_inited is 1 (AsanInited, then TryAsanInitFromRtl through F_tryinit), so REAL(strlen) = musl's strlen
   (D6A/AStrlenW) runs; common_flags()->intercept_strlen is 1, so the range [s, s + len + 1) is checked as __asan_memset
   checks its range (D6A/AMemsetW): for len + 1 > 64 through __asan_region_is_poisoned (F_rip), else the aligned
   shadow words and, on a nonzero word, the byte check. Returns len. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_rip. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_tryinit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import AStrlenW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTier0U.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
(* returns len in a0 with every callee-saved register and sp kept; memory changes only in the stack window *)
Definition aistrlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (len : Z) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2224, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (str slack : list byte) (RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation len := (Z.of_nat (length str)).
  Notation n := (Z.of_nat (length str) + 1)%Z.
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2224)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  Hypothesis INI : rt_inited m.
  (* REAL(strlen), and common_flags()->intercept_strlen (byte 251 of the common flags object AddrA.d__ZN11__sanitizer21common_flags_dont_useE) *)
  Hypothesis REALS : ro_cells asegs m AddrA.d__ZN14__interception11real_strlenE [C8 (Z_to_bv 64 AddrA.f_strlen)].
  Hypothesis FLG : ro_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xfb) [C1 (Z_to_bv 8 1)].
  Hypothesis STR : bytes_at asegs m D (str ++ Z_to_bv 8 0 :: slack).
  Hypothesis NONUL : ~ In (Z_to_bv 8 0) str.
  Hypothesis PAD : ((- (D + len + 1)) mod 8 <= Z.of_nat (length slack))%Z.
  Hypothesis RO1 : ro_cells asegs m (AddrA.p_strlen__3c + 808) [C8 (Z_to_bv 64 CMAGIC)].
  Hypothesis RO2 : ro_cells asegs m (AddrA.p_strlen__40 + 772) [C8 (Z_to_bv 64 HIGHS)].
  Hypothesis SEPD : (D + n + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RD : rng RNG D (n + Z.of_nat (length slack)).
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).

  Notation POST := (aistrlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc len lo m).

  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk asegs mc lo (bv_unsigned sp + -2144)
    /\ stk asegs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -64)
    /\ munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc
    /\ wmono asegs m mc /\ mem_inv asegs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc
    /\ unpoisoned mc D (D + n)
    /\ wr_at asegs mc (shad RLO2) (shad RHI2 - shad RLO2).

  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ KHIGH <= lo /\ 0 <= n < 2^64 /\ n <= 2^40
     /\ 0 <= D /\ D + n + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0)%Z.

  Lemma BND_ok : BND.
  Proof.
    unfold BND. destruct ST as (L0 & _). destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R2 as R2'. unfold sf_hide in R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF.
    first [clear -L0 LO KLO NSZ LED AD R2'; Z.div_mod_to_equations; nia | Z.div_mod_to_equations; nia].
  Qed.

  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B. unfold BL. lia. Qed.

  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1 & UD1 & WR21).

  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in STR; change (?P) with (sf_hide P) in SEPD; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.

  Lemma inv_of : forall mc,
    rw_cells asegs mc (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk asegs mc lo (bv_unsigned sp + -2144) ->
    stk asegs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -64) ->
    munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    rt_got mc -> rt_shbase mc -> rt_layout mc ->
    INV mc.
  Proof.
    intros mc FR ST1 STP MU1 WM1 MI1 G1 G3 G5. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    split; [exact FR|]. repeat (split; [assumption|]).
    assert (SS : forall lo' hi', (0 <= lo' -> hi' + 8 <= 2^47 -> shad (hi' - 1) + 1 <= 17594333495296)%Z).
    { intros lo' hi' H1 H2. rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact UDST | exact MU1 |]. cbn [disjoint_from]. pose proof (SS D (D + n)%Z). lia. }
    eapply wr_at_transport; eassumption.
  Qed.

  (* ___interceptor_strlen+0xb8 .. +0xe0: the epilogue, a0 = len *)
  Lemma LX : forall mc x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 (Z_to_bv 64 len) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f____interceptor_strlen + 0xb8)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep IV.
    clear GOT1 SHB1 LAY1 WR21 UD1.
    do 11 zstep.
    pose proof (stk_merge asegs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  (* ___interceptor_strlen+0x1b0 .. +0x1bc: the byte loop over the shadow bytes before the last *)
  Lemma LWL : forall mc (k : nat) (c : Z) x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (D + n - 1) - c) = k -> (shad D <= c < shad (D + n - 1))%Z ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp (Z_to_bv 64 n) (Z_to_bv 64 0)
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (len + D) 3)) x13 x14 x15 x16 x17
               a0 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE) x20 (Z_to_bv 64 len) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f____interceptor_strlen + 0x1b0)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1 Hk Hc. prep IV.
    revert c x13 Hk Hc. induction k as [|k IH]; intros c x13 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (D + n - 1) = 2147450880 + Z.shiftr (len + D) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd asegs mc D (D + n) c UD1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      zstep. zstep. eapply LX; eassumption.
  Qed.

  (* ___interceptor_strlen+0x190 .. +0x1ac: the byte check (an aligned shadow word was nonzero) *)
  Lemma LWS : forall mc x1 x5 x6 x7 x14 x15 x16 x17 x20 x21 x22 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp (Z_to_bv 64 n) (Z_to_bv 64 len)
               (Z_to_bv 64 (2147450880 + Z.shiftr D 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (len + D) 3))
               (Z_to_bv 64 (len + D)) x14 x15 x16 x17
               a0 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE) x20 x21 x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f____interceptor_strlen + 0x190)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd asegs mc D (D + n) (len + D) 1 UD1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((len + D) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      zstep. zstep. eapply LX; eassumption.
    - eapply LWL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  (* ___interceptor_strlen+0x64: after REAL(strlen) and the flag test; a0 = len *)
  Lemma LB : forall mc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp (Z_to_bv 64 1) (Z_to_bv 64 len)
               x11 x12 x13 x14 x15 x16 x17
               a0 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE) x20 x21 x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f____interceptor_strlen + 0x64)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep IV.
    zstep. zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. if_cases K2; zify_cond K2.
    - (* len >= 64: __asan_region_is_poisoned over [s, s + len + 1) *)
      zstep. zstep. if_cases K3; zify_cond K3. 2:{ exfalso. clear - K3 BL0. lia. }
      do 3 zstep.
      call_sp rip_spec;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1
        | first [exact APPD | rewrite ?unsigned_lit by lia; exact APPD]
        | first [exact UD1 | rewrite ?unsigned_lit by lia; exact UD1]
        | pose proof BND_ok as B; unfold BND in B; rewrite ?unsigned_lit by lia; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      zstep. zstep. eapply LX; eapply inv_of; eassumption.
    - (* len < 64: the aligned shadow words around the range *)
      assert (N1 : (1 <= n <= 64)%Z) by (clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 10 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia. zsimp.
      unfold sf_hide in R2.
      destruct (shadow_probe8 asegs mc RLO2 RHI2 D WR21 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc RLO2 RHI2 (len + D) WR21 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      zstep. zstep. zstep. zstep. if_cases K5; zify_cond K5.
      + eapply LWS; eassumption.
      + eapply LX; exact IV0.
  Qed.

  Lemma aistrlen_body :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrA.f___interceptor_trampoline_strlen) fc None m (seg_rom asegs)).
  Proof.
    pose proof (munch_refl [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    pose proof FLG as FLGn.
    let v := eval vm_compute in (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xfb)%Z in
      change (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xfb)%Z with v in FLGn.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2144)%Z) by lia.
    change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
    change (?P) with (sf_hide P) in STR; change (?P) with (sf_hide P) in SEPD; change (?P) with (sf_hide P) in PAD.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST. change (?P) with (sf_hide P) in WR2.
    zstep.
    carve_frame 64%nat ST0.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -2144) (bv_unsigned sp + -64) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 11 zstep.
    (* AsanInited *)
    zstep. zstep. zstep. zstep. rewrite ?sxb_sval. change (sval (Z_to_bv 8 1)) with 1%Z. do 5 zstep.
    if_cases K0; zify_cond K0. { exfalso. clear - K0. lia. }
    (* TryAsanInitFromRtl *)
    zstep.
    call_sp tryinit_spec; [ exact MI | exact ST0 | lia | unfold KHIGH, sf_hide in *; lia | exact INI
                          | eapply rng_sub'; [exact RSTK | lia] | ].
    (* REAL(strlen) = musl's strlen *)
    do 5 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (STR1 : bytes_at asegs m1 D (str ++ Z_to_bv 8 0 :: slack))
        by (unfold sf_hide in STR, SEPD; eapply bytes_at_transport; [exact STR | eassumption |];
            rewrite length_app; cbn [length disjoint_from]; lia) end.
    call astrlen_spec; [ exact STR1 | exact NONUL | unfold sf_hide in PAD; exact PAD | assumption | assumption | assumption | ].
    zstep. try (if_cases K1; zify_cond K1; [exfalso; clear - K1; lia|]).
    zstep. zstep. zstep. zstep. try (if_cases K2; zify_cond K2; [exfalso; clear - K2; lia|]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (IV : INV m1) by (eapply inv_of; eassumption) end.
    eapply LB; exact IV.
  Qed.
End Proofs.

Lemma aistrlen_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (str slack : list byte) (RLO2 RHI2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2224)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m -> rt_inited m ->
  ro_cells asegs m AddrA.d__ZN14__interception11real_strlenE [C8 (Z_to_bv 64 AddrA.f_strlen)] -> ro_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xfb) [C1 (Z_to_bv 8 1)] ->
  bytes_at asegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str ->
  ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  ro_cells asegs m (AddrA.p_strlen__3c + 808) [C8 (Z_to_bv 64 CMAGIC)] -> ro_cells asegs m (AddrA.p_strlen__40 + 772) [C8 (Z_to_bv 64 HIGHS)] ->
  (bv_unsigned a0 + (Z.of_nat (length str) + 1) + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + (Z.of_nat (length str) + 1)) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + (Z.of_nat (length str) + 1)) ->
  (Z.of_nat (length str) + 1 <= 2^40)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + (Z.of_nat (length str) + 1) <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0
   /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a0) ((Z.of_nat (length str) + 1) + Z.of_nat (length slack)) ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (aistrlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.of_nat (length str)) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f___interceptor_trampoline_strlen) fc None m (seg_rom asegs)).
Proof. intros. eapply aistrlen_body; eassumption. Qed.
End CANSEC1.

(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/A_de2F.v (template md5         ) against the laid both
   Both/DUA/Zd/A_deStmt (        , b5's form), on the both deflateEnd (both listing l.96074-     ). Each TRY_FREE's
   join point re-reads the state through s0 with a null and an alignment check (`beqz -> unimp ; and 7 ; bnez ->
   unimp`) before the field's shadow check; the join points are the previous calls' return addresses, so the ASan
   piece adeA_back has no both statement and its walk [adeA_back_ok] is not here (b5's A_deStmt header says why);
   the epilogue restores ra and s0 .. s6 from the 64-byte frame. tfW / tf0 / st / ret are walked as b5 stated them;
   no head is re-stated. *)
(*              (ASan deflate): the walks of DUA/Zd/A_deStmt's deflateEnd pieces after the entry: back (`mv a0,s7` after a
   buffer's zfree), tfW / tf0 (the TRY_FREEs of head, prev, window), st (to zfree of the state) and ret.
   Release path (          ,               ): adeA_ret_ok destructs adeA_fpz (four ranges). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
(* s4 / s5 back to the statements' shadow_of form *)
Local Ltac sh_back E X B :=
  replace (X + 7) with (Z.shiftr (B + 56) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]);
  replace (X + 9) with (Z.shiftr (B + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).

Section Walk.
Context {rc : runConstT}.

Lemma adeA_tfW_ok : adeA_tfW.
Proof.
  unfold adeA_tfW, ade_tab.
  intros RNG F fc sp lo pv S Q m za zf opq st L off ra p y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26
    y27 y28 y29 y30 y31 IN GEO FP MI ZS PF SZP SZS ZF ZF2 ZO P0 K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold ade_strm in ZS.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 128) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (128 / 8)) with 16%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K |- *. unfold SHB in SZP, SZS, RPVS, RSS, K |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN16 : Z.of_nat (length (repeat (Z_to_bv 8 0) 16)) = 16) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 128 <= 2 ^ 47) by (clear - S0 SM; lia).
  sh_atx ESVP SVP pv (pv + 56) 7. sh_atx ESVP SVP pv (pv + 72) 9.
  cbn [In] in IN.
  destruct IN as [E|[E|[E|[]]]]; injection E as E1 E2 E3; subst L off ra.
  - (* head (+ 0x160): lbu a0,0(s4) ; bnez ; ld a0,0(s0) = S ; beqz -> unimp ; and a1,a0,7 ; bnez -> unimp ;
       add a0,a0,120 ; srl ; add ; lbu shadow(S + 120) ; bnez ; ld a1,0(a0) ; beqz *)
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS 15. zstep. zstep. if_false.
    zstep. zstep. brF_f K0. clear K0.
    (* lbu a0,0(s5) ; bnez ; srl a0,s2,3 ; add ; lbu shadow(pv + 80) ; bnez ; ld a2 = zfree ; ld a0 = opaque ; jalr *)
    sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite ret_pc_even by lia.
    sh_back ESVP SVP pv. exact K.
  - (* prev at + 112 (+ 0x1b8) *)
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 112) 14. sh_rd SZS 14. zstep. zstep. if_false.
    zstep. zstep. brF_f K0. clear K0.
    sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite ret_pc_even by lia.
    sh_back ESVP SVP pv. exact K.
  - (* window at + 96 (+ 0x210) *)
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    zstep. zstep. brF_f K0. clear K0.
    sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite ret_pc_even by lia.
    sh_back ESVP SVP pv. exact K.
Qed.

Lemma adeA_tf0_ok : adeA_tf0.
Proof.
  unfold adeA_tf0, ade_tab.
  intros RNG F fc sp lo pv S Q m za zf opq st L off ra y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26
    y27 y28 y29 y30 y31 IN GEO FP MI ZS PF SZP SZS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold ade_strm in ZS.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 128) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (128 / 8)) with 16%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K |- *. unfold SHB in SZP, SZS, RPVS, RSS, K |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN16 : Z.of_nat (length (repeat (Z_to_bv 8 0) 16)) = 16) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 128 <= 2 ^ 47) by (clear - S0 SM; lia).
  sh_atx ESVP SVP pv (pv + 56) 7. sh_atx ESVP SVP pv (pv + 72) 9.
  cbn [In] in IN.
  destruct IN as [E|[E|[E|[]]]]; injection E as E1 E2 E3; subst L off ra.
  - sh_rd SZP 7. zstep. zstep. if_false. zstep.
    zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS 15. zstep. zstep. if_false.
    zstep. zstep. brF_t K0. clear K0.
    sh_back ESVP SVP pv. apply K.
  - sh_rd SZP 7. zstep. zstep. if_false. zstep.
    zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 112) 14. sh_rd SZS 14. zstep. zstep. if_false.
    zstep. zstep. brF_t K0. clear K0.
    sh_back ESVP SVP pv. apply K.
  - sh_rd SZP 7. zstep. zstep. if_false. zstep.
    zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    zstep. zstep. brF_t K0. clear K0.
    sh_back ESVP SVP pv. apply K.
Qed.

Lemma adeA_st_ok : adeA_st.
Proof.
  unfold adeA_st, A_DE_L4, A_DE_RA_ST.
  intros RNG F fc sp lo pv S Q m za zf opq st y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27
    y28 y29 y30 y31 GEO FP MI ZS SZP ZF ZF2 ZO K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold ade_strm in ZS.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, K |- *. unfold SHB in SZP, RPVS, K |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  sh_atx ESVP SVP pv (pv + 56) 7. sh_atx ESVP SVP pv (pv + 72) 9.
  (* + 0x268: lbu a0,0(s5) ; bnez ; srl a0,s2,3 ; add ; lbu shadow(pv + 80) ; bnez ; lbu a0,0(s4) ; bnez *)
  sh_rd SZP 9. zstep. zstep. if_false.
  zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
  sh_rd SZP 7. zstep. zstep. if_false.
  (* ld a2,0(s1) = zfree ; ld a1,0(s0) = state ; ld a0,0(s2) = opaque ; jalr a2 *)
  zstep. zstep. zstep. zstep. rewrite ret_pc_even by lia.
  sh_back ESVP SVP pv. exact K.
Qed.

(*                speed (proof only): adeA_ret_ok's tail for one status case, so each of the 8 cases is its own sentence
   (the `destruct SOK ..; subst st; <tail>` sentence took 5.55 s u). The hypotheses come in as arguments (an Ltac body
   cannot name them); the tail's text is the 11-15 one. *)
Local Ltac de2_tail K MU WM RT ST FR ESVP m pv sp :=
  (* add a0,s6,-113 ; snez ; add a0,-1 ; and a1,a0,-3 ; mv a0,a1 ; the 8 restores ; add sp,64 ; ret *)
  do 14 zstep; release_frame FR ST sp; zstep;
  apply evtF_done;
  match goal with |- context [Z_to_bv 64 (?a + 64)] => replace (a + 64) with sp by lia end;
  (* BUSY: the result computes to 2^64 - 3, i.e. Z_DATA_ERROR *)
  try (lazymatch goal with |- context [Z_to_bv 64 (Z.land ?v ?w)] =>
         replace (Z_to_bv 64 (Z.land v w)) with (Z_to_bv 64 (-3)) by (apply bv_eq; vm_compute; reflexivity) end);
  (eapply K; [ exact MU | exact WM | assumption | exact (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) | exact ST
             | assumption |
               unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
               assumption ]).

Lemma adeA_ret_ok : adeA_ret.
Proof.
  unfold adeA_ret, A_DE_RA_ST.
  intros RNG F fc sp lo pv S st Q m sv x1 x8 x9 x18 x19 x20 x21 x22
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR ZS SZP SOK K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).   (* release path: adeA_fpz, no state range *)
  unfold adeA_frame in FR.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SZP0 : shz0 psegs m pv 112) by exact SZP.
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SPV : pv + 112 <= SVP \/ SVP + 14 <= pv)
    by (unfold id in ESVP; rewrite ESVP; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  sh_atx ESVP SVP pv (pv + 56) 7.
  pose proof (munch_refl [(pv + 56, pv + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  (* + 0x298: lbu a0,0(s4) = shadow(pv + 56) ; bnez ; sd zero,0(s0) *)
  sh_rd SZP 7. zstep. zstep. if_false. zstep.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (*                 one sentence per status case (de2_tail above) *)
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
  1: de2_tail K MU WM RT ST FR ESVP m pv sp.
Qed.

End Walk.

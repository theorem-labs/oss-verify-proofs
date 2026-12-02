(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_ibeF.v (unit-d (               ),           ;             's cut
                                     ): the both re-walk of DUA/Zi/A_ibeF.v against       's Both/DUA/Zi/A_ibeStmt.
   The both inflateBackEnd (49 instructions) is the ASan body plus UBSan's strm & 7 check after the NULL test
   (inflateBackEnd+0x1c), closed on `pv mod 8 = 0`. The comments below are the template's. *)
(*                      (claim                         ;                    /       ): the AU r2 port by the Both route
   (port_r4 +             + retarget_r5 +            ; retarget_r5 changed nothing in this text). Dis check (            ,
   function-relative): the AU r2 inflateBackEnd is 49 instructions, the ASan r2 body plus one alignment check after the NULL
   test (and a1,a2,7 ; bnez to the trap) and an unimp at the end, as this Both walk has it. The absolute address of the 11-15
   header comment is removed (symbol plus offset only). *)
(* pc-inflate (ASan inflate API ring,           item 2): the walks of DUA/Zi/A_ibeStmt, inflateBackEnd on the set-16
   dsl ASan image in the footprint form (A_iendF's recipe). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ibeStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Walk.
Context {rc : runConstT}.

Lemma abeA_enter_ok : abeA_enter.
Proof.
  unfold abeA_enter.
  intros RNG F fc sp lo pv Q m S zfh opq
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT SC ZC SZP SR ZF ZFE ZO K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IBE, A_IBE_RA, abeA_frame in *. unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS, SHV |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* PROLOGUE: the frame, the 3 saves, mv a2,a0 ; li a0,-2 ; beqz a2 *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  zstep. carve_frame 32%nat ST. do 3 zstep. zstep. zstep. zstep. brF_f K0. clear K0.
  (* both: and a1,a2,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTa. clear KTa.
  (* auipc ; ld GOT ; ld a4 = SHB ; add s0,a2,56 ; srl s1 ; add s1 ; lbu shadow(pv + 56) ; bnez ; ld a1 = state ; beqz *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add a3,a2,72 ; srl ; add ; lbu shadow(pv + 72) ; bnez ; ld a3 = zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep.
  brF_f K2. clear K2.
  (* add a0,a2,80 ; srl ; add ; lbu shadow(pv + 80) ; bnez ; ld a0 = opaque ; jalr a3 *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep.
  replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]).
  replace (SVP + 7) with (Z.shiftr (pv + 56) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    eapply K; [ exact MU | exact WM | exact MI
              | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU; cbn [outside]; repeat split; try exact I; lia
              | exact ST | exact FR | exact SC | exact ZC
              | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                exact SZP ]
  end.
Qed.

Lemma abeA_zf_ok : abeA_zf.
Proof.
  unfold abeA_zf.
  intros RNG F fc sp lo pv Q m sv jk x1 x8 x9
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR SC SZP K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_IBE_RA, abeA_frame in *. unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  pose proof (munch_refl [(pv + 56, pv + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lbu a0 = shadow(pv + 56) via s1 ; bnez ; sd zero -> strm->state ; the 3 restores ; add sp ; ret *)
  replace (Z.shiftr (pv + 56) 3 + 2147450880) with (SVP + 7)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; symmetry; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  sh_rd SZP 7. zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done. replace (sp - 32 + 32) with sp by lia.
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    apply K; [ exact MU | exact WM | exact MI | exact ST | exact SC
             | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
               exact SZP ]
  end.
Qed.
End Walk.

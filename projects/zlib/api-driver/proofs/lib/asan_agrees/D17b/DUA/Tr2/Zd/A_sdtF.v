(*              (ASan deflate): the walks of DUA/Zd/A_sdtStmt's deflateSetDictionary tail (asdA_tail from + 0x698,
   asdA_tail0 from + 0x694). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dkitF A_sdStmt A_sdtStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).

Section Walk.
Context {rc : runConstT}.

Lemma asdA_tail_ok : asdA_tail.
Proof.
  unfold asdA_tail.
  intros RNG F fc sp lo pv S Q m nxt avl wr la ss bs x160 x168 x176 x184 ins w0 cn ca jA jC
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR ZPV SW SBS SMS SIN SZP SZS NXR AVR WRR LAR SSR SLR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold asdA_tframe in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVS SVS S (S + 180) 22.
  pose proof (munch_refl [(pv, pv + 12); (S + 48, S + 52); (S + 152, S + 164); (S + 168, S + 188); (S + 5932, S + 5936)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* zlib 1.4: add a1,s1,172 ; srl ; add ; lb shadow(S + 172) ; ld a6,104(sp) = wrap ; bnez ; lw a3 = strstart *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep. sx0. zstep. zstep. if_false.
  zstep. rewrite (sx32_small ss) by lia.
  (* add a1,s1,152 ; srl a4 ; add a3,a3,a2 ; sw a3 -> strstart ; add a4 ; lbu shadow(S + 152) ; ld a5 ; ld a6 ;
     ld a7 ; ld t0 ; bnez a4 *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS 19. zstep.
  (* zlib 1.4: three frame loads (a5 112, a7 96, t0 88 = S + 5932), then bnez a4 *)
  zstep. zstep. zstep. zstep. if_false.
  (* zlib 1.4: sll a3,32 ; srl a3,32 ; sd a3 -> block_start *)
  zstep. zstep. rewrite (Z.mod_small (ss + la) 4294967296) by lia. zstep.
  (* zlib 1.4: srl a1,t0,3 ; add ; lb shadow(S + 5932) ; bnez ; sw a2,0(t0) -> insert *)
  zstep. zstep. sh_atx ESVS SVS S (S + 5932) 741. sh_rd SZS 741. zstep. sx0. zstep. if_false. zstep.
  (* lb a1,0(s8) = shadow(S + 180) ; bnez ; sw zero -> lookahead *)
  sh_rd SZS 22. zstep. sx0. zstep. if_false. zstep.
  (* add a1,s1,184 ; srl ; add ; lb shadow(S + 184) ; bnez ; li a2,2 ; add a1,s1,160 ; sw a2 -> S + 184 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 184) 23. sh_rd SZS 23. zstep. sx0.
  (* zlib 1.4: ld t0,80(sp) = pv + 8 sits before the branch *)
  zstep. zstep. if_false. zstep. zstep. zstep.
  (* srl ; add ; lb shadow(S + 160) ; bnez ; sw a2 -> S + 160 *)
  zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. sx0. zstep. if_false. zstep.
  (* add a1,s1,168 ; srl ; add ; lb shadow(S + 168) ; bnez ; sw zero -> S + 168 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 168) 21. sh_rd SZS 21. zstep. sx0. zstep. if_false. zstep.
  (* ld a1,48(sp) = shadow(pv) ; lbu ; bnez ; ld a1,40(sp) = next_in ; sd a1 -> strm->next_in *)
  zstep. unfold shadow_of, SHB.
  replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
  sh_rd SZP 0. zstep. zstep. if_false. zstep. zstep.
  (* ld a0,64(sp) = shadow(pv + 8) ; lb ; bnez ; ld a0,56(sp) = avail_in ; sw a0,0(t0) -> strm->avail_in *)
  zstep. unfold shadow_of, SHB. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep. sx0. zstep. if_false. zstep. zstep.
  (* lb a0,0(a7) = shadow(S + 48) ; bnez ; li a3,0 ; sw a6,0(a5) -> wrap ; j *)
  sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep. sx0. zstep. if_false. zstep. zstep. zstep.
  (* mv a0,a3 ; the 13 restores ; add sp,304 ; ret *)
  zstep. do 14 zstep. release_frame FR ST sp. zstep. apply evtF_done.
  try (match goal with |- context [Z_to_bv 64 (?a + 304)] => replace (a + 304) with sp by lia end).
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact ZPV | exact SW | exact SBS | exact SMS
            | exact SIN | exact SZP1 | exact SZS1].
Qed.

Lemma asdA_tail0_ok : asdA_tail0.
Proof.
  unfold asdA_tail0.
  intros RNG F fc sp lo pv S Q m nxt avl wr la ss bs x160 x168 x176 x184 ins w0 cn ca jA jC
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR ZPV SW SBS SMS SIN SZP SZS NXR AVR WRR LAR SSR SLR K.
  pose proof GEO as GEO0. pose proof FP as FP0. pose proof FR as FR0.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  unfold asdA_tframe in FR.
  (* ld a0,192(sp) *)
  zstep.
  eapply asdA_tail_ok; [exact y8 | exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact FR0 | exact ZPV | exact SW
                       | exact SBS | exact SMS | exact SIN | exact SZP | exact SZS | lia | lia | lia | lia | lia | lia
                       | exact K].
Qed.

End Walk.

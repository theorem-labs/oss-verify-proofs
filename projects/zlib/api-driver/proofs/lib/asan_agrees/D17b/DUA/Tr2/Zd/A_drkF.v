(*              (ASan deflate,                      item 5): the walks of DUA/Zd/A_drkStmt's deflateResetKeep pieces on
   the set-16 dsl ASan image in the footprint form, with their shadow checks (pc-inflate's A_iendF recipe: the shadow
   bytes at atom bases, sh_rd for each checked access). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.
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

Section Walk.
Context {rc : runConstT}.

(** + 0x00 .. + 0xd8: the prologue and deflateStateCheck on a legal stream (U: ZdResetRawU.rk_entry) *)
Lemma adrk_head : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  drkA_geo sp lo pv S -> drkA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st ->
  (forall (m0 : mem) (a2 a3 a4 : word),
     munch [(sp - 48, sp)] m m0 -> wmono psegs m m0 -> mem_inv psegs m0 -> rt_cellsA m0 -> stk psegs m0 lo (sp - 48) ->
     drkA_frame sp m0 x1 x8 x9 x18 x19 x20 ->
     rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
     rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
     shz0 psegs m0 pv 112 -> shz0 psegs m0 S 5968 ->
     evtF psegs RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                a2 a3 a4 x15 x16 x17 (Z_to_bv 64 SHB) x19 (Z_to_bv 64 (shadow_of (pv + 56))) x21 x22 x23 x24 x25 x26 x27
                x28 x29 x30 x31)
           F (Z_to_bv 64 (A_DRK + 0xd8)) fc None m0 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DRK) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
    x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SZP SZS ZA ZF SOK K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RWIN).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DRK, drkA_frame in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SZP0 : shz0 psegs m pv 112) by exact SZP. assert (SZS0 : shz0 psegs m S 5968) by exact SZS.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; lia).
  pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-48 ; the 6 saves ; mv a1,a0 ; li a0,-2 ; beqz a1 *)
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. (* was do 6 zstep (3.5 s u,     ) *)
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s2 = SHB ; add a2,a1,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add a2,a1,72 ; srl ; add ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add s0,a1,56 ; srl s4 ; add s4 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* srl a3,a2,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a3,a1 *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  (* add a2,a2,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
  (* the legal statuses: each path reaches + 0xd8 with only a2 .. a4 changed *)
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a4' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                 (Z_to_bv 64 st) a3' a4' x15 x16 x17 (Z_to_bv 64 2147450880) x19 (Z_to_bv 64 (SVP + 7)) x21 x22 x23 x24
                 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflateResetKeep + 0xd8)) fc None M0 (seg_rom psegs)))
  end.
  { intros a3' a4'.
    replace (SVP + 7) with (shadow_of (pv + 56))
      by (unfold shadow_of, SHB; unfold id in ESVP; apply (shb_off pv); [lia | lia | exact ESVP | lia | lia]).
    replace (sp - 48) with (sp + -48) by lia.
    eapply K; try eassumption.
    - unfold shz0. rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia). change (Z.to_nat (112 / 8)) with 14%nat.
      unfold shadow_of, SHB. unfold id in ESVP. rewrite <- ESVP. exact SZP.
    - unfold shz0. rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia). change (Z.to_nat (5968 / 8)) with 746%nat.
      unfold shadow_of, SHB. unfold id in ESVS. rewrite <- ESVS. exact SZS. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42: bltu taken ; li 666 ; beq not taken ; li 42 ; beq taken *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_t K7. clear K7.
    apply TAIL.
  - (* 57 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 69 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 73 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 91 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 103 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 113 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 666: bltu taken ; li 666 ; beq taken *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
Qed.

(** the form of a 32-bit unsigned field read back by `lwu` *)
Lemma zx32_fit : forall w, 0 <= w < 2 ^ 32 -> zx32 (Z_to_bv 64 w) = Z_to_bv 64 w.
Proof. intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia. reflexivity. Qed.

(** zlib 1.4 (                 ; ASan image, deflateResetKeep + 0x2a0 .. + 0x374, read in s3/dis/a14.dis) *)
Lemma adrkA_ret_ok : adrkA_ret.
Proof.
  unfold adrkA_ret.
  intros RNG F fc sp lo pv S Q m k ss mt0 bs pl ma la ml x1 x8 x9 x18 x19 x20
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR C5928 MATCH SZS KR SSR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RWIN).
  destruct MATCH as (C152 & C160 & C168 & C172 & C180 & C184).
  unfold A_DRK_RA, drkA_frame in *. unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS |- *.
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN746 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 48, sp); (S + 152, S + 164); (S + 168, S + 172); (S + 180, S + 188);
                          (S + 5928, S + 5932)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* lui a0,1 ; addw a0,a0,1832 ; add a0,s0,a0 ; srl ; add ; lb shadow(S + 5928) ; bnez ; sw s1 -> matches *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 5928) 741. sh_rd SZS 741. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  (* add a0,s0,172 ; srl ; add ; lb shadow(S + 172) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a0,s0,152 ; srl ; add ; lbu shadow(S + 152) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS 19. zstep. zstep. if_false.
  (* lwu a1 = strstart ; add a0,s0,180 ; sd a1 -> block_start *)
  zstep. rewrite (zx32_fit ss) by lia. zstep. zstep.
  (* srl a1,a0,3 ; add ; lb shadow(S + 180) ; bnez ; sw zero -> lookahead *)
  zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  (* add a0,s0,184 ; srl ; add ; lb shadow(S + 184) ; bnez ; li a1,2 ; add a0,s0,160 ; sw a1 -> match_length *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 184) 23. sh_rd SZS 23. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. zstep. zstep.
  (* srl a2,a0,3 ; add ; lb shadow(S + 160) ; bnez ; sw a1 -> prev_length *)
  zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  (* add a1,s0,168 ; srl a0 ; add ; lb shadow(S + 168) ; bnez ; li a0,0 ; sw zero -> match_available *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 168) 21. sh_rd SZS 21. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. zstep.
  (* the 6 restores ; add sp,48 *)
  do 7 zstep. release_frame FR ST sp.
  (* ret *)
  zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 48)] => replace (a + 48) with sp by lia end.
  eapply K; try eassumption.
  - eapply A_dkitF.rt_cellsA_hiW; [exact RT | exact MU | exact WM |].
    repeat (apply Forall_cons; [cbn [fst]; lia|]). apply Forall_nil.
  - unfold drk_match.
    split; [exact C152| split; [exact C160| split; [exact C168| split; [exact C172| split; [exact C180| exact C184]]]]].
  - unfold shz0. rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia).
    change (Z.to_nat (5968 / 8)) with 746%nat. unfold shadow_of, SHB. unfold id in ESVS. rewrite <- ESVS. exact SZS.
Qed.

End Walk.

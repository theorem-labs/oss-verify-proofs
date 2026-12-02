(*              (ASan deflate): the walks of DUA/Zd/A_sdStmt's accepted deflateSetDictionary entries, after A_sdF's
   asd_head: asdA_enter1 (wrap == 1: to adler32's entry) and asdA_enter0n (wrap not 1 or 2, no CLEAR_HASH: wrap := 0,
   the cut, to fill_window's entry).
   zlib 1.4 (                 ;                  holds the code read): the registers moved, the frame gets the slot 80,
   a wrap == 0 stream runs the block at + 0x6bc (asdA_enter0n's second branch), and that block's refusal is
   [asdA_bad0_ok]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_dikitF A_sdStmt A_sdF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3, text-local (    ): lia := lia_fast below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_new E X B k := match goal with |- context [Z.shiftr ?a 3 + 2147450880] => sh_atx E X B a k end.
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.   (*           speed edit *)
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
(* the refusal epilogue at + 0xb8: mv a0,a3 (= -2) ; the 13 restores ; add sp,304 ; ret (A_sdF's bad_tail) *)
Local Ltac bad_tail FR ST K MU WM RT sp :=
  zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  try (match goal with |- context [Z_to_bv 64 (?a + 304)] => replace (a + 304) with sp by lia end);
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mm _) =>
    let RT1 := fresh "RT1" in
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia);
    eapply K; [exact MU | exact WM | assumption | exact RT1 | exact ST]
  end.

(** the form of a 32-bit unsigned field read back by `lwu` (A_drkF.zx32_fit) *)
Lemma zx32_fitS : forall w, 0 <= w < 2 ^ 32 -> zx32 (Z_to_bv 64 w) = Z_to_bv 64 w.
Proof. intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia. reflexivity. Qed.

Section Walk.
Context {rc : runConstT}.

Lemma asdA_enter1_ok : asdA_enter1.
Proof.
  unfold asdA_enter1.
  intros RNG F fc sp lo pv S Q m za zf dp dl adl
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS ZAD SC SW SL SZP SZS ZA ZF DPR DLR ADR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | left; reflexivity | ].
  intros m0 jA j40 j48 j56 j64 jB j176 t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (ZAD0 : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 adl)])
    by (eapply rw_cells_transport; [exact ZAD | exact MU | exact WM | disj]).
  assert (SW0 : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 1)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  clear ZAD SW SL ZS SC SZP SZS.
  unfold A_SD_RA_ADL, asd_strm, asdA_frame in *.
  unfold shz0 in SZP0, SZS0. rewrite (nshz_al pv 112) in SZP0 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP0. change (Z.to_nat (5968 / 8)) with 746%nat in SZS0.
  unfold shadow_of in SZP0, SZS0, RPVS, RSS, K |- *. unfold SHB in SZP0, SZS0, RPVS, RSS, K |- *.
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
  sh_atx ESVP SVP pv (pv + 56) 7.
  (* beqz a1 (dictionary <> NULL) *)
  zstep. brF_f K5. clear K5.
  (* lbu a5,0(a6) ; bnez ; ld s1 = S ; add s9,s1,48 ; srl ; add s11 ; lb shadow(S + 48) ; bnez ; lw s10 = wrap ;
     li a4,2 ; beq s10,a4 *)
  sh_rd SZP0 7. zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 1) by lia. zstep. zstep. if_false.
  (* lui a4,1 ; addw a4,a4,1836 ; li a5,1 ; add s7,s1,a4 ; sd a0,192(sp) ; bne s10,a5 *)
  zstep. zstep. zstep. zstep. zstep. zstep. if_false.
  (* add a4,s1,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw a4 = status ; li a5,42 ; bne *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS0 1. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 42) by lia. zstep. zstep. if_false.
  (* add a6,s1,180 ; srl ; add ; lb shadow(S + 180) ; bnez ; lw a4 = lookahead ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
  (* add s4,a0,96 ; srl s3 ; add s3 ; lbu shadow(pv + 96) ; bnez ; mv s6,a6 ; ld a0 = adler ; mv s2,a1 ; mv s5,a2 ;
     jal adler32 *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 96) 12. sh_rd SZP0 12. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  sh_back ESVP SVP pv (pv + 96) 12. sh_back ESVS SVS S (S + 48) 6.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP0);
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS0);
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI0 | exact RT1 | exact ST0 | exact FR | exact ZS0 | exact ZAD0 | exact SC0
            | exact SW0 | exact SL0 | exact SZP1 | exact SZS1].
Qed.

Lemma asdA_enter0n_ok : asdA_enter0n.
Proof.
  unfold asdA_enter0n.
  intros RNG F fc sp lo pv S Q m za zf st dp dl wr wsz nxt avl bs ss
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS ZPV SC SW SWZ SBS SSS SL SZP SZS ZA ZF SOK DPR DLR WRR W1 W2 WSR NXR AVR DPDL NCL BSR SSR BSE K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | exact SOK | ].
  intros m0 jA j40 j48 j56 j64 jB j176 t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (ZPV0 : rw_cells psegs m0 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)])
    by (eapply rw_cells_transport; [exact ZPV | exact MU | exact WM | disj]).
  assert (SW0 : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 wr)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SWZ0 : rw_cells psegs m0 (S + 80) [C4 (Z_to_bv 64 wsz)])
    by (eapply rw_cells_transport; [exact SWZ | exact MU | exact WM | disj]).
  assert (SBS0 : rw_cells psegs m0 (S + 152) [C8 (Z_to_bv 64 bs)])
    by (eapply rw_cells_transport; [exact SBS | exact MU | exact WM | disj]).
  assert (SSS0 : rw_cells psegs m0 (S + 172) [C4 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SSS | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  clear ZPV SW SWZ SBS SSS SL ZS SC SZP SZS.
  assert (MU' : munch [(sp - 304, sp); (pv, pv + 12); (S + 48, S + 52)] m m0)
    by (eapply munch_weaken; [| exact MU]; unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
  clear MU. rename MU' into MU.
  unfold A_SD_RA_FW, asd_strm, asdA_frame, asdA_fwframe in *.
  (* the frame's 112 bytes at 80 .. 191: the slot 80 apart *)
  apply (rw_cells_split_CB psegs m0 (sp - 304) [CB 48 jA; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64] 112 jB _
           [8%nat; 104%nat]) in FR; [| reflexivity].
  cbn [app mk_CB_cells] in FR.
  unfold shz0 in SZP0, SZS0. rewrite (nshz_al pv 112) in SZP0 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP0. change (Z.to_nat (5968 / 8)) with 746%nat in SZS0.
  unfold shadow_of in SZP0, SZS0, RPVS, RSS, K |- *. unfold SHB in SZP0, SZS0, RPVS, RSS, K |- *.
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
  sh_atx ESVP SVP pv (pv + 56) 7.
  (* beqz a1 (dictionary <> NULL) *)
  zstep. brF_f K5. clear K5.
  (* lbu a5,0(a6) ; bnez ; ld s1 = S ; add s9,s1,48 ; srl ; add s11 ; lb shadow(S + 48) ; bnez ; lw s10 = wrap ;
     li a4,2 ; beq s10,a4 (not taken) *)
  sh_rd SZP0 7. zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small wr) by lia. zstep. zstep. brF_f K6. clear K6.
  (*           speed edit: wr <> 2 served the beq above only; NCL / BSE are used by name in the wrap = 0 branch only
     (unhidden there): out of every lia's case splits from here *)
  clear W2. hide NCL. hide BSE.
  (* lui a4,1 ; addw a4,a4,1836 ; li a5,1 ; add s7,s1,a4 ; sd a0,192(sp) ; bne s10,a5 (taken -> + 0x210) *)
  zstep. zstep. zstep. zstep. zstep. zstep. brF_t K7. clear K7.
  (*           speed edit: wr <> 1 served the bne above only; every later lia split on it *)
  clear W1.
  (* add s2,s1,180 ; srl ; add ; lb shadow(S + 180) ; bnez ; lw a4 = lookahead ; bnez (not taken) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
  (* beqz s10,+0x6bc *)
  zstep.
  destruct (Z.eq_dec wr 0) as [W0|W0].
  - (* wrap == 0: the block at + 0x6bc; here the dictionary is shorter than the window and block_start = strstart *)
    subst wr. if_true.
    assert (LT : dl < wsz) by (clear - NCL; unfold id in NCL; lia).
    assert (EB : bs = ss) by (unfold id in BSE; apply BSE; reflexivity). subst bs.
    assert (ED1 : asd_dp dp dl wsz = dp) by (unfold asd_dp; destruct (Z.leb_spec wsz dl); lia).
    assert (ED2 : asd_dl dl wsz = dl) by (unfold asd_dl; destruct (Z.leb_spec wsz dl); lia).
    rewrite ED1, ED2 in K.
    clear NCL BSE.   (*            both consumed above (LT, EB); a disjunction and an implication to every later lia *)
    (* mv s8,s2 ; add s5,s1,172 ; srl s2,s5,3 ; add s2,s2,s0 ; lb shadow(S + 172) ; bnez *)
    zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS0 21. zstep. sx0. zstep. if_false.
    (* add s6,s1,152 ; srl s3 ; add s3 ; lbu shadow(S + 152) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS0 19. zstep. zstep. if_false.
    (* lwu a4 = strstart ; ld a5 = block_start ; bne a5,a4 (equal) *)
    zstep. rewrite (zx32_fitS ss) by lia. zstep. zstep. brF_f K8. clear K8.
    (* lb a3,0(s11) ; bnez ; sw zero -> wrap *)
    sh_rd SZS0 6. zstep. sx0. zstep. if_false. zstep.
    (* add s4,s1,80 ; srl ; add ; lb shadow(S + 80) ; bnez ; lw a3 = w_size ; bgeu a2,a3 (not taken) *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS0 10. zstep. sx0. zstep. if_false.
    zstep. rewrite (sx32_small wsz) by lia. zstep. brF_f K9. clear K9.
    (* mv s2,s8 ; add a5,a0,8 ; srl a3,a5,3 ; add a3,a3,s0 ; sd a3,72(sp) ; lb shadow(pv + 8) ; beqz a3 (-> + 0x298) *)
    zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. zstep. sh_rd SZP0 1. zstep. sx0. zstep. if_true.
    (* + 0x298: sd a5,80(sp) ; srl a3,a0,3 ; add ; sd a3,56(sp) ; lbu shadow(pv) ; bnez *)
    zstep. zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
    zstep. sh_rd SZP0 0. zstep. zstep. if_false.
    (* ld a3 = next_in ; sd a3,48(sp) ; lw a3 = avail_in ; sd a3,64(sp) ; sd a1 -> next_in ; sw a2 -> avail_in ;
       mv a0,s1 ; jal fill_window *)
    zstep. zstep. zstep. rewrite (sx32_small avl) by lia. zstep. zstep. zstep. zstep. zstep.
    replace (SVP + 0) with (Z.shiftr pv 3 + 2147450880) in FR by (unfold id in ESVP; rewrite ESVP; lia).
    replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880) in FR
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    sh_back ESVS SVS S (S + 48) 6.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP0);
      assert (SZS1 : shz0 psegs mm S 5968)
        by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS0);
      assert (RT1 : rt_cellsA mm)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
            intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
    end.
    eapply K; [exact MU | exact WM | exact MI0 | exact RT1 | exact ST0 | exact FR | exact ZS0 | exact ZPV0 | exact SC0
              | exact SW0 | exact SWZ0 | exact SBS0 | exact SSS0 | exact SL0 | exact SZP1 | exact SZS1].
  - (* wrap <> 0: the common path at + 0x230 *)
    brF_f K8. clear K8.
    (*           speed edit: `wr <> 0` is a disjunction to every later lia (stores 2.7 s); only the beqz above needs it *)
    clear W0 NCL BSE.
    (* lb a3,0(s11) ; bnez ; sw zero -> wrap *)
    sh_rd SZS0 6. zstep. sx0. zstep. if_false. zstep.
    (* add s4,s1,80 ; srl ; add ; lb shadow(S + 80) ; bnez ; lw a3 = w_size ; bltu a2,a3 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS0 10. zstep. sx0. zstep. if_false.
    zstep. rewrite (sx32_small wsz) by lia. zstep.
    (* TAILW: + 0x280, with the kept dictionary in a1 / a2 *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
      assert (TAILW : forall (d1 d2 : Z) (a3' a4' a5' : word), d1 = asd_dp dp dl wsz -> d2 = asd_dl dl wsz ->
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 2147450880) (Z_to_bv 64 S) (Z_to_bv 64 pv)
                   (Z_to_bv 64 d1) (Z_to_bv 64 d2) a3' a4' a5' (Z_to_bv 64 (SVP + 7)) a7
                   (Z_to_bv 64 (S + 180)) x19 (Z_to_bv 64 (S + 80)) x21 x22 (Z_to_bv 64 (S + 5932)) x24
                   (Z_to_bv 64 (S + 48)) (Z_to_bv 64 wr) (Z_to_bv 64 (SVS + 6)) x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrA.f_deflateSetDictionary + 0x280)) fc None M0 (seg_rom psegs)))
    end.
    { intros d1 d2 a3' a4' a5' E1 E2.
      assert (D1R : 0 < d1 < 2 ^ 64) by (subst d1; unfold asd_dp; destruct (Z.leb_spec wsz dl); lia).
      assert (D2R : 0 <= d2 < 2 ^ 31) by (subst d2; unfold asd_dl; destruct (Z.leb_spec wsz dl); lia).
      (* + 0x280: add a5,a0,8 ; srl a3,a5,3 ; add a3,a3,s0 ; sd a3,72(sp) ; lb a3,0(a3) = shadow(pv + 8) ; bnez *)
      zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. zstep. sh_rd SZP0 1. zstep. sx0. zstep. if_false.
      (* + 0x298: sd a5,80(sp) ; srl a3,a0,3 ; add ; sd a3,56(sp) ; lbu shadow(pv) ; bnez *)
      zstep. zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
      zstep. sh_rd SZP0 0. zstep. zstep. if_false.
      (* ld a3 = next_in ; sd a3,48(sp) ; lw a3 = avail_in ; sd a3,64(sp) ; sd a1 -> next_in ; sw a2 -> avail_in ;
         mv a0,s1 ; jal fill_window *)
      zstep. zstep. zstep. rewrite (sx32_small avl) by lia. zstep. zstep. zstep. zstep. zstep.
      replace (SVP + 0) with (Z.shiftr pv 3 + 2147450880) in FR by (unfold id in ESVP; rewrite ESVP; lia).
      replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880) in FR
        by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
      sh_back ESVS SVS S (S + 48) 6.
      subst d1 d2.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (SZP1 : shz0 psegs mm pv 112)
          by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
              change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP0);
        assert (SZS1 : shz0 psegs mm S 5968)
          by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
              change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS0);
        assert (RT1 : rt_cellsA mm)
          by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
              intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
      end.
      eapply K; [exact MU | exact WM | exact MI0 | exact RT1 | exact ST0 | exact FR | exact ZS0 | exact ZPV0 | exact SC0
                | exact SW0 | exact SWZ0 | exact SBS0 | exact SSS0 | exact SL0 | exact SZP1 | exact SZS1]. }
    destruct (Z_lt_le_dec dl wsz) as [LT|GE].
    + (* bltu taken -> + 0x280, no cut *)
      brF_t K9. clear K9. eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
    + (* bltu not taken: the cut at + 0x258 *)
      brF_f K9. clear K9.
      (* the cut: srl a3,s4,3 ; add ; lb shadow(S + 80) ; bnez ; lw a3 = w_size ; subw ; slli 32 ; srli 32 ; add a1 ; mv a2,a3 *)
      zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS0 10. zstep. sx0. zstep. if_false.
      zstep. rewrite (sx32_small wsz) by lia. zstep. rewrite swrap_id32 by lia. zstep. zstep.
      rewrite (Z.mod_small (dl - wsz) 4294967296) by lia. zstep. zstep.
      eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
Qed.

(** zlib 1.4: the wrap == 0 block's refusal (block_start <> strstart) *)
Lemma asdA_bad0_ok : asdA_bad0.
Proof.
  unfold asdA_bad0.
  intros RNG F fc sp lo pv S Q m za zf st dp dl bs ss
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC SW SBS SSS SL SZP SZS ZA ZF SOK DPR DLR BSR SSR BNE K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | exact SOK | ].
  intros m0 jA j40 j48 j56 j64 jB j176 t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (SW0 : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SBS0 : rw_cells psegs m0 (S + 152) [C8 (Z_to_bv 64 bs)])
    by (eapply rw_cells_transport; [exact SBS | exact MU | exact WM | disj]).
  assert (SSS0 : rw_cells psegs m0 (S + 172) [C4 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SSS | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  clear SW SBS SSS SL ZS SC SZP SZS.
  unfold asd_strm, asdA_frame in *.
  unfold shz0 in SZP0, SZS0. rewrite (nshz_al pv 112) in SZP0 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP0. change (Z.to_nat (5968 / 8)) with 746%nat in SZS0.
  unfold shadow_of in SZP0, SZS0, RPVS, RSS |- *. unfold SHB in SZP0, SZS0, RPVS, RSS |- *.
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
  sh_atx ESVP SVP pv (pv + 56) 7.
  (* beqz a1 (dictionary <> NULL) *)
  zstep. brF_f K5. clear K5.
  (* lbu ; bnez ; ld s1 = S ; add s9,s1,48 ; srl ; add s11 ; lb shadow(S + 48) ; bnez ; lw s10 = wrap = 0 ; li a4,2 ;
     beq (no) *)
  sh_rd SZP0 7. zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. zstep. if_false.
  (* lui a4,1 ; addw a4,a4,1836 ; li a5,1 ; add s7,s1,a4 ; sd a0,192(sp) ; bne s10,a5 (taken) *)
  zstep. zstep. zstep. zstep. zstep. zstep. if_true.
  (* add s2,s1,180 ; srl ; add ; lb shadow(S + 180) ; bnez ; lw a4 = lookahead ; bnez (no) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
  (* beqz s10 (taken -> + 0x6bc) *)
  zstep. if_true.
  (* mv s8,s2 ; add s5,s1,172 ; srl s2,s5,3 ; add s2,s2,s0 ; lb shadow(S + 172) ; bnez *)
  zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS0 21. zstep. sx0. zstep. if_false.
  (* add s6,s1,152 ; srl s3 ; add s3 ; lbu shadow(S + 152) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS0 19. zstep. zstep. if_false.
  (* lwu a4 = strstart ; ld a5 = block_start ; bne a5,a4 (taken -> + 0xb8) *)
  zstep. rewrite (zx32_fitS ss) by lia. zstep. zstep. brF_t K8. clear K8.
  bad_tail FR ST0 K MU WM RT sp.
Qed.

End Walk.

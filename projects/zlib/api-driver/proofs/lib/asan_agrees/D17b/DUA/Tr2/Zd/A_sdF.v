(*              (ASan deflate): the walks of DUA/Zd/A_sdStmt's deflateSetDictionary pieces from the entry: [asd_head]
   (the prologue and deflateStateCheck on a legal stream, up to the dictionary check at + 0x130), asdA_bad, asdA_enter1
   and asdA_enter0n. The frame is split at once into the slots the pieces write (A_sdkit's asd_frame_split). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_diStmt A_dikitF A_sdStmt.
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
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.   (*           speed edit: facts lia need not split on *)
(* the refusal epilogue at + 0xb8: mv a0,a3 (= -2) ; the 13 restores ; add sp,288 ; ret *)
Local Ltac bad_tail FR ST K MU WM RT sp PVA SA :=
  (*           speed edit: the epilogue only loads from the frame, releases it and closes with MU / WM / mem_inv / RT1 /
     ST; no disjunction in the context (PVA, SA, ...) is needed there, and every lia (and the Qed's terms, five copies)
     split on them: cleared for this goal (PVA / SA stay as parameters, unused) *)
  repeat match goal with H : _ \/ _ |- _ => clear H end;
  zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  try (match goal with |- context [Z_to_bv 64 (?a + 304)] => replace (a + 304) with sp by lia end);
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mm _) =>
    let RT1 := fresh "RT1" in
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia);
    eapply K; [exact MU | exact WM | assumption | exact RT1 | exact ST]
  end.

(** deflateSetDictionary's carved frame as the slots its pieces write. zlib 1.4 (                 ): 304 bytes: 48
    bytes, four 8-byte slots (48 .. 72), 112 bytes, the slot 192, and the 13 save slots (200 .. 296); 1.3.1: 288
    bytes: 40 bytes, four slots (40 .. 64), 104 bytes, the slot 176, the saves *)
Definition asd_slots (j : list byte) : list cell :=
  [CB 48 (sl j 0 48); CB 8 (sl j 48 8); CB 8 (sl j 56 8); CB 8 (sl j 64 8); CB 8 (sl j 72 8); CB 112 (sl j 80 112);
   CB 8 (sl j 192 8); CB 8 (sl j 200 8); CB 8 (sl j 208 8); CB 8 (sl j 216 8); CB 8 (sl j 224 8); CB 8 (sl j 232 8);
   CB 8 (sl j 240 8); CB 8 (sl j 248 8); CB 8 (sl j 256 8); CB 8 (sl j 264 8); CB 8 (sl j 272 8); CB 8 (sl j 280 8);
   CB 8 (sl j 288 8); CB 8 (sl j 296 8)].

Lemma asd_frame_split : forall (m : mem) A j,
  rw_cells psegs m A [CB 304 j] -> rw_cells psegs m A (asd_slots j).
Proof.
  intros m A j H.
  assert (L : length j = 304%nat) by (destruct H as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto).
  eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold asd_slots. cbn [cells_wf cell_wf].
    repeat (split; [apply sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold asd_slots. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.

Section Walk.
Context {rc : runConstT}.

(*           Qed cut (memory qed-cut-section-lemma-recipe;           tools mk_ctxprobe / cut_gen, copied): the TAIL
   assertion of asdA_bad_ok (+ 0x130 on, with the five refusal epilogues) as its own Section lemma; asdA_bad_ok's
   Qed was 2.15 - 2.47 s. Statement = the proof context at that point (      p1), verbatim. *)
  Lemma asdA_bad_tailS : forall (RNG : footprint)
      (F : bvmap 5 word)
      (fc : bv 32)
      (sp lo pv S : Z)
      (Q : machine_state -> Prop)
      (m : mem)
      (za zf st dp dl wr la : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (LO : lo + 304 <= sp)
      (SP16 : sp mod 16 = 0)
      (SPH : sp <= 2 ^ 47)
      (SPL : 17594333495296 <= sp + -304)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47)
      (PVA : pv + 112 <= lo \/ sp <= pv)
      (S0 : 0 < S)
      (S8 : S mod 8 = 0)
      (SM : 0 <= S /\ S + 5968 <= 2147450880 \/ 17594333495296 <= S /\ S + 5968 <= 2 ^ 47)
      (SA : S + 5968 <= lo \/ sp <= S)
      (PS : id (pv + 112 <= S \/ S + 5968 <= pv))
      (SI : AddrA.img_hi <= S)
      (PI : AddrA.img_hi <= pv)
      (LI : AddrA.img_hi <= lo)
      (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (RSTK : rng RNG (sp + -304) 304)
      (RPV : rng RNG pv 112)
      (SVP : Z)
      (RPVS : rng RNG SVP 14)
      (RS : rng RNG S 5968)
      (SVS : Z)
      (RSS : rng RNG SVS 746)
      (m0 : mem)
      (MI : mem_inv psegs m0)
      (RT : rt_cellsA m)
      (ZS : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)])
      (SC : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)])
      (SW : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 wr)])
      (SL : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 la)])
      (SZP : u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14))
      (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 746))
      (ZA : 0 < za < 2 ^ 64)
      (ZF : 0 < zf < 2 ^ 64)
      (SOK : drk_status_ok st)
      (DPR : 0 <= dp < 2 ^ 64)
      (DLR : 0 <= dl < 2 ^ 31)
      (WRR : - 2 ^ 31 <= wr < 2 ^ 31)
      (LAR : - 2 ^ 31 <= la < 2 ^ 31)
      (BAD : id (dp = 0 \/ wr = 2 \/ wr = 1 /\ st <> 42 \/ la <> 0))
      (K : forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word), munch [(sp + -304, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs)))
      (GOT : rw_cells psegs m0 AddrA.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address)])
      (SHV : rw_cells psegs m0 AddrA.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)])
      (LO0 : 0 <= lo)
      (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
      (SR : 0 < S /\ S + 5968 <= 2 ^ 47)
      (STR : - 2 ^ 31 <= st < 2 ^ 31)
      (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
      (SSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
      (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
      (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746)
      (ESVP : id (SVP = (Z.shiftr pv 3) + 2147450880))
      (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880))
      (MU : munch [(sp + -304, sp)] m m0)
      (WM : wmono psegs m m0)
      (ST : stk psegs m0 lo (sp + -304))
      (junk : list byte)
      (FR : rw_cells psegs m0 (sp + -304) [CB 48 (sl junk 0 48); CB 8 (sl junk 48 8); CB 8 (sl junk 56 8); CB 8 (sl junk 64 8); CB 8 (sl junk 72 8); CB 112 (sl junk 80 112); CB 8 (sl junk 192 8); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      (RD : ov_read_bytes psegs m0 (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0])
      (RD0 : ov_read_bytes psegs m0 (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0])
      (RD1 : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0])
      (RD2 : ov_read_bytes psegs m0 (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0])
      (RD3 : ov_read_bytes psegs m0 (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall a7' t0' : word, evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 (sp + -304)) x3 x4 t0' x6 x7 (Z_to_bv 64 2147450880) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (AddrA.f_deflateSetDictionary + 304)) fc None m0 (seg_rom psegs)).
Proof.
intros RNG F fc sp lo pv S Q m za zf st dp dl wr la x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT ZS SC SW SL SZP SZS ZA ZF SOK DPR DLR WRR LAR BAD K GOT SHV LO0 PVR SR STR SPB SSB HN14 HN744 ESVP ESVS MU WM ST junk FR RD RD0 RD1 RD2 RD3.
  intros a7' t0'.
    destruct (Z.eq_dec dp 0) as [D0|D0].
    - (* beqz a1 taken -> + 0xb8 *)
      subst dp. zstep. if_true. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
    - zstep. brF_f K5. clear K5. hide D0.
      (* lbu a5,0(a6) ; bnez ; ld s1 = S ; add s6,s1,48 ; srl ; add s8 ; lb shadow(S + 48) ; bnez ; lw s7 = wrap ;
         li a4,2 ; beq s7,a4 *)
      sh_rd SZP 7. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep. sx0. zstep. if_false.
      zstep. rewrite (sx32_small wr) by lia. zstep.
      destruct (Z.eq_dec wr 2) as [W2|W2].
      + subst wr. zstep. if_true. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
      + zstep. brF_f K6. clear K6. hide W2.
        (* zlib 1.4: lui a4,1 ; addw a4,a4,1836 ; li a5,1 ; add s7,s1,a4 ; sd a0,192(sp) ; bne s10,a5 *)
        zstep. zstep. zstep. zstep. zstep. zstep.
        destruct (Z.eq_dec wr 1) as [W1|W1].
        * subst wr. if_false.
          (* add a4,s1,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw a4 = status ; li a5,42 ; bne *)
          zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false.
          zstep. rewrite (sx32_small st) by lia. zstep. zstep.
          destruct (Z.eq_dec st 42) as [S42|S42].
          -- brF_f K7. clear K7.
             (* add s9,s1,180 ; srl ; add ; lb shadow(S + 180) ; bnez ; lw a4 = lookahead ; bnez (taken) *)
             zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep. sx0. zstep. if_false.
             zstep. rewrite (sx32_small la) by lia. zstep.
             assert (LA0 : la <> 0) by (clear - BAD D0 S42; unfold id in BAD, D0; lia).
             brF_t K8. clear K8. hide LA0. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
          -- brF_t K7. clear K7. hide S42. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
        * brF_t K7. clear K7. hide W1.
          (* add s9,s1,180 ; srl ; add ; lb shadow(S + 180) ; bnez ; lw a4 = lookahead ; bnez (taken) *)
          zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep. sx0. zstep. if_false.
          zstep. rewrite (sx32_small la) by lia. zstep.
          assert (LA0 : la <> 0) by (clear - BAD D0 W1 W2; unfold id in BAD, D0, W1, W2; lia).
          brF_t K8. clear K8. hide LA0. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
Qed.

Lemma asdA_bad_ok : asdA_bad.
Proof.
  unfold asdA_bad.
  intros RNG F fc sp lo pv S Q m za zf st dp dl wr la
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC SW SL SZP SZS ZA ZF SOK DPR DLR WRR LAR BAD K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_SD, asd_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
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
  pose proof (munch_refl [(sp - 304, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (*           speed edit: the refusal path stores into no pv / S cell, so PS (pv apart from S) is never needed; BAD is
     needed only by the two clear-list lias below (unhidden there). Every other lia (and the Qed's lia terms) split on both. *)
  hide PS. hide BAD.
  (* addi sp,-288 ; the frame's slots ; the 13 saves ; li a3,-2 ; beqz a0 *)
  zstep. carve_frame 304%nat ST. apply asd_frame_split in FR. unfold asd_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.   (* the 13 saves, one sentence each (    ) *)
  zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s0 = SHB ; add a4,a0,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add a4,a0,72 ; srl ; add ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add a4,a0,56 ; srl a6 ; add a6 ; lbu shadow(pv + 56) ; bnez ; ld a5 = S ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* srl a7,a5,3 ; add ; lbu shadow(S) ; bnez ; ld a7 = s->strm ; beq a7,a0 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  (* add a5,a5,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw a5 = status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false. zstep.
  rewrite (sx32_small st) by lia.
  (* TAIL: + 0x130, after the legal-status check *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a7' t0' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -304)) x3 x4 t0' x6 x7 (Z_to_bv 64 2147450880) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                 (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflateSetDictionary + 0x130)) fc None M0 (seg_rom psegs)))
  end.
  { exact (asdA_bad_tailS RNG F fc sp lo pv S Q m za zf st dp dl wr la x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT ZS SC SW SL SZP SZS ZA ZF SOK DPR DLR WRR LAR BAD K GOT SHV LO0 PVR SR STR SPB SSB HN14 HN744 ESVP ESVS MU WM ST junk FR RD RD0 RD1 RD2 RD3). }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42: bltu taken ; li a7,666 ; beq (no) ; li a7,42 ; bne (no) ; j *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_false. zstep. zstep. if_false. zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 666: bltu taken ; li a7,666 ; beq taken *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_true. apply TAIL.
Qed.

(** + 0x00 .. + 0x130: the prologue (the frame split into its slots) and deflateStateCheck on a legal stream; the
    accepted pieces continue from here (A_sd2F) *)
Lemma asd_head : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st dp dl : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  asdA_geo sp lo pv S -> asdA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) (asd_strm S za zf) -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st ->
  (forall (m0 : mem) (jA j40 j48 j56 j64 jB j176 : list byte) (t0 a7 : word),
     munch [(sp - 304, sp)] m m0 -> wmono psegs m m0 -> mem_inv psegs m0 -> rt_cellsA m0 -> stk psegs m0 lo (sp - 304) ->
     asdA_frame sp m0 jA (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) jB (CB 8 j176)
       x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
     rw_cells psegs m0 (pv + 56) (asd_strm S za zf) -> rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
     shz0 psegs m0 pv 112 -> shz0 psegs m0 S 5968 ->
     evtF psegs RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st)
                (Z_to_bv 64 (shadow_of (pv + 56))) a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateSetDictionary + 0x130)) fc None m0 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_SD) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st dp dl
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC SZP SZS ZA ZF SOK K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_SD, asd_strm, asdA_frame in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K. unfold SHB in SZP, SZS, RPVS, RSS, SHV, K.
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
  pose proof (munch_refl [(sp - 304, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 304%nat ST. apply asd_frame_split in FR. unfold asd_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.   (* the 13 saves, one sentence each (    ) *)
  zstep. zstep. brF_f K0. clear K0.
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false. zstep.
  rewrite (sx32_small st) by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a7' t0' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -304)) x3 x4 t0' x6 x7 (Z_to_bv 64 2147450880) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                 (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflateSetDictionary + 0x130)) fc None M0 (seg_rom psegs)))
  end.
  { intros a7' t0'.
    replace (SVP + 7) with (Z.shiftr (pv + 56) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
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
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SC | exact SZP1
              | exact SZS1]. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_false. zstep. zstep. if_false. zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_true. apply TAIL.
Qed.

End Walk.

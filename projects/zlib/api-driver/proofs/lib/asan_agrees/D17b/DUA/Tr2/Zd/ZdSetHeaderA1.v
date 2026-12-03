(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdSetHeaderA1.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:      speed: the wrap-2 munch_weaken side goal clears the walk context before tauto (clear - Hx; a63 3.5 s user); BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 c3342ccb1abdd6c07f1830054ade5129 *)
(*              (ASan deflate, deflateSetHeader's whole call, part 1): the walk of deflateSetHeader on the set-16 dsl ASan
   image ([a1115], partd/dis/a_deflateSetHeader.s) in the footprint form, on a legal stream (A_drkF.adrk_head's recipe:
   the shadow bytes at atom bases, sh_rd for each checked access): the 16-byte frame, deflateStateCheck inline, the
   wrapper test, and on wrap 2 the store state->gzhead := head; a0 = Z_STREAM_ERROR (-2) otherwise, Z_OK (the shadow
   byte just loaded) after the store. U: ZdRawU.deflateSetHeader_raw. *)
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

Definition A_DSH : Z := AddrA.f_deflateSetHeader.   (** [a1115] *)

(** where things lie: the 16-byte frame on the thread stack in HighMem; the z_stream pv and the state S apart from it
    and from each other *)
Definition ashA_geo (sp lo pv S : Z) : Prop :=
  lo + 16 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 16
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 80 /\ (S + 80 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 80 <= pv) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state's first 80 bytes with their shadow *)
Definition ashA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 16) 16 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 80 /\ rng RNG (shadow_of S) 10.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

Lemma ash_walkA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st wr hp : Z) (gh : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ashA_geo sp lo pv S -> ashA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m (S + 56) [C8 gh] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 80 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> -2 ^ 31 <= wr < 2 ^ 31 ->
  (forall (m' : mem) (y12 y13 y14 y15 y16 y17 : word),
     munch [(sp - 16, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
     wr <> 2 ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 hp) y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  (forall (m' : mem) (y12 y13 y14 y15 y16 y17 : word),
     munch [(sp - 16, sp); (S + 56, S + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
     stk psegs m' lo sp -> wr = 2 -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 hp)] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 hp) y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 hp) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DSH) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st wr hp gh x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
    x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC WRc GHc SZP SZS ZA ZF SOK WRR KB KG.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DSH in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 80) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (80 / 8)) with 10%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 16)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 10 <= sp - 16)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 80 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; lia).
  pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-16 ; sd ra ; mv a3,a0 ; li a0,-2 ; beqz a3 *)
  zstep. carve_frame 16%nat ST. zstep.
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld a5 = SHB ; add a2,a3,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add a2,a3,72 ; srl ; add ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add a2,a3,56 ; srl a6 ; add a6 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* srl a7,a4,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; beq a7,a3 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  (* add a4,a4,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
  (* + 0xd0, after the status test: the wrapper, then the store or the return *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a4' a7' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 hp)
                 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) a4' (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7)) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflateSetHeader + 0xd0)) fc None M0 (seg_rom psegs)))
  end.
  { intros a4' a7'.
    (* lbu shadow(pv + 56) ; bnez ; ld state ; add a2,a3,48 ; srl ; add ; lb shadow(S + 48) ; bnez ; lw wrap *)
    sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6.
    zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (sx32_small wr) by lia.
    (* li a4,2 ; bne a2,a4 *)
    zstep. zstep.
    destruct (Z.eq_dec wr 2) as [W2|W2].
    - (* wrap 2: add a2,a3,56 ; srl a0 ; add a0 ; lbu shadow(S + 56) ; bnez ; sd a1 = head ; ld ra ; add sp ; ret *)
      brF_f K5. clear K5. subst wr.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?Mc _) =>
        assert (MU' : munch [(sp - 16, sp); (S + 56, S + 64)] m Mc)
          by (eapply munch_weaken; [| eassumption]; intros x Hx; cbn [outside] in Hx |- *; clear - Hx; tauto)
      end.
      clear MU.
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 56) 7. sh_rd SZS 7. zstep. zstep. if_false.
      zstep. zstep. zstep. release_frame FR ST sp.
      zstep.
      apply evtF_done.
      try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
      eapply KG; try eassumption; [| reflexivity].
      eapply A_dkitF.rt_cellsA_hiW; [exact RT | eassumption | eassumption |].
      repeat (apply Forall_cons; [cbn [fst]; lia|]). apply Forall_nil.
    - (* not gzip: ld ra ; add sp ; ret, with a0 = -2 *)
      brF_t K5. clear K5.
      zstep. zstep. release_frame FR ST sp.
      zstep.
      apply evtF_done.
      try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
      eapply KB; try eassumption.
      eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia]. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42: bltu taken ; li 666 ; beq not taken ; li 42 ; bne not taken ; j *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_f K7. clear K7.
    zstep. apply TAIL.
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

End Walk.

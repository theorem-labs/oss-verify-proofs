(*            (shared C5               , rules               ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ;                 /       ): r2 ASan edition. retarget_r5 (         , ASan
   AddrA pair): no literal to relabel; namecheck / decscan clean. Nothing changed but the module paths. *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the found path of inflateSync on the dsl ASan image (got = 4).
   zlib 1.4 (mmap-port           , HAND-OFF DUA-isync       ; a14.dis        ): 1.4's found path CALLS inflateReset
   (`jal inflateReset` at + 0x4f4; the 1.3.1 text walked the reset inlined, + 0x4a8 .. + 0x878), so the walk is two
   pieces around the call, which A_isyncA composes with the reset's contract A_irwStmt.inflateReset_stmtA:
   - [isync_found_preA] + 0x49c .. inflateReset's entry: the eight spills at SB + 24 .. SB + 88, a0 = strm,
     ra = + 0x4f8;
   - [isync_found_tailA] + 0x4f8 .. + 0x61c: total_in and total_out put back, flags put back, wrap := 0 when
     flags = -1, else the reset's wrap & ~4; wbits 0 -> 15 (the window free under it, `jalr a2` at + 0x5d8, is dead:
     wbits = 0 has no window); mode TYPE; a1 = Z_OK, a0 = F. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irStmt.   (* A_IR, inflateReset's entry *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_rkKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.


(** the wrap the found path leaves (U's ZiSyncLemP.wr_sync on the two fields) *)
Definition wr_syncA (fl wrap : Z) : Z := if fl =? -1 then 0 else Z.land wrap (Z.lnot 4).

(** U's DU/Zi/ZiSyncU kit, here image-free *)
Lemma and5_bvI : forall w, Z_to_bv 64 (Z.land (Z.land w 18446744073709551615) 18446744073709551611) = Z_to_bv 64 (Z.land w (Z.lnot 4)).
Proof.
  intros w. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  replace 18446744073709551611 with (Z.lnot 4 mod 2^64) by reflexivity.
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones w 64) by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 64) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma land64_zeroI : forall w, -2^63 <= w < 2^63 -> (Z.land w 18446744073709551615 = 0 <-> w = 0).
Proof.
  intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  split; intros H; [Z.div_mod_to_equations; lia| subst w; reflexivity].
Qed.

Lemma land1_64I : forall w, Z.land (Z.land w 18446744073709551615) 1 = Z.land w 1.
Proof. intros w. rewrite <- Z.land_assoc. reflexivity. Qed.

Lemma zx32_modI : forall w, zx32 (Z_to_bv 64 w) = Z_to_bv 64 (w mod 2^32).
Proof.
  intros w. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma wr_syncA_range : forall fl wrap, -2^31 <= wrap < 2^31 -> -2^31 <= wr_syncA fl wrap < 2^31.
Proof.
  intros fl wrap Hw. unfold wr_syncA. destruct (fl =? -1); [lia|].
  assert (E : Z.land wrap (Z.lnot 4) / 2^31 = wrap / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_land. change (Z.shiftr (Z.lnot 4) 31) with (-1).
    rewrite Z.land_m1_r. reflexivity. }
  Z.div_mod_to_equations. lia.
Qed.

Section FoundA.
  Context {rc : runConstT}.

  (** the eight spill slots FoundPre writes at SB + 24 .. SB + 88, as the reset's return finds them *)
  Definition found_spillsA (S pv F fl tout : Z) : list cell :=
    [C8 (wz (S + 28)); C8 (wz tout); C8 (wz (pv + 40)); C8 (wz fl); C8 (wz (Z.shiftr (S + 28) 3 + 2147450880));
     C8 (wz (S + 8)); C8 (wz (Z.shiftr (S + 8) 3 + 2147450880)); C8 (wz F)].

  (** zlib 1.4 FoundPre (mmap-port           , a14.dis         + 0x49c .. + 0x4f4): from the search's found exit to
      inflateReset's entry. s7 = &mode, ra = its shadow address (the drain's), a0 = the fake frame F, s1 = SB (the spill
      base; the search spilled S at SB + 88), s2 = pv, s10 = the shadow base. Spills &flags, total_out, &total_out,
      flags, the shadow address of flags, &mode, its shadow address and F to SB + 24 .. SB + 88, then
      `jal inflateReset` with a0 = strm and ra = + 0x4f8; s7 = the shadow address of &total_out from here on *)
  Definition isync_found_preA : Prop :=
    forall (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (SB pv S F fl tout : Z) (j24 j32 j40 j48 j56 j64 j72 j80 : word)
           (x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
      mem_inv psegs m ->
      (* placement *)
      S mod 16 = 0 -> amem_rng S 7176 -> 0 < S -> amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 ->
      (pv + 112 <= S \/ S + 7176 <= pv) ->
      SB mod 32 = 0 -> amem_rng SB 120 -> 0 < SB -> (S + 7176 <= SB \/ SB + 120 <= S) ->
      (pv + 112 <= SB \/ SB + 120 <= pv) ->
      (* the cells *)
      rw_cells psegs m (SB + 24) [C8 j24; C8 j32; C8 j40; C8 j48; C8 j56; C8 j64; C8 j72; C8 j80] ->
      rw_cells psegs m (SB + 88) [C8 (wz S)] ->
      rw_cells psegs m (S + 28) [C4 (wz fl)] -> rw_cells psegs m (pv + 40) [C8 (wz tout)] ->
      -2 ^ 31 <= fl < 2 ^ 31 -> 0 <= tout < 2 ^ 64 ->
      (* the shadow *)
      shz0 psegs m S 7176 -> shz0 psegs m pv 112 ->
      (* the footprint *)
      rng RNG S 7176 -> rng RNG (shadow_of S) 897 -> rng RNG pv 112 -> rng RNG (shadow_of pv) 14 -> rng RNG SB 120 ->
      (* the continuation: inflateReset's entry *)
      (forall (mX : mem) (y11 y13 : word),
         munch [(SB + 24, SB + 88)] m mX -> wmono psegs m mX -> mem_inv psegs mX ->
         rw_cells psegs mX (SB + 24) (found_spillsA S pv F fl tout) -> rw_cells psegs mX (SB + 88) [C8 (wz S)] ->
         Q (MS (mkR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x4f8))) (wz SB) x3 x4 x5 x6 x7 x8 (wz SB) (wz pv) y11
                    x12 y13 x14 x15 x16 x17 (wz pv) x19 x20 x21 x22 (wz (Z.shiftr (pv + 40) 3 + 2147450880)) x24 x25
                    (wz 2147450880) x27 x28 x29 x30 x31)
               FR (wz A_irStmt.A_IR) fc None mX (seg_rom psegs))) ->
      evtF psegs RNG Q
        (MS (mkR (wz (Z.shiftr (S + 8) 3 + 2147450880)) (wz SB) x3 x4 x5 x6 x7 x8 (wz SB) (wz F) x11 x12 x13 x14 x15 x16
                 x17 (wz pv) x19 x20 x21 x22 (wz (S + 8)) x24 x25 (wz 2147450880) x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x49c))) fc None m (seg_rom psegs)).

  Lemma isync_found_preA_ok : isync_found_preA.
  Proof.
    unfold isync_found_preA.
    intros RNG FR fc Q m SB pv S F fl tout j24 j32 j40 j48 j56 j64 j72 j80
      x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31
      MI S16 SM S0 PM P0 P8 APS SB32 SBM SB0 ASB APB CSP CS88 CFL CTO RFL RTO SZS SZP RS RSS RP RPS RSB K.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, PM, SBM.
    unfold shz0 in SZS, SZP. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia). change (Z.to_nat (112 / 8)) with 14%nat in SZP.
    unfold shadow_of, SHB in SZS, SZP, RSS, RPS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    pose proof (munch_refl [(SB + 24, SB + 88)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the z_stream's shadow, out of the stepper's sight across the spills (carried by hand with MU) *)
    hide SZP.
    assert (E28 : SVS + 3 = Z.shiftr (S + 28) 3 + 2147450880)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E8 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E40 : SVP + 5 = Z.shiftr (pv + 40) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - P0; Z.div_mod_to_equations; lia).
    (* sd s7,64(s1) ; ld a1,88(s1) (S) ; add a3,a1,28 ; srl a1,a3,3 ; add a1,a1,s10 ; sd a1,56(s1) *)
    zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 28) 3. zstep.
    (* lb a1,0(a1) (flags' shadow) ; bnez *)
    sh_rd SZS 3. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* sd ra,72(s1) ; sd a0,80(s1) ; add a0,s2,40 ; sd a0,40(s1) ; srl s7,a0,3 ; add s7,s7,s10 *)
    zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 40) 5.
    (* lbu a0,0(s7) (total_out's shadow) ; bnez *)
    unhide SZP. unfold u8ro in SZP.
    eapply ShadowKitA.bytes_at_munch in SZP;
      [| exact MU | intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
                    clear - Hi SVPB SBM; lia].
    lazymatch type of SZP with bytes_at ?sg ?mm ?B ?l => change (u8ro sg mm B l) in SZP end.
    sh_rd SZP 5. zstep. zstep. if_false.
    (* sd a3,24(s1) ; lw a0,0(a3) flags ; sd a0,48(s1) ; ld a0,40(s2) total_out ; sd a0,32(s1) ; mv a0,s2 ;
       jal inflateReset *)
    zstep. zstep. rewrite (Stdio_pure.sx32_small fl) by lia. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    rewrite E40.
    eapply K; [exact MU| exact WM| exact MI| | exact CS88].
    unfold found_spillsA. rewrite <- E28. exact CSP.
  Qed.

  (** zlib 1.4 FoundTail (a14.dis + 0x4f8 .. + 0x61c): back from inflateReset with the callee-saved registers
      FoundPre left (s4 / s5 / s6 = the shadow address of &total_in, &total_in and the searched total_in; s7 = the
      shadow address of &total_out) and the spills at SB + 24 .. SB + 96: total_in and total_out put back, flags put
      back, wrap := 0 when flags = -1, else wrap & ~4 (from the reset's wrap), wbits 0 -> 15 (the window free under it
      is dead: wbits = 0 has no window), mode TYPE, a1 = Z_OK, a0 = F, on to the epilogue at + 0x61c *)
  Definition isync_found_tailA : Prop :=
    forall (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (SB pv S F fl tout tinN : Z) (ti3 to3 md3 wr3 fl3 wb3 win3 : Z)
           (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x27 x28 x29 x30 x31 : word),
      mem_inv psegs m ->
      (* placement *)
      S mod 16 = 0 -> amem_rng S 7176 -> 0 < S -> amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 ->
      (pv + 112 <= S \/ S + 7176 <= pv) ->
      SB mod 32 = 0 -> amem_rng SB 120 -> 0 < SB -> (S + 7176 <= SB \/ SB + 120 <= S) ->
      (pv + 112 <= SB \/ SB + 120 <= pv) ->
      (* the spills *)
      rw_cells psegs m (SB + 24) (found_spillsA S pv F fl tout) -> rw_cells psegs m (SB + 88) [C8 (wz S)] ->
      (* the cells as the reset left them *)
      rw_cells psegs m (pv + 16) [C8 (wz ti3)] -> rw_cells psegs m (pv + 40) [C8 (wz to3)] ->
      rw_cells psegs m (S + 8) [C4 (wz md3)] -> rw_cells psegs m (S + 16) [C4 (wz wr3)] ->
      rw_cells psegs m (S + 28) [C4 (wz fl3)] -> rw_cells psegs m (S + 68) [C4 (wz wb3)] ->
      rw_cells psegs m (S + 88) [C8 (wz win3)] ->
      -2 ^ 31 <= fl < 2 ^ 31 -> 0 <= tout < 2 ^ 64 -> 0 <= tinN < 2 ^ 64 ->
      -2 ^ 31 <= wr3 < 2 ^ 31 -> 0 <= wb3 < 2 ^ 32 -> 0 <= win3 < 2 ^ 64 -> (wb3 = 0 -> win3 = 0) ->
      (* the shadow *)
      shz0 psegs m S 7176 -> shz0 psegs m pv 112 ->
      (* the footprint *)
      rng RNG S 7176 -> rng RNG (shadow_of S) 897 -> rng RNG pv 112 -> rng RNG (shadow_of pv) 14 -> rng RNG SB 120 ->
      (* the continuation, at + 0x61c *)
      (forall (mX : mem) (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 : word),
         munch [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32);
                (S + 68, S + 72)] m mX ->
         wmono psegs m mX -> mem_inv psegs mX ->
         rw_cells psegs mX (pv + 16) [C8 (wz tinN)] -> rw_cells psegs mX (pv + 40) [C8 (wz tout)] ->
         rw_cells psegs mX (S + 8) [C4 (wz 16191)] -> rw_cells psegs mX (S + 16) [C4 (wz (wr_syncA fl wr3))] ->
         rw_cells psegs mX (S + 28) [C4 (wz fl)] -> rw_cells psegs mX (S + 68) [C4 (wz (if wb3 =? 0 then 15 else wb3))] ->
         Q (MS (mkR y1 (wz SB) x3 x4 y5 y6 y7 x8 (wz SB) (wz F) (wz 0) y12 y13 y14 y15 y16 y17 (wz pv) x19 y20 y21 y22
                    y23 x24 x25 (wz 2147450880) x27 y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x61c))) fc None mX (seg_rom psegs))) ->
      evtF psegs RNG Q
        (MS (mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17 (wz pv) x19
                 (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz (pv + 16)) (wz tinN)
                 (wz (Z.shiftr (pv + 40) 3 + 2147450880)) x24 x25 (wz 2147450880) x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x4f8))) fc None m (seg_rom psegs)).

  Lemma isync_found_tailA_ok : isync_found_tailA.
  Proof.
    unfold isync_found_tailA.
    intros RNG FR fc Q m SB pv S F fl tout tinN ti3 to3 md3 wr3 fl3 wb3 win3
      x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x27 x28 x29 x30 x31
      MI S16 SM S0 PM P0 P8 APS SB32 SBM SB0 ASB APB CSP CS88 CTI CTO CMD CWR CFL CWB CWN
      RFL RTO RTI RWR RWB RWN WZ SZS SZP RS RSS RP RPS RSB K.
    unfold found_spillsA in CSP.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, PM, SBM.
    unfold shz0 in SZS, SZP. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia). change (Z.to_nat (112 / 8)) with 14%nat in SZP.
    unfold shadow_of, SHB in SZS, SZP, RSS, RPS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    assert (E28 : Z.shiftr (S + 28) 3 + 2147450880 = SVS + 3)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E8 : Z.shiftr (S + 8) 3 + 2147450880 = SVS + 1)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E16 : Z.shiftr (pv + 16) 3 + 2147450880 = SVP + 2)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - P0; Z.div_mod_to_equations; lia).
    assert (E40 : Z.shiftr (pv + 40) 3 + 2147450880 = SVP + 5)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - P0; Z.div_mod_to_equations; lia).
    rewrite E28, E8 in CSP. rewrite E16, E40.
    pose proof (munch_refl [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20);
                            (S + 28, S + 32); (S + 68, S + 72)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* lbu a0,0(s4) (total_in's shadow) ; bnez ; sd s6,0(s5) (total_in := the searched total_in) *)
    sh_rd SZP 2. zstep. zstep. if_false. hide SZP. zstep.
    (* lbu a0,0(s7) (total_out's shadow) ; ld a5,72(s1) ; bnez ; ld a0,40(s1) ; ld a1,32(s1) ; sd a1,0(a0)
       (total_out := the saved one) *)
    unhide SZP. unfold u8ro in SZP.
    eapply ShadowKitA.bytes_at_munch in SZP;
      [| exact MU | intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
                    clear - Hi SVPB PM SM; lia].
    lazymatch type of SZP with bytes_at ?sg ?mm ?B ?l => change (u8ro sg mm B l) in SZP end.
    sh_rd SZP 5. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
    (* ld a0,56(s1) ; lb a1,0(a0) (flags' shadow) ; ld a0,80(s1) (F) ; ld a6,88(s1) (S) ; bnez *)
    zstep. sh_rd SZS 3. zstep. rewrite ?(sxb_small 0) by lia. zstep. zstep. zstep. if_false.
    (* ld a4,48(s1) ; sw a4,28(a6) (flags := the saved one) ; add a1,a6,16 ; li a3,-1 ; srl a2,a1,3 ; beq a4,a3 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (wr_syncA_range fl wr3 RWR) as RWS.
    (* both arms meet at + 0x56c with the new wrap in a3 *)
    match goal with |- evtF ?sg ?RN ?QQ (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (MEET : forall a3v : word, a3v = wz (wr_syncA fl wr3) ->
                evtF sg RN QQ (MS (bvmap_set (13%bv : reg) a3v R) FF
                                  (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x56c))) fcc rv mm ro))
    end.
    { intros a3v EA3. subst a3v.
      (* add a2,a2,s10 ; lb a2,0(a2) (wrap's shadow) ; bnez ; sw a3,16(a6) (wrap) *)
      zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep.
      (* add s5,a6,68 ; srl s7,s5,3 ; add s7,s7,s10 ; lb a1,0(s7) (wbits' shadow) ; bnez ; lw a1,0(s5) wbits ;
         bnez a1 *)
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia. zstep.
      if_false. zstep. zstep.
      if_cases KB; zify_cond KB.
      all: lazymatch type of KB with
           | ~ _ =>
               (* wbits <> 0: straight to + 0x600 *)
               let KN := fresh "KN" in
               assert (KN : wb3 <> 0) by (intros E; apply KB; apply (proj2 (ZiSyncLemP.sx32_u0 _ RWB)); exact E);
               replace (if wb3 =? 0 then 15 else wb3) with wb3 in K
                 by (rewrite (proj2 (Z.eqb_neq _ _) KN); reflexivity)
           | _ = _ =>
               (* wbits = 0: no window; add s6,a6,88 ; srl s4,s6,3 ; add s4,s4,s10 ; lbu a1,0(s4) (window's shadow) ;
                  bnez ; ld a1,0(s6) window ; beqz a1 (taken: the zfree call under it is dead) ; lb a1,0(s7)
                  (wbits' shadow) ; bnez ; li a1,15 ; sw a1,0(s5) (wbits := 15) *)
               let KZ := fresh "KZ" in let W0 := fresh "W0" in
               assert (KZ : wb3 = 0) by exact (proj1 (ZiSyncLemP.sx32_u0 _ RWB) KB);
               pose proof (WZ KZ) as W0; subst wb3 win3;
               zstep; zstep; zstep; sh_atx ESVS SVS S (S + 88) 11; sh_rd SZS 11; zstep; zstep; if_false; zstep; zstep;
               if_true; sh_rd SZS 8; zstep; rewrite ?(sxb_small 0) by lia; zstep; if_false; zstep; zstep
           end.
      (* + 0x600: lb a1,0(a5) (mode's shadow) ; bnez ; li a1,0 ; lui a2,4 ; add a2,a2,-193 ; ld a3,64(s1) ;
         sw a2,0(a3) (mode TYPE) *)
      all: (sh_rd SZS 1; zstep; rewrite ?(sxb_small 0) by lia; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: apply evtF_done.
      all: eapply K; [exact MU| exact WM| exact MI| exact CTI| exact CTO| exact CMD| exact CWR| exact CFL| exact CWB]. }
    if_cases KF; zify_cond KF.
    - (* flags = -1: li a3,0 *)
      zstep. eapply MEET. unfold wr_syncA. rewrite (ZiSyncLemP.flags_m1 fl RFL KF). reflexivity.
    - (* add a3,a2,s10 ; lb a3,0(a3) (wrap's shadow) ; bnez ; lw a3,0(a1) wrap ; and a3,a3,-5 ; j *)
      zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. rewrite (Stdio_pure.sx32_small wr3) by lia. zstep. zstep. eapply MEET.
      assert (FLn : fl <> -1) by (intros E; apply KF; rewrite E; reflexivity).
      unfold wr_syncA. rewrite (proj2 (Z.eqb_neq _ _) FLn). apply and5_bvI.
  Qed.
End FoundA.



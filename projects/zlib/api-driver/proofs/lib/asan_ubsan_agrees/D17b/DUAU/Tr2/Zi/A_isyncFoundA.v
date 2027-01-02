(*            (shared C5               , rules                ):                                 ,                 11-15 text                                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                    1 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_isyncFoundA.v (mmap-port (               ),           ;             's marker
                                                  , unit-d's stop line): the both RE-WALK of DUA/Zi/A_isyncFoundA.v
   (mmap-port's 1.4 ASan text). The both inflateSync (at its f_inflateSync entry, both listing l.120795-      ; unit-d's
                                         ) calls inflateReset at + 0x4ec (ra = + 0x4f0), so the walk is the two
   pieces around the call, as in the template:
   - [isync_found_preA] + 0x4a8 .. inflateReset's entry;
   - [isync_found_tailA] + 0x4f0 .. + 0x5fc.
   The both code has NO fake frame and NO frame pointer: the spills are FOUR (SB + 0 .. SB + 32: &flags, the shadow
   address of &mode, S, &mode), flags and total_out live in s8 / s7 across the call, the shadow base is in s5, and the
   tail ends at + 0x5fc (the epilogue's entry) with a1 = Z_OK. Both statements are RE-STATED for these registers and
   cells (OLD / NEW rows to             ); the model lemmas (wr_syncA, the bit kit) are the template's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt.   (* A_IR, inflateReset's entry *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).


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

Lemma zx32_modI : forall w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32 (Z_to_bv 64 w) = Z_to_bv 64 (w mod 2^32).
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
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the four spill slots FoundPre writes at SB + 0 .. SB + 32, as the reset's return finds them: &flags, the shadow
      address of &mode, S, &mode *)
  Definition found_spillsA (S : Z) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (S + 28)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (Z.shiftr (S + 8) 3 + 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (S + 8))].

  (** the both FoundPre (both listing l.120795, inflateSync + 0x4a8 .. + 0x4ec): from the search's found exit to
      inflateReset's entry. s4 = S, a0 = strm, s5 = the shadow base, s3 = &mode, s7 = its shadow address, sp = SB.
      flags' shadow (s11), the three spills of s7 / s4 / s3 at SB + 8 .. SB + 24, total_out's shadow (s1), &flags to
      SB + 0, s8 = flags, s7 = total_out, s3 = strm, then `jal inflateReset` with a0 = strm and ra = + 0x4f0 *)
  Definition isync_found_preA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (SB pv S fl tout : Z) (j0 j8 j16 j24 : word)
           (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
      (* placement *)
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> 0 < S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 ->
      (pv + 112 <= S \/ S + 7176 <= pv) ->
      SB mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng SB 32 -> 0 < SB -> (S + 7176 <= SB \/ SB + 32 <= S) ->
      (pv + 112 <= SB \/ SB + 32 <= pv) ->
      (* the cells *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SB [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j16; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j24] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz fl)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tout)] ->
      -2 ^ 31 <= fl < 2 ^ 31 -> 0 <= tout < 2 ^ 64 ->
      (* the shadow *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
      (* the footprint *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 32 ->
      (* the continuation: inflateReset's entry *)
      (forall (mX : mem) (y11 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SB, SB + 32)] m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX SB (found_spillsA S) ->
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x4f0))) (wz SB) x3 x4 x5 x6 x7 x8
                    (wz (Z.shiftr (pv + 40) 3 + 2147450880)) (wz pv) y11 x12 (wz (S + 28)) x14 x15 x16 x17 x18 (wz pv)
                    (wz (pv + 40)) (wz 2147450880) x22 (wz tout) (wz fl) x25 x26
                    (wz (Z.shiftr (S + 28) 3 + 2147450880)) x28 x29 x30 x31)
               FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irStmt.A_IR) fc None mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 (wz (S + 8)) (wz S)
                 (wz 2147450880) x22 (wz (Z.shiftr (S + 8) 3 + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x4a8))) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  Lemma isync_found_preA_ok : isync_found_preA.
  Proof.
    unfold isync_found_preA.
    intros RNG FR fc Q m SB pv S fl tout j0 j8 j16 j24
      x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31
      MI S16 SM S0 PM P0 P8 APS SB16 SBM SB0 ASB APB CSP CFL CTO RFL RTO SZS SZP RS RSS RP RPS RSB K.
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
    pose proof (munch_refl [(SB, SB + 32)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    assert (E28 : SVS + 3 = Z.shiftr (S + 28) 3 + 2147450880)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E40 : SVP + 5 = Z.shiftr (pv + 40) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - P0; Z.div_mod_to_equations; lia).
    (* add a3,s4,28 ; srl s11,a3,3 ; add s11,s11,s5 ; lb a1,0(s11) (flags' shadow) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 28) 3.
    sh_rd SZS 3. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* the z_stream's shadow, out of the stepper's sight across the spills (carried by hand with MU) *)
    hide SZP.
    (* sd s7,8(sp) ; sd s4,16(sp) ; sd s3,24(sp) ; add s4,a0,40 ; srl s1,s4,3 ; add s1,s1,s5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 40) 5.
    (* lbu a1,0(s1) (total_out's shadow) ; bnez *)
    unhide SZP. unfold u8ro in SZP.
    eapply ShadowKitA.bytes_at_munch in SZP;
      [| exact MU | intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
                    clear - Hi SVPB SBM; lia].
    lazymatch type of SZP with bytes_at ?sg ?mm ?B ?l => change (u8ro sg mm B l) in SZP end.
    sh_rd SZP 5. zstep. zstep. if_false.
    (* sd a3,0(sp) ; lw s8,0(a3) flags ; ld s7,40(a0) total_out ; mv s3,a0 ; jal inflateReset *)
    zstep. zstep. rewrite (Stdio_pure.sx32_small fl) by lia. zstep. zstep. zstep.
    apply evtF_done.
    rewrite E40, E28.
    eapply K; [exact MU| exact WM| exact MI|].
    unfold found_spillsA. exact CSP.
  Qed.

  (** the both FoundTail (+ 0x4f0 .. + 0x5fc): back from inflateReset with the callee-saved registers FoundPre left
      (s1 = the shadow address of &total_out, s2 = &total_in, s3 = strm, s4 = &total_out, s5 = the shadow base,
      s7 = total_out, s8 = flags, s9 = the shadow address of &total_in, s10 = the searched total_in, s11 = the shadow
      address of &flags) and the spills at SB: total_in and total_out put back, flags put back, wrap := 0 when
      flags = -1, else the reset's wrap & ~4; wbits 0 -> 15 (the window free under it, `jalr a2` at + 0x5c4, is
                                                                                          *)
  Definition isync_found_tailA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (SB pv S fl tout tinN : Z) (ti3 to3 md3 wr3 fl3 wb3 win3 : Z)
           (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
      (* placement *)
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> 0 < S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 ->
      (pv + 112 <= S \/ S + 7176 <= pv) ->
      SB mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng SB 32 -> 0 < SB -> (S + 7176 <= SB \/ SB + 32 <= S) ->
      (pv + 112 <= SB \/ SB + 32 <= pv) ->
      (* the spills *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SB (found_spillsA S) ->
      (* the cells as the reset left them *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ti3)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz to3)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz md3)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz wr3)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz fl3)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz wb3)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz win3)] ->
      -2 ^ 31 <= fl < 2 ^ 31 -> 0 <= tout < 2 ^ 64 -> 0 <= tinN < 2 ^ 64 ->
      -2 ^ 31 <= wr3 < 2 ^ 31 -> 0 <= wb3 < 2 ^ 32 -> 0 <= win3 < 2 ^ 64 -> (wb3 = 0 -> win3 = 0) ->
      (* the shadow *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
      (* the footprint *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SB 32 ->
      (* the continuation, at + 0x5fc *)
      (forall (mX : mem) (y9 y10 y12 y13 y15 y18 y19 y20 y23 y24 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32);
                (S + 68, S + 72)] m mX ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tinN)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tout)] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 16191)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (wr_syncA fl wr3))] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz fl)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 68) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (if wb3 =? 0 then 15 else wb3))] ->
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 y9 y10 (wz 0) y12 y13 x14 y15 x16 x17 y18 y19 y20 (wz 2147450880) x22
                    y23 y24 (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz tinN) (wz (Z.shiftr (S + 28) 3 + 2147450880))
                    x28 x29 x30 x31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x5fc))) fc None mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 (wz (Z.shiftr (pv + 40) 3 + 2147450880)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz (pv + 16)) (wz pv) (wz (pv + 40)) (wz 2147450880) x22 (wz tout) (wz fl)
                 (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz tinN) (wz (Z.shiftr (S + 28) 3 + 2147450880))
                 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x4f0))) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  Lemma isync_found_tailA_ok : isync_found_tailA.
  Proof.
    unfold isync_found_tailA.
    intros RNG FR fc Q m SB pv S fl tout tinN ti3 to3 md3 wr3 fl3 wb3 win3
      x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31
      MI S16 SM S0 PM P0 P8 APS SB16 SBM SB0 ASB APB CSP CTI CTO CMD CWR CFL CWB CWN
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
    rewrite E8 in CSP. rewrite E16, E40, E28. rewrite E16, E28 in K.
    pose proof (munch_refl [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20);
                            (S + 28, S + 32); (S + 68, S + 72)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* lbu a0,0(s9) (total_in's shadow) ; bnez ; sd s10,0(s2) (total_in := the searched total_in) *)
    sh_rd SZP 2. zstep. zstep. if_false. hide SZP. zstep.
    (* lbu a0,0(s1) (total_out's shadow) ; bnez ; sd s7,0(s4) (total_out := the saved one) *)
    unhide SZP. unfold u8ro in SZP.
    eapply ShadowKitA.bytes_at_munch in SZP;
      [| exact MU | intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
                    clear - Hi SVPB PM SM; lia].
    lazymatch type of SZP with bytes_at ?sg ?mm ?B ?l => change (u8ro sg mm B l) in SZP end.
    sh_rd SZP 5. zstep. zstep. if_false. zstep.
    (* lb a0,0(s11) (flags' shadow) ; mv a2,s3 ; bnez *)
    sh_rd SZS 3. zstep. rewrite ?(sxb_small 0) by lia. zstep. zstep. if_false.
    (* ld a5,16(sp) (S) ; sw s8,28(a5) (flags := the saved one) ; add a0,a5,16 ; li a3,-1 ; srl a1,a0,3 ; beq s8,a3 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (wr_syncA_range fl wr3 RWR) as RWS.
    (* both arms meet at + 0x550 with the new wrap in a3 *)
    match goal with |- evtF ?sg ?RN ?QQ (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (MEET : forall a3v : word, a3v = wz (wr_syncA fl wr3) ->
                evtF sg RN QQ (MS (bvmap_set (13%bv : reg) a3v R) FF
                                  (Z_to_bv 64 (addr! (AddrAU.f_inflateSync + 0x550))) fcc rv mm ro))
    end.
    { intros a3v EA3. subst a3v.
      (* ld s1,24(sp) (&mode) ; ld s8,8(sp) (its shadow address) ; add a1,a1,s5 ; lb a1,0(a1) (wrap's shadow) ;
         bnez ; sw a3,16(a5) (wrap) *)
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia. zstep.
      if_false. zstep.
      (* add s2,a5,68 ; srl s4,s2,3 ; add s4,s4,s5 ; lb a0,0(s4) (wbits' shadow) ; bnez ; lw a0,0(s2) wbits ;
         bnez a0 *)
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia. zstep.
      if_false. zstep. zstep.
      if_cases KB; zify_cond KB.
      all: lazymatch type of KB with
           | ~ _ =>
               (* wbits <> 0: straight to + 0x5e4 *)
               let KN := fresh "KN" in
               assert (KN : wb3 <> 0) by (intros E; apply KB; apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.sx32_u0 _ RWB)); exact E);
               replace (if wb3 =? 0 then 15 else wb3) with wb3 in K
                 by (rewrite (proj2 (Z.eqb_neq _ _) KN); reflexivity)
           | _ = _ =>
               (* wbits = 0: no window; add s3,a5,88 ; srl s7,s3,3 ; add s7,s7,s5 ; lbu a0,0(s7) (window's shadow) ;
                  bnez ; ld a1,0(s3) window ; beqz a1 (taken: the zfree call under it is dead) ; lb a0,0(s4)
                  (wbits' shadow) ; bnez ; li a0,15 ; sw a0,0(s2) (wbits := 15) *)
               let KZ := fresh "KZ" in let W0 := fresh "W0" in
               assert (KZ : wb3 = 0) by exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.sx32_u0 _ RWB) KB);
               pose proof (WZ KZ) as W0; subst wb3 win3;
               zstep; zstep; zstep; sh_atx ESVS SVS S (S + 88) 11; sh_rd SZS 11; zstep; zstep; if_false; zstep; zstep;
               if_true; sh_rd SZS 8; zstep; rewrite ?(sxb_small 0) by lia; zstep; if_false; zstep; zstep
           end.
      (* + 0x5e4: lb a0,0(s8) (mode's shadow) ; bnez ; li a1,0 ; lui a0,4 ; add a0,a0,-193 ; sw a0,0(s1)
         (mode TYPE) *)
      all: (sh_rd SZS 1; zstep; rewrite ?(sxb_small 0) by lia; zstep; if_false; zstep; zstep; zstep; zstep).
      all: apply evtF_done.
      all: eapply K; [exact MU| exact WM| exact MI| exact CTI| exact CTO| exact CMD| exact CWR| exact CFL| exact CWB]. }
    if_cases KF; zify_cond KF.
    - (* flags = -1: li a3,0 *)
      zstep. eapply MEET. unfold wr_syncA. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.flags_m1 fl RFL KF). reflexivity.
    - (* add a3,a1,s5 ; lb a3,0(a3) (wrap's shadow) ; bnez ; lw a3,0(a0) wrap ; and a3,a3,-5 ; j *)
      zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. rewrite (Stdio_pure.sx32_small wr3) by lia. zstep. zstep. eapply MEET.
      assert (FLn : fl <> -1) by (intros E; apply KF; rewrite E; reflexivity).
      unfold wr_syncA. rewrite (proj2 (Z.eqb_neq _ _) FLn). apply and5_bvI.
  Qed.
End FoundA.

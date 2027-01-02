(*            (shared C5               , rules               ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ;                 /       ): r2 ASan edition. retarget_r5 (         , ASan
   AddrA pair): no literal to relabel; namecheck / decscan clean. Statements unchanged.     (proof only,                     ):
   the 11-15 proof of isync_drainA_ok did the four drain lengths (bits / 8 = 1 .. 4) in one term (Qed 3.2 s u, `all:`
   sentences up to 6.4 s u on r2); it is now five lemmas isync_drainA_k<k>_ok over the helper isync_drainA_k k (the same
   statement plus `bits / 8 = k`), each the original script with exactly k store rounds, and isync_drainA_ok dispatches on
   bits / 8; the round Ltac dround is used as three sentences (dround_a / dround_b1 / dround_b2). *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the drain segment of inflateSync on the dsl ASan image,
   A_INFLATESYNC + 0x1f0 .. + 0x37c (zlib 1.4; 1.3.1 .. + 0x38c), the ASan twin of the drain in               (U's
   +0x13c .. +0x1cc): outside SYNC,
   mode := SYNC, hold >>= bits & 7, bits &= ~7, the bit buffer's n = bits / 8 whole bytes stored into the 4-byte sync
   buffer of the call's class-0 fake frame (F + 32; its shadow byte is the frame's 04, so each store takes the 1-byte
   slow path), hold / bits drained, the buffer searched (A_isyncLoopA.bsearch_loopA), have := got. In SYNC nothing is
   written (zlib 1.4 spills nothing here; 1.3.1 kept the mode's shadow address at SB + 88). The post states the four struct cells as DP/Zi/ZiSyncLemP.pre_sync_drain has
   them. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iendF.   (* shb_off *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
(* one round of the drain's store loop (zlib 1.4 +0x290): srl t6,a5,3 ; add t6,t6,s10 ; lb t6 (the buffer's shadow
   byte, 04) ; bnez (taken) ; andi s4,a5,7 ; blt s4,t6 (taken: i < 4) ; sb t3,0(t5) ; srli t3,t3,8 ; addi a5 ; addi t5 ;
   addiw t4,t4,8 ; addi a7 ; up to the bnez t4. The byte store is `le1 (wz _)`, which StepF's cell_of_bytes does not
   take, so it is rewritten to [_] and absorbed by hand. *)
Local Ltac dround F SVF ESVF FSH :=
  zstep; zstep;
  match goal with |- context [Z.shiftr ?a 3 + 2147450880] =>
    replace (Z.shiftr a 3 + 2147450880) with (SVF + 4)
      by (symmetry; apply (shb_off F); [lia| lia| unfold id in ESVF; exact ESVF| lia| lia]) end;
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    let RD := fresh "RD" in
    let L := lazymatch type of FSH with u8ro _ _ _ ?L => L end in
    pose proof (u8ro_read psegs mm SVF L 4 (Z_to_bv 8 4) (wa (SVF + 4)) FSH eq_refl ltac:(lia) eq_refl) as RD end;
  let K1 := fresh "K" in
  zstep; rewrite ?(sxb_small 4) by lia; zstep; brF_t K1; clear K1; zstep; zstep;
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if bv_lts (Z_to_bv 64 (Z.land ?a 7)) _ then _ else _) _ _ _ _) =>
    replace (Z.land a 7) with (a mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity) end;
  let K2 := fresh "K" in
  brF_t_by K2 ltac:(rewrite !A_iinitF.signed_small64 in K2 by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia);
  clear K2;
  zstep; rewrite ShadowKitA.le1_Z; mem_after_store;
  zstep; zstep; zstep; zstep; zstep; zstep.

Local Ltac dround_a F SVF ESVF FSH :=
  zstep; zstep;
  match goal with |- context [Z.shiftr ?a 3 + 2147450880] =>
    replace (Z.shiftr a 3 + 2147450880) with (SVF + 4)
      by (symmetry; apply (shb_off F); [lia| lia| unfold id in ESVF; exact ESVF| lia| lia]) end;
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    let RD := fresh "RD" in
    let L := lazymatch type of FSH with u8ro _ _ _ ?L => L end in
    pose proof (u8ro_read psegs mm SVF L 4 (Z_to_bv 8 4) (wa (SVF + 4)) FSH eq_refl ltac:(lia) eq_refl) as RD end;
  let K1 := fresh "K" in
  zstep; rewrite ?(sxb_small 4) by lia; zstep; brF_t K1; clear K1; zstep; zstep.
Local Ltac dround_b1 :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if bv_lts (Z_to_bv 64 (Z.land ?a 7)) _ then _ else _) _ _ _ _) =>
    replace (Z.land a 7) with (a mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity) end;
  let K2 := fresh "K" in
  brF_t_by K2 ltac:(rewrite !A_iinitF.signed_small64 in K2 by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia);
  clear K2.
Local Ltac dround_b2 :=
  zstep; rewrite ShadowKitA.le1_Z; mem_after_store;
  zstep; zstep; zstep; zstep; zstep; zstep.

Lemma nshz_alI : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_litI : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma land_m8I : forall b, 0 <= b < 2^64 -> Z.land b 18446744073709551608 = 8 * (b / 8).
Proof.
  intros b Hb.
  replace 18446744073709551608 with (Z.land (Z.ones 64) (Z.lnot (Z.ones 3))) by reflexivity.
  rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia.
Qed.

(** the four struct cells the drain leaves: in SYNC as they were; else SYNC, hold >> bits, 0, and the buffer search's
    got (ZiSyncLemP.pre_sync_drain's text) *)
Definition drain_postA (mode bits hold have : Z) : Z * Z * Z * Z :=
  if mode =? InflateState.SYNC then (mode, hold, bits, have)
  else (InflateState.SYNC, Z.shiftr hold bits, 0,
        fst (InflateSync.syncsearch 0 (ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8)) (Z.to_nat (bits / 8))))).

(** the frame's shadow as the entry poisons it: 32-byte left redzone, the 4-byte buffer, the right redzone *)
Definition frame_shA : list byte :=
  [Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 4; Z_to_bv 8 243; Z_to_bv 8 243; Z_to_bv 8 243].

(** the buffer F + 32 .. F + 36 under that shadow, as A_isyncLoopA.bsearch_loopA takes it *)
Lemma shz_frameI : forall segs m F SVF, F mod 64 = 0 -> 0 <= F -> SVF = Z.shiftr F 3 + 2147450880 ->
  u8ro segs m SVF frame_shA -> shz segs m (F + 32) 4.
Proof.
  intros segs m F SVF HF HF0 ESV FS. exists 4. split.
  - unfold shz_last_ok. right. split; [lia|]. Z.div_mod_to_equations. lia.
  - unfold shz_bytes.
    replace (nshz (F + 32) 4) with 1%nat
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    cbn [Nat.pred repeat app]. unfold shadow_of, SHB.
    replace (Z.shiftr (F + 32) 3 + 2147450880) with (SVF + 4)
      by (subst SVF; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    unfold u8ro in *. unfold frame_shA in FS.
    change [Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 4; Z_to_bv 8 243; Z_to_bv 8 243;
            Z_to_bv 8 243]
      with ([Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 241; Z_to_bv 8 241] ++ [Z_to_bv 8 4]
            ++ [Z_to_bv 8 243; Z_to_bv 8 243; Z_to_bv 8 243]) in FS.
    apply bytes_at_app in FS. destruct FS as [_ FS]. apply bytes_at_app in FS. destruct FS as [FS _].
    exact FS.
Qed.

Lemma bvland8I : forall x, Z_to_bv 8 (Z.land x 255) = Z_to_bv 8 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Zmod_mod.
Qed.

Lemma rw_cells_bytesI : forall segs m A cs, rw_cells segs m A cs -> bytes_at segs m A (cells_bytes cs).
Proof. intros segs m A cs [[_ H] _]. exact H. Qed.

Lemma bytes_at_prefixI : forall segs m A l1 l2, bytes_at segs m A (l1 ++ l2) -> bytes_at segs m A l1.
Proof. intros segs m A l1 l2 H. apply bytes_at_app in H. exact (proj1 H). Qed.

Section DrainA.
  Context {rc : runConstT}.

  (** zlib 1.4 (mmap-port           , a14.dis         + 0x1f0 .. + 0x37c; 1.3.1 + 0x1f0 .. + 0x38c): s5 = S, s8 = the
      fake frame F, s10 = the shadow base. The 1.4 drain spills nothing (1.3.1 kept the mode's shadow address at
      SB + 88 and ra at SB + 80); it leaves ra = the mode's shadow address, s7 = &mode, a2 = &have for the search and
      the found path, and keeps a1 / a6 (&avail_in and its shadow address, from the entry) and s1 / s2 / s9 / s11 *)
  Definition isync_drainA : Prop :=
    forall (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (S F mode bits hold have : Z) (c0 c1 c2 c3 : byte)
           (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
      mem_inv psegs m ->
      (* placement: the state, the frame *)
      S mod 16 = 0 -> amem_rng S 7176 -> 0 < S ->
      F mod 64 = 0 -> amem_rng F 64 -> 0 < F ->
      (S + 7176 <= F \/ F + 64 <= S) ->
      (* the cells *)
      rw_cells psegs m (S + 8) [C4 (wz mode)] -> rw_cells psegs m (S + 96) [C8 (wz hold); C4 (wz bits)] ->
      rw_cells psegs m (S + 156) [C4 (wz have)] ->
      rw_cells psegs m (F + 32) [C1 c0; C1 c1; C1 c2; C1 c3] ->
      (* the shadow *)
      shz0 psegs m S 7176 -> u8ro psegs m (shadow_of F) frame_shA ->
      (* the ranges *)
      16180 <= mode <= 16211 -> 0 <= bits < 40 -> 0 <= hold < 2 ^ bits -> 0 <= have < 2 ^ 32 ->
      (* the footprint *)
      rng RNG S 7176 -> rng RNG (shadow_of S) 897 -> rng RNG F 64 -> rng RNG (shadow_of F) 8 ->
      (* the continuation, at + 0x37c *)
      (forall (mX : mem) (y5 y6 y7 y13 y14 y15 y17 y20 y28 y29 y30 y31 : word),
         munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
         wmono psegs m mX -> mem_inv psegs mX ->
         (let '(md, hd, bt, hv) := drain_postA mode bits hold have in
          rw_cells psegs mX (S + 8) [C4 (wz md)] /\ rw_cells psegs mX (S + 96) [C8 (wz hd); C4 (wz bt)]
          /\ rw_cells psegs mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) ->
         Q (MS (mkR (wz (Z.shiftr (S + 8) 3 + 2147450880)) x2 x3 x4 y5 y6 y7 x8 x9 x10 x11 (wz (S + 156)) y13 y14 y15
                    x16 y17 x18 x19 y20 (wz S) x22 (wz (S + 8)) (wz F) x25 (wz 2147450880) x27 y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x37c))) fc None mX (seg_rom psegs))) ->
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 (wz S) x22 x23 (wz F) x25 (wz 2147450880) x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x1f0))) fc None m (seg_rom psegs)).

  Definition isync_drainA_k (k : Z) : Prop :=
    forall (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (S F mode bits hold have : Z) (c0 c1 c2 c3 : byte)
           (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
      bits / 8 = k ->
      mem_inv psegs m ->
      (* placement: the state, the frame *)
      S mod 16 = 0 -> amem_rng S 7176 -> 0 < S ->
      F mod 64 = 0 -> amem_rng F 64 -> 0 < F ->
      (S + 7176 <= F \/ F + 64 <= S) ->
      (* the cells *)
      rw_cells psegs m (S + 8) [C4 (wz mode)] -> rw_cells psegs m (S + 96) [C8 (wz hold); C4 (wz bits)] ->
      rw_cells psegs m (S + 156) [C4 (wz have)] ->
      rw_cells psegs m (F + 32) [C1 c0; C1 c1; C1 c2; C1 c3] ->
      (* the shadow *)
      shz0 psegs m S 7176 -> u8ro psegs m (shadow_of F) frame_shA ->
      (* the ranges *)
      16180 <= mode <= 16211 -> 0 <= bits < 40 -> 0 <= hold < 2 ^ bits -> 0 <= have < 2 ^ 32 ->
      (* the footprint *)
      rng RNG S 7176 -> rng RNG (shadow_of S) 897 -> rng RNG F 64 -> rng RNG (shadow_of F) 8 ->
      (* the continuation, at + 0x37c *)
      (forall (mX : mem) (y5 y6 y7 y13 y14 y15 y17 y20 y28 y29 y30 y31 : word),
         munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
         wmono psegs m mX -> mem_inv psegs mX ->
         (let '(md, hd, bt, hv) := drain_postA mode bits hold have in
          rw_cells psegs mX (S + 8) [C4 (wz md)] /\ rw_cells psegs mX (S + 96) [C8 (wz hd); C4 (wz bt)]
          /\ rw_cells psegs mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) ->
         Q (MS (mkR (wz (Z.shiftr (S + 8) 3 + 2147450880)) x2 x3 x4 y5 y6 y7 x8 x9 x10 x11 (wz (S + 156)) y13 y14 y15
                    x16 y17 x18 x19 y20 (wz S) x22 (wz (S + 8)) (wz F) x25 (wz 2147450880) x27 y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x37c))) fc None mX (seg_rom psegs))) ->
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 (wz S) x22 x23 (wz F) x25 (wz 2147450880) x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x1f0))) fc None m (seg_rom psegs)).

  (**     split (         , r2): the same proof, one case of bits / 8 per lemma (the 11-15 text proved the four drain
      lengths in one term: Qed 3.2 s u on r2); isync_drainA itself is unchanged. *)
  Lemma isync_drainA_k0_ok : isync_drainA_k 0.
  Proof.
    unfold isync_drainA_k.
    intros RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3
      x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31
      EN0 MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV
      RS RSS RF RFS K.
    cbv beta.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, FM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of, SHB in SZS, RSS, RFS, FSH.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVFB : 2147450880 <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HNF : Z.of_nat (length frame_shA) = 8) by reflexivity.
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVF := Z.shiftr F 3 + 2147450880) in *.
    assert (ESVF : id (SVF = Z.shiftr F 3 + 2147450880)) by reflexivity. clearbody SVF.
    pose proof (munch_refl [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the mode's shadow address, as the post states it *)
    assert (ESP1 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (symmetry; apply (shb_off S); [lia| lia| unfold id in ESVS; exact ESVS| lia| lia]).
    (* add s7,s5,8 ; srl a2,s7,3 ; add ra,a2,s10 ; lb a2,0(ra) ; bnez a2 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lw a3,0(s7) mode ; lui a2,4 ; addw a4,a2,-173 (SYNC) ; add a2,s5,156 ; beq a3,a4 *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia. zstep. zstep. zstep. zstep.
    if_cases KS; zify_cond KS.
    { (* in SYNC: straight to +0x37c *)
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_eq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      exact (conj CMD (conj CHB (conj CHV RHV))). }
    (* outside SYNC: lb a3,0(ra) ; bnez *)
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lui a4,4 ; add a3,s5,104 ; addi a4,a4,-193 ; srl t1,a3,3 ; addi a4,a4,20 ; sw a4,8(s5) (mode := SYNC) ;
       add t1,t1,s10 ; lb a4,0(t1) (bits' shadow) ; bnez *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13.
    sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* add a4,s5,96 ; srl t2,a4,3 ; add t2,t2,s10 ; lbu a5,0(t2) (hold's shadow) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    (* lwu a5,104(s5) bits ; ld a7,0(a4) hold ; andi t0,a5,7 ; srl a7,a7,t0 ; andi a5,a5,-8 ; sd a7,0(a4) ; beqz a5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_litI bits) by lia. rewrite ?(unsigned_lit bits) by lia. rewrite ?(land_m8I bits) by lia.
    if_cases KB0; zify_cond KB0.
    { (* bits < 8, nothing to drain (+0x358): lb a4,0(t1) ; bnez ; li a4,0 ; sw zero,0(a3) (bits := 0) ; then +0x368:
         have := 0 *)
      sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. zstep.
      zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. apply evtF_done.
      assert (B8 : bits < 8) by (clear - KB0 RBT; Z.div_mod_to_equations; lia).
      assert (EH : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                   = Z.shiftr hold bits).
      { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
        change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
        rewrite (Z.mod_small hold) by lia.
        change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
        rewrite (Z.mod_small bits) by lia. rewrite (Z.mod_small bits) by lia. reflexivity. }
      rewrite EH in CHB.
      rewrite ESP1.
      eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      replace (Z.to_nat (bits / 8)) with 0%nat by (rewrite Z.div_small by lia; reflexivity).
      cbn [ZiSyncLemP.drain_bytes InflateSync.syncsearch InflateSync.syncsearch_loop fst].
      refine (conj CMD (conj CHB (conj CHV _))). lia. }
    (* bits >= 8 (+0x274): lbu a7,0(t2) (hold's shadow) ; bnez ; ld t3,0(a4) ; add t0,s8,32 ; negw t4,a5 ;
       mv t5,t0 ; mv a5,t0 *)
    exfalso. clear - KB0 EN0 RBT. Z.div_mod_to_equations. lia.
  Qed.
  Lemma isync_drainA_k1_ok : isync_drainA_k 1.
  Proof.
    unfold isync_drainA_k.
    intros RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3
      x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31
      EN0 MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV
      RS RSS RF RFS K.
    cbv beta.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, FM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of, SHB in SZS, RSS, RFS, FSH.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVFB : 2147450880 <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HNF : Z.of_nat (length frame_shA) = 8) by reflexivity.
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVF := Z.shiftr F 3 + 2147450880) in *.
    assert (ESVF : id (SVF = Z.shiftr F 3 + 2147450880)) by reflexivity. clearbody SVF.
    pose proof (munch_refl [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the mode's shadow address, as the post states it *)
    assert (ESP1 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (symmetry; apply (shb_off S); [lia| lia| unfold id in ESVS; exact ESVS| lia| lia]).
    (* add s7,s5,8 ; srl a2,s7,3 ; add ra,a2,s10 ; lb a2,0(ra) ; bnez a2 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lw a3,0(s7) mode ; lui a2,4 ; addw a4,a2,-173 (SYNC) ; add a2,s5,156 ; beq a3,a4 *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia. zstep. zstep. zstep. zstep.
    if_cases KS; zify_cond KS.
    { (* in SYNC: straight to +0x37c *)
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_eq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      exact (conj CMD (conj CHB (conj CHV RHV))). }
    (* outside SYNC: lb a3,0(ra) ; bnez *)
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lui a4,4 ; add a3,s5,104 ; addi a4,a4,-193 ; srl t1,a3,3 ; addi a4,a4,20 ; sw a4,8(s5) (mode := SYNC) ;
       add t1,t1,s10 ; lb a4,0(t1) (bits' shadow) ; bnez *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13.
    sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* add a4,s5,96 ; srl t2,a4,3 ; add t2,t2,s10 ; lbu a5,0(t2) (hold's shadow) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    (* lwu a5,104(s5) bits ; ld a7,0(a4) hold ; andi t0,a5,7 ; srl a7,a7,t0 ; andi a5,a5,-8 ; sd a7,0(a4) ; beqz a5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_litI bits) by lia. rewrite ?(unsigned_lit bits) by lia. rewrite ?(land_m8I bits) by lia.
    if_cases KB0; zify_cond KB0.
    { (* bits < 8, nothing to drain (+0x358): lb a4,0(t1) ; bnez ; li a4,0 ; sw zero,0(a3) (bits := 0) ; then +0x368:
         have := 0 *)
      sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. zstep.
      zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. apply evtF_done.
      assert (B8 : bits < 8) by (clear - KB0 RBT; Z.div_mod_to_equations; lia).
      assert (EH : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                   = Z.shiftr hold bits).
      { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
        change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
        rewrite (Z.mod_small hold) by lia.
        change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
        rewrite (Z.mod_small bits) by lia. rewrite (Z.mod_small bits) by lia. reflexivity. }
      rewrite EH in CHB.
      rewrite ESP1.
      eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      replace (Z.to_nat (bits / 8)) with 0%nat by (rewrite Z.div_small by lia; reflexivity).
      cbn [ZiSyncLemP.drain_bytes InflateSync.syncsearch InflateSync.syncsearch_loop fst].
      refine (conj CMD (conj CHB (conj CHV _))). lia. }
    (* bits >= 8 (+0x274): lbu a7,0(t2) (hold's shadow) ; bnez ; ld t3,0(a4) ; add t0,s8,32 ; negw t4,a5 ;
       mv t5,t0 ; mv a5,t0 *)
    sh_rd SZS 12. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
    remember (F + 32) as FB eqn:EFB.
    assert (HBF : 0 <= FB /\ FB + 4 <= 2 ^ 64) by lia.
    (* the bit buffer's whole bytes: hold >> (bits & 7) *)
    assert (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                  = Z.shiftr hold (bits mod 8)).
    { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
      change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite (Z.mod_small hold) by lia.
      change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
      rewrite (Z.mod_small (bits mod 2 ^ 3)) by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
    rewrite EH8.
    remember (Z.shiftr hold (bits mod 8)) as h eqn:Eh.
    assert (HH : 0 <= h < 2 ^ 40).
    { rewrite Eh. pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as BM.
      assert (HB40 : hold < 2 ^ 40) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as PP.
      split; [apply Z.div_pos; lia|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia| lia]. }
    pose proof EN0 as EN. rewrite EN.
    dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    all: (if_false; zstep).
    (* +0x2d0: lbu a5,0(t2) (hold's shadow) ; bnez ; sd t3,0(a4) (hold := t3) ; lb a4,0(t1) (bits' shadow) ; bnez ;
       li a5,0 ; li a4,0 ; sw zero,0(a3) (bits := 0) ; li t1,4 *)
    all: (sh_rd SZS 12; zstep; zstep; if_false; zstep; sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
          zstep; if_false; zstep; zstep; zstep; zstep).
    (* +0x2f4: the buffer search over the n stored bytes, bl = drain_bytes h n *)
    all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
           assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
    all: lazymatch type of ENN with _ = ?n => set (bl := ZiSyncLemP.drain_bytes h n) end.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
           assert (BB : bytes_at psegs mm FB (to_bytes bl))
             by (unfold bl, to_bytes; cbn [ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                 apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                 eapply bytes_at_prefixI; exact CBUF);
           assert (BSH : shz psegs mm FB 4)
             by (rewrite EFB; apply (shz_frameI psegs mm F SVF); [lia| lia| unfold id in ESVF; exact ESVF| exact FSH]) end.
    all: assert (BLN : ZIface.zlength bl = Z.of_nat (Z.to_nat (bits / 8)))
           by (rewrite ENN; unfold bl; apply ZiSyncLemP.drain_bytes_len).
    all: rewrite ENN in BLN.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := FB) (BN := 4) (bl := bl) (j := 0) (g := 0);
      [ exact BB | apply ZiSyncLemP.drain_bytes_range | exact BSH | lia | lia
      | eapply rng_sub; [exact RF| lia| lia]
      | pose proof ESVF as E'; unfold id in E'; eapply rng_sub; [exact RFS| |];
        unfold shadow_of, SHB, nshz; rewrite E', EFB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        [Z.div_mod_to_equations; lia| rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia]
      | reflexivity | lia | lia | ] end.
    (* +0x368: srl a3,a2,3 ; add a3,a3,s10 ; lb a3,0(a3) (have's shadow) ; bnez ; sw a4,0(a2) (have := got) *)
    all: intros G N y14 y30 y31 KG.
    all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
          if_false; zstep; apply evtF_done).
    all: rewrite ESP1.
    all: eapply K; [exact MU| exact WM| exact MI| ].
    all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
    all: assert (EG : fst (InflateSync.syncsearch 0 (ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                       (Z.to_nat (bits / 8)))) = G)
           by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
               rewrite KG; reflexivity).
    all: rewrite EG.
    all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
           replace (Z.shiftr hold bits) with v
             by (rewrite Eh, !Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
    all: pose proof (ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
    all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.
  Lemma isync_drainA_k2_ok : isync_drainA_k 2.
  Proof.
    unfold isync_drainA_k.
    intros RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3
      x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31
      EN0 MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV
      RS RSS RF RFS K.
    cbv beta.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, FM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of, SHB in SZS, RSS, RFS, FSH.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVFB : 2147450880 <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HNF : Z.of_nat (length frame_shA) = 8) by reflexivity.
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVF := Z.shiftr F 3 + 2147450880) in *.
    assert (ESVF : id (SVF = Z.shiftr F 3 + 2147450880)) by reflexivity. clearbody SVF.
    pose proof (munch_refl [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the mode's shadow address, as the post states it *)
    assert (ESP1 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (symmetry; apply (shb_off S); [lia| lia| unfold id in ESVS; exact ESVS| lia| lia]).
    (* add s7,s5,8 ; srl a2,s7,3 ; add ra,a2,s10 ; lb a2,0(ra) ; bnez a2 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lw a3,0(s7) mode ; lui a2,4 ; addw a4,a2,-173 (SYNC) ; add a2,s5,156 ; beq a3,a4 *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia. zstep. zstep. zstep. zstep.
    if_cases KS; zify_cond KS.
    { (* in SYNC: straight to +0x37c *)
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_eq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      exact (conj CMD (conj CHB (conj CHV RHV))). }
    (* outside SYNC: lb a3,0(ra) ; bnez *)
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lui a4,4 ; add a3,s5,104 ; addi a4,a4,-193 ; srl t1,a3,3 ; addi a4,a4,20 ; sw a4,8(s5) (mode := SYNC) ;
       add t1,t1,s10 ; lb a4,0(t1) (bits' shadow) ; bnez *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13.
    sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* add a4,s5,96 ; srl t2,a4,3 ; add t2,t2,s10 ; lbu a5,0(t2) (hold's shadow) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    (* lwu a5,104(s5) bits ; ld a7,0(a4) hold ; andi t0,a5,7 ; srl a7,a7,t0 ; andi a5,a5,-8 ; sd a7,0(a4) ; beqz a5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_litI bits) by lia. rewrite ?(unsigned_lit bits) by lia. rewrite ?(land_m8I bits) by lia.
    if_cases KB0; zify_cond KB0.
    { (* bits < 8, nothing to drain (+0x358): lb a4,0(t1) ; bnez ; li a4,0 ; sw zero,0(a3) (bits := 0) ; then +0x368:
         have := 0 *)
      sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. zstep.
      zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. apply evtF_done.
      assert (B8 : bits < 8) by (clear - KB0 RBT; Z.div_mod_to_equations; lia).
      assert (EH : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                   = Z.shiftr hold bits).
      { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
        change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
        rewrite (Z.mod_small hold) by lia.
        change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
        rewrite (Z.mod_small bits) by lia. rewrite (Z.mod_small bits) by lia. reflexivity. }
      rewrite EH in CHB.
      rewrite ESP1.
      eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      replace (Z.to_nat (bits / 8)) with 0%nat by (rewrite Z.div_small by lia; reflexivity).
      cbn [ZiSyncLemP.drain_bytes InflateSync.syncsearch InflateSync.syncsearch_loop fst].
      refine (conj CMD (conj CHB (conj CHV _))). lia. }
    (* bits >= 8 (+0x274): lbu a7,0(t2) (hold's shadow) ; bnez ; ld t3,0(a4) ; add t0,s8,32 ; negw t4,a5 ;
       mv t5,t0 ; mv a5,t0 *)
    sh_rd SZS 12. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
    remember (F + 32) as FB eqn:EFB.
    assert (HBF : 0 <= FB /\ FB + 4 <= 2 ^ 64) by lia.
    (* the bit buffer's whole bytes: hold >> (bits & 7) *)
    assert (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                  = Z.shiftr hold (bits mod 8)).
    { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
      change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite (Z.mod_small hold) by lia.
      change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
      rewrite (Z.mod_small (bits mod 2 ^ 3)) by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
    rewrite EH8.
    remember (Z.shiftr hold (bits mod 8)) as h eqn:Eh.
    assert (HH : 0 <= h < 2 ^ 40).
    { rewrite Eh. pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as BM.
      assert (HB40 : hold < 2 ^ 40) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as PP.
      split; [apply Z.div_pos; lia|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia| lia]. }
    pose proof EN0 as EN. rewrite EN.
    dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    if_true. dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    all: (if_false; zstep).
    (* +0x2d0: lbu a5,0(t2) (hold's shadow) ; bnez ; sd t3,0(a4) (hold := t3) ; lb a4,0(t1) (bits' shadow) ; bnez ;
       li a5,0 ; li a4,0 ; sw zero,0(a3) (bits := 0) ; li t1,4 *)
    all: (sh_rd SZS 12; zstep; zstep; if_false; zstep; sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
          zstep; if_false; zstep; zstep; zstep; zstep).
    (* +0x2f4: the buffer search over the n stored bytes, bl = drain_bytes h n *)
    all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
           assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
    all: lazymatch type of ENN with _ = ?n => set (bl := ZiSyncLemP.drain_bytes h n) end.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
           assert (BB : bytes_at psegs mm FB (to_bytes bl))
             by (unfold bl, to_bytes; cbn [ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                 apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                 eapply bytes_at_prefixI; exact CBUF);
           assert (BSH : shz psegs mm FB 4)
             by (rewrite EFB; apply (shz_frameI psegs mm F SVF); [lia| lia| unfold id in ESVF; exact ESVF| exact FSH]) end.
    all: assert (BLN : ZIface.zlength bl = Z.of_nat (Z.to_nat (bits / 8)))
           by (rewrite ENN; unfold bl; apply ZiSyncLemP.drain_bytes_len).
    all: rewrite ENN in BLN.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := FB) (BN := 4) (bl := bl) (j := 0) (g := 0);
      [ exact BB | apply ZiSyncLemP.drain_bytes_range | exact BSH | lia | lia
      | eapply rng_sub; [exact RF| lia| lia]
      | pose proof ESVF as E'; unfold id in E'; eapply rng_sub; [exact RFS| |];
        unfold shadow_of, SHB, nshz; rewrite E', EFB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        [Z.div_mod_to_equations; lia| rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia]
      | reflexivity | lia | lia | ] end.
    (* +0x368: srl a3,a2,3 ; add a3,a3,s10 ; lb a3,0(a3) (have's shadow) ; bnez ; sw a4,0(a2) (have := got) *)
    all: intros G N y14 y30 y31 KG.
    all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
          if_false; zstep; apply evtF_done).
    all: rewrite ESP1.
    all: eapply K; [exact MU| exact WM| exact MI| ].
    all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
    all: assert (EG : fst (InflateSync.syncsearch 0 (ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                       (Z.to_nat (bits / 8)))) = G)
           by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
               rewrite KG; reflexivity).
    all: rewrite EG.
    all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
           replace (Z.shiftr hold bits) with v
             by (rewrite Eh, !Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
    all: pose proof (ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
    all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.
  Lemma isync_drainA_k3_ok : isync_drainA_k 3.
  Proof.
    unfold isync_drainA_k.
    intros RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3
      x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31
      EN0 MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV
      RS RSS RF RFS K.
    cbv beta.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, FM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of, SHB in SZS, RSS, RFS, FSH.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVFB : 2147450880 <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HNF : Z.of_nat (length frame_shA) = 8) by reflexivity.
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVF := Z.shiftr F 3 + 2147450880) in *.
    assert (ESVF : id (SVF = Z.shiftr F 3 + 2147450880)) by reflexivity. clearbody SVF.
    pose proof (munch_refl [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the mode's shadow address, as the post states it *)
    assert (ESP1 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (symmetry; apply (shb_off S); [lia| lia| unfold id in ESVS; exact ESVS| lia| lia]).
    (* add s7,s5,8 ; srl a2,s7,3 ; add ra,a2,s10 ; lb a2,0(ra) ; bnez a2 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lw a3,0(s7) mode ; lui a2,4 ; addw a4,a2,-173 (SYNC) ; add a2,s5,156 ; beq a3,a4 *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia. zstep. zstep. zstep. zstep.
    if_cases KS; zify_cond KS.
    { (* in SYNC: straight to +0x37c *)
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_eq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      exact (conj CMD (conj CHB (conj CHV RHV))). }
    (* outside SYNC: lb a3,0(ra) ; bnez *)
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lui a4,4 ; add a3,s5,104 ; addi a4,a4,-193 ; srl t1,a3,3 ; addi a4,a4,20 ; sw a4,8(s5) (mode := SYNC) ;
       add t1,t1,s10 ; lb a4,0(t1) (bits' shadow) ; bnez *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13.
    sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* add a4,s5,96 ; srl t2,a4,3 ; add t2,t2,s10 ; lbu a5,0(t2) (hold's shadow) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    (* lwu a5,104(s5) bits ; ld a7,0(a4) hold ; andi t0,a5,7 ; srl a7,a7,t0 ; andi a5,a5,-8 ; sd a7,0(a4) ; beqz a5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_litI bits) by lia. rewrite ?(unsigned_lit bits) by lia. rewrite ?(land_m8I bits) by lia.
    if_cases KB0; zify_cond KB0.
    { (* bits < 8, nothing to drain (+0x358): lb a4,0(t1) ; bnez ; li a4,0 ; sw zero,0(a3) (bits := 0) ; then +0x368:
         have := 0 *)
      sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. zstep.
      zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. apply evtF_done.
      assert (B8 : bits < 8) by (clear - KB0 RBT; Z.div_mod_to_equations; lia).
      assert (EH : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                   = Z.shiftr hold bits).
      { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
        change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
        rewrite (Z.mod_small hold) by lia.
        change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
        rewrite (Z.mod_small bits) by lia. rewrite (Z.mod_small bits) by lia. reflexivity. }
      rewrite EH in CHB.
      rewrite ESP1.
      eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      replace (Z.to_nat (bits / 8)) with 0%nat by (rewrite Z.div_small by lia; reflexivity).
      cbn [ZiSyncLemP.drain_bytes InflateSync.syncsearch InflateSync.syncsearch_loop fst].
      refine (conj CMD (conj CHB (conj CHV _))). lia. }
    (* bits >= 8 (+0x274): lbu a7,0(t2) (hold's shadow) ; bnez ; ld t3,0(a4) ; add t0,s8,32 ; negw t4,a5 ;
       mv t5,t0 ; mv a5,t0 *)
    sh_rd SZS 12. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
    remember (F + 32) as FB eqn:EFB.
    assert (HBF : 0 <= FB /\ FB + 4 <= 2 ^ 64) by lia.
    (* the bit buffer's whole bytes: hold >> (bits & 7) *)
    assert (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                  = Z.shiftr hold (bits mod 8)).
    { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
      change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite (Z.mod_small hold) by lia.
      change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
      rewrite (Z.mod_small (bits mod 2 ^ 3)) by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
    rewrite EH8.
    remember (Z.shiftr hold (bits mod 8)) as h eqn:Eh.
    assert (HH : 0 <= h < 2 ^ 40).
    { rewrite Eh. pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as BM.
      assert (HB40 : hold < 2 ^ 40) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as PP.
      split; [apply Z.div_pos; lia|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia| lia]. }
    pose proof EN0 as EN. rewrite EN.
    dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    if_true. dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    if_true. dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    all: (if_false; zstep).
    (* +0x2d0: lbu a5,0(t2) (hold's shadow) ; bnez ; sd t3,0(a4) (hold := t3) ; lb a4,0(t1) (bits' shadow) ; bnez ;
       li a5,0 ; li a4,0 ; sw zero,0(a3) (bits := 0) ; li t1,4 *)
    all: (sh_rd SZS 12; zstep; zstep; if_false; zstep; sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
          zstep; if_false; zstep; zstep; zstep; zstep).
    (* +0x2f4: the buffer search over the n stored bytes, bl = drain_bytes h n *)
    all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
           assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
    all: lazymatch type of ENN with _ = ?n => set (bl := ZiSyncLemP.drain_bytes h n) end.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
           assert (BB : bytes_at psegs mm FB (to_bytes bl))
             by (unfold bl, to_bytes; cbn [ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                 apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                 eapply bytes_at_prefixI; exact CBUF);
           assert (BSH : shz psegs mm FB 4)
             by (rewrite EFB; apply (shz_frameI psegs mm F SVF); [lia| lia| unfold id in ESVF; exact ESVF| exact FSH]) end.
    all: assert (BLN : ZIface.zlength bl = Z.of_nat (Z.to_nat (bits / 8)))
           by (rewrite ENN; unfold bl; apply ZiSyncLemP.drain_bytes_len).
    all: rewrite ENN in BLN.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := FB) (BN := 4) (bl := bl) (j := 0) (g := 0);
      [ exact BB | apply ZiSyncLemP.drain_bytes_range | exact BSH | lia | lia
      | eapply rng_sub; [exact RF| lia| lia]
      | pose proof ESVF as E'; unfold id in E'; eapply rng_sub; [exact RFS| |];
        unfold shadow_of, SHB, nshz; rewrite E', EFB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        [Z.div_mod_to_equations; lia| rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia]
      | reflexivity | lia | lia | ] end.
    (* +0x368: srl a3,a2,3 ; add a3,a3,s10 ; lb a3,0(a3) (have's shadow) ; bnez ; sw a4,0(a2) (have := got) *)
    all: intros G N y14 y30 y31 KG.
    all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
          if_false; zstep; apply evtF_done).
    all: rewrite ESP1.
    all: eapply K; [exact MU| exact WM| exact MI| ].
    all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
    all: assert (EG : fst (InflateSync.syncsearch 0 (ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                       (Z.to_nat (bits / 8)))) = G)
           by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
               rewrite KG; reflexivity).
    all: rewrite EG.
    all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
           replace (Z.shiftr hold bits) with v
             by (rewrite Eh, !Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
    all: pose proof (ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
    all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.
  Lemma isync_drainA_k4_ok : isync_drainA_k 4.
  Proof.
    unfold isync_drainA_k.
    intros RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3
      x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31
      EN0 MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV
      RS RSS RF RFS K.
    cbv beta.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, FM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of, SHB in SZS, RSS, RFS, FSH.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVFB : 2147450880 <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HNF : Z.of_nat (length frame_shA) = 8) by reflexivity.
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVF := Z.shiftr F 3 + 2147450880) in *.
    assert (ESVF : id (SVF = Z.shiftr F 3 + 2147450880)) by reflexivity. clearbody SVF.
    pose proof (munch_refl [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the mode's shadow address, as the post states it *)
    assert (ESP1 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (symmetry; apply (shb_off S); [lia| lia| unfold id in ESVS; exact ESVS| lia| lia]).
    (* add s7,s5,8 ; srl a2,s7,3 ; add ra,a2,s10 ; lb a2,0(ra) ; bnez a2 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lw a3,0(s7) mode ; lui a2,4 ; addw a4,a2,-173 (SYNC) ; add a2,s5,156 ; beq a3,a4 *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia. zstep. zstep. zstep. zstep.
    if_cases KS; zify_cond KS.
    { (* in SYNC: straight to +0x37c *)
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_eq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      exact (conj CMD (conj CHB (conj CHV RHV))). }
    (* outside SYNC: lb a3,0(ra) ; bnez *)
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lui a4,4 ; add a3,s5,104 ; addi a4,a4,-193 ; srl t1,a3,3 ; addi a4,a4,20 ; sw a4,8(s5) (mode := SYNC) ;
       add t1,t1,s10 ; lb a4,0(t1) (bits' shadow) ; bnez *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13.
    sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* add a4,s5,96 ; srl t2,a4,3 ; add t2,t2,s10 ; lbu a5,0(t2) (hold's shadow) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    (* lwu a5,104(s5) bits ; ld a7,0(a4) hold ; andi t0,a5,7 ; srl a7,a7,t0 ; andi a5,a5,-8 ; sd a7,0(a4) ; beqz a5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_litI bits) by lia. rewrite ?(unsigned_lit bits) by lia. rewrite ?(land_m8I bits) by lia.
    if_cases KB0; zify_cond KB0.
    { (* bits < 8, nothing to drain (+0x358): lb a4,0(t1) ; bnez ; li a4,0 ; sw zero,0(a3) (bits := 0) ; then +0x368:
         have := 0 *)
      sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. zstep.
      zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. apply evtF_done.
      assert (B8 : bits < 8) by (clear - KB0 RBT; Z.div_mod_to_equations; lia).
      assert (EH : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                   = Z.shiftr hold bits).
      { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
        change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
        rewrite (Z.mod_small hold) by lia.
        change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
        rewrite (Z.mod_small bits) by lia. rewrite (Z.mod_small bits) by lia. reflexivity. }
      rewrite EH in CHB.
      rewrite ESP1.
      eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      replace (Z.to_nat (bits / 8)) with 0%nat by (rewrite Z.div_small by lia; reflexivity).
      cbn [ZiSyncLemP.drain_bytes InflateSync.syncsearch InflateSync.syncsearch_loop fst].
      refine (conj CMD (conj CHB (conj CHV _))). lia. }
    (* bits >= 8 (+0x274): lbu a7,0(t2) (hold's shadow) ; bnez ; ld t3,0(a4) ; add t0,s8,32 ; negw t4,a5 ;
       mv t5,t0 ; mv a5,t0 *)
    sh_rd SZS 12. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
    remember (F + 32) as FB eqn:EFB.
    assert (HBF : 0 <= FB /\ FB + 4 <= 2 ^ 64) by lia.
    (* the bit buffer's whole bytes: hold >> (bits & 7) *)
    assert (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land (bv_unsigned (zx32 (wz bits))) 7) 63)
                  = Z.shiftr hold (bits mod 8)).
    { rewrite (zx32_litI bits) by lia. rewrite (unsigned_lit bits) by lia.
      change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite (Z.mod_small hold) by lia.
      change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
      rewrite (Z.mod_small (bits mod 2 ^ 3)) by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
    rewrite EH8.
    remember (Z.shiftr hold (bits mod 8)) as h eqn:Eh.
    assert (HH : 0 <= h < 2 ^ 40).
    { rewrite Eh. pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as BM.
      assert (HB40 : hold < 2 ^ 40) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as PP.
      split; [apply Z.div_pos; lia|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia| lia]. }
    pose proof EN0 as EN. rewrite EN.
    dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    if_true. dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    if_true. dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    if_true. dround_a F SVF ESVF FSH. dround_b1. dround_b2.
    all: (if_false; zstep).
    (* +0x2d0: lbu a5,0(t2) (hold's shadow) ; bnez ; sd t3,0(a4) (hold := t3) ; lb a4,0(t1) (bits' shadow) ; bnez ;
       li a5,0 ; li a4,0 ; sw zero,0(a3) (bits := 0) ; li t1,4 *)
    all: (sh_rd SZS 12; zstep; zstep; if_false; zstep; sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
          zstep; if_false; zstep; zstep; zstep; zstep).
    (* +0x2f4: the buffer search over the n stored bytes, bl = drain_bytes h n *)
    all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
           assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
    all: lazymatch type of ENN with _ = ?n => set (bl := ZiSyncLemP.drain_bytes h n) end.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
           assert (BB : bytes_at psegs mm FB (to_bytes bl))
             by (unfold bl, to_bytes; cbn [ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                 apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                 eapply bytes_at_prefixI; exact CBUF);
           assert (BSH : shz psegs mm FB 4)
             by (rewrite EFB; apply (shz_frameI psegs mm F SVF); [lia| lia| unfold id in ESVF; exact ESVF| exact FSH]) end.
    all: assert (BLN : ZIface.zlength bl = Z.of_nat (Z.to_nat (bits / 8)))
           by (rewrite ENN; unfold bl; apply ZiSyncLemP.drain_bytes_len).
    all: rewrite ENN in BLN.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := FB) (BN := 4) (bl := bl) (j := 0) (g := 0);
      [ exact BB | apply ZiSyncLemP.drain_bytes_range | exact BSH | lia | lia
      | eapply rng_sub; [exact RF| lia| lia]
      | pose proof ESVF as E'; unfold id in E'; eapply rng_sub; [exact RFS| |];
        unfold shadow_of, SHB, nshz; rewrite E', EFB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        [Z.div_mod_to_equations; lia| rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia]
      | reflexivity | lia | lia | ] end.
    (* +0x368: srl a3,a2,3 ; add a3,a3,s10 ; lb a3,0(a3) (have's shadow) ; bnez ; sw a4,0(a2) (have := got) *)
    all: intros G N y14 y30 y31 KG.
    all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
          if_false; zstep; apply evtF_done).
    all: rewrite ESP1.
    all: eapply K; [exact MU| exact WM| exact MI| ].
    all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
    all: assert (EG : fst (InflateSync.syncsearch 0 (ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                       (Z.to_nat (bits / 8)))) = G)
           by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
               rewrite KG; reflexivity).
    all: rewrite EG.
    all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
           replace (Z.shiftr hold bits) with v
             by (rewrite Eh, !Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
    all: pose proof (ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
    all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  Lemma isync_drainA_ok : isync_drainA.
  Proof.
    unfold isync_drainA.
    intros RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31
      MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV RS RSS RF RFS K.
    assert (NN : bits / 8 = 0 \/ bits / 8 = 1 \/ bits / 8 = 2 \/ bits / 8 = 3 \/ bits / 8 = 4)
      by (clear - RBT; Z.div_mod_to_equations; lia).
    destruct NN as [E|[E|[E|[E|E]]]].
    - exact (isync_drainA_k0_ok RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 E MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV RS RSS RF RFS K).
    - exact (isync_drainA_k1_ok RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 E MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV RS RSS RF RFS K).
    - exact (isync_drainA_k2_ok RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 E MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV RS RSS RF RFS K).
    - exact (isync_drainA_k3_ok RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 E MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV RS RSS RF RFS K).
    - exact (isync_drainA_k4_ok RNG FR fc Q m S F mode bits hold have c0 c1 c2 c3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 E MI S16 SM S0 F64 FM F0 APSF CMD CHB CHV CBUF SZS FSH RMD RBT RHD RHV RS RSS RF RFS K).
  Qed.
End DrainA.



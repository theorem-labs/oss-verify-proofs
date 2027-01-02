(*           (           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         ,
   lps         ) of 11-15         D17b/DUA/Sp/A_flag.v (md5                                 ); names kept (   (c)); module paths by                  
   The cut edition (three lemmas, five tactics, no image address): no change beyond module paths. *)
(*        (                ),             Orig/ CUT EDITION r1 of DUA/Sp/A_flag.v for the ORIGINAL ASan image.
   The original has no function for the flag read (target_run inlines it), so the mover refuses the text.
   Made by                              from the laid text           its lines 1-21 and 24-79, VERBATIM except
   three Require lines, which name the Orig/ twins as the mover's twin of                 does.
   CUT: line 22 (the function's entry constant) and lines 81-310 (the function's post and its walk).
   KEPT: three lemmas and five tactics; none names an image address.
   r1 against r0 (3d302e9c): the Require of the model text DU/Sp/H_flag is DROPPED from line 15: only the cut
   walk used that model, and the kit compiles without it (          's term of          ). *)
(*           (ASan VM reads, family (a), r3             the footprint form,                        evtF over RNG, one
   rng premise per object the walk touches (its stack, the image, V and its shadow, the payload and its shadow), the r2
   walk replayed under FpKitA): dsl_flag on the set-16 dsl ASan image, the twin of             's
   dsl_flag_spec (its model: flag_val / flag_vmc / flag_ok, imported). The ASan body inlines dsl_u8 and checks the
   shadow of every V field it touches (bits / nbits at +576 / +580, pc at +16, frame_end at +32, prog at +0) and of
   the operand byte. Premises beyond U's: the shadow base cells (shbase_ok), V's 648 bytes with zero shadow (shz0),
   the payload addressable by its shadow (ShadowA.shz), V and the payload in client windows (LayoutA.amem_rng). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
(*            the 11-15 line also imported DUA/A_u16; nothing of this cut edition names A_u16 (its three lemmas and five
   tactics read ShadowA, Lib and Stdlib only), so the r2 text drops that import and does not wait for Tr2/A_u16 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* the partial-granule check (x & 7) < k, as blt sees it, from ShadowA.addr_ok *)
Lemma lts_land7 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8)) = x mod 8)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

(* lb of a shadow byte k (0 <= k < 128) leaves k *)
Lemma sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 -> Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(* a shadow address [Z.shiftr (x + c) 3] for a literal field offset c, as V's aligned granule base plus c / 8 *)
Ltac shr3_lit x c :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity).

(* the shadow address of V's field at literal offset c, as V's shadow base SV (an atom, ESV : id (SV = ...)) plus c / 8 *)
Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  shr3_lit x c;
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

(* the shadow facts at the end of a read helper's walk, back in the statement's form (the post's last three conjuncts) *)
Ltac shfin GOT SHV N81 SZV ESV r LAST SZU EPB :=
  split; [split; [exact GOT| exact SHV]|];
  split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|];
  exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU].

(* granule offset 0: the read facts' [B + 0] as the load's [B] *)
Ltac fix0 := repeat match goal with H : context [?b + 0] |- _ => rewrite Z.add_0_r in H end.

(* the read fact for V's shadow byte at granule k (V's 81 shadow bytes are zero) *)
Ltac vsh_rd SZV k :=
  lazymatch type of SZV with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) SZV
                  (nth_error_repeat (Z_to_bv 8 0) n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

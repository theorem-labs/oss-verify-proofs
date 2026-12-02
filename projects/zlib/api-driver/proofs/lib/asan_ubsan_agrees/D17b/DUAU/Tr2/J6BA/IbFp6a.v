(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template               (md5         ) with the patch list                         (1 patches). What changes: fp_img / fp_shimg hold the both image's length         (       ); fp_frame472's range is the frame below the save area, 504 bytes on the both image (IB_SAVE 608, the lowest save at 504: B:L122553); the lemma's NAME is kept because the arms cite it. shlo / shln / sh_rng_div / win_sh / win_sh_sub, which seat b2's texts cite, are untouched. *)
(* reloc14 2b269a90986702c6f8cf17fb5990ba5c *)
(* ZIB_A (g-residue,           ): J6BA's side of E1/SymEx2F.
   - symexF's fast-path access hook for a shadow byte whose address the walk holds as `shadow_of x` (a value loaded
     from the frame): rewrite it to the `x / 2 ^ 3 + SHB` form, then place it in an rng over `P / 2 ^ 3 + SHB` with the
     divisions as equations (symexF_acc_div).
   - IBFP v RNG: one rng per object an inflateBack arm touches, and per object's shadow (in the `P / 2 ^ 3 + SHB` form
     symexF places shadow bytes in), and the walks' premises drawn from it.
   - win_sh: the shadow of the 64-byte-aligned window around a range, which __asan_memcpy's region checks load
     (mmap-port's D6A/CalleeF6a.win_shad_rng with AsanEmbed.shad a = 0x7fff8000 + a >> 3 unfolded); IBFP has it for
     the window and the two input buffers, the ranges the STORED copy hands __asan_memcpy. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.

Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  end.

(** an object's shadow bytes, as an rng range *)
Definition shlo (P : Z) : Z := P / 2 ^ 3 + 2147450880.
Definition shln (P L : Z) : Z := (P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1.

(** IBFP states each shadow in the layer's form (                 item 6: shadow_of / nshz, as fpA does); the walks
    place shadow bytes in the `P / 2 ^ 3 + SHB` form above *)
Lemma sh_rng_div : forall RNG P L, rng RNG (shadow_of P) (Z.of_nat (nshz P L)) -> rng RNG (shlo P) (shln P L).
Proof.
  intros RNG P L H. unfold shlo, shln. rewrite ShadowSym.shadow_of_div in H. unfold nshz in H.
  rewrite !Z.shiftr_div_pow2 in H by lia. eapply rng_sub; [exact H | lia | lia].
Qed.

(** the shadow of the 64-byte-aligned window around [P, P + n) *)
Definition win_sh (RNG : footprint) (P n : Z) : Prop :=
  rng RNG (2147450880 + Z.shiftr (64 * (P / 64)) 3)
    (2147450880 + Z.shiftr (64 * ((P + n + 63) / 64)) 3 - (2147450880 + Z.shiftr (64 * (P / 64)) 3)).

Lemma win_sh_sub : forall RNG P L Q n, win_sh RNG P L -> P <= Q -> 0 <= n -> Q + n <= P + L -> win_sh RNG Q n.
Proof.
  unfold win_sh. intros RNG P L Q n H H1 H2 H3.
  assert (M1 : Z.shiftr (64 * (P / 64)) 3 <= Z.shiftr (64 * (Q / 64)) 3).
  { rewrite !Z.shiftr_div_pow2 by lia. apply Z.div_le_mono; [lia|].
    apply Z.mul_le_mono_nonneg_l; [lia|]. apply Z.div_le_mono; lia. }
  assert (M2 : Z.shiftr (64 * ((Q + n + 63) / 64)) 3 <= Z.shiftr (64 * ((P + L + 63) / 64)) 3).
  { rewrite !Z.shiftr_div_pow2 by lia. apply Z.div_le_mono; [lia|].
    apply Z.mul_le_mono_nonneg_l; [lia|]. apply Z.div_le_mono; lia. }
  revert H M1 M2.
  generalize (Z.shiftr (64 * (P / 64)) 3) (Z.shiftr (64 * (Q / 64)) 3) (Z.shiftr (64 * ((Q + n + 63) / 64)) 3)
    (Z.shiftr (64 * ((P + L + 63) / 64)) 3).
  intros a b c d H M1 M2. eapply rng_sub; [exact H | lia | lia].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Fp.
  Variable v : ibcv.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation ZP := (bc_ZP v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation CSP := (bc_CSP v). Local Abbreviation INP := (bc_INP v). Local Abbreviation INN := (bc_INN v).
  Local Abbreviation NIN := (bc_NIN v). Local Abbreviation NN := (bc_NN v).

  (** the objects an arm touches: the frame, `next`'s frame, the z_stream, the state block, the ctx, the window, the
      callees' stack; the two input buffers when non-empty; the image *)
  Definition ib_objs : list (Z * Z) :=
    [(FA, sp - FA); (NF, IB_NFR); (ZP, 112); (S, 7176); (CP, 48); (W, WN); (CSP - IB_CSTK, IB_CSTK)].

  Record IBFP (RNG : footprint) : Prop := IBF {
    fp_obj : forall P L, In (P, L) ib_objs -> rng RNG P L;
    fp_inp : 0 < INN -> rng RNG INP INN;
    fp_nin : 0 < NN -> rng RNG NIN NN;
    fp_img : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo);
    fp_sh : forall P L, (In (P, L) ib_objs \/ ((P, L) = (INP, INN) /\ 0 < INN) \/ ((P, L) = (NIN, NN) /\ 0 < NN)) ->
            rng RNG (shadow_of P) (Z.of_nat (nshz P L));
    fp_shimg : rng RNG (shadow_of AddrAU.img_lo) (Z.of_nat (nshz AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)));
    fp_wsh : win_sh RNG W WN;
    fp_wshi : 0 < INN -> win_sh RNG INP INN;
    fp_wshn : 0 < NN -> win_sh RNG NIN NN }.

  Section Draw.
    Variable RNG : footprint.
    Hypothesis FP : IBFP RNG.
    Hypothesis C : ibctx v.

    (* BOTH (b3 draft): the frame below the saves is [FA, FA + 504) (`sd s11,504(sp)` B:L122553); the name is kept *)
    Lemma fp_frame472 : rng RNG FA 504.
    Proof using FP C.
      pose proof (fa_of_bounds sp) as (Fa1 & Fa2). unfold IB_SAVE in *.
      apply (rng_sub RNG FA (sp - FA)); [apply (fp_obj _ FP); cbn; tauto | lia | lia].
    Qed.
    Lemma fp_nfslot : rng RNG (NF + 32) 8.
    Proof using FP.
      apply (rng_sub RNG NF IB_NFR); [apply (fp_obj _ FP); cbn; tauto | lia | unfold IB_NFR; lia].
    Qed.
    Lemma fp_S : rng RNG S 7176.
    Proof using FP. apply (fp_obj _ FP); cbn; tauto. Qed.
    Lemma fp_ZP : rng RNG ZP 112.
    Proof using FP. apply (fp_obj _ FP); cbn; tauto. Qed.
    Lemma fp_CP : rng RNG CP 48.
    Proof using FP. apply (fp_obj _ FP); cbn; tauto. Qed.
    Lemma fp_W : rng RNG W WN.
    Proof using FP. apply (fp_obj _ FP); cbn; tauto. Qed.
    Lemma fp_cstk : rng RNG (CSP - IB_CSTK) IB_CSTK.
    Proof using FP. apply (fp_obj _ FP); cbn; tauto. Qed.
    Lemma fp_cstk16 : rng RNG (CSP - 16) 16.
    Proof using FP C.
      pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
      apply (rng_sub RNG (CSP - IB_CSTK) IB_CSTK); [apply (fp_obj _ FP); cbn; tauto | unfold IB_CSTK; lia | lia].
    Qed.

    Lemma fp_shS : rng RNG (S / 2 ^ 3 + 2147450880) 897.
    Proof using FP C.
      pose proof (bx_S v C) as (CS1 & CS2 & CS3).
      pose proof (sh_rng_div RNG S 7176 (fp_sh _ FP S 7176 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia.
    Qed.
    Lemma fp_shZP : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
    Proof using FP C.
      pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
      pose proof (sh_rng_div RNG ZP 112 (fp_sh _ FP ZP 112 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((ZP + 112 - 1) / 2 ^ 3 - ZP / 2 ^ 3 + 1) with 14 in H; [exact H|].
      clear - CZ3. Z.div_mod_to_equations. lia.
    Qed.
    Lemma fp_shCP : rng RNG (CP / 2 ^ 3 + 2147450880) 6.
    Proof using FP C.
      pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
      pose proof (sh_rng_div RNG CP 48 (fp_sh _ FP CP 48 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((CP + 48 - 1) / 2 ^ 3 - CP / 2 ^ 3 + 1) with 6 in H; [exact H|].
      clear - CC3. Z.div_mod_to_equations. lia.
    Qed.
    Lemma fp_shNF : rng RNG ((NF + 32) / 2 ^ 3 + 2147450880) 1.
    Proof using FP C.
      pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
      pose proof (sh_rng_div RNG NF IB_NFR (fp_sh _ FP NF IB_NFR ltac:(left; cbn; tauto))) as H.
      unfold shlo, shln, IB_NFR in H.
      apply (rng_sub RNG _ _ _ _ H); clear - CNF1 CNF3; Z.div_mod_to_equations; lia.
    Qed.
    Lemma fp_shW : rng RNG (W / 2 ^ 3 + 2147450880) ((W + WN - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
    Proof using FP. exact (sh_rng_div RNG W WN (fp_sh _ FP W WN ltac:(left; cbn; tauto))). Qed.
    Lemma fp_shINP : 0 < INN -> rng RNG (INP / 2 ^ 3 + 2147450880) ((INP + INN - 1) / 2 ^ 3 - INP / 2 ^ 3 + 1).
    Proof using FP.
      intros H. exact (sh_rng_div RNG INP INN (fp_sh _ FP INP INN ltac:(right; left; split; [reflexivity | exact H]))).
    Qed.
    Lemma fp_shNIN : 0 < NN -> rng RNG (NIN / 2 ^ 3 + 2147450880) ((NIN + NN - 1) / 2 ^ 3 - NIN / 2 ^ 3 + 1).
    Proof using FP.
      intros H. exact (sh_rng_div RNG NIN NN (fp_sh _ FP NIN NN ltac:(right; right; split; [reflexivity | exact H]))).
    Qed.
  End Draw.
End Fp.
End FXG.

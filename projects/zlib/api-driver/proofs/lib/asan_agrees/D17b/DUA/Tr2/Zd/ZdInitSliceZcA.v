(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitSliceZcA.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (zc item 3, deflateInit2_ at zlib's own hooks): the z_stream's slice facts (ZdStmtA.slice_okA, which
   deflateReset's walk takes) at deflateInit2_'s tail, from the slice at the call's entry, when the z_stream lies in a
   fake frame (compress2's): the frame is 64-aligned and a multiple of 64 long (HFKB at the instance), so each range's
   64-aligned ASan window lies in the frame, whose shadow is a client address the call keeps writable; its zero shadow
   is the chain's own fact. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Section Slice.
Context {rc : runConstT}.

Lemma slice_keep_fakeZ : forall RNG RNG' (m m' : mem) F0 FN A k,
  ZdStmtA.slice_okA RNG m A k -> ITreeAU2.fp_le RNG RNG' -> shz0 psegs m' A k ->
  F0 mod 64 = 0 -> FN mod 64 = 0 -> F0 <= A -> A + k <= F0 + FN -> 0 <= F0 -> F0 + FN <= 2 ^ 47 ->
  (forall x, F0 <= x < F0 + FN ->
     wview psegs m (Mem.wa (shadow_of x)) <> None -> wview psegs m' (Mem.wa (shadow_of x)) <> None) ->
  ZdStmtA.slice_okA RNG' m' A k.
Proof.
  intros RNG RNG' m m' F0 FN A k SL LE SZ' F64 N64 L1 L2 F0p T KW P n H1 H2 H3.
  destruct (SL P n H1 H2 H3) as (SZ & (AM & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RG & WS).
  assert (E : forall a, shadow_of (8 * (a - SHB)) = a).
  { intros a. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia. }
  split; [|split; [|split]].
  - apply (shz0_shz psegs m' P n); [lia | exact H3 |].
    exact (ShadowKitA.shz0_sub psegs m' A k P n ltac:(lia) H1 H3 H2 ltac:(lia) SZ').
  - split; [exact AM|]. split; [exact NB|].
    exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
    split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|].
    split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|].
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    unfold ShadowWrA.shw, Mem.wr_at in SW |- *. destruct SW as (W0 & W1 & W).
    assert (WB : F0 <= 64 * (P / 64) /\ 64 * ((P + n + 63) / 64) <= F0 + FN
                 /\ RLO <= 64 * (P / 64) /\ 64 * ((P + n + 63) / 64) <= RHI).
    { clear - F64 N64 L1 L2 H1 H2 H3 R1 R2 R3 R4. Z.div_mod_to_equations. lia. }
    destruct WB as (WB1 & WB2 & WB3 & WB4).
    unfold nshz, shadow_of in W0, W1, W |- *.
    rewrite !Z.shiftr_div_pow2 in W0 by lia. rewrite !Z.shiftr_div_pow2 in W1 by lia.
    rewrite !Z.shiftr_div_pow2 in W by lia. rewrite !Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8 in W0, W1, W |- *.
    rewrite Z2Nat.id in W1, W by (clear - R3 R4 H3; Z.div_mod_to_equations; lia).
    rewrite Z2Nat.id by (clear - H3; Z.div_mod_to_equations; lia).
    assert (PB : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
    split; [unfold SHB; clear - PB WB1 WB2 F0p T; Z.div_mod_to_equations; lia|].
    split; [unfold SHB; clear - PB WB1 WB2 F0p T; Z.div_mod_to_equations; lia|].
    intros i Hi.
    set (a := 64 * (P / 64) / 8 + SHB + i) in *.
    assert (Ea : shadow_of (8 * (a - SHB)) = a) by exact (E a).
    unfold shadow_of in Ea. rewrite Z.shiftr_div_pow2 in Ea by lia. change (2 ^ 3) with 8 in Ea.
    assert (XB : F0 <= 8 * (a - SHB) < F0 + FN).
    { subst a. clear - Hi WB1 WB2 F64 N64. Z.div_mod_to_equations. lia. }
    assert (WM : wview psegs m (wa a) <> None).
    { replace a with (RLO / 8 + SHB + (a - (RLO / 8 + SHB))) by lia. apply W.
      subst a. clear - Hi WB3 WB4 R1 R2. Z.div_mod_to_equations. lia. }
    pose proof (KW (8 * (a - SHB)) XB) as K2.
    unfold shadow_of in K2. rewrite Z.shiftr_div_pow2 in K2 by lia. change (2 ^ 3) with 8 in K2.
    rewrite Ea in K2. exact (K2 WM).
  - exact (ITreeAU2.rng_fp_le _ _ _ _ LE RG).
  - unfold CalleeF6a.win_shad_rng in *. exact (ITreeAU2.rng_fp_le _ _ _ _ LE WS).
Qed.

End Slice.

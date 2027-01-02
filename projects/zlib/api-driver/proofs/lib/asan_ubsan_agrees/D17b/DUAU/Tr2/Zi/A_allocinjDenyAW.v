(*            (shared C5               , rules                ):                                    ,                 11-15 text                                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   EDITS (             ,                     ): the tramp_alloc statics are AddrAU.d_tramp_* (as            's             row); absolute 11-15 addresses in comments dropped (each comment names its function).
   SPEED (             ,                      ,     proof only): the green ASan template's two edits (its l.124-126 / l.136-137): BX stated by lia; NCX's mlia over n's range (my round b2: 2.41 / 3.63 s user).
   RETARGET (             ; retarget_r5 of the r14 bundle,                 +               ): the 11-15 image range in                     's rng premise is the AU image's, by name: start AddrAU.img_lo, length AddrAU.img_hi - AddrAU.img_lo (a value-only statement change). *)
(* BOTH-image text Both/DUA/Zi/A_allocinjDenyAW.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the WALK part of the both twin of
   DUA/Zi/A_allocinjDenyA.v under the split by name, NOT built, NOT a delivery. THE WALK IS THE ASan TEMPLATE's, word
   for word but the both module paths: the both                (both listing l.137512-      , 25 instructions) is
   instruction for instruction the ASan image's (ASan listing l.136882-      ):             carries no check of
   either sanitizer; its two globals are read by name (AddrAU.d_tramp_armed, AddrAU.d_tramp_ext).
   The comment below is the ASan template's: its addresses are an older ASan image's. *)
(* pc-inflate (ASan (B), the hooks):                on the set-16 dsl ASan image (its entry, 25 insns, a leaf with no
   shadow checks: its statics are packed locals of            ), in the footprint form:               's
                       replayed through FpKitA. The body has U's shape instruction for instruction
   (asanB/A-aefdeny.s), so the walk and its arithmetic lemmas are U's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ZBridge SysStep Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
(* b5: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_allocinjDenyA.

(* b5: the template's proof tactic (Local in the non-walk part, so it does not come through its Require) *)
(** a branch on a literal condition (the armed byte just loaded) *)
Local Ltac ifF_lit :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.


Section DenyA.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Lemma aef_alloc_deny_specA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits n : Z) (ext : list Z) (rest : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK + 4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 bits); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 n)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength ext))] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4096 (map (Z_to_bv 8) ext ++ rest)] ->
  0 <= bits < 2^32 -> 0 <= n < 2^32 -> Forall (fun e => 0 <= e < 256) ext ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_allocinjDenyA.aef_deny_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bits n ext m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.paef_deny_entry) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros until rest. intros AR NC EL EXT HB HN HE MI RIMG.
  unfold paef_deny_entry, PAEF_BLOCK, PAEF_EXT in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrAU.d_tramp_bits32 in NC by reflexivity end.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrAU.d_tramp_ext_len in EL by reflexivity end.
  pose proof (munch_refl [(AddrAU.d_tramp_armed + 8, AddrAU.d_tramp_armed + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (*     (          ; carried from the ASan template): the 11-15 text took BX from rw_cells_bound and normalised it with
     cbn [cells_size csize Nat.add] (2.3 s u: the unary 4096 + 0); BX is used only as a fact for lia, so it is stated here
     directly, in the same shape *)
  assert (BX : (0 <= AddrAU.d_tramp_ext /\ AddrAU.d_tramp_ext + Z.of_nat 4096 <= 2^64)%Z) by lia.
  assert (LX : length (map (Z_to_bv 8) ext ++ rest) = 4096%nat) by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn in W; tauto).
  rewrite length_app, length_map in LX.
  (* the post's counter cell, whichever exit *)
  assert (NCX : forall m', rw_cells psegs m' AddrAU.d_tramp_bits32
                            [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 n)) + 1))] ->
                          rw_cells psegs m' (AddrAU.d_tramp_armed + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))]).
  { intros m' H. apply (rw_cells_C4_eq psegs m' _ [C4 (Z_to_bv 64 bits)] (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 n)) + 1))); [| exact H].
    unfold sx32. rewrite (unsigned_lit n) by lia. rewrite !Z_to_bv_unsigned, DslBytes.m32_mod. unfold DslBytes.two32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
    (*     (2) (          ; carried from the ASan template): the 11-15 text ran mlia over the whole context here (3.9 s u);
       it needs only n's range *)
    clear - HN. ZBridge.mlia. }
  zstep. zstep. zstep. zstep. ifF_lit.
  zstep. zstep. zstep. zstep.
  zstep. if_cases K; zify_cond K.
  - (* 32 <= i: the extension bytes *)
    apply (proj1 (sx32_u32_gt31A n HN)) in K.
    zstep. zstep. zstep. rewrite (aef_kexprA n) by lia.
    set (k := (n - 32) / 8) in *. assert (HK : 0 <= k < 2^29) by (subst k; ZBridge.mlia).
    assert (ABIT : DslState.aef_bit bits ext n = if (Z.to_N k <? DslBytes.lengthN ext)%N then Z.testbit (DslBytes.nthN (Z.to_N k) ext 0) (n mod 8) else false).
    { unfold DslState.aef_bit. replace (n <? 32) with false by (symmetry; apply Z.ltb_ge; lia). cbv zeta. fold k.
      replace ((n - 32) mod 8) with (n mod 8) by ZBridge.mlia. reflexivity. }
    zstep. if_cases K2; zify_cond K2.
    + (* k >= ext_len: return 0 *)
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      zstep. zstep.
      rewrite KitFacts.lengthN_length in ABIT. replace (Z.to_N k <? N.of_nat (length ext))%N with false in ABIT by (symmetry; apply N.ltb_ge; lia).
      unfold aef_deny_postA, PAEF_BLOCK. rewrite ABIT. cbn [Z.b2z]. finish2. all: try eassumption. apply NCX; assumption.
    + (* k < ext_len: read ext[k] *)
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      zstep. zstep.
      replace (Z_to_bv 64 (AddrAU.d_tramp_ext + k) : word) with (wa (AddrAU.d_tramp_ext + k)) by reflexivity.
      pose proof (rw_cells_bytes_at _ _ _ _ EXT) as BA. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      assert (RD : ov_read_bytes psegs m0 (wa (AddrAU.d_tramp_ext + k)) 1 = Some [Z_to_bv 8 (znth ext k)]).
      { rewrite (bytes_at_read psegs m0 AddrAU.d_tramp_ext _ k 1 BA) by (rewrite ?length_app, ?length_map; lia).
        f_equal. rewrite skipn_app. rewrite skipn_map. rewrite firstn_app. rewrite length_map, length_skipn, length_map.
        replace (1 - (length ext - Z.to_nat k))%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r.
        unfold znth. destruct (Z.ltb_spec k 0); [lia|].
        destruct (skipn (Z.to_nat k) ext) as [|c tl] eqn:E.
        - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
        - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat k)), <- (nth_skipn _ ext 0 0%Z), E. reflexivity. }
      assert (CR : 0 <= znth ext k < 256).
      { unfold znth. destruct (Z.ltb_spec k 0); [lia|]. apply (proj1 (List.Forall_forall _ _) HE). apply nth_In. lia. }
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (aef_val_hiA (znth ext k) n CR HN).
      rewrite KitFacts.lengthN_length, KitFacts.nthN_nth in ABIT.
      replace (Z.to_N k <? N.of_nat (length ext))%N with true in ABIT by (symmetry; apply N.ltb_lt; lia).
      replace (nth (N.to_nat (Z.to_N k)) ext 0) with (znth ext k) in ABIT by (unfold znth; destruct (Z.ltb_spec k 0); [lia|]; rewrite Z_N_nat; reflexivity).
      unfold aef_deny_postA, PAEF_BLOCK. rewrite ABIT. finish2. all: try eassumption. apply NCX; assumption.
  - (* i < 32: the 32-bit word *)
    assert (K' : n < 32) by (destruct (Z.lt_ge_cases n 32) as [L|L]; [exact L | exfalso; pose proof (proj2 (sx32_u32_gt31A n HN) L); lia]).
    zstep. zstep. zstep. zstep. zstep.
    rewrite (aef_val_loA bits n HB ltac:(lia)).
    unfold aef_deny_postA, PAEF_BLOCK. unfold DslState.aef_bit. replace (n <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
    finish2. all: try eassumption. apply NCX; assumption.
Qed.

End DenyA.

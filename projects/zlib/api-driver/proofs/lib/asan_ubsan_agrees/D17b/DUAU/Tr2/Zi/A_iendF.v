(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_iendF.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both RE-WALK of DUA/Zi/A_iendF.v, NOT built,
   NOT a delivery. Made by                     (rules                      ) from the ASan walk, each change one
   difference of the both listing (inflateEnd, B l.120158-      ) from the ASan listing:
   - the prologue saves SEVEN registers (no s6): `do 7 zstep`; the epilogue restores seven: `do 8 zstep`;
   - four trap checks the ASan code does not have (and x,7 ; bnez -> unimp on strm and on the state, twice; beqz ->
     unimp on the state's second read): closed by lia from `Z.land pv 7 = 0`, `Z.land S 7 = 0` (USpTac.land7_mod8 on
     aieA_geo's `pv mod 8 = 0`, `S mod 8 = 0`) and `0 < S`;
   - the window's zfree call is `ld a2 ; ld a0 ; jalr a2` (ASan: five instructions with `mv s6,a0`);
   - back from the window's free there is no `mv a0,s6`: the zfree field is read through s1.
   The comment below is the ASan template's. *)
(* pc-inflate (ASan (B),                      item 2): the walk of DUA/Zi/A_iendStmt's statements, inflateEnd on the
   set-16 dsl ASan image in the footprint form, with its shadow checks (A_updwinF's recipe: the shadow blocks at atom
   bases, sh_rd for each checked read).
   Release path (          ,               ): aieA_zfs_ok destructs aieA_fpz (four ranges). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                      (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** shadow(a) = the atom base X + k, for a in granule k of the 8-aligned base B; X = shadow(B) *)
Lemma shb_off : forall B X a k, B mod 8 = 0 -> 0 <= B -> X = Z.shiftr B 3 + 2147450880 -> 0 <= k ->
  B + 8 * k <= a < B + 8 * k + 8 -> Z.shiftr a 3 + 2147450880 = X + k.
Proof.
  intros B X a k HB B0 EX K0 HA. subst X. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(** inflateStateCheck's mode test, `(unsigned)(mode - HEAD) > SYNC - HEAD`, as compiled (lw; addw -16180) *)
Lemma mode_chk : forall mode, 16180 <= mode <= 16211 ->
  bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 mode)) + 18446744073709535436) = mode - 16180.
Proof.
  intros mode H. unfold sx32. rewrite (unsigned_lit mode) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

Lemma aieA_zfs_ok : aieA_zfs.
Proof.
  unfold aieA_zfs.
  intros RNG F fc sp lo pv S Q m jk x1 x8 x9 x18 x19 x20 x21
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR WS SZP K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).   (* release path: aieA_fpz, no state range *)
  unfold A_IE_RA_S, aieA_frame in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  unfold shz0 in SZP. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= pv + 56 \/ pv + 88 <= Z.shiftr (pv + 56) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  pose proof (munch_refl [(pv + 56, pv + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lbu a0,0(s4) = shadow(pv + 56) ; bnez ; li a1,0 ; sd zero -> strm->state ; mv a0,a1 *)
  replace SVP with (SVP + 0) by lia. sh_rd SZP 0.
  zstep. zstep. if_false.
  zstep. zstep. zstep.
  (* both: the 7 restores ; add sp ; ret *)
  do 8 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  assert (SZP1 : shz0 psegs m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  match goal with |- context [Z_to_bv 64 (?a + 64)] => replace (a + 64) with sp by lia end.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact WS | exact SZP1].
Qed.

Lemma aieA_zfw_ok : aieA_zfw.
Proof.
  unfold aieA_zfw.
  intros RNG F fc sp lo pv S Q m zah zfh opq
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP MI ZS SZP ZF ZF2 ZO K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA) as _.
  unfold A_IE_RA_W, A_IE_RA_S, aie_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold shz0 in SZP. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  (* both: no `mv a0,s6`. lbu a0,0(s5) = shadow(pv + 72) ; bnez *)
  sh_atx ESVP SVP (pv + 56) (pv + 72) 2. sh_rd SZP 2. zstep. zstep. if_false.
  (* srl a1,s2,3 ; add a1,a1,s3 ; lbu shadow(pv + 80) ; bnez *)
  zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 80) 3. sh_rd SZP 3. zstep. zstep. if_false.
  (* lbu a1,0(s4) = shadow(pv + 56) ; bnez *)
  replace SVP with (SVP + 0) by lia. sh_rd SZP 0. zstep. zstep. if_false.
  (* both: ld a2,0(s1) = zfree ; ld a1,0(s0) = state ; ld a0,0(s2) = opaque ; jalr a2 *)
  zstep. zstep. zstep. zstep.
  rewrite ret_pc_even by lia.
  rewrite ?Z.add_0_r.
  replace (SVP + 2) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off (pv + 56)); [lia | lia | exact E' | lia | lia]).
  unfold id in ESVP. rewrite ESVP.
  eapply K.
Qed.

Lemma aieA_enterW_ok : aieA_enterW.
Proof.
  unfold aieA_enterW.
  intros RNG F fc sp lo pv S Q m zah zfh opq mode W
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC WC SZP SZS ZA ZF ZF2 ZO MR WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IE, A_IE_RA_W, aieA_frame, aie_strm, IE_HEAD, IE_SYNC in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 96) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP. change (Z.to_nat (96 / 8)) with 12%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 12 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 12)) = 12) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 96 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* both: the facts the four trap checks close on (UBSan: `strm & 7`, `state & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  (* PROLOGUE (both): the frame, the 7 saves, li a1,-2 ; beqz a0 ; and a2,a0,7 ; bnez -> unimp *)
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 64%nat ST. do 2 zstep. do 2 zstep. do 2 zstep. zstep.   (*                 the 7 saves in 4 sentences (do 7 = 3.7 s u) *)
  zstep. zstep. brF_f K0. clear K0.
  zstep. zstep. brF_f KA. clear KA.
  (* auipc ; ld GOT ; ld s3 = SHB ; add a2,a0,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 64) 1. sh_rd SZP 1.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add s1,a0,72 ; srl s5 ; add s5 ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 72) 2. sh_rd SZP 2.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add s0,a0,56 ; srl s4 ; add s4 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. replace (Z.shiftr (pv + 56) 3 + 2147450880) with (SVP + 0)
    by (unfold id in ESVP; rewrite ESVP; lia). sh_rd SZP 0.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* both: and a3,a2,7 ; bnez -> unimp (the state is 8-aligned) *)
  zstep. zstep. brF_f KB. clear KB.
  (* srl a3,a2,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a3,a0 *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  (* add a2,a2,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw mode ; lui ; addi ; addw ; li 31 ; bltu *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  (* lbu a1,0(s4) ; bnez ; ld a1 = state ; add a1,88 ; srl ; add ; lbu shadow(S + 88) ; bnez ; ld window ; add s2,a0,80 *)
  zstep. zstep. if_false. zstep.
  (* both: beqz a1 -> unimp (the state re-read is non-NULL) ; and a2,a1,7 ; bnez -> unimp *)
  zstep. brF_f KC. clear KC. zstep. zstep. brF_f KD. clear KD.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11.
  zstep. zstep. if_false. zstep. zstep.
  (* beqz a1 (W <> 0) ; lbu shadow(pv + 72) via s5 ; bnez ; srl a2,s2,3 ; add ; lbu shadow(pv + 80) ; bnez *)
  zstep. brF_f K6. clear K6. zstep. zstep. if_false.
  zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 80) 3. sh_rd SZP 3. zstep. zstep. if_false.
  (* both: ld a2 = zfree ; ld a0 = opaque ; jalr a2 *)
  zstep. zstep. zstep.
  rewrite ret_pc_even by lia.
  (* FOLD *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm (pv + 56) 32)
      by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegs mm S 96)
      by (unfold shz0; rewrite (nshz_al S 96) by (Z.div_mod_to_equations; lia); change (Z.to_nat (96 / 8)) with 12%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    pose proof (rt_cellsA_munch _ _ m mm RT MU ltac:(lia)) as RT1
  end.
  replace (SVP + 2) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off (pv + 56)); [lia | lia | exact E' | lia | lia]).
  rewrite ?Z.add_0_r. unfold id in ESVP. rewrite ESVP.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SC | exact WC
            | exact SZP1 | exact SZS1].
Qed.

Lemma aieA_enter0_ok : aieA_enter0.
Proof.
  unfold aieA_enter0.
  intros RNG F fc sp lo pv S Q m zah zfh opq mode
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC WC SZP SZS ZA ZF ZF2 ZO MR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IE, A_IE_RA_S, aieA_frame, aie_strm, IE_HEAD, IE_SYNC in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 96) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP. change (Z.to_nat (96 / 8)) with 12%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 12 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 12)) = 12) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 96 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* both: the facts the four trap checks close on (UBSan: `strm & 7`, `state & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  (* PROLOGUE and inflateStateCheck: enterW's walk *)
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 64%nat ST. do 2 zstep. do 2 zstep. do 2 zstep. zstep.   (*                 the 7 saves in 4 sentences (do 7 = 3.7 s u) *)
  zstep. zstep. brF_f K0. clear K0.
  zstep. zstep. brF_f KA. clear KA.
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 64) 1. sh_rd SZP 1.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 72) 2. sh_rd SZP 2.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. replace (Z.shiftr (pv + 56) 3 + 2147450880) with (SVP + 0)
    by (unfold id in ESVP; rewrite ESVP; lia). sh_rd SZP 0.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* both: and a3,a2,7 ; bnez -> unimp (the state is 8-aligned) *)
  zstep. zstep. brF_f KB. clear KB.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  zstep. zstep. if_false. zstep.
  (* both: beqz a1 -> unimp (the state re-read is non-NULL) ; and a2,a1,7 ; bnez -> unimp *)
  zstep. brF_f KC. clear KC. zstep. zstep. brF_f KD. clear KD.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11.
  zstep. zstep. if_false. zstep. zstep.
  (* beqz a1 (window = 0): taken, to +0x138 *)
  zstep. brF_t K6. clear K6.
  (* lbu shadow(pv + 72) via s5 ; bnez ; srl a1,s2,3 ; add ; lbu shadow(pv + 80) ; bnez ; lbu shadow(pv + 56) via s4 ;
     bnez *)
  zstep. zstep. if_false.
  zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 80) 3. sh_rd SZP 3. zstep. zstep. if_false.
  zstep. zstep. if_false.
  (* ld a2 = zfree ; ld a0 = opaque ; ld a1 = state ; jalr a2 *)
  zstep. zstep. zstep. zstep.
  rewrite ret_pc_even by lia.
  (* FOLD *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm (pv + 56) 32)
      by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegs mm S 96)
      by (unfold shz0; rewrite (nshz_al S 96) by (Z.div_mod_to_equations; lia); change (Z.to_nat (96 / 8)) with 12%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    pose proof (rt_cellsA_munch _ _ m mm RT MU ltac:(lia)) as RT1
  end.
  replace (SVP + 2) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off (pv + 56)); [lia | lia | exact E' | lia | lia]).
  rewrite ?Z.add_0_r. unfold id in ESVP. rewrite ESVP.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SC | exact WC
            | exact SZP1 | exact SZS1].
Qed.

End Walk.

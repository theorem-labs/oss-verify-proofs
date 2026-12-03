(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AHnrW to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_rip.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AKit RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import F_apoison.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require F_ammap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require AModelFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Import APoisonStk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



Local Definition hidP (P : Prop) : Prop := P.
Arguments hidP : simpl never.
Local Ltac hideP H := let T := type of H in change (hidP T) in H.
Local Ltac unhideP H := unfold hidP in H.

Section CANSEC1. Context {rc : runConstT}.

 
Definition pus_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma pus_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> ATOP <= lo ->
  ro_cells asegs m AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1 [C8 (Z_to_bv 64 1)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (pus_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan22PlatformUnpoisonStacksEv) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros MI ST LO KLO G90 RI RSTK.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  atop_facts. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 16%nat ST.
  do 3 zstep. do 3 zstep. if_true.
  do 5 zstep. release_frame FR ST (bv_unsigned sp). finish.
Qed.



Definition gct_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (T lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma gct_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo ATSDv CTX T : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> ATOP <= lo ->
  rw_cells asegs m AddrA.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells asegs m AddrA.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m (bv_unsigned tp + -88) [C8 (Z_to_bv 64 ATSDv)] ->
  rw_cells asegs m ATSDv [C8 (Z_to_bv 64 CTX)] -> rw_cells asegs m (CTX + 152) [C8 (Z_to_bv 64 T)] ->
  4096 <= CTX -> CTX + 160 <= ATOP -> 0 <= ATSDv -> ATSDv + 8 <= ATOP -> 0 <= T < 2^64 ->
  88 <= bv_unsigned tp -> bv_unsigned tp <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned tp + -88) 8 -> rng RNG ATSDv 8 -> rng RNG (CTX + 152) 8 ->
  evtF asegs RNG (gct_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc T lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros until T. intros MI ST LO KLO TK1 TK2 TP88 TS CT C0 C1' A0 A1 T0 TP0 TP1 RI RSTK RTP RATSD RCT.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  atop_facts. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 8%nat ST.
  do 3 zstep.
  do 4 zstep. if_false.
  do 7 zstep.
  change (bv_unsigned (sx32 (Z_to_bv 64 0))) with 0%Z. rewrite ?Z.shiftl_0_l, ?Zmod_0_l, ?Z.shiftr_0_l, ?Z.add_0_r.
  do 2 zstep.
  zstep. try (if_cases K; zify_cond K; [exfalso; lia|]).
  do 4 zstep. release_frame FR ST (bv_unsigned sp). finish.
Qed.

 
Definition XV : Z := 0xaaaaaaaaaaaaaaaa.    

 
Definition hnr_bot (spz : Z) : Z := (spz - 4160) - (spz - 4160) mod 4096.



Definition ahnr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B SIZE FS NG lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (shad B, shad B + shlen SIZE); (NG, NG + 1)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (shad B) [CB (Z.to_nat (shlen SIZE)) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen SIZE)))]
    /\ (FS < 2 /\ rw_cells asegs m' NG [C1 (Z_to_bv 8 0)] \/ 2 <= FS /\ rw_cells asegs m' NG [C1 (Z_to_bv 8 1)]).

Lemma ahnr_body : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : word -> option byte) (lo ATSDv CTX T TOP BOT FS NG B : Z) (junk : list byte),
  B = hnr_bot (bv_unsigned sp) ->
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 -> ATOP <= lo ->
  rt_inited m ->
  ro_cells asegs m AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1 [C8 (Z_to_bv 64 1)] -> ro_cells asegs m AddrA.a___asan_handle_no_return_1 [C8 (Z_to_bv 64 XV)] ->
  rw_cells asegs m AddrA.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells asegs m AddrA.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m (bv_unsigned tp + -88) [C8 (Z_to_bv 64 ATSDv)] ->
  rw_cells asegs m ATSDv [C8 (Z_to_bv 64 CTX)] -> rw_cells asegs m (CTX + 152) [C8 (Z_to_bv 64 T)] ->
  rw_cells asegs m AddrA.a___asan_handle_no_return_2 [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer14PageSizeCachedE)] -> rw_cells asegs m AddrA.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m T [C8 (Z_to_bv 64 CTX); C8 (Z_to_bv 64 TOP); C8 (Z_to_bv 64 BOT)] ->
  rw_cells asegs m (T + 40) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (T + 72) [C8 (Z_to_bv 64 FS)] ->
  (FS = 0 \/ (2 <= FS /\ NG = FS + 96)) -> rw_cells asegs m NG [C1 (Z_to_bv 8 0)] ->
  poison_cells m ->
  rw_cells asegs m (shad B) [CB (Z.to_nat (shlen (TOP - B))) junk] ->
   
  0 <= BOT -> BOT < TOP -> TOP mod 4096 = 0 -> TOP <= 2^47 -> ATOP + 8 <= B -> bv_unsigned sp <= TOP -> TOP - B <= 2^26 ->
   
  4096 <= CTX -> CTX + 160 <= ATOP -> (CTX + 160 <= KLS \/ (addr! LibA.Shadow.KHIGH) <= CTX) ->
  4096 <= T -> T + 80 <= ATOP -> (T + 80 <= KLS \/ (addr! LibA.Shadow.KHIGH) <= T) ->
  AddrA.img_hi <= NG -> NG + 1 <= ATOP -> (NG + 1 <= KLS \/ (addr! LibA.Shadow.KHIGH) <= NG) ->
  AddrA.img_lo <= ATSDv -> ATSDv + 8 <= AIMG_HI -> AddrA.img_lo + 88 <= bv_unsigned tp -> bv_unsigned tp <= AIMG_HI ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned tp + -88) 8 -> rng RNG ATSDv 8 -> rng RNG (CTX + 152) 8 -> rng RNG T 80 ->
  rng RNG NG 1 -> rng RNG (shad B) (shlen (TOP - B)) ->
  evtF asegs RNG (ahnr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B (TOP - B) FS NG lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f___asan_handle_no_return) fc None m (seg_rom asegs)).
Proof.
  intros until junk.
  intros EB MI ST LO KLO INI G90 X10 TK1 TK2 TP88 TS CT PG1 PG2 TH1 TH2 TH3 FSC NGC PC SHW
         G0 G1 G2 G3 G4 G5 G6 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 RI RSTK RTP RATSD RCT RT RNG1 RSH.
  pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp); (shad B, shad B + shlen (TOP - B)); (NG, NG + 1)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  atop_facts. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  unfold KLS, AIMG_HI in *.
  hideP L3. hideP L6. hideP L9. hideP FSC.    
   
  assert (SHB : shad B = (addr! LibA.Shadow.KLOW) + B / 8 /\ shlen (TOP - B) = (TOP - B) / 8).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; reflexivity. }
   
  assert (BB : B <= bv_unsigned sp - 4160 /\ bv_unsigned sp - 8256 < B /\ B mod 4096 = 0)
    by (rewrite EB; unfold hnr_bot; Z.div_mod_to_equations; lia).
  assert (SHR : (addr! (shad LibA.Shadow.KHIGH)) <= shad B /\ shad B + shlen (TOP - B) <= (addr! LibA.Shadow.KHIGH) /\ 0 <= shlen (TOP - B)).
  { destruct SHB as [-> ->]. Z.div_mod_to_equations. lia. }
  pose proof ST as ST0.
  carve_frame 56%nat ST0.
  destruct (stk_split _ _ lo (bv_unsigned sp + -80) (bv_unsigned sp + -56) ST0 ltac:(lia)) as [ST1 STP]. clear ST0.
   
  do 6 zstep.
  zstep. zstep. zstep. rewrite ?sxb_lit by lia.
  do 3 zstep. first [if_false | (if_cases K0; zify_cond K0; [exfalso; lia|])].
   
  zstep.
  call_sp pus_spec.
  all: try eassumption.
  all: try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  zstep. first [if_false | (if_cases K1; zify_cond K1; [exfalso; lia|])].
   
  do 4 zstep.
   
  zstep.
  call_sp (gct_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ATSDv CTX T).
  all: try eassumption.
  all: try lia.
  all: try eassumption; try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  zstep. if_cases K2; zify_cond K2. { exfalso. lia. }
   
  do 4 zstep. first [if_true | (if_cases K3; zify_cond K3; [|exfalso; lia])].
   
  zstep. zstep. rewrite ?sxb_lit by lia.
  zstep. zstep. first [if_true | (if_cases K4; zify_cond K4; [|exfalso; lia])].
  do 6 zstep.
   
  do 8 zstep.
   
  replace (BOT <? TOP) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  change ((0 - 1) mod 18446744073709551616) with 18446744073709551615.
  rewrite land_ones_l by lia.
  rewrite F_ammap.land_align4096 by lia.
  replace (bv_unsigned sp + -64 - 4096 - (bv_unsigned sp + -64 - 4096) mod 4096) with B
    by (rewrite EB; unfold hnr_bot; replace (bv_unsigned sp + -64 - 4096) with (bv_unsigned sp - 4160) by lia; reflexivity).
   
  do 2 zstep.
  zstep. if_cases K5; zify_cond K5; [| exfalso; try rewrite Z.mod_small in K5 by lia; lia].
  do 6 zstep.
   
  replace (Z.land (TOP - B + 7) 268435448) with (TOP - B).
  2:{ change 268435448 with (281474976710648 mod 2 ^ 28).
      rewrite Bytes.land_mod_pow2_r by lia. rewrite AModelFacts.land_align8_48 by lia.
      Z.div_mod_to_equations. lia. }
   
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M _) =>
    assert (PC1 : poison_cells M)
      by (eapply poison_cells_frame; [exact PC | exact MU | exact WM |];
          repeat constructor; cbn [fst]; unfold AIMG_HI; lia) end.
  zstep.
  

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M _) =>
    pose proof (munch_refl [(lo, bv_unsigned sp); (shad B, shad B + shlen (TOP - B))] M) as MUP;
    pose proof (wmono_refl asegs M) as WMP end.
  hideP CT. hideP TH1. hideP TH2. hideP TH3. hideP NGC. hideP SHW.    
  call_sp (poison_shadow_spec0_stk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B (TOP - B) 0).
  all: try (unhideP SHW; exact SHW).
  all: try eassumption.
  all: try reflexivity.
  all: try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  lazymatch type of MUP with munch ?Wp ?M0 ?M1 =>
    unhideP CT; apply (rw_cells_transport asegs Wp M0 M1 _ _) in CT;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L3; destruct L3; lia ];
    unhideP TH1; apply (rw_cells_transport asegs Wp M0 M1 _ _) in TH1;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L6; destruct L6; lia ];
    unhideP TH2; apply (rw_cells_transport asegs Wp M0 M1 _ _) in TH2;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L6; destruct L6; lia ];
    unhideP TH3; apply (rw_cells_transport asegs Wp M0 M1 _ _) in TH3;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L6; destruct L6; lia ];
    unhideP NGC; apply (rw_cells_transport asegs Wp M0 M1 _ _) in NGC;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L9; destruct L9; lia ]
  end.
  clear MUP WMP.
   
  zstep.
  call_sp (gct_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ATSDv CTX T).
  all: try eassumption.
  all: try lia.
  all: try eassumption; try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  zstep. if_cases K6; zify_cond K6. { exfalso. lia. }
   
  zstep. rewrite ?sxb_lit by lia.
  zstep. first [if_false | (if_cases K7; zify_cond K7; [exfalso; lia|])].
   
  unhideP FSC.    
  zstep. zstep. zstep. zstep.
  destruct FSC as [FS0 | (FS2 & ENG)].
  -  
    subst FS. rewrite Z.land_0_r. change (Z.b2z (0 <? 2) + -1) with 0.
    zstep. first [if_true | (if_cases K8; zify_cond K8; [|exfalso; lia])].
    do 7 zstep.
    lazymatch goal with H : stk _ _ lo (bv_unsigned sp + -80) |- _ => pose proof (stk_merge _ _ _ _ _ H STP ltac:(lia)) as STm; clear H STP end.
    release_frame FR STm (bv_unsigned sp).
    unhideP L3. unhideP L6. unhideP L9.
    finish2.
    all: try (left; split; [lia | eassumption]).
  -  
    subst NG. replace (FS <? 2) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with 18446744073709551615. rewrite land_ones_l by lia.
    unhideP L9.    
    zstep. first [if_false | (if_cases K8; zify_cond K8; [exfalso; lia|])].
    zstep. zstep. zstep. zstep.
    do 7 zstep.
    lazymatch goal with H : stk _ _ lo (bv_unsigned sp + -80) |- _ => pose proof (stk_merge _ _ _ _ _ H STP ltac:(lia)) as STm; clear H STP end.
    release_frame FR STm (bv_unsigned sp).
    unhideP L3. unhideP L6.
    finish2.
    all: try (right; split; [lia | eassumption]).
Qed.

End CANSEC1.

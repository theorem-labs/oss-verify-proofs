(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzOpenSA GzStateKeepA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseCalleeSA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Local Lemma word_of_unsignedE : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

 
 
 
Local Lemma shr3_offE : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthE : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.



Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offE x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthE n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac wval := first [ rewrite unsigned_lit by lia; reflexivity
                         | unfold zx32; rewrite ?unsigned_lit by lia; rewrite ?Z.mod_small by lia; rewrite ?unsigned_lit by lia;
                           reflexivity ].

 
Local Ltac shval :=
  lazymatch goal with
  | ESV : id (?SV = Z.shiftr ?x 3 + SHB) |- bv_unsigned (Z_to_bv 64 (?SV + ?k)) = Z.shiftr (?x + ?c) 3 + SHB =>
      unfold id in ESV; subst SV;
      rewrite unsigned_lit by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
      rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia
  end.

 
Local Ltac shval2 :=
  lazymatch goal with
  | |- bv_unsigned (Z_to_bv 64 (Z.shiftr ?x 3 + SHB)) = Z.shiftr ?x 3 + SHB =>
      rewrite unsigned_lit by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia); reflexivity
  end.

 
Local Ltac bref K :=
  first [ lia
        | rewrite ?unsigned_lit_wrap in K; Z.div_mod_to_equations; lia ].
Local Ltac brf K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; bref K | zify_cond K ]
  end.
Local Ltac brt K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ zify_cond K | exfalso; zify_cond K; bref K ]
  end.

 
Local Ltac wval2 := rewrite unsigned_lit by lia; lia.

Section GzVacateWalkA.
  Context {rc : runConstT}.

   
  

   
  Lemma gzvac_null_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sp lo : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned a0 = p ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 0)] ->
    gz_blkA m p -> gz_fpA RNG p -> shbase_ok psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    stk psegsAS m lo sp -> ATOP <= lo -> lo + 80 <= sp -> sp <= 2 ^ 47 -> rng RNG (sp + -80) 80 ->
    (p + 248 <= sp + -80 \/ sp <= p) -> mem_inv psegsAS m ->
    (forall (sp' a0' a1' : word) (m' : mem),
       bv_unsigned sp' = sp -> bv_unsigned a0' = 0 ->
       munch [(sp + -80, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 0)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp' gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_vacate) fc None m (seg_rom psegsAS)).
  Proof.
    intros until lo. intros Hp Hp2 HA0 C136 (AL & SZ & RV) (FP & FPS) SHB0 RIMG ST LOA LOS SPH RFR SEP MI K.
    apply word_of_unsignedE in HA0. subst a0.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (munch_refl [(sp + -80, sp)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp + -80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST sp.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
    all: first [ eassumption | wval | wval2 ].
  Qed.

   
  

   
  Lemma gzvac_room_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx av ib sz sp lo : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned a0 = p ->
    0 < nx -> 0 <= av < 2 ^ 32 -> 0 <= ib -> 0 <= sz < 2 ^ 32 ->
    nx + av < 2 ^ 64 -> ib + sz < 2 ^ 64 -> nx + av <= ib + sz ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 av)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    gz_blkA m p -> gz_fpA RNG p -> shbase_ok psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    stk psegsAS m lo sp -> ATOP <= lo -> lo + 80 <= sp -> sp <= 2 ^ 47 -> rng RNG (sp + -80) 80 ->
    (p + 248 <= sp + -80 \/ sp <= p) -> mem_inv psegsAS m ->
    (forall (sp' a0' a1' a2' a3' a4' : word) (m' : mem),
       bv_unsigned sp' = sp -> bv_unsigned a0' = 0 ->
       munch [(sp + -80, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 av)] ->
       rw_cells psegsAS m' (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 40) [C4 (Z_to_bv 64 sz)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp' gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_vacate) fc None m (seg_rom psegsAS)).
  Proof.
    intros until lo. intros Hp Hp2 HA0 Hnx Hav Hib Hsz Hna His ROOM C136 C144 C48 C40 (AL & SZ & RV) (FP & FPS) SHB0 RIMG
      ST LOA LOS SPH RFR SEP MI K.
    apply word_of_unsignedE in HA0. subst a0.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (munch_refl [(sp + -80, sp)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp + -80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. brf B0. clear B0.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. brt B1. clear B1.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST sp.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
    all: first [ eassumption | wval | wval2 ].
  Qed.

   
  

   
  Lemma gzvac_to_comp_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx av ib sz sp lo : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned a0 = p ->
    0 < nx -> 0 <= av < 2 ^ 32 -> 0 <= ib -> 0 <= sz < 2 ^ 32 ->
    nx + av < 2 ^ 64 -> ib + sz < 2 ^ 64 -> ib + sz < nx + av ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 av)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    gz_blkA m p -> gz_fpA RNG p -> shbase_ok psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    stk psegsAS m lo sp -> ATOP <= lo -> lo + 80 <= sp -> sp <= 2 ^ 47 -> rng RNG (sp + -80) 80 ->
    (p + 248 <= sp + -80 \/ sp <= p) -> mem_inv psegsAS m ->
    (forall (a1' a2' a3' a4' s0' s1' s2' s3' s4' s5' s6' s7' : word) (m' : mem) (jk : list byte),
       bv_unsigned a1' = 0 -> bv_unsigned a2' = av -> bv_unsigned a3' = ib + sz -> bv_unsigned a4' = sz ->
       bv_unsigned s0' = p + 136 -> bv_unsigned s1' = p + 144 -> bv_unsigned s2' = p + 40 -> bv_unsigned s3' = p + 48 ->
       bv_unsigned s4' = Z.shiftr (p + 144) 3 + SHB -> bv_unsigned s5' = Z.shiftr (p + 136) 3 + SHB ->
       bv_unsigned s6' = Z.shiftr (p + 40) 3 + SHB -> bv_unsigned s7' = Z.shiftr (p + 48) 3 + SHB ->
       munch [(sp + -80, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp + -80) ->
       rw_cells psegsAS m' (sp + -80) [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 av)] ->
       rw_cells psegsAS m' (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 40) [C4 (Z_to_bv 64 sz)] ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xac)) (Z_to_bv 64 (sp + -80)) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 p)
                  a1' a2' a3' a4' a5 a6 a7 s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAS.f_gz_comp) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_vacate) fc None m (seg_rom psegsAS)).
  Proof.
    intros until lo. intros Hp Hp2 HA0 Hnx Hav Hib Hsz Hna His NOROOM C136 C144 C48 C40 (AL & SZ & RV) (FP & FPS) SHB0 RIMG
      ST LOA LOS SPH RFR SEP MI K.
    apply word_of_unsignedE in HA0. subst a0.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (munch_refl [(sp + -80, sp)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp + -80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
    zstep. zstep. brf B0. clear B0.
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. brf B1. clear B1.
     
    zstep. zstep.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
     
    all: try eassumption.
    all: try shval.
    all: try shval2.
    all: first [ wval | wval2 ].
  Qed.
End GzVacateWalkA.

Section GzVacateWalkA2.
  Context {rc : runConstT}.

   
  

   
  Lemma gzvac_after_comp0_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (o0 o1 o2 o3 o4 o5 o6 o7 ra0 : word) (jk : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx ib sp lo : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> 0 <= nx < 2 ^ 64 -> 0 <= ib < 2 ^ 64 ->
    bv_unsigned s0 = p + 136 -> bv_unsigned s1 = p + 144 -> bv_unsigned s3 = p + 48 ->
    bv_unsigned s4 = Z.shiftr (p + 144) 3 + SHB -> bv_unsigned s5 = Z.shiftr (p + 136) 3 + SHB ->
    bv_unsigned s7 = Z.shiftr (p + 48) 3 + SHB ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] ->
    gz_blkA m p -> gz_fpA RNG p ->
    stk psegsAS m lo (sp + -80) -> ATOP <= lo -> lo + 80 <= sp -> sp <= 2 ^ 47 -> rng RNG (sp + -80) 80 ->
    rw_cells psegsAS m (sp + -80) [CB 8 jk; C8 o7; C8 o6; C8 o5; C8 o4; C8 o3; C8 o2; C8 o1; C8 o0; C8 ra0] ->
    (p + 248 <= sp + -80 \/ sp <= p) -> mem_inv psegsAS m ->
    (forall (sp' a0' a1' a2' : word) (m' : mem),
       bv_unsigned sp' = sp -> bv_unsigned a0' = 0 ->
       munch [(p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' (p + 48) [C8 (Z_to_bv 64 ib)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra0 sp' gp tp t0 t1 t2 o0 o1 a0' a1' a2' a3 a4 a5 a6 a7 o2 o3 o4 o5 o6 o7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (ret_pc (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xac))) fc None m (seg_rom psegsAS)).
  Proof.
    intros until lo. intros Hp Hp2 Hnx Hib H0 H1 H3 H4 H5 H7 C136 C144 C48 (AL & SZ & RV) (FP & FPS) ST LOA LOS SPH RFR FR
      SEP MI K.
    apply word_of_unsignedE in H0. subst s0. apply word_of_unsignedE in H1. subst s1.
    apply word_of_unsignedE in H3. subst s3.
    apply word_of_unsignedE in H4. subst s4. apply word_of_unsignedE in H5. subst s5.
    apply word_of_unsignedE in H7. subst s7.
    replace (ret_pc (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xac))) with (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xac))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp + -80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
     
    vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
     
    zstep. zstep. zstep. if_true.
     
    vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST sp.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
    all: first [ eassumption | wval | wval2 ].
  Qed.

   
  

   
  Lemma gzvac_after_comp_to_move_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx av ib sp : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> 0 <= nx < 2 ^ 64 -> 0 < av < 2 ^ 32 -> 0 <= ib < 2 ^ 64 ->
    bv_unsigned s0 = p + 136 -> bv_unsigned s1 = p + 144 -> bv_unsigned s3 = p + 48 ->
    bv_unsigned s4 = Z.shiftr (p + 144) 3 + SHB -> bv_unsigned s5 = Z.shiftr (p + 136) 3 + SHB ->
    bv_unsigned s7 = Z.shiftr (p + 48) 3 + SHB ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 av)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] ->
    gz_blkA m p -> gz_fpA RNG p -> mem_inv psegsAS m -> ATOP <= sp + -80 ->
    (forall (a0' a1' a2' s4' s5' s7' : word),
       bv_unsigned a0' = ib -> bv_unsigned a1' = nx -> bv_unsigned a2' = av ->
       bv_unsigned s4' = Z.shiftr (p + 144) 3 + SHB -> bv_unsigned s5' = Z.shiftr (p + 136) 3 + SHB ->
       bv_unsigned s7' = Z.shiftr (p + 48) 3 + SHB ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xd8)) (Z_to_bv 64 (sp + -80)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 136)) s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (p + 48)) s4' s5' s6 s7'
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAS.f___asan_memmove) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (ret_pc (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xac))) fc None m (seg_rom psegsAS)).
  Proof.
    intros until sp. intros Hp Hp2 Hnx Hav Hib H0 H1 H3 H4 H5 H7 C136 C144 C48 (AL & SZ & RV) (FP & FPS) MI SPA K.
    apply word_of_unsignedE in H0. subst s0. apply word_of_unsignedE in H1. subst s1.
    apply word_of_unsignedE in H3. subst s3.
    apply word_of_unsignedE in H4. subst s4. apply word_of_unsignedE in H5. subst s5.
    apply word_of_unsignedE in H7. subst s7.
    replace (ret_pc (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xac))) with (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xac))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
    vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
     
    zstep. zstep. zstep. brf B0. clear B0.
     
    vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep.
    eapply K.
     
    all: try eassumption.
    all: try shval.
    all: try shval2.
    all: first [ wval | wval2 ].
  Qed.

   
  

   
  Lemma gzvac_after_move_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (o0 o1 o2 o3 o4 o5 o6 o7 ra0 : word) (jk : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx av ib sz sp lo : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> 0 <= nx < 2 ^ 64 -> 0 <= av < 2 ^ 31 -> 0 <= ib < 2 ^ 64 -> 0 <= sz < 2 ^ 31 ->
    bv_unsigned s0 = p + 136 -> bv_unsigned s1 = p + 144 -> bv_unsigned s2 = p + 40 -> bv_unsigned s3 = p + 48 ->
    bv_unsigned s4 = Z.shiftr (p + 144) 3 + SHB -> bv_unsigned s6 = Z.shiftr (p + 40) 3 + SHB ->
    bv_unsigned s7 = Z.shiftr (p + 48) 3 + SHB ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 av)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    gz_blkA m p -> gz_fpA RNG p ->
    stk psegsAS m lo (sp + -80) -> ATOP <= lo -> lo + 80 <= sp -> sp <= 2 ^ 47 -> rng RNG (sp + -80) 80 ->
    rw_cells psegsAS m (sp + -80) [CB 8 jk; C8 o7; C8 o6; C8 o5; C8 o4; C8 o3; C8 o2; C8 o1; C8 o0; C8 ra0] ->
    (p + 248 <= sp + -80 \/ sp <= p) -> mem_inv psegsAS m ->
    (forall (sp' a0' a1' : word) (m' : mem),
       bv_unsigned sp' = sp -> bv_unsigned a0' = (if sz <? av then 1 else 0) ->
       munch [(p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 av)] ->
       rw_cells psegsAS m' (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 40) [C4 (Z_to_bv 64 sz)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra0 sp' gp tp t0 t1 t2 o0 o1 a0' a1' a2 a3 a4 a5 a6 a7 o2 o3 o4 o5 o6 o7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (ret_pc (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xd8))) fc None m (seg_rom psegsAS)).
  Proof.
    intros until lo. intros Hp Hp2 Hnx Hav Hib Hsz H0 H1 H2 H3 H4 H6 H7 C136 C144 C48 C40 (AL & SZ & RV) (FP & FPS) ST LOA
      LOS SPH RFR FR SEP MI K.
    apply word_of_unsignedE in H0. subst s0. apply word_of_unsignedE in H1. subst s1.
    apply word_of_unsignedE in H2. subst s2. apply word_of_unsignedE in H3. subst s3.
    apply word_of_unsignedE in H4. subst s4. apply word_of_unsignedE in H6. subst s6.
    apply word_of_unsignedE in H7. subst s7.
    replace (ret_pc (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xd8))) with (Z_to_bv 64 (AddrAS.f_gz_vacate + 0xd8))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp + -80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep.
     
    vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
     
    vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST sp.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
    all: try eassumption.
    all: try (first [ wval | wval2 ]).
     
    all: assert (E1 : bv_unsigned (sx32 (Z_to_bv 64 sz)) = sz)
           by (rewrite sx32_small by lia; rewrite unsigned_lit by lia; reflexivity).
    all: assert (E2 : bv_unsigned (sx32 (Z_to_bv 64 av)) = av)
           by (rewrite sx32_small by lia; rewrite unsigned_lit by lia; reflexivity).
    all: rewrite E1, E2.
    all: destruct (sz <? av); cbn [Z.b2z]; rewrite unsigned_lit by lia; reflexivity.
  Qed.
End GzVacateWalkA2.

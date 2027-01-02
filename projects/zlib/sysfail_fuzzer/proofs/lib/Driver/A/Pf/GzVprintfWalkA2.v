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

 
Lemma word_of_unsignedE : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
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

Section GzVprintfWalkA2.
  Context {rc : runConstT}.

   
   
   
  Lemma gzv_vac_null_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s1 = p ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 0)] ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall (a0' a5' a6' s4' s6' s7' s8' : word),
       bv_unsigned a5' = p + 144 -> bv_unsigned a6' = Z.shiftr (p + 136) 3 + SHB -> bv_unsigned s4' = 1 ->
       bv_unsigned s6' = p + 136 -> bv_unsigned s7' = p + 48 -> bv_unsigned s8' = Z.shiftr (p + 120) 3 + SHB ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0' a1 a2 a3 a4 a5' a6' a7 s2 s3 s4'
                  (Z_to_bv 64 (p + 40)) s6' s7' s8' (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr (p + 40) 3 + SHB)) s11
                  t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x224)) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 (p + 40)) s6 s7 (Z_to_bv 64 (Z.shiftr (p + 120) 3 + SHB)) (Z_to_bv 64 SHB)
               (Z_to_bv 64 (Z.shiftr (p + 40) 3 + SHB)) s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x11c)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until p. intros Hp Hp2 HS1 C136 (AL & SZ & RV) (FP & FPS) K.
    apply word_of_unsignedE in HS1. subst s1.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep. if_true.
     
    vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    eapply K. all: first [ shval | shval2 | wval ].
  Qed.

   
  

   
  Lemma gzv_vac_room_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 w0 w8 w16 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx av ib sz sp : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s1 = p ->
    0 < nx -> 0 <= av < 2 ^ 32 -> 0 <= ib -> 0 <= sz < 2 ^ 32 ->
    nx + av < 2 ^ 64 -> ib + sz < 2 ^ 64 -> nx + av <= ib + sz ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 av)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    rw_cells psegsAS m (sp) [C8 w0; C8 w8; C8 w16] ->
    mem_inv psegsAS m -> ATOP <= sp -> sp + 128 <= 2 ^ 64 -> rng RNG (sp) 128 ->
    (p + 248 <= sp \/ sp + 128 <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall (a0' a1' a2' a3' a5' a6' s4' s6' s7' s8' s10' s11' v16 : word) (m' : mem),
       bv_unsigned a5' = p + 144 -> bv_unsigned a6' = Z.shiftr (p + 136) 3 + SHB -> bv_unsigned s4' = 1 ->
       bv_unsigned s6' = p + 136 -> bv_unsigned s7' = p + 48 -> bv_unsigned s8' = Z.shiftr (p + 120) 3 + SHB ->
       bv_unsigned s10' = Z.shiftr (p + 40) 3 + SHB -> bv_unsigned s11' = Z.shiftr (p + 48) 3 + SHB ->
       bv_unsigned v16 = Z.shiftr (p + 120) 3 + SHB ->
       munch [(sp, sp + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (sp) [C8 w0; C8 w8; C8 v16] ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 av)] ->
       rw_cells psegsAS m' (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 40) [C4 (Z_to_bv 64 sz)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0' a1' a2' a3' a4 a5' a6' a7 s2 s3 s4'
                  (Z_to_bv 64 (p + 40)) s6' s7' s8' (Z_to_bv 64 SHB) s10' s11' t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x224)) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 (p + 40)) s6 s7 (Z_to_bv 64 (Z.shiftr (p + 120) 3 + SHB)) (Z_to_bv 64 SHB)
               (Z_to_bv 64 (Z.shiftr (p + 40) 3 + SHB)) s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x11c)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until sp. intros Hp Hp2 HS1 Hnx Hav Hib Hsz Hna His ROOM C136 C144 C48 C40 FR MI SPA SPH FRNG SEP
      (AL & SZ & RV) (FP & FPS) K.
    apply word_of_unsignedE in HS1. subst s1.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (munch_refl [(sp, sp + 24)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep. brf B0. clear B0.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
     
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
     
    zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. brt B1. clear B1.
     
    zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
    all: first [ eassumption | shval | shval2 | wval ].
  Qed.

   
  

   
  Lemma gzv_vac_to_comp_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 w0 w8 w16 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx av ib sz sp : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s1 = p ->
    0 < nx -> 0 <= av < 2 ^ 32 -> 0 <= ib -> 0 <= sz < 2 ^ 32 ->
    nx + av < 2 ^ 64 -> ib + sz < 2 ^ 64 -> ib + sz < nx + av ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 av)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    rw_cells psegsAS m (sp) [C8 w0; C8 w8; C8 w16] ->
    mem_inv psegsAS m -> ATOP <= sp -> sp + 128 <= 2 ^ 64 -> rng RNG (sp) 128 ->
    (p + 248 <= sp \/ sp + 128 <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall (a0' a1' a2' a3' a5' a6' s4' s6' s7' s8' s10' s11' v0 v8 v16 : word) (m' : mem),
       bv_unsigned a0' = p -> bv_unsigned a1' = 0 ->
       bv_unsigned a5' = p + 144 -> bv_unsigned a6' = Z.shiftr (p + 136) 3 + SHB -> bv_unsigned s4' = 1 ->
       bv_unsigned s6' = p + 136 -> bv_unsigned s7' = p + 48 -> bv_unsigned s8' = Z.shiftr (p + 144) 3 + SHB ->
       bv_unsigned s10' = Z.shiftr (p + 40) 3 + SHB -> bv_unsigned s11' = Z.shiftr (p + 48) 3 + SHB ->
       bv_unsigned v0 = Z.shiftr (p + 136) 3 + SHB -> bv_unsigned v8 = p + 144 ->
       bv_unsigned v16 = Z.shiftr (p + 120) 3 + SHB ->
       munch [(sp, sp + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (sp) [C8 v0; C8 v8; C8 v16] ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 av)] ->
       rw_cells psegsAS m' (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 40) [C4 (Z_to_bv 64 sz)] ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x19c)) (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0' a1' a2' a3'
                  a4 a5' a6' a7 s2 s3 s4' (Z_to_bv 64 (p + 40)) s6' s7' s8' (Z_to_bv 64 SHB) s10' s11' t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAS.f_gz_comp) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 (p + 40)) s6 s7 (Z_to_bv 64 (Z.shiftr (p + 120) 3 + SHB)) (Z_to_bv 64 SHB)
               (Z_to_bv 64 (Z.shiftr (p + 40) 3 + SHB)) s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x11c)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until sp. intros Hp Hp2 HS1 Hnx Hav Hib Hsz Hna His NOROOM C136 C144 C48 C40 FR MI SPA SPH FRNG SEP
      (AL & SZ & RV) (FP & FPS) K.
    apply word_of_unsignedE in HS1. subst s1.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (munch_refl [(sp, sp + 24)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. brf B0. clear B0.
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. brf B1. clear B1.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
    all: first [ eassumption | shval | shval2 | wval ].
  Qed.

   
  

   
  Lemma gzv_vac_after_comp_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 v0 v8 v16 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p nx ib sp : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s1 = p -> 0 <= nx < 2 ^ 64 -> 0 <= ib < 2 ^ 64 ->
    bv_unsigned s6 = p + 136 -> bv_unsigned s7 = p + 48 -> bv_unsigned s8 = Z.shiftr (p + 144) 3 + SHB ->
    bv_unsigned s10 = Z.shiftr (p + 40) 3 + SHB -> bv_unsigned s11 = Z.shiftr (p + 48) 3 + SHB ->
    bv_unsigned v0 = Z.shiftr (p + 136) 3 + SHB -> bv_unsigned v8 = p + 144 ->
    bv_unsigned v16 = Z.shiftr (p + 120) 3 + SHB ->
    rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ib)] ->
    rw_cells psegsAS m (sp) [C8 v0; C8 v8; C8 v16] ->
    mem_inv psegsAS m -> ATOP <= sp -> sp + 128 <= 2 ^ 64 -> rng RNG (sp) 128 ->
    (p + 248 <= sp \/ sp + 128 <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall (a0' a1' a2' a5' a6' s8' s11' : word) (m' : mem),
       bv_unsigned a5' = p + 144 -> bv_unsigned a6' = Z.shiftr (p + 136) 3 + SHB ->
       bv_unsigned s8' = Z.shiftr (p + 120) 3 + SHB -> bv_unsigned s11' = Z.shiftr (p + 48) 3 + SHB ->
       munch [(p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' (p + 48) [C8 (Z_to_bv 64 ib)] -> rw_cells psegsAS m' (sp) [C8 v0; C8 v8; C8 v16] ->
       evtF psegsAS RNG Q
         (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0' a1' a2' a3 a4 a5' a6' a7 s2 s3 s4
                  (Z_to_bv 64 (p + 40)) s6 s7 s8' (Z_to_bv 64 SHB) s10 s11' t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x224)) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 (p + 40)) s6 s7 s8 (Z_to_bv 64 SHB) s10 s11 t3 t4 t5 t6)
          F (ret_pc (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x19c))) fc None m (seg_rom psegsAS)).
  Proof.
    intros until sp. intros Hp Hp2 HS1 Hnx Hib H6 H7 H8 H10 H11 V0 V8 V16 C136 C144 C48 FR MI SPA SPH FRNG SEP
      (AL & SZ & RV) (FP & FPS) K.
    apply word_of_unsignedE in HS1. subst s1.
    apply word_of_unsignedE in H6. subst s6. apply word_of_unsignedE in H7. subst s7.
    apply word_of_unsignedE in H8. subst s8. apply word_of_unsignedE in H10. subst s10.
    apply word_of_unsignedE in H11. subst s11.
    apply word_of_unsignedE in V0. subst v0. apply word_of_unsignedE in V8. subst v8.
    apply word_of_unsignedE in V16. subst v16.
    replace (ret_pc (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x19c))) with (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x19c))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
     
    vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. if_true.
     
    vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep.
     
    vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_true.
    eapply K.
    all: try (lazymatch goal with |- rw_cells _ _ _ _ => eassumption end).
    all: first [ eassumption | shval | shval2 | wval ].
  Qed.

   
  

   
  Lemma gzv_err_test_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p e ag : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s1 = p -> bv_unsigned s4 = 1 ->
    - 2 ^ 31 <= e < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
    rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 e)] -> rw_cells psegsAS m (p + 76) [C4 (Z_to_bv 64 ag)] ->
    gz_blkA m p -> gz_fpA RNG p ->
    (e = 0 -> forall a0' : word,
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                  (Z_to_bv 64 (p + 40)) s6 s7 s8 (Z_to_bv 64 SHB) s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x298)) fc None m (seg_rom psegsAS))) ->
    (e <> 0 -> ag = 0 -> forall a0' a1' a2' : word, bv_unsigned a0' = e mod 2 ^ 64 ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4
                  (Z_to_bv 64 (p + 40)) s6 s7 s8 (Z_to_bv 64 SHB) s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x3a4)) fc None m (seg_rom psegsAS))) ->
    (e <> 0 -> ag <> 0 -> forall a0' a1' a2' : word,
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4
                  (Z_to_bv 64 (p + 40)) s6 s7 s8 (Z_to_bv 64 SHB) s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x298)) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 (p + 40)) s6 s7 s8 (Z_to_bv 64 SHB) s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzvprintf + 0x224)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until ag. intros Hp Hp2 HS1 HS4 He Hag C120 C76 (AL & SZ & RV) (FP & FPS) KZ KA0 KA1.
    apply word_of_unsignedE in HS1. subst s1. apply word_of_unsignedE in HS4. subst s4.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. rewrite (sx32_small e) by lia || idtac. zstep.
    destruct (Z.eq_dec e 0) as [E0 | N0].
    - subst e. first [ if_true ]. eapply (KZ eq_refl).
    - brf B0. clear B0.
       
      zstep. first [ if_true ].
       
      zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small ag) by lia || idtac. zstep.
      destruct (Z.eq_dec ag 0) as [A0 | NA].
      + subst ag. first [ if_true ]. eapply (KA0 N0 eq_refl).
        first [ rewrite unsigned_lit_wrap; reflexivity | wval ].
      + brf B1. clear B1. eapply (KA1 N0 NA).
  Qed.
End GzVprintfWalkA2.

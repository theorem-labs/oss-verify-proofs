(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr InitMem ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import ARecW2S ARecW2L.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Local Ltac aqlit_w5 :=
  try change (AddrA.d__ZN6__asanL8instanceE + 0x2d8) with (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d8)) in *;
  try change (AddrA.d__ZN6__asanL8instanceE + 0x370) with (addr! (AddrA.d__ZN6__asanL8instanceE + 0x370)) in *;
  try change (AddrA.d__ZN6__asanL8instanceE + 0x378) with (addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)) in *.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

 
Lemma wsubM : forall x y : Z, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 x) - bv_unsigned (Z_to_bv 64 y)) = Z_to_bv 64 (x - y).
Proof.
  intros x y. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. rewrite (Zminus_mod x y). reflexivity.
Qed.

 
Definition turn_end (m mf : amem) (T B BL : Z) (gcnt gnx glast gb : Z) (tf c0 l0 tb bsz bcnt lsz lcnt : Z) (lo sp : Z)
    : Prop :=
     munch [(T, T + 32); (AQ_GCACHE, AQ_GCACHE + 32); (B, B + 24); (BL, BL + 24)] m mf /\ wmono asegs m mf
  /\ mem_inv asegs mf /\ stk asegs mf lo sp
  /\ rw_cells asegs mf AQ_GCACHE [C8 (Z_to_bv 64 gcnt); C8 (Z_to_bv 64 gnx); C8 (Z_to_bv 64 glast); C8 (Z_to_bv 64 gb)]
  /\ rw_cells asegs mf B [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)]
  /\ rw_cells asegs mf BL [C8 (Z_to_bv 64 B); C8 (Z_to_bv 64 lsz); C8 (Z_to_bv 64 lcnt)]
  /\ rw_cells asegs mf T [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)].

Lemma move_one_N : forall (B BL nx gl gcnt gb bsz bcnt lsz lcnt tcnt tf c0 l0 tb lo : Z) RNG (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 Q_MIN -> a4 = Z_to_bv 64 tcnt -> a5 = Z_to_bv 64 BL ->
  a6 = Z_to_bv 64 (gcnt + 1) -> t0 = Z_to_bv 64 B ->
  0 < tcnt < 2^32 -> 0 <= gcnt < 2^32 -> 0 <= bsz -> bsz <= gb < 2^62 -> 0 <= tb < 2^62 -> Q_MIN < gb ->
  0 <= bcnt < 2^62 -> 0 <= lsz < 2^62 -> 0 <= lcnt < 2^62 -> 0 <= tf < 2^64 -> 0 <= c0 < 2^64 -> 0 <= l0 < 2^64 ->
  0 <= gl < 2^64 -> (nx = 0 \/ AIMG_HI <= nx < 2^64) ->
  AIMG_HI <= B -> B + Q_BATCH_BYTES <= ATOP -> AIMG_HI <= BL -> BL + Q_BATCH_BYTES <= ATOP ->
  (B + Q_BATCH_BYTES <= BL \/ BL + Q_BATCH_BYTES <= B) ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp + 32 <= 2^64 ->
  rng RNG (bv_unsigned sp) 32 -> rng RNG AQ_GCACHE 32 -> rng RNG B 24 -> rng RNG BL 24 ->
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> ATOP <= lo ->
  rw_cells asegs m AQ_GCACHE [C8 (Z_to_bv 64 (gcnt + 1)); C8 (Z_to_bv 64 B); C8 (Z_to_bv 64 gl); C8 (Z_to_bv 64 gb)] ->
  rw_cells asegs m B [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)] ->
  rw_cells asegs m BL [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 lsz); C8 (Z_to_bv 64 lcnt)] ->
  rw_cells asegs m (bv_unsigned sp) [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)] ->
   
  (Q_MIN >= gb - bsz -> forall mf t0' t1' t2' a4' a5' a6' a7',
     turn_end m mf (bv_unsigned sp) B BL gcnt nx (if nx =? 0 then 0 else gl) (gb - bsz) tf (tcnt + 1) B (tb + bsz)
              bsz bcnt lsz lcnt lo (bv_unsigned sp) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0 a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x158))) fc None mf (seg_rom asegs))) ->
   
  (Q_MIN < gb - bsz -> forall mf t1' t2' a7',
     turn_end m mf (bv_unsigned sp) B BL gcnt nx (if nx =? 0 then 0 else gl) (gb - bsz) tf c0 l0 (tb + bsz)
              bsz bcnt lsz lcnt lo (bv_unsigned sp) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp (Z_to_bv 64 nx) t1' t2' s0 s1 a0 a1 a2 a3 (Z_to_bv 64 (tcnt + 1)) (Z_to_bv 64 B)
                              (Z_to_bv 64 gcnt) a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None mf (seg_rom asegs))) ->
  evtF asegs RNG P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros EA0 EA1 EA4 EA5 EA6 ET0 TC0 GC0 BS0 GB0 TB0 QM BC0 LS0 LC0 TF0 C00 L00 GL0 NX0 B1 B2 BL1 BL2 SEP
    SP1 SP2 RT RG RB RBL MI ST LO QC HC LC TC KOUT KLOOP.
  subst a0 a1 a4 a5 a6 t0.
  pose proof atop_range as ATR. word_range sp SPR.
  unfold AIMG_HI, Q_BATCH_BYTES, Q_MIN, AQUAR_Q, AQ_GCACHE in *. aqlit_w5.
  pose proof (munch_refl [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24); (BL, BL + 24)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  step. if_cases K0; zify_cond K0; [exfalso; try rewrite Z.mod_small in K0 by lia; lia|].    
  step.                                    
  step.                                    
   
  match goal with |- evtF ?segs ?RN ?QQ (MS ?RR ?FF _ ?fcc ?rv ?mm0 ?ro) =>
    assert (KJ : forall mm, munch [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24); (BL, BL + 24)] m mm ->
              wmono asegs m mm -> mem_inv asegs mm -> stk asegs mm lo (bv_unsigned sp) ->
              rw_cells asegs mm (addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)) [C8 (Z_to_bv 64 (gcnt + 1)); C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (if nx =? 0 then 0 else gl));
                                         C8 (Z_to_bv 64 gb)] ->
              rw_cells asegs mm B [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)] ->
              rw_cells asegs mm BL [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 lsz); C8 (Z_to_bv 64 lcnt)] ->
              rw_cells asegs mm (bv_unsigned sp) [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)] ->
              evtF segs RN QQ (MS RR FF (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x110))) fcc rv mm ro))
  end.
  { intros mm MU2 WM2 MI2 ST2 QC2 HC2 LC2 TC2.
    clear QC HC LC TC MU WM MI ST.
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    rewrite wsubM in QC2.
    step.                                  
    step.                                  
    step. if_cases K1; zify_cond K1; [| exfalso; try rewrite Z.mod_small in K1 by lia; lia].    
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step. if_cases K2; zify_cond K2.       
    - step.                                
      step.                                
      assert (KC : 241591905 >= gb - bsz) by (clear -K2; lia).
      eapply evtF_eq; [| eapply (KOUT KC);
                         unfold turn_end; repeat (match goal with |- _ /\ _ => split end); eassumption ].
      cbv delta [mkR]; reflexivity.
    - assert (KC : 241591905 < gb - bsz) by (clear -K2; lia).
      eapply evtF_eq; [| eapply (KLOOP KC);
                         unfold turn_end; repeat (match goal with |- _ /\ _ => split end); eassumption ].
      cbv delta [mkR]; reflexivity. }
  step. if_cases K3; zify_cond K3.
  -  
    assert (NX : nx <> 0) by (intros ->; try rewrite Z.mod_small in K3 by lia; lia).
    apply KJ; try eassumption. rewrite (proj2 (Z.eqb_neq nx 0) NX). eassumption.
  -  
    assert (NX : nx = 0) by (try rewrite Z.mod_small in K3 by lia; lia).
    step.                                  
    apply KJ; try eassumption. subst nx. cbn [Z.eqb]. eassumption.
Qed.

 
Definition turn_end0 (m mf : amem) (T B : Z) (gcnt gnx glast gb : Z) (tf c0 l0 tb bsz bcnt : Z) (lo sp : Z) : Prop :=
     munch [(T, T + 32); (AQ_GCACHE, AQ_GCACHE + 32); (B, B + 24)] m mf /\ wmono asegs m mf
  /\ mem_inv asegs mf /\ stk asegs mf lo sp
  /\ rw_cells asegs mf AQ_GCACHE [C8 (Z_to_bv 64 gcnt); C8 (Z_to_bv 64 gnx); C8 (Z_to_bv 64 glast); C8 (Z_to_bv 64 gb)]
  /\ rw_cells asegs mf B [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)]
  /\ rw_cells asegs mf T [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)].

Lemma move_one_0 : forall (B nx gl gcnt gb bsz bcnt tcnt tf c0 l0 tb lo : Z) RNG (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 Q_MIN -> a4 = Z_to_bv 64 tcnt ->
  a6 = Z_to_bv 64 (gcnt + 1) -> t0 = Z_to_bv 64 B -> tcnt = 0 -> tb = 0 ->
  0 <= gcnt < 2^32 -> 0 <= bsz -> bsz <= gb < 2^62 -> Q_MIN < gb ->
  0 <= bcnt < 2^62 -> 0 <= c0 < 2^64 -> 0 <= l0 < 2^64 -> 0 <= tf < 2^64 ->
  0 <= gl < 2^64 -> (nx = 0 \/ AIMG_HI <= nx < 2^64) ->
  AIMG_HI <= B -> B + Q_BATCH_BYTES <= ATOP ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp + 32 <= 2^64 ->
  rng RNG (bv_unsigned sp) 32 -> rng RNG AQ_GCACHE 32 -> rng RNG B 24 ->
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> ATOP <= lo ->
  rw_cells asegs m AQ_GCACHE [C8 (Z_to_bv 64 (gcnt + 1)); C8 (Z_to_bv 64 B); C8 (Z_to_bv 64 gl); C8 (Z_to_bv 64 gb)] ->
  rw_cells asegs m B [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)] ->
  rw_cells asegs m (bv_unsigned sp) [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)] ->
  (Q_MIN >= gb - bsz -> forall mf t0' t1' t2' a4' a5' a6' a7',
     turn_end0 m mf (bv_unsigned sp) B gcnt nx (if nx =? 0 then 0 else gl) (gb - bsz) B (tcnt + 1) B (tb + bsz)
               bsz bcnt lo (bv_unsigned sp) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0 a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x158))) fc None mf (seg_rom asegs))) ->
  (Q_MIN < gb - bsz -> forall mf t1' t2' a7',
     turn_end0 m mf (bv_unsigned sp) B gcnt nx (if nx =? 0 then 0 else gl) (gb - bsz) B c0 l0 (tb + bsz)
               bsz bcnt lo (bv_unsigned sp) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp (Z_to_bv 64 nx) t1' t2' s0 s1 a0 a1 a2 a3 (Z_to_bv 64 (tcnt + 1)) (Z_to_bv 64 B)
                              (Z_to_bv 64 gcnt) a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None mf (seg_rom asegs))) ->
  evtF asegs RNG P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros EA0 EA1 EA4 EA6 ET0 TC00 TB00 GC0 BS0 GB0 QM BC0 C00 L00 TF0 GL0 NX0 B1 B2
    SP1 SP2 RT RG RB MI ST LO QC HC TC KOUT KLOOP.
  subst a0 a1 a4 a6 t0.
  pose proof atop_range as ATR. word_range sp SPR.
  unfold AIMG_HI, Q_BATCH_BYTES, Q_MIN, AQUAR_Q, AQ_GCACHE in *. aqlit_w5.
  pose proof (munch_refl [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  step. if_cases K0; zify_cond K0; [exfalso; try rewrite Z.mod_small in K0 by lia; lia|].    
  step.                                    
  step.                                    
  match goal with |- evtF ?segs ?RN ?QQ (MS ?RR ?FF _ ?fcc ?rv ?mm0 ?ro) =>
    assert (KJ : forall mm, munch [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24)] m mm ->
              wmono asegs m mm -> mem_inv asegs mm -> stk asegs mm lo (bv_unsigned sp) ->
              rw_cells asegs mm (addr! (AddrA.d__ZN6__asanL8instanceE + 0x378)) [C8 (Z_to_bv 64 (gcnt + 1)); C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (if nx =? 0 then 0 else gl));
                                         C8 (Z_to_bv 64 gb)] ->
              rw_cells asegs mm B [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)] ->
              rw_cells asegs mm (bv_unsigned sp) [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)] ->
              evtF segs RN QQ (MS RR FF (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x110))) fcc rv mm ro))
  end.
  { intros mm MU2 WM2 MI2 ST2 QC2 HC2 TC2.
    clear QC HC TC MU WM MI ST.
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    rewrite wsubM in QC2.
    step.                                  
    step.                                  
    step. if_cases K1; zify_cond K1; [exfalso; try rewrite Z.mod_small in K1 by lia; lia|].    
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step.                                  
    step. if_cases K2; zify_cond K2.       
    - step.                                
      step.                                
      assert (KC : 241591905 >= gb - bsz) by (clear -K2; lia).
      eapply evtF_eq; [| eapply (KOUT KC);
                         unfold turn_end0; repeat (match goal with |- _ /\ _ => split end); eassumption ].
      cbv delta [mkR]; reflexivity.
    - assert (KC : 241591905 < gb - bsz) by (clear -K2; lia).
      eapply evtF_eq; [| eapply (KLOOP KC);
                         unfold turn_end0; repeat (match goal with |- _ /\ _ => split end); eassumption ].
      cbv delta [mkR]; reflexivity. }
  step. if_cases K3; zify_cond K3.
  - assert (NX : nx <> 0) by (intros ->; try rewrite Z.mod_small in K3 by lia; lia).
    apply KJ; try eassumption. rewrite (proj2 (Z.eqb_neq nx 0) NX). eassumption.
  - assert (NX : nx = 0) by (try rewrite Z.mod_small in K3 by lia; lia).
    step.                                  
    apply KJ; try eassumption. subst nx. cbn [Z.eqb]. eassumption.
Qed.

End CANSEC1.

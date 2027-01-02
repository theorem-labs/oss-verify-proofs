(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2M.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2M.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2M
   = the r2 port of         D17b/AsanW/ARecW2M.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones.
   r2 edits after the base: the relabel sums (AddrAU.X + 0xNN) wrapped as (addr! (..)) for the walk steps (+ Require Import AddrEval;                     ); r2 AQConst names AQUAR_Q / AQ_GCACHE by symbol sums, so a Local Ltac aqlit_w5 puts each back as its addr! literal after the unfold (                 ). *)
(* reloc14 33e29fc0d3e5c26b33ea12c692075c88 *)
(*            (W2, Quarantine::Recycle;          ): one turn of the move loop ([a1115]), the tmp cache non-empty.
   The turn pops the global head p into tmp's tail after pl; it leaves at [a1115] (min_size >= the new size: tmp's count
   and tail stored) or comes back to [a1115]. Only the touched cells are live through the walk (the global header, p's
   and pl's first three words, tmp); the callers reassemble the lists (ARecW2L). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2L.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                (r2): AQConst's quarantine words are symbol sums (AQUAR_Q = __asan::instance + 0x2d8, AQ_MUTEX = + 0x370,
   AQ_GCACHE = + 0x378); a walk step needs the literal, so after unfolding them each sum is put back as its addr! literal *)
Local Ltac aqlit_w5 :=
  try change (AddrAU.d__ZN6__asanL8instanceE + 0x2d8) with (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d8)) in *;
  try change (AddrAU.d__ZN6__asanL8instanceE + 0x370) with (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) in *;
  try change (AddrAU.d__ZN6__asanL8instanceE + 0x378) with (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) in *.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(* F_adorec's wsub (mmap-port, not laid), renamed *)
Lemma wsubM : forall x y : Z, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 x) - bv_unsigned (Z_to_bv 64 y)) = Z_to_bv 64 (x - y).
Proof.
  intros x y. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. rewrite (Zminus_mod x y). reflexivity.
Qed.

(** the cells a turn ends with, for its two exits *)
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
  (* out: min_size >= the new size *)
  (Q_MIN >= gb - bsz -> forall mf t0' t1' t2' a4' a5' a6' a7',
     turn_end m mf (bv_unsigned sp) B BL gcnt nx (if nx =? 0 then 0 else gl) (gb - bsz) tf (tcnt + 1) B (tb + bsz)
              bsz bcnt lsz lcnt lo (bv_unsigned sp) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0 a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x158))) fc None mf (seg_rom asegs))) ->
  (* around: min_size < the new size *)
  (Q_MIN < gb - bsz -> forall mf t1' t2' a7',
     turn_end m mf (bv_unsigned sp) B BL gcnt nx (if nx =? 0 then 0 else gl) (gb - bsz) tf c0 l0 (tb + bsz)
              bsz bcnt lsz lcnt lo (bv_unsigned sp) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp (Z_to_bv 64 nx) t1' t2' s0 s1 a0 a1 a2 a3 (Z_to_bv 64 (tcnt + 1)) (Z_to_bv 64 B)
                              (Z_to_bv 64 gcnt) a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None mf (seg_rom asegs))) ->
  evtF asegs RNG P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros EA0 EA1 EA4 EA5 EA6 ET0 TC0 GC0 BS0 GB0 TB0 QM BC0 LS0 LC0 TF0 C00 L00 GL0 NX0 B1 B2 BL1 BL2 SEP
    SP1 SP2 RT RG RB RBL MI ST LO QC HC LC TC KOUT KLOOP.
  subst a0 a1 a4 a5 a6 t0.
  pose proof atop_range as ATR. word_range sp SPR.
  unfold AIMG_HI, Q_BATCH_BYTES, Q_MIN, AQUAR_Q, AQ_GCACHE in *. aqlit_w5.
  pose proof (munch_refl [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24); (BL, BL + 24)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  step. if_cases K0; zify_cond K0; [exfalso; try rewrite Z.mod_small in K0 by lia; lia|].   (* beqz a6 *)
  step.                                   (* ld a7,0(t0): p's next *)
  step.                                   (* sd a7,168(a0): the global head := next *)
  (* bnez a7: the tail := 0 when the global list empties; both ways meet at [a1115] *)
  match goal with |- evtF ?segs ?RN ?QQ (MS ?RR ?FF _ ?fcc ?rv ?mm0 ?ro) =>
    assert (KJ : forall mm, munch [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24); (BL, BL + 24)] m mm ->
              wmono asegs m mm -> mem_inv asegs mm -> stk asegs mm lo (bv_unsigned sp) ->
              rw_cells asegs mm (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) [C8 (Z_to_bv 64 (gcnt + 1)); C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (if nx =? 0 then 0 else gl));
                                         C8 (Z_to_bv 64 gb)] ->
              rw_cells asegs mm B [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)] ->
              rw_cells asegs mm BL [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 lsz); C8 (Z_to_bv 64 lcnt)] ->
              rw_cells asegs mm (bv_unsigned sp) [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)] ->
              evtF segs RN QQ (MS RR FF (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x110))) fcc rv mm ro))
  end.
  { intros mm MU2 WM2 MI2 ST2 QC2 HC2 LC2 TC2.
    clear QC HC LC TC MU WM MI ST.
    step.                                 (* add a6,a6,-1 *)
    step.                                 (* sd a6,160(a0): the count - 1 *)
    step.                                 (* ld t1,8(t0): p's size *)
    step.                                 (* ld t2,184(a0) *)
    step.                                 (* sub t1,t2,t1 *)
    step.                                 (* sd t1,184(a0): the size - p's *)
    rewrite wsubM in QC2.
    step.                                 (* mv t1,t0 *)
    step.                                 (* sd zero,0(t0): p's next := 0 *)
    step. if_cases K1; zify_cond K1; [| exfalso; try rewrite Z.mod_small in K1 by lia; lia].   (* bnez a4: tmp non-empty *)
    step.                                 (* sd t1,0(a5): pl's next := p *)
    step.                                 (* ld a5,8(t1): p's size *)
    step.                                 (* ld t0,24(sp) *)
    step.                                 (* add a5,t0,a5 *)
    step.                                 (* sd a5,24(sp): tmp's size + p's *)
    step.                                 (* ld t2,184(a0) *)
    step.                                 (* add a4,a4,1 *)
    step.                                 (* mv t0,a7 *)
    step.                                 (* mv a5,t1 *)
    step. if_cases K2; zify_cond K2.      (* bgeu a1,t2: out? *)
    - step.                               (* sd a4,0(sp): tmp's count *)
      step.                               (* sd t1,16(sp): tmp's tail *)
      assert (KC : 241591905 >= gb - bsz) by (clear -K2; lia).
      eapply evtF_eq; [| eapply (KOUT KC);
                         unfold turn_end; repeat (match goal with |- _ /\ _ => split end); eassumption ].
      cbv delta [mkR]; reflexivity.
    - assert (KC : 241591905 < gb - bsz) by (clear -K2; lia).
      eapply evtF_eq; [| eapply (KLOOP KC);
                         unfold turn_end; repeat (match goal with |- _ /\ _ => split end); eassumption ].
      cbv delta [mkR]; reflexivity. }
  step. if_cases K3; zify_cond K3.
  - (* taken: the global list goes on *)
    assert (NX : nx <> 0) by (intros ->; try rewrite Z.mod_small in K3 by lia; lia).
    apply KJ; try eassumption. rewrite (proj2 (Z.eqb_neq nx 0) NX). eassumption.
  - (* not taken: the global list is empty now, its tail := 0 *)
    assert (NX : nx = 0) by (try rewrite Z.mod_small in K3 by lia; lia).
    step.                                 (* sd zero,176(a0) *)
    apply KJ; try eassumption. subst nx. cbn [Z.eqb]. eassumption.
Qed.

(** the tmp cache empty: no tail to link, tmp's head := p ([a1115]) *)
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
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x158))) fc None mf (seg_rom asegs))) ->
  (Q_MIN < gb - bsz -> forall mf t1' t2' a7',
     turn_end0 m mf (bv_unsigned sp) B gcnt nx (if nx =? 0 then 0 else gl) (gb - bsz) B c0 l0 (tb + bsz)
               bsz bcnt lo (bv_unsigned sp) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp (Z_to_bv 64 nx) t1' t2' s0 s1 a0 a1 a2 a3 (Z_to_bv 64 (tcnt + 1)) (Z_to_bv 64 B)
                              (Z_to_bv 64 gcnt) a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None mf (seg_rom asegs))) ->
  evtF asegs RNG P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros EA0 EA1 EA4 EA6 ET0 TC00 TB00 GC0 BS0 GB0 QM BC0 C00 L00 TF0 GL0 NX0 B1 B2
    SP1 SP2 RT RG RB MI ST LO QC HC TC KOUT KLOOP.
  subst a0 a1 a4 a6 t0.
  pose proof atop_range as ATR. word_range sp SPR.
  unfold AIMG_HI, Q_BATCH_BYTES, Q_MIN, AQUAR_Q, AQ_GCACHE in *. aqlit_w5.
  pose proof (munch_refl [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  step. if_cases K0; zify_cond K0; [exfalso; try rewrite Z.mod_small in K0 by lia; lia|].   (* beqz a6 *)
  step.                                   (* ld a7,0(t0): p's next *)
  step.                                   (* sd a7,168(a0): the global head := next *)
  match goal with |- evtF ?segs ?RN ?QQ (MS ?RR ?FF _ ?fcc ?rv ?mm0 ?ro) =>
    assert (KJ : forall mm, munch [(bv_unsigned sp, bv_unsigned sp + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32); (B, B + 24)] m mm ->
              wmono asegs m mm -> mem_inv asegs mm -> stk asegs mm lo (bv_unsigned sp) ->
              rw_cells asegs mm (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) [C8 (Z_to_bv 64 (gcnt + 1)); C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (if nx =? 0 then 0 else gl));
                                         C8 (Z_to_bv 64 gb)] ->
              rw_cells asegs mm B [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 bcnt)] ->
              rw_cells asegs mm (bv_unsigned sp) [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 tf); C8 (Z_to_bv 64 l0); C8 (Z_to_bv 64 tb)] ->
              evtF segs RN QQ (MS RR FF (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x110))) fcc rv mm ro))
  end.
  { intros mm MU2 WM2 MI2 ST2 QC2 HC2 TC2.
    clear QC HC TC MU WM MI ST.
    step.                                 (* add a6,a6,-1 *)
    step.                                 (* sd a6,160(a0): the count - 1 *)
    step.                                 (* ld t1,8(t0): p's size *)
    step.                                 (* ld t2,184(a0) *)
    step.                                 (* sub t1,t2,t1 *)
    step.                                 (* sd t1,184(a0): the size - p's *)
    rewrite wsubM in QC2.
    step.                                 (* mv t1,t0 *)
    step.                                 (* sd zero,0(t0): p's next := 0 *)
    step. if_cases K1; zify_cond K1; [exfalso; try rewrite Z.mod_small in K1 by lia; lia|].   (* bnez a4: tmp empty *)
    step.                                 (*         *)
    step.                                 (* sd t1,8(sp): tmp's head := p *)
    step.                                 (*         *)
    step.                                 (* ld a5,8(t1): p's size *)
    step.                                 (* ld t0,24(sp) *)
    step.                                 (* add a5,t0,a5 *)
    step.                                 (* sd a5,24(sp): tmp's size + p's *)
    step.                                 (* ld t2,184(a0) *)
    step.                                 (* add a4,a4,1 *)
    step.                                 (* mv t0,a7 *)
    step.                                 (* mv a5,t1 *)
    step. if_cases K2; zify_cond K2.      (* bgeu a1,t2: out? *)
    - step.                               (* sd a4,0(sp): tmp's count *)
      step.                               (* sd t1,16(sp): tmp's tail *)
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
    step.                                 (* sd zero,176(a0) *)
    apply KJ; try eassumption. subst nx. cbn [Z.eqb]. eassumption.
Qed.

End CANSEC1.

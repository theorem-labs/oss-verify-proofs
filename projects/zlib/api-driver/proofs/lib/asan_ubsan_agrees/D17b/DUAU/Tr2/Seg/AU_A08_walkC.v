(*                      (             ): the MACHINE WALK of AU arm 8, part C: the extra field (take, the inlined dup with
   __asan_memcpy, the two checked stores), the name and the comment (dsl_cstr, the checked stores), the deflateSetHeader call
   (see AU_A08_walkA's header for the pin, the route and the register roles; part B for hblk8).
     au8_ex   +0x31a0  a1 := h+32 parked at SB+360 ; fe = 0 -> +0x3230 ; n := 0 (SB+528) ; dsl_take(V, 256, SB+528)
     au8_tk   +0x31c0  s3 := n ; 65536 < n -> +0x3230 ; s9 := p ; dsl_zalloc(V, n)
     au8_z2   +0x31e0  NULL -> +0x3230 ; s9 := q ; n = 0 -> +0x31fc ; __asan_memcpy(q, p, n)
     au8_mc   +0x31fc  shadow(h+24) = 0 ; q at h+24 ; shadow(h+32) = 0 ; n at h+32 ; then +0x3230
     au8_nmf  +0x3230  dsl_flag(V)
     au8_nm   +0x3238  s3 := h+40 ; fn = 0 -> +0x325c ; dsl_cstr(V)
     au8_nms  +0x3248  shadow(h+40) = 0 ; the name at h+40 ; then +0x325c
     au8_cmf  +0x325c  dsl_flag(V)
     au8_cm   +0x3264  s9 := h+56 ; fc = 0 -> +0x3288 ; dsl_cstr(V)
     au8_cms  +0x3274  shadow(h+56) = 0 ; the comment at h+56 ; then +0x3288
     au8_sh   +0x3288  deflateSetHeader(p, h) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require Import AU_A08_walkA AU_A08_walkB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition P8_RET_TK  : Z := (addr! (AddrAU.f_target_run + 0x31c0)).   (** ra of jal dsl_take *)
Definition P8_RET_Z2  : Z := (addr! (AddrAU.f_target_run + 0x31e0)).   (** ra of the extra's jal dsl_zalloc *)
Definition P8_RET_MC  : Z := (addr! (AddrAU.f_target_run + 0x31fc)).   (** ra of jal __asan_memcpy (also the n = 0 join) *)
Definition P8_NMF     : Z := (addr! (AddrAU.f_target_run + 0x3230)).   (** the name's flag *)
Definition P8_RET_F4  : Z := (addr! (AddrAU.f_target_run + 0x3238)).   (** ra of jal dsl_flag (name) *)
Definition P8_RET_C1  : Z := (addr! (AddrAU.f_target_run + 0x3248)).   (** ra of the name's jal dsl_cstr *)
Definition P8_CMF     : Z := (addr! (AddrAU.f_target_run + 0x325c)).   (** the comment's flag *)
Definition P8_RET_F5  : Z := (addr! (AddrAU.f_target_run + 0x3264)).   (** ra of jal dsl_flag (comment) *)
Definition P8_RET_C2  : Z := (addr! (AddrAU.f_target_run + 0x3274)).   (** ra of the comment's jal dsl_cstr *)
Definition P8_SETH    : Z := (addr! (AddrAU.f_target_run + 0x3288)).   (** the call of deflateSetHeader *)
Definition P8_RET_SH  : Z := (addr! (AddrAU.f_target_run + 0x3294)).   (** ra of jal deflateSetHeader *)

Section SegC.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au8_ex] +0x31a0 (a0 = fe): add a1,s6,32 ; sd a1,360(s1) ; beqz a0 -> +0x3230 ; sd zero,528(s1) ; li a1,256 ;
      add a2,s1,528 ; mv a0,s10 ; jal dsl_take *)
  Lemma au8_ex : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h fe : Z) (w360 w528 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> 0 <= fe < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 360) [C8 w360] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    rw_cells psegs m (SB + 528) [C8 w528] -> LibA.ExecF.rng RNG (SB + 528) 8 ->
    (fe = 0 -> forall m', munch [(SB + 360, SB + 368); (SB + 528, SB + 536)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 360) [C8 (wz (h + 32))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz 0) (wz (h + 32)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz P8_NMF) fc None m' (seg_rom psegs))) ->
    (fe <> 0 -> forall m', munch [(SB + 360, SB + 368); (SB + 528, SB + 536)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 360) [C8 (wz (h + 32))] -> rw_cells psegs m' (SB + 528) [C8 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_TK) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz 256) (wz (SB + 528)) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_take) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz fe) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_F3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB H0 HB FR MI C360 R360 C528 R528 K0 K1. unfold P8_RET_F3, P8_NMF, P8_RET_TK in *.
    (* ONE munch over both slots: zstep checks every store against every munch hypothesis in context *)
    pose proof (munch_refl [(SB + 360, SB + 368); (SB + 528, SB + 536)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add a1,s6,32 ; sd a1,360(s1) ; beqz a0 *)
    zstep. first [ zstep | au8_probe 40 ]. zstep.
    destruct (Z.eq_dec fe 0) as [F0|F1].
    - subst fe. brF_t B. try clear B. first [ eapply K0; [reflexivity| eassumption ..] | au8_probe 41 ].
    - brF_f B. try clear B.
      (* sd zero,528(s1) ; li a1,256 ; add a2,s1,528 ; mv a0,s10 ; jal dsl_take *)
      first [ zstep | au8_probe 42 ]. do 4 zstep.
      first [ eapply K1; [exact F1| eassumption ..] | au8_probe 43 ].
  Qed.

  (** [au8_tk] +0x31c0 (a0 = p): ld s3,528(s1) ; lui a1,0x10 ; bltu a1,s3 -> +0x3230 ; mv a2,a0 ; mv a0,s10 ; mv a1,s3 ;
      mv s9,a2 ; jal dsl_zalloc *)
  Lemma au8_tk : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V p n : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= p < 2^64 -> 0 <= n < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 528) [C8 (wz n)] -> LibA.ExecF.rng RNG (SB + 528) 8 ->
    (65536 < n -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz p) (wz 65536) x12 x13 x14 x15 x16 x17
                                            x18 (wz n) x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                                       F (wz P8_NMF) fc None m (seg_rom psegs))) ->
    (n <= 65536 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_Z2) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz n) (wz p) x13 x14 x15 x16 x17
                                             x18 (wz n) x20 x21 x22 x23 x24 (wz p) (wz V) x27 x28 x29 x30 x31)
                                        F (wz AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_TK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB PR NR MI C528 R528 KB KZ. unfold P8_RET_TK, P8_NMF, P8_RET_Z2 in *.
    (* ld s3,528(s1) ; lui a1,0x10 ; bltu a1,s3 *)
    zstep. zstep. zstep.
    destruct (Z_lt_le_dec 65536 n) as [NB|NS].
    - brF_t B. try clear B. first [ exact (KB NB) | au8_probe 44 ].
    - brF_f B. try clear B. do 5 zstep. first [ exact (KZ NS) | au8_probe 45 ].
  Qed.

  (** [au8_z2] +0x31e0 (a0 = q): beqz a0 -> +0x3230 ; mv a1,s9 ; mv s9,a0 ; beqz s3 -> +0x31fc ; mv a0,s9 ; mv a2,s3 ;
      jal __asan_memcpy *)
  Lemma au8_z2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V p q n : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 <= p < 2^64 -> 0 <= q < 2^64 -> 0 <= n < 2^64 ->
    (q = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                        x18 (wz n) x20 x21 x22 x23 x24 (wz p) (wz V) x27 x28 x29 x30 x31)
                                   F (wz P8_NMF) fc None m (seg_rom psegs))) ->
    (q <> 0 -> n = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz q) (wz p) x12 x13 x14 x15 x16 x17
                                                  x18 (wz n) x20 x21 x22 x23 x24 (wz q) (wz V) x27 x28 x29 x30 x31)
                                             F (wz P8_RET_MC) fc None m (seg_rom psegs))) ->
    (q <> 0 -> n <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_MC) x2 x3 x4 x5 x6 x7 x8 x9 (wz q) (wz p) (wz n) x13 x14 x15 x16 x17
                                                   x18 (wz n) x20 x21 x22 x23 x24 (wz q) (wz V) x27 x28 x29 x30 x31)
                                              F (wz AddrAU.f___asan_memcpy) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz q) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz n) x20 x21 x22 x23 x24 (wz p) (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_Z2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR QR NR KN K0 KC. unfold P8_RET_Z2, P8_NMF, P8_RET_MC in *.
    (* beqz a0 *)
    zstep. destruct (Z.eq_dec q 0) as [Q0|Q1].
    - subst q. brF_t B. try clear B. first [ exact (KN eq_refl) | au8_probe 46 ].
    - brF_f B. try clear B.
      (* mv a1,s9 ; mv s9,a0 ; beqz s3 *)
      zstep. zstep. zstep. destruct (Z.eq_dec n 0) as [N0|N1].
      + subst n. brF_t B. try clear B. first [ exact (K0 Q1 eq_refl) | au8_probe 47 ].
      + brF_f B. try clear B. do 3 zstep. first [ exact (KC Q1 N1) | au8_probe 48 ].
  Qed.

  (** [au8_mc] +0x31fc: add a0,s6,24 ; srl a1,a0,3 ; add a1,a1,s4 ; lbu a1,0(a1) ; ld a3,360(s1) ; bnez a1 (not taken) ;
      sd s9,24(s6) ; srl a0,a3,3 ; add a0,a0,s4 ; lb a1,0(a0) ; ld a0,528(s1) ; bnez a1 (not taken) ; sw a0,0(a3) ;
      then +0x3230 *)
  Lemma au8_mc : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h sho q n : Z) (w24 w32 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> 0 <= q < 2^64 -> 0 <= n < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 360) [C8 (wz (h + 32))] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    rw_cells psegs m (SB + 528) [C8 (wz n)] -> LibA.ExecF.rng RNG (SB + 528) 8 ->
    rw_cells psegs m (h + 24) [C8 w24] -> LibA.ExecF.rng RNG (h + 24) 8 ->
    rw_cells psegs m (h + 32) [C4 w32] -> LibA.ExecF.rng RNG (h + 32) 4 ->
    u8ro psegs m (Z.shiftr (h + 24) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 24) 3 + sho) 1 ->
    u8ro psegs m (Z.shiftr (h + 32) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 32) 3 + sho) 1 ->
    (forall m' (y10 y11 y13 : word), munch [(h + 24, h + 32); (h + 32, h + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (h + 24) [C8 (wz q)] -> rw_cells psegs m' (h + 32) [C4 (wz n)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) y10 y11 x12 y13 x14 x15 x16 x17
                                 x18 x19 (wz sho) x21 (wz h) x23 x24 (wz q) (wz V) x27 x28 x29 x30 x31)
                            F (wz P8_NMF) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sho) x21 (wz h) x23 x24 (wz q) (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_MC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HB QR NR MI C360 R360 C528 R528 C24 R24 C32 R32 SH24 RS24 SH32 RS32 K.
    unfold P8_RET_MC, P8_NMF in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 24) ltac:(lia)) as Q24. pose proof (shr3_rngA8 h 24 ltac:(lia) ltac:(lia)) as G24.
    pose proof (shr3_leA8 (h + 32) ltac:(lia)) as Q32. pose proof (shr3_rngA8 h 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (munch_refl [(h + 24, h + 32); (h + 32, h + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1A SH24.
    (* add a0,s6,24 ; srl a1,a0,3 ; add a1,a1,s4 ; lbu a1,0(a1) ; ld a3,360(s1) ; bnez a1 *)
    zstep. zstep. zstep. first [ zstep | au8_probe 49 ]. zstep. zstep. brF_f0 G1.
    (* sd s9,24(s6) *)
    first [ zstep | au8_probe 50 ].
    (* the h+32 shadow byte's read fact after the h+24 store (apart: SEP1) *)
    sh1A SH32.
    (* srl a0,a3,3 ; add a0,a0,s4 ; lb a1,0(a0) ; ld a0,528(s1) ; bnez a1 *)
    zstep. zstep. first [ zstep | au8_probe 51 ]. rewrite ?au8_sxb0. zstep. zstep. brF_f0 G2.
    (* sw a0,0(a3) ; then +0x3230 *)
    first [ zstep | au8_probe 52 ].
    first [ eapply K; eassumption | au8_probe 53 ].
  Qed.

  (** [au8_nmf] +0x3230: mv a0,s10 ; jal dsl_flag *)
  Lemma au8_nmf : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_F4) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_flag) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_NMF) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P8_NMF, P8_RET_F4 in *. zstep. zstep. first [ exact K | au8_probe 54 ]. Qed.

  (** [au8_nm] +0x3238 (a0 = fn): add s3,s6,40 ; beqz a0 -> +0x325c ; mv a0,s10 ; jal dsl_cstr *)
  Lemma au8_nm : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V h fv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < h -> h + 80 <= 2^64 -> 0 <= fv < 2^64 ->
    (fv = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                         x18 (wz (h + 40)) x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                                    F (wz P8_CMF) fc None m (seg_rom psegs))) ->
    (fv <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_C1) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                                          x18 (wz (h + 40)) x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                                     F (wz AddrAU.f_dsl_cstr) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_F4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros H0 HB FR K0 K1. unfold P8_RET_F4, P8_CMF, P8_RET_C1 in *.
    zstep. zstep. destruct (Z.eq_dec fv 0) as [F0|F1].
    - subst fv. brF_t B. try clear B. first [ exact (K0 eq_refl) | au8_probe 55 ].
    - brF_f B. try clear B. zstep. zstep. first [ exact (K1 F1) | au8_probe 56 ].
  Qed.

  (** [au8_nms] +0x3248 (a0 = the name's pointer): srl a1,s3,3 ; add a1,a1,s4 ; lbu a1,0(a1) ; bnez a1 (not taken) ;
      sd a0,0(s3) ; then +0x325c *)
  Lemma au8_nms : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB h sho nv : Z) (w40 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> 0 <= nv < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (h + 40) [C8 w40] -> LibA.ExecF.rng RNG (h + 40) 8 ->
    u8ro psegs m (Z.shiftr (h + 40) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 40) 3 + sho) 1 ->
    (forall m' (y11 : word), munch [(h + 40, h + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (h + 40) [C8 (wz nv)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz nv) y11 x12 x13 x14 x15 x16 x17
                                 x18 (wz (h + 40)) (wz sho) x21 (wz h) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P8_CMF) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz nv) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (h + 40)) (wz sho) x21 (wz h) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P8_RET_C1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HB NR MI C40 R40 SHK RSH K. unfold P8_RET_C1, P8_CMF in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 40) ltac:(lia)) as Q40. pose proof (shr3_rngA8 h 40 ltac:(lia) ltac:(lia)) as G40.
    pose proof (munch_refl [(h + 40, h + 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1A SHK.
    zstep. zstep. first [ zstep | au8_probe 57 ]. zstep. brF_f0 G1.
    first [ zstep | au8_probe 58 ].
    first [ eapply K; eassumption | au8_probe 59 ].
  Qed.

  (** [au8_cmf] +0x325c: mv a0,s10 ; jal dsl_flag *)
  Lemma au8_cmf : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_F5) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_flag) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_CMF) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P8_CMF, P8_RET_F5 in *. zstep. zstep. first [ exact K | au8_probe 60 ]. Qed.

  (** [au8_cm] +0x3264 (a0 = fc): add s9,s6,56 ; beqz a0 -> +0x3288 ; mv a0,s10 ; jal dsl_cstr *)
  Lemma au8_cm : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V h fv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < h -> h + 80 <= 2^64 -> 0 <= fv < 2^64 ->
    (fv = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                         x18 x19 x20 x21 (wz h) x23 x24 (wz (h + 56)) (wz V) x27 x28 x29 x30 x31)
                                    F (wz P8_SETH) fc None m (seg_rom psegs))) ->
    (fv <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_C2) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                                          x18 x19 x20 x21 (wz h) x23 x24 (wz (h + 56)) (wz V) x27 x28 x29 x30 x31)
                                     F (wz AddrAU.f_dsl_cstr) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_F5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros H0 HB FR K0 K1. unfold P8_RET_F5, P8_SETH, P8_RET_C2 in *.
    zstep. zstep. destruct (Z.eq_dec fv 0) as [F0|F1].
    - subst fv. brF_t B. try clear B. first [ exact (K0 eq_refl) | au8_probe 61 ].
    - brF_f B. try clear B. zstep. zstep. first [ exact (K1 F1) | au8_probe 62 ].
  Qed.

  (** [au8_cms] +0x3274 (a0 = the comment's pointer): srl a1,s9,3 ; add a1,a1,s4 ; lbu a1,0(a1) ; bnez a1 (not taken) ;
      sd a0,0(s9) ; then +0x3288 *)
  Lemma au8_cms : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB h sho cv : Z) (w56 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> 0 <= cv < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (h + 56) [C8 w56] -> LibA.ExecF.rng RNG (h + 56) 8 ->
    u8ro psegs m (Z.shiftr (h + 56) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 56) 3 + sho) 1 ->
    (forall m' (y11 : word), munch [(h + 56, h + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (h + 56) [C8 (wz cv)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz cv) y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz sho) x21 (wz h) x23 x24 (wz (h + 56)) x26 x27 x28 x29 x30 x31)
                            F (wz P8_SETH) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz cv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sho) x21 (wz h) x23 x24 (wz (h + 56)) x26 x27 x28 x29 x30 x31)
                         F (wz P8_RET_C2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HB CR MI C56 R56 SHK RSH K. unfold P8_RET_C2, P8_SETH in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 56) ltac:(lia)) as Q56. pose proof (shr3_rngA8 h 56 ltac:(lia) ltac:(lia)) as G56.
    pose proof (munch_refl [(h + 56, h + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1A SHK.
    zstep. zstep. first [ zstep | au8_probe 63 ]. zstep. brF_f0 G1.
    first [ zstep | au8_probe 64 ].
    first [ eapply K; eassumption | au8_probe 65 ].
  Qed.

  (** [au8_sh] +0x3288: mv a0,s8 ; mv a1,s6 ; jal deflateSetHeader *)
  Lemma au8_sh : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (p h : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_SH) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz h) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz h) x23 (wz p) x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_deflateSetHeader) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz h) x23 (wz p) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P8_SETH) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P8_SETH, P8_RET_SH in *. do 3 zstep. first [ exact K | au8_probe 66 ]. Qed.
End SegC.

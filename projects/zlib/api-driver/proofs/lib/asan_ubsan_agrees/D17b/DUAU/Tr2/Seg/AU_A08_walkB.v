(*                      (             ): the MACHINE WALK of AU arm 8, part B: the hset return, the grant and the five
   operands with their shadow-checked stores (see AU_A08_walkA's header for the pin, the route and the register roles).
     au8_hs    +0x30cc  s3 := 1 ; then the grant
     au8_grant +0x30d0  s2 := op ; dsl_zalloc(V, 80)
     au8_z1    +0x30e0  NULL -> +0x3324 -> the tail ; s6 := h ; dsl_flag(V)
     au8_f1    +0x30f0  UBSan (h & 7 = 0) ; s4 := SHB ; shadow(h) = 0 ; text at h ; dsl_u32(V)
     au8_t32   +0x3118  shadow(h+8) = 0 ; time at h+8 ; dsl_u8(V)
     au8_os    +0x3138  shadow(h+20) = 0 ; os at h+20 ; dsl_u8(V)
     au8_xf    +0x3158  shadow(h+16) = 0 ; rewound to SB+232 ; xflags at h+16 ; dsl_flag(V)
     au8_hc    +0x317c  s5 := h+68 ; its shadow address to SB+168 ; shadow(h+68) = 0 ; hcrc at h+68 ; dsl_flag(V)
   The shadow byte of each store is 0 (a fresh 80-byte ASan heap block): its lb / lbu leaves 0 and the bnez to the report /
   partial-granule path is not taken. Shadow facts are NOT carried across the stores here: the caller transports them. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require Import AU_A08_walkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** shift bounds (11-15 Both/DUA/Sp/A7_segA.shr3_leA,    ) *)
Lemma shr3_leA8 : forall x, 0 <= x -> 0 <= Z.shiftr x 3 /\ 8 * Z.shiftr x 3 <= x.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
  apply Z.mul_div_le. lia.
Qed.

(** a shadow check's branch on a literal 0 byte: zstep may already have resolved it (11-15 A7_segA.brF_t0, the bnez form) *)
Ltac brF_f0 K :=
  first [ brF_f K; try clear K
        | lazymatch goal with |- LibA.ExecF.evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (LibA.ExecF.evtF s r q (MS R Fr b x y z w)) end
        | idtac ].

(** a read fact for a one-byte shadow cell (11-15 A7_segA.sh1,    ) *)
Ltac sh1A H :=
  lazymatch type of H with u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m A [b] 0 b (wa A) H eq_refl ltac:(cbn [length]; lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.

(** the shadow bytes of h .. h+72 lie in the 10 bytes from shadow(h) (11-15 A8_segA.shr3_rngA,    ) *)
Lemma shr3_rngA8 : forall x c, 0 <= x -> 0 <= c <= 72 -> Z.shiftr x 3 <= Z.shiftr (x + c) 3 < Z.shiftr x 3 + 10.
Proof.
  intros x c Hx Hc. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** the header block h (80 bytes) and its 10 shadow bytes, apart from each other and from the slot frame SB .. SB+536
    (11-15 A8_segA.hblkA at the AU frame; the shadow offset [sho] as loaded from SB+392) *)
Definition hblk8 (SB sho h : Z) : Prop :=
  0 < h /\ h + 80 <= 2^64 /\ 0 <= sho /\ Z.shiftr h 3 + sho + 10 <= 2^64
  /\ (Z.shiftr h 3 + sho + 10 <= h \/ h + 80 <= Z.shiftr h 3 + sho)
  /\ (h + 80 <= SB \/ SB + 536 <= h)
  /\ (Z.shiftr h 3 + sho + 10 <= SB \/ SB + 536 <= Z.shiftr h 3 + sho).

Definition P8_RET_HS' : Z := P8_RET_HS.

Section SegB.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au8_grant] +0x30d0: mv s2,s6 ; li a1,80 ; mv a0,s10 ; jal dsl_zalloc *)
  Lemma au8_grant : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_Z1) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz 80) x12 x13 x14 x15 x16 x17
                              x22 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_GRANT) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P8_GRANT, P8_RET_Z1 in *. do 4 zstep. first [ exact K | au8_probe 10 ]. Qed.

  (** [au8_hs] +0x30cc: li s3,1 ; then the grant (+0x30d0) *)
  Lemma au8_hs : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_Z1) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz 80) x12 x13 x14 x15 x16 x17
                              x22 (wz 1) x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_HS) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P8_RET_HS, P8_RET_Z1 in *. do 5 zstep. first [ exact K | au8_probe 11 ]. Qed.

  (** [au8_z1] +0x30e0 (a0 = h): beqz a0 -> +0x3324 (li s8,1 ; mv s6,s2 ; j +0x35e4) ; mv s6,a0 ; mv a0,s10 ; jal dsl_flag *)
  Lemma au8_z1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V h : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= h < 2^64 ->
    (h = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                        x18 x19 x20 x21 x18 x23 (wz 1) x25 (wz V) x27 x28 x29 x30 x31)
                                   F (wz P8_ACCT) fc None m (seg_rom psegs))) ->
    (h <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_F1) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                                        x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                                   F (wz AddrAU.f_dsl_flag) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz h) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_Z1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros HR K0 K1. unfold P8_RET_Z1, P8_ACCT, P8_RET_F1 in *.
    zstep. destruct (Z.eq_dec h 0) as [H0|H1].
    - subst h. brF_t B. try clear B. do 3 zstep. first [ exact (K0 eq_refl) | au8_probe 12 ].
    - brF_f B. try clear B. do 3 zstep. first [ exact (K1 H1) | au8_probe 13 ].
  Qed.

  (** [au8_f1] +0x30f0 (a0 = text): and a1,s6,7 ; bnez a1 -> unimp (not taken) ; srl a2,s6,3 ; ld s4,392(s1) ;
      add a2,a2,s4 ; lb a2,0(a2) ; bnez a2 (not taken) ; sw a0,0(s6) ; mv a0,s10 ; jal dsl_u32 *)
  Lemma au8_f1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h sho tx : Z) (w0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> h mod 8 = 0 -> 0 <= sho -> Z.shiftr h 3 + sho < 2^64 ->
    0 <= tx < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 392) [C8 (wz sho)] -> LibA.ExecF.rng RNG (SB + 392) 8 ->
    rw_cells psegs m h [C4 w0] -> LibA.ExecF.rng RNG h 4 ->
    u8ro psegs m (Z.shiftr h 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr h 3 + sho) 1 ->
    (forall m' (y11 y12 : word), munch [(h, h + 4)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' h [C4 (wz tx)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_U32) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u32) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz tx) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_F1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB H0 HB H8 SH0 SHB TXR MI C392 R392 C0 R0 SHK RSH K.
    unfold P8_RET_F1, P8_RET_U32 in *.
    pose proof (shr3_leA8 h ltac:(lia)) as Q0.
    sh1A SHK.
    (* and a1,s6,7 ; bnez a1 (UBSan: not to the trap) *)
    zstep. zstep. rewrite ?(land7_mod8 h) by lia. brF_f0 U0.
    (* srl a2,s6,3 ; ld s4,392(s1) ; add a2,a2,s4 ; lb a2,0(a2) ; bnez a2 *)
    zstep. zstep. zstep. first [ zstep | au8_probe 14 ]. rewrite ?au8_sxb0. zstep. brF_f0 G1.
    pose proof (munch_refl [(h, h + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sw a0,0(s6) ; mv a0,s10 ; jal dsl_u32 *)
    first [ zstep | au8_probe 15 ]. zstep. zstep.
    first [ eapply K; eassumption | au8_probe 16 ].
  Qed.

  (** [au8_t32] +0x3118 (a0 = time): add a1,s6,8 ; srl a2,a1,3 ; add a2,a2,s4 ; lbu a2,0(a2) ; bnez a2 (not taken) ;
      sd a0,8(s6) ; mv a0,s10 ; jal dsl_u8 *)
  Lemma au8_t32 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h sho tm : Z) (w8 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> 0 <= tm < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (h + 8) [C8 w8] -> LibA.ExecF.rng RNG (h + 8) 8 ->
    u8ro psegs m (Z.shiftr (h + 8) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 8) 3 + sho) 1 ->
    (forall m' (y11 y12 : word), munch [(h + 8, h + 16)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (h + 8) [C8 (wz tm)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_U8A) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz tm) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_U32) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HB TR MI C8 R8 SHK RSH K. unfold P8_RET_U32, P8_RET_U8A in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 8) ltac:(lia)) as Q8. pose proof (shr3_rngA8 h 8 ltac:(lia) ltac:(lia)) as G8.
    sh1A SHK.
    (* add a1,s6,8 ; srl a2,a1,3 ; add a2,a2,s4 ; lbu a2,0(a2) ; bnez a2 *)
    zstep. zstep. zstep. first [ zstep | au8_probe 20 ]. zstep. brF_f0 G1.
    pose proof (munch_refl [(h + 8, h + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd a0,8(s6) ; mv a0,s10 ; jal dsl_u8 *)
    first [ zstep | au8_probe 21 ]. zstep. zstep.
    first [ eapply K; eassumption | au8_probe 22 ].
  Qed.

  (** [au8_os] +0x3138 (a0 = os): add a1,s6,20 ; srl a2,a1,3 ; add a2,a2,s4 ; lb a2,0(a2) ; bnez a2 (not taken) ;
      sw a0,20(s6) ; mv a0,s10 ; jal dsl_u8 *)
  Lemma au8_os : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h sho osv : Z) (w20 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> 0 <= osv < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (h + 20) [C4 w20] -> LibA.ExecF.rng RNG (h + 20) 4 ->
    u8ro psegs m (Z.shiftr (h + 20) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 20) 3 + sho) 1 ->
    (forall m' (y11 y12 : word), munch [(h + 20, h + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (h + 20) [C4 (wz osv)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_U8B) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz osv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_U8A) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HB OR MI C20 R20 SHK RSH K. unfold P8_RET_U8A, P8_RET_U8B in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 20) ltac:(lia)) as Q20. pose proof (shr3_rngA8 h 20 ltac:(lia) ltac:(lia)) as G20.
    sh1A SHK.
    zstep. zstep. zstep. first [ zstep | au8_probe 23 ]. rewrite ?au8_sxb0. zstep. brF_f0 G1.
    pose proof (munch_refl [(h + 20, h + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    first [ zstep | au8_probe 24 ]. zstep. zstep.
    first [ eapply K; eassumption | au8_probe 25 ].
  Qed.

  (** [au8_xf] +0x3158 (a0 = xflags): add a1,s6,16 ; srl a2,a1,3 ; add a2,a2,s4 ; lb a2,0(a2) ; bnez a2 (not taken) ;
      sd s3,232(s1) (rewound) ; sw a0,16(s6) ; mv a0,s10 ; jal dsl_flag *)
  Lemma au8_xf : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h sho xfv : Z) (w16 w232 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> 0 <= xfv < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (h + 16) [C4 w16] -> LibA.ExecF.rng RNG (h + 16) 4 ->
    rw_cells psegs m (SB + 232) [C8 w232] -> LibA.ExecF.rng RNG (SB + 232) 8 ->
    u8ro psegs m (Z.shiftr (h + 16) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 16) 3 + sho) 1 ->
    (forall m' (y11 y12 : word), munch [(SB + 232, SB + 240); (h + 16, h + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 232) [C8 x19] -> rw_cells psegs m' (h + 16) [C4 (wz xfv)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_F2) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz xfv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_U8B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HB XR MI C16 R16 C232 R232 SHK RSH K. unfold P8_RET_U8B, P8_RET_F2 in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 16) ltac:(lia)) as Q16. pose proof (shr3_rngA8 h 16 ltac:(lia) ltac:(lia)) as G16.
    sh1A SHK.
    zstep. zstep. zstep. first [ zstep | au8_probe 26 ]. rewrite ?au8_sxb0. zstep. brF_f0 G1.
    pose proof (munch_refl [(SB + 232, SB + 240); (h + 16, h + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s3,232(s1) ; sw a0,16(s6) ; mv a0,s10 ; jal dsl_flag *)
    first [ zstep | au8_probe 27 ]. first [ zstep | au8_probe 28 ]. zstep. zstep.
    first [ eapply K; eassumption | au8_probe 29 ].
  Qed.

  (** [au8_hc] +0x317c (a0 = hcrc): add s5,s6,68 ; srl a1,s5,3 ; add a1,a1,s4 ; sd a1,168(s1) (its shadow address
      parked) ; lb a1,0(a1) ; bnez a1 (not taken) ; sw a0,0(s5) ; mv a0,s10 ; jal dsl_flag *)
  Lemma au8_hc : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h sho hcv : Z) (w68 w168 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> 0 <= hcv < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (h + 68) [C4 w68] -> LibA.ExecF.rng RNG (h + 68) 4 ->
    rw_cells psegs m (SB + 168) [C8 w168] -> LibA.ExecF.rng RNG (SB + 168) 8 ->
    u8ro psegs m (Z.shiftr (h + 68) 3 + sho) [Z_to_bv 8 0] -> LibA.ExecF.rng RNG (Z.shiftr (h + 68) 3 + sho) 1 ->
    (forall m' (y11 : word), munch [(SB + 168, SB + 176); (h + 68, h + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 168) [C8 (wz (Z.shiftr (h + 68) 3 + sho))] -> rw_cells psegs m' (h + 68) [C4 (wz hcv)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_F3) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz sho) (wz (h + 68)) (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz hcv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sho) x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_F2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HB HR MI C68 R68 C168 R168 SHK RSH K. unfold P8_RET_F2, P8_RET_F3 in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 68) ltac:(lia)) as Q68. pose proof (shr3_rngA8 h 68 ltac:(lia) ltac:(lia)) as G68.
    pose proof (munch_refl [(SB + 168, SB + 176); (h + 68, h + 72)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add s5,s6,68 ; srl a1,s5,3 ; add a1,a1,s4 ; sd a1,168(s1) *)
    zstep. zstep. zstep. first [ zstep | au8_probe 30 ].
    (* the shadow byte's read fact AFTER the frame store (SHK carried across it: the frame is apart from h's shadow) *)
    sh1A SHK.
    first [ zstep | au8_probe 31 ]. rewrite ?au8_sxb0. zstep. brF_f0 G1.
    (* sw a0,0(s5) ; mv a0,s10 ; jal dsl_flag *)
    first [ zstep | au8_probe 32 ]. zstep. zstep.
    first [ eapply K; eassumption | au8_probe 33 ].
  Qed.
End SegB.

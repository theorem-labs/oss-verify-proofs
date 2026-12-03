(*                       U_A02_proof.v = segment U_A02 (UBSan arm 2, uncompress; api r2          UBSAN pin            ,
   lps         ): PART 1 the machine walk (uu2_s0 .. uu2_s5), PART 2 the top (uncompress_U, U_A02_stmt_proof), the
   second =         's U_A02_c14t3.v (        ) =             's     text U_A02_c14t2.v (                   's
   rw_cells_merge3 for the sc_out merges, the uncompress2 tail as Lemma uncompress2_tailU) +         's Lemma uncompress_tailU
   (the uncompress tail, same generator), all over my core c14 (        ). *)
(*                      (api r2          UBSAN, pin                     , lps         ): segment U_A02 = ARM 2
   (uncompress) of target_run on the r2 UBSan pin, the proof of                's U_A02_stmt. Route (       , UBSan
   section): dsl_step is inlined in the r2 UBSan target_run, so the walk has the PLAIN shape;                 11-15 plain
   proof (w2 sources D17b/DP/Sp/P_uncompressO.v, P_uncompressO_head.v: ou2_s0 .. ou2_s5) with the r2 UBSan values.
   PART 1: the machine pieces, read off the r2 UBSan target_run listing (symbol + offset):
     +0xbe4  ld a1,8(s8) (sc_in) ; li s10,2 ; bnez ; [j +0x2944] ; ld a0,16(s8) (sc_out) ; bnez ; [j +0x2944] ;
             add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes                                     (uu2_s0)
     +0xc10  mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 ; mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 ; the u16 and its mod 16385
             (mul by 65533, the quotient's two halves) ; sd dlen at sp+264 ; sd slen at sp+1152 ; add a0,sp,504 ;
             jal dsl_flag                                                                               (uu2_s1)
     +0xc68  ld a2 = sc_in ; ld a4 = sc_out ; mv s2,a0 (two) ; add a1,sp,264 ; bnez a0 ;
             two = 0: [j +0x2228] mv a0,a4 ; mv a3,s0 ; jal uncompress ;
             two = 1: add a3,sp,1152 ; mv a0,a4 ; jal uncompress2                                       (uu2_s1b)
     +0x2234 back from uncompress: mv s1,a0 ; mv a4,s0 ; the note's arguments ; jal dsl_note           (uu2_s2u)
     +0xc8c  back from uncompress2: ld a4,1152(sp) ; mv s1,a0 ; j +0x223c ; the note's arguments ; jal dsl_note (uu2_s2u2)
     +0x2258 back from the note: rc <> 0 or dlen' > 16384: +0x23d8 ; else dsl_report(V, "  out", 0, sc_out, dlen')
                                                                                                        (uu2_s3)
     +0x2280 back from the report: ld a2 = sc_out ; ld a3 = dlen' ; add a0,sp,504 ; li a1,1 ; j +0x23b8 ; jal keep
                                                                                                        (uu2_s4)
     +0x23bc back from keep: j +0x23d8                                                                  (uu2_s4r)
     +0x23d8 snez s10,s1 ; j +0x2944 (P_ACCT)                                                          (uu2_s5)
   r2 UBSan changes from the 11-15 plain route: V at SPF+504 (was 536), dlen at SPF+264 = P_S_OFF (was 296), slen at
   SPF+1152 = P_LOCALS_OFF (was 1184), the statics base in s8 = x24 (was s6), the rc flag in s10 = x26 (was s11), the
   accounting tail P_ACCT = target_run+0x2944 (was +0x3c88); dsl_u8 is CALLED twice (the plain pin inlines the u16) and
   dsl_flag is CALLED (the plain pin inlines it); the mod 16385 is clang's multiply-by-65533 form. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_UU_ENTRY : Z := (addr! (AddrU.f_target_run + 0xbe4)).       (** = P_ARM_ENTRY 2 *)
Definition P_UU_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0xc10)).   (** ra of the jal stage_bytes *)
Definition P_UU_RET_U8A : Z := (addr! (AddrU.f_target_run + 0xc1c)).     (** ra of the first jal dsl_u8 *)
Definition P_UU_RET_U8B : Z := (addr! (AddrU.f_target_run + 0xc28)).     (** ra of the second jal dsl_u8 *)
Definition P_UU_RET_FLAG : Z := (addr! (AddrU.f_target_run + 0xc68)).    (** ra of the jal dsl_flag *)
Definition P_UU_RET_UNC2 : Z := (addr! (AddrU.f_target_run + 0xc8c)).    (** ra of the jal uncompress2 *)
Definition P_UU_RET_UNC : Z := (addr! (AddrU.f_target_run + 0x2234)).    (** ra of the jal uncompress *)
Definition P_UU_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2258)).   (** ra of the jal dsl_note *)
Definition P_UU_RET_REP : Z := (addr! (AddrU.f_target_run + 0x2280)).    (** ra of the jal dsl_report *)
Definition P_UU_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0x23bc)).   (** ra of the jal keep: j +0x23d8 *)
Definition P_UU_TAIL : Z := (addr! (AddrU.f_target_run + 0x23d8)).       (** snez s10,s1 ; j P_ACCT *)
Definition P_UU_FMT : Z := AddrU.a_target_run_68.                         (** "uncompress two=%d in=%lu used=%lu rc=%d\n" *)
Definition P_UU_OUT : Z := AddrU.a_target_run_20.                         (** "  out" *)

Lemma P_UU_ENTRY_arm : P_UU_ENTRY = P_ARM_ENTRY 2.
Proof. vm_compute. reflexivity. Qed.

(** +0xbe4: the two NULL tests (sc_in, sc_out: the statics' cells +8 / +16), stage_bytes(V, sc_in, 8192, K_ZBUF)
    (11-15 ou2_s0, P_uncompressO_head.v l.49) *)
Lemma uu2_s0 : forall (Q : machine_state -> Prop) (SP sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* sc_in = NULL: skip *)
  (sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL: skip *)
  (sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI SI SO K0 K1 KC.
  unfold P_UU_ENTRY, P_UU_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a1,8(s8) ; li s10,2 ; bnez a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0. (* j +0x2944 *) zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1. (* j +0x2944 *) zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

(** the u16 bounded by SC_OUT, clang's form: x = lo + 256 hi ; q = (x * 65533) >> 30 ; x - (q << 14 | q mod 4), as a 32-bit
    word, zero-extended from 16 bits = x mod 16385, on all 65536 byte pairs *)
Lemma two_bytes_mod16385 : forall g : Z -> Z -> Z,
  zforallb 256 0 (fun x => zforallb 256 0 (fun y => Z.eqb (g x y) ((x + 256 * y) mod 16385))) = true ->
  forall x y, 0 <= x < 256 -> 0 <= y < 256 -> g x y = (x + 256 * y) mod 16385.
Proof.
  intros g H x y Hx Hy.
  pose proof (zforallb_spec 256 0 _ H x ltac:(change (0 + Z.of_nat 256) with 256; lia)) as Hx'. cbv beta in Hx'.
  pose proof (zforallb_spec 256 0 _ Hx' y ltac:(change (0 + Z.of_nat 256) with 256; lia)) as Hy'. cbv beta in Hy'.
  apply Z.eqb_eq in Hy'. exact Hy'.
Qed.

Lemma bv_wrap32_smallU : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof.
  intros z H. unfold bv_wrap. replace (bv_modulus 32) with (2^32) by reflexivity. apply Z.mod_small; exact H.
Qed.

(** the same identity in the exact form the walk leaves in a0 after +0xc28 .. +0xc54 (x = lo | (hi << 8) as a 32-bit
    word; q = (x * 65533 mod 2^64) >> 30; a0 = zext16 (sext32 (x - ((q << 14) | sext32 (wrap32 (x * 65533) >> 30))))),
    proved symbolically: q = x / 16385 <= 3, so (q << 14) | q = 16385 q *)
Lemma mod16385_clang : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  (bv_swrap 32
     (Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a -
      Z.lor (Z.shiftl (Z.shiftr ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                   mod 18446744073709551616) 30) 14 mod 18446744073709551616)
            (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                                  mod 18446744073709551616)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb.
  pose proof (byte_cases (fun c => Z.eqb (bv_swrap 32 (Z.shiftl c 8) mod 18446744073709551616) (c * 256))
                ltac:(vm_compute; reflexivity) b Hb) as E1.
  cbv beta in E1. apply Z.eqb_eq in E1. rewrite E1. clear E1.
  rewrite (lor_bytes a b) by lia.
  set (X := a + 256 * b). assert (XR : 0 <= X < 65536) by (subst X; lia). clearbody X.
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia.
  rewrite (bv_wrap32_smallU (X * 65533)) by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 30) with 1073741824.
  assert (Q : (X * 65533) / 1073741824 = X / 16385 /\ 0 <= X / 16385 <= 3).
  { pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as M1.
    pose proof (Z.div_mod X 16385 ltac:(lia)) as D2.
    pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
    set (q1 := (X * 65533) / 1073741824) in *. set (r1 := (X * 65533) mod 1073741824) in *.
    set (q2 := X / 16385) in *. set (r2 := X mod 16385) in *.
    clearbody q1 r1 q2 r2. lia. }
  destruct Q as [Q QR]. rewrite Q.
  set (q := X / 16385) in *.
  rewrite (swrap32_id q) by lia. rewrite (Z.mod_small q 18446744073709551616) by lia.
  rewrite (Z.shiftl_mul_pow2 q 14) by lia. rewrite (Z.mod_small (q * 2 ^ 14) 18446744073709551616) by lia.
  rewrite (lor_pow2 14 q q) by lia.
  pose proof (Z.div_mod X 16385 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
  fold q in D2. change (2 ^ 14) with 16384 in *.
  rewrite (swrap32_id (X - (q + q * 16384))) by lia.
  rewrite (Z.mod_small (X - (q + q * 16384)) 18446744073709551616) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** the value in a0 (a function of the two bytes [a] [b]) is [(a + 256 * b) mod 16385]: EQ, by [mod16385_clang], else by
    the 65536 cases *)
Ltac a0_mod16385 a b Ra Rb EQ :=
  match goal with
  | |- context [Z_to_bv 64 (?E0 mod 65536)] =>
      let E := constr:(E0 mod 65536) in
      lazymatch E with context [a] => idtac end;
      lazymatch E with context [b] => idtac end;
      first [ assert (EQ : E = (a + 256 * b) mod 16385) by exact (mod16385_clang a b Ra Rb)
            | idtac "a0_mod16385: mod16385_clang did not match, 65536 cases";
              let f := eval pattern a, b in E in
              lazymatch f with
              | ?g _ _ =>
                  pose proof (two_bytes_mod16385 g ltac:(vm_compute; reflexivity) a b Ra Rb) as EQ;
                  cbv beta in EQ
              end ]
  end.

(** +0xc10: back from stage_bytes (a0 = n): s0 = n ; the two dsl_u8 calls (U_u8.dsl_u8_spec, built for r2 in w2) ; the
    u16 mod 16385 ; dlen := it at sp+264 ; slen := n at sp+1152 ; a0 = V ; at dsl_flag's entry
    (11-15 ou2_s1 + the first half of ou2_s1b, P_uncompressO_head.v l.110 / l.228) *)
Lemma uu2_s1 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (P : list byte) (w1 w2 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= n < 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  mv_prog v + mv_prog_len v <= SP ->
  rw_cells psegs m (SP + 264) [C8 w1] -> rw_cells psegs m (SP + 1152) [C8 w2] ->
  (forall (m' : word -> option byte) (z9 z11 z12 z13 : word),
     VAT psegs m' (SP + 504) (set_pc v (u16_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 (u16_val v P mod 16385))] -> rw_cells psegs m' (SP + 1152) [C8 (Z_to_bv 64 n)] ->
     munch [(SP + 504 + 16, SP + 504 + 24); (SP + 264, SP + 272); (SP + 1152, SP + 1160)] m m' ->
     wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) z9 (Z_to_bv 64 (SP + 504))
                      z11 z12 z13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB NR V PB MI PRE PLO W1 W2 K.
  unfold P_UU_RET_STAGE, P_UU_RET_FLAG in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
  unfold zu64 in Rpc, Rfe, Rpg.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 504 + 16, SP + 504 + 24); (SP + 264, SP + 272); (SP + 1152, SP + 1160)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 #1 *)
  zstep. zstep. zstep.
  call (dsl_u8_spec (SP + 504) v P); [exact V| exact PB| exact MI| exact PRE|].
  clear V. rewrite u8_val_obyte, u8_pc_obyte with (payload := P) in *. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) P (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) P (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
  rename PC into V. clear POST. rename MI0 into MI.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 #2 *)
  zstep. zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v1 := vv) in V end.
  call (dsl_u8_spec (SP + 504) v1 P); [exact V| exact PB| exact MI| |].
  { subst v1. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v1. rewrite u8_val_obyte, u8_pc_obyte with (payload := P) in *. vmcbn. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) P pc1) as [b pc2] eqn:H2. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) P pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
  rename PC into V. clear POST. rename MI0 into MI.
  vat_open V.
  (* slliw a0,a0,8 ; lui a1,16 ; or a0,a0,s1 ; addiw a1,a1,-3 ; mul a1,a0,a1 ; srliw a2,a1,30 ; srli a1,a1,30 ;
     slli a1,a1,14 ; or a1,a1,a2 ; subw a0,a0,a1 ; slli a0,a0,48 ; srli a0,a0,48 *)
  do 6 zstep.
  do 6 zstep.
  a0_mod16385 a b R1 R2 EQ.
  (* sd a0,264(sp) ; sd s0,1152(sp) ; add a0,sp,504 ; jal dsl_flag *)
  zstep. zstep. zstep. zstep.
  rewrite EQ in *. clear EQ.
  assert (EU : u16_val v P = a + 256 * b) by (unfold u16_val, u16_fun; rewrite H1, H2; reflexivity).
  assert (EP : u16_pc v P = pc2) by (unfold u16_pc, u16_fun; rewrite H1, H2; reflexivity).
  rewrite EU, EP in K.
  eapply K; first [ eassumption | (vat_close; eassumption) ].
Qed.

(** +0xc68: back from dsl_flag (a0 = two, 0 or 1): the call's arguments (a0 = sc_out, a1 = sp+264, a2 = sc_in), then
    uncompress (a3 = n, by value) or uncompress2 (a3 = sp+1152) (11-15 the second half of ou2_s1b) *)
Lemma uu2_s1b : forall (Q : machine_state -> Prop) (SP tw sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> (tw = 0 \/ tw = 1) -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* two = 0: uncompress(sc_out, &dlen, sc_in, n) *)
  (tw = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_UNC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) x8 (Z_to_bv 64 sout) x15 x16 x17
                      (Z_to_bv 64 tw) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_uncompress) fc None m (seg_rom psegs))) ->
  (* two = 1: uncompress2(sc_out, &dlen, sc_in, &slen) *)
  (tw = 1 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_UNC2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 sout) x15 x16 x17
                      (Z_to_bv 64 tw) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_uncompress2) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 tw) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_FLAG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB TW SIR SOR MI SI SO K0 K1.
  unfold P_UU_RET_FLAG, P_UU_RET_UNC, P_UU_RET_UNC2, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,8(s8) ; ld a4,16(s8) ; mv s2,a0 ; add a1,sp,264 ; bnez a0 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct TW as [T0|T1].
  - subst tw. br_f B0. try clear B0.
    (* j +0x2228 ; mv a0,a4 ; mv a3,s0 ; jal uncompress *)
    zstep. zstep. zstep. zstep. exact (K0 eq_refl).
  - subst tw. br_t B0. try clear B0.
    (* add a3,sp,1152 ; mv a0,a4 ; jal uncompress2 *)
    zstep. zstep. zstep. exact (K1 eq_refl).
Qed.

(** +0x2234: back from uncompress (a0 = rc): s1 = rc ; a4 = n ; the fmt ; a0 = V ; a2 = two ; a3 = n ; a5 = rc ;
    jal dsl_note (11-15 ou2_s2u) *)
Lemma uu2_s2u : forall (Q : machine_state -> Prop) (SP : Z) (n two rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_UU_FMT)
                   two n n rc x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_UNC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_UU_RET_UNC, P_UU_RET_NOTE, P_UU_FMT in *.
  (* mv s1,a0 ; mv a4,s0 ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; mv a5,s1 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** +0xc8c: back from uncompress2 (a0 = rc): a4 = slen' (sp+1152) ; s1 = rc ; j +0x223c ; the fmt ; a0 = V ; a2 = two ;
    a3 = n ; a5 = rc ; jal dsl_note (11-15 ou2_s2u2) *)
Lemma uu2_s2u2 : forall (Q : machine_state -> Prop) (SP sl : Z) (n two rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sl < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 1152) [C8 (Z_to_bv 64 sl)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_UU_FMT)
                   two n (Z_to_bv 64 sl) rc x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_UNC2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SLR MI SLC K. unfold P_UU_RET_UNC2, P_UU_RET_NOTE, P_UU_FMT in *.
  (* ld a4,1152(sp) ; mv s1,a0 ; j +0x223c ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; mv a5,s1 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** (11-15 P_uncompressO_head.land64_nz2, restated) *)
Lemma land64_nz2U : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

(** the same in the [mod 2^64] form zstep leaves for [bnez] on the r2 pin *)
Lemma mod64_nzU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r R NZ. change 18446744073709551616 with (2^64). destruct (Z.lt_ge_cases r 0) as [L|G].
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

(** +0x2258: back from the note: rc <> 0 or dlen' > 16384 -> +0x23d8 (the snez) ; else dsl_report(V, "  out", 0, sc_out,
    dlen') (11-15 ou2_s3) *)
Lemma uu2_s3 : forall (Q : machine_state -> Prop) (SP rcz dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^31 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (~ (rcz = 0 /\ dl <= 16384) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (if rcz =? 0 then 16384 else bv_unsigned x10))
                      x11 x12 x13 (Z_to_bv 64 (if rcz =? 0 then dl else bv_unsigned x14)) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_UU_TAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 -> dl <= 16384 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 P_UU_OUT) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dl) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI DLC SO KF KR.
  unfold P_UU_RET_NOTE, P_UU_RET_REP, P_UU_TAIL, P_UU_OUT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* bnez s1 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* ld a4,264(sp) ; lui a0,0x4 ; bltu a0,a4 *)
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
    + br_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,16(s8) ; auipc a0 ; add a1,"  out" ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(first [ apply (land64_nz2U rcz); [lia| exact RNZ| exact B0]
                           | apply (mod64_nzU rcz); [lia| exact RNZ| exact B0] ]). all: try clear B0.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    try rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

(** +0x2280: back from the report: keep(V, K_RAW, sc_out, dlen') (keep returns to +0x23bc) (11-15 ou2_s4) *)
Lemma uu2_s4 : forall (Q : machine_state -> Prop) (SP dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^31 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UU_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 1)
                   (Z_to_bv 64 sout) (Z_to_bv 64 dl) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_REP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI DLC SO K.
  unfold P_UU_RET_REP, P_UU_RET_KEEP, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; ld a3,264(sp) ; add a0,sp,504 ; li a1,1 ; j +0x23b8 ; jal keep *)
  do 6 zstep. exact K.
Qed.

(** +0x23bc: back from keep: j +0x23d8 *)
Lemma uu2_s4r : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_TAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_UU_RET_KEEP, P_UU_TAIL in *.
  zstep. exact K.
Qed.

(** +0x23d8: snez s10,s1 ; j +0x2944 (11-15 ou2_s5, the flag now in s10) *)
Lemma uu2_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UU_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_UU_TAIL, P_ACCT in *.
  (* snez s10,s1 *)
  zstep.
  lazymatch goal with |- context [Z.b2z (0 <? ?E)] =>
    replace (Z.b2z (0 <? E)) with (if rcz =? 0 then 0 else 1);
    [ (* j +0x2944 *) zstep; exact K
    | destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|];
      assert (EE : E = rcz mod 18446744073709551616)
        by first [ reflexivity
                 | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ];
      try rewrite EE;
      pose proof (mod64_nzU rcz ltac:(lia) NE) as L;
      pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as MB;
      replace (0 <? rcz mod 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity ]
  end.
Qed.

(* ===================== PART 2: the top ===================== *)
(*                              segment U_A02 (UBSan arm 2, uncompress) CORE = the port of the 11-15 D17b/DP/Sp/P_uncompressO.v
   uncompress_O (l.113-1012, the same steps in the same order) to the r2 UBSan pin, over the walk of SegUA02.U_A02_proof
   (uu2_s0 .. uu2_s5) and the sites of src/U_A02_top.v's Section. DRAFT: it needs the DU Tr2/Sp twins of       's layer
   (PA_lib, PA_minvR, PA_minvRS, PA_model, P_aflag;      same names as the DP twins) and is compiled when they are built.
   r2 UBSan changes (each marked (* U: *) in place):
   - frame: V @SPF+504, dlen word @SPF+264 = the head of the line band (CB 240 @P_S_OFF; 11-15: hn+S band CB 248 @288, dlen
     @296), slen word @SPF+1152 = the head of the locals band (11-15: 1184), saves @1208, frame 1312; DU pscratch has five
     bands (scr CB 48 @SPF, CB 32 @SPF+64, CB 8 @SPF+144, line, locals);
   - the u16 is read by two CALLED dsl_u8 (uu2_s1, over the built U_u8.dsl_u8_spec) and dsl_flag is CALLED
     (dsl_flag_spec_r2) where the plain pin inlines both (11-15 ou2_s1 / ou2_s1b); the walk window W45 gains dsl_flag's 16
     stack bytes below SPF;
   - the rc flag is s10 (11-15 s11); the tail is acct_from_tailK_r2 / tail_generic_r2 (      's DU sites);
   - the sites: zc_libDP_r2 (zc_libDU: zc_uncompress / zc_uncompress2, ZC_STACK_U), stage_siteP_stmt_r2, keep_siteO_stmt_r2,
     note_siteG_r2 / report_siteGP_r2 (called with librep hp LR_FRAME LR_VM TW as 11-15 called note_siteG LIB hpP ...). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D A12D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_minvR PA_hnO P_infO_lib PA_minvRS.   (* PA_hnO: presP_weakenO (         's DU twin) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zc_libDP_r2 stage_consts_r2 stage_siteP_stmt_r2
     keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2 dsl_flag_spec_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A02.   (* the fixed statement U_A02_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** an arena block's two header cells (11-15 P_uncompressO.v:67-75, restated there from P_infpush) *)
Lemma arena_chain_cellU {rc : runConstT} : forall m head ar LA b A sz, arena_chain psegs m head ar LA -> In (b, A, sz) LA ->
  exists nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
Proof.
  intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin; cbn in CH, Hin;
    try contradiction.
  destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
  - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
  - exact (IH nx LA b A sz CH' Hin).
Qed.

(** U: the DU P_aflag exports sites/du/dsl_flag_spec_r2: one flag_val / flag_vmc for the model and the site *)

(** (11-15 P_uncompressO_head.land1_cases, restated) *)
Lemma land1_casesU : forall x, Z.land x 1 = 0 \/ Z.land x 1 = 1.
Proof.
  intros x. rewrite Z.land_ones with (n := 1) by lia. change (2 ^ 1) with 2.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.
Qed.

(** small pure lemmas restated locally (           ), copied from          's                  (lines 126-231), which cites
    their 11-15 sources (P_infO_lib.v:85-139, P_arm_lib.v:75-77, PA_mut.v:135-156 / 217-234, PA_a26.v:40-43 / 66-80 /
    194-195); image-free; switched to the built twins when        builds them *)
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(** stated over       's note_siteG_r2.vnote_d_r2 (the 11-15 PA_model.vnote_d body word for word), whose post the arm reads *)
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
(** 11-15 D17b/DP/Sp/P_arm_lib.v:75-77 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
(** 11-15 D17b/DP/Sp/PA_mut.v:217-227, 230-234 (A26_model) and :135-156 (u16_two_u8, u16_sim); 11-15 D17b/DP/Sp/PA_a26.v:40-43,
    66-80, 194-195 (H_bounded / A26_sim): the bounded u16 of the flag-clear branch. Local (   ) until       's Tr2/Sp/PA_mut and
    Tr2/Sp/PA_a26 are built; the same names and texts. *)
Lemma upd_pr_upd : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans : forall (d1 d2 d3 : DS), prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma u16D_prstep : forall (d : DS), prstep d (snd (u16D d)).
Proof.
  intros d. unfold u16D. pose proof (u8D_prstep d) as A. destruct (u8D d) as [a d1]. cbn [snd] in A.
  pose proof (u8D_prstep d1) as B. destruct (u8D d1) as [b d2]. cbn [snd] in B |- *. eapply prstep_trans; eauto.
Qed.
Definition DSL_BUF_MAX : Z := 65536.
Definition cap_clamp (cap : Z) : Z := if DSL_BUF_MAX <? cap then DSL_BUF_MAX else cap.
Definition bounded_val (v : vmc) (payload : list byte) (cap : Z) : Z := (u16_val v payload) mod (cap_clamp cap + 1).
Lemma boundedD_prstep : forall cap (d : DS), prstep d (snd (boundedD cap d)).
Proof. intros cap d. unfold boundedD. pose proof (u16D_prstep d) as A. destruct (u16D d) as [x d1]. exact A. Qed.
Section SimU02.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).
  Lemma u16_two_u8 : forall c P,
    u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P /\ u16_pc c P = u8_pc (set_pc c (u8_pc c)).
  Proof.
    intros c P. unfold u16_val, u16_pc, u16_fun. rewrite !(u8_val_obyte _ P), !(u8_pc_obyte _ P). vmcbn.
    destruct (obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.
  Lemma u16_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u16D d) = u16_val c (to_bytes (d_prog d)) /\ REL (snd (u16D d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (u16D d)) /\ dkeep d (snd (u16D d)).
  Proof.
    intros d c R WF. unfold u16D.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1). destruct (u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (u8_sim hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. replace (set_pc c (u8_pc (set_pc c (u8_pc c)))) with (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) by reflexivity.
    exact R2.
  Qed.
  Lemma bounded_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d ->
    Z.of_N (fst (boundedD cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
    /\ REL (snd (boundedD cap d)) (set_pc c (u16_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (boundedD cap d)) /\ dkeep d (snd (boundedD cap d)).
  Proof.
    intros cap d c R WF. unfold boundedD, bounded_val, cap_clamp.
    pose proof (u16_sim d c R WF) as (A & R1 & W1 & K1). destruct (u16D d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _]. fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    unfold DSL_BUF_MAX. change (DslState.DSL_BUF_MAX Lz) with 65536%N.
    destruct (N.ltb_spec 65536 cap); [replace (65536 <? Z.of_N cap) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (65536 <? Z.of_N cap) with false by (symmetry; apply Z.ltb_ge; lia)];
      rewrite N2Z.inj_mod, Z2N.id, ?N2Z.inj_add by lia; cbn [Z.of_N]; reflexivity.
  Qed.
End SimU02.

(** the note line's length and byte facts (11-15 D17b/DP/Sp/PA_a26.v:470-490, image-free;    ) *)
(* (the hex8 cases of the 11-15 tactics are dropped: arm 2's note line has no %x) *)
Ltac line_bytes := unfold nl; repeat first [apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                                            | apply bytes_ok_app| apply bytes_ok_cons; [Lia.lia|]].
Ltac line_len :=
  unfold zlength, nl; cbv delta [DslBytes.byte];
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  | |- context [sdecZ ?v] =>
      let X := fresh "L" in pose proof (sdecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (sdecZ v); intros
  end;
  repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; Lia.lia.

(** a closed side goal in its own constant (abstract), unless it has an evar *)
Tactic Notation "ab" tactic3(tac) := first [ abstract tac | tac ].

(** three adjacent byte cells as one (         's local helper rw_cells_merge3, P_A02_proof.v l.116-125, RULING       stated
    over variable sizes so the arm's Qed never checks a cbn cast over the concrete 16384-byte sc_out terms) *)
Lemma rw_cells_merge3 : forall m A (a b c : nat) (x y z : list byte),
  rw_cells psegs m A [CB a x; CB b y; CB c z] -> rw_cells psegs m A [CB (a + (b + c)) (x ++ y ++ z)].
Proof.
  intros m A a b c x y z H.
  pose proof (rw_cells_merge psegs m A [] [CB a x; CB b y; CB c z] [] H) as X.
  cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes app Nat.add] in X.
  rewrite !app_nil_r, !Nat.add_0_r in X. exact X.
Qed.

Section ArmU2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : LR_VM_law librep.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  Hypothesis TW : towrite_stmt.
  Hypothesis zc_libDP_r2 : zc_libDU.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z2 : zstepD 2%N = ZArmsGen.op_uncompress raw_malloc raw_free ps_so set_so_ps.
  (**      the budget lift's two model facts *)
  Hypothesis BK2 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.
  Hypothesis BKK2 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.

  (** the accounting at the end of either branch (11-15 l.553-558 / l.650-656 / l.908-913 / l.1005-1011, factored):
      from the arm's last memory m4, D-state d4 and rc, the tail runs to arm_postP *)
  Lemma tailU : forall F d d4 m m4 st4 c4 rcv (FR4 : bvmap 5 word) (fc4 : bv 32) rcz
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    rcv = rc_okZ rcz -> -2^31 <= rcz < 2^31 -> 0 <= rcv <= 2 ->
    MINVC F d4 st4 m4 c4 -> pscratch F m4 -> presP F (winArmP F) m m4 -> dinv d4 -> arm_frame d d4 -> frm0 fc4 ->
    x21 = Z_to_bv 64 2 -> rcv = (if rcz =? 0 then 0 else 1) ->
    evt psegs (arm_postP librep hp F 2%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 2%N) rcv d4) st4)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END))
               x26 (Z_to_bv 64 1) x28 x29 x30 x31)
          FR4 (Z_to_bv 64 P_UU_TAIL) fc4 None m4 (seg_rom psegs)).
  Proof.
    intros F d d4 m m4 st4 c4 rcv FR4 fc4 rcz x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31
           AOK NOK NLE NSK ERC RC RCB MC4 PSCR4 PRA4 DI4 AF4 FRM4 -> E01.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 2%N d d4 m m4 st4 c4 rcv AOK NOK NLE NSK RCB MC4 PSCR4 PRA4 DI4 AF4)
      as (WFC & V4 & MEMI4 & SP0 & SPB & PRIME & TK).
    unfold wz in *.
    eapply (uu2_s5 _ rcz m4 FR4 fc4); [exact RC|].
    rewrite <- E01.
    (* U: at P_ACCT the register file is the loop's (plregs), op 2 in s5, rc in s10 *)
    unfold wz.
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c4 FR4 fc4 WFC m4 2 rcv); [lia| exact RCB| exact V4| exact PRIME| exact MEMI4|].
    exact (TK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR4 fc4 FRM4).
  Qed.

  (** uncompress2_tailU: the tail of core c14 (U_A02_core.v          l.853-1163) as a named lemma (             for          ,
                 ; form agreed with           the hypotheses the tail uses, in context order, with their context names; a
      let-bound name is a variable and its equation). Generated by                                      from a Show dump. *)
  Lemma uncompress2_tailU :
    forall (F : actxP)
      (d : DS)
      (st : PState)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB0b : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (sc3 : list byte)
      (SB0c : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
      (hl : list byte)
      (loc : list byte)
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (LA : list block)
      (LBL : list block)
      (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (P : list byte)
      (EP : P = to_bytes (d_prog d))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (T1 : zt_in_ok (d_t d) = true)
      (T2 : zt_out_ok (d_t d) = true)
      (T3 : zt_dict_ok (d_t d) = true)
      (T4 : zt_win_ok (d_t d) = true)
      (p1 : bptr)
      (p2 : bptr)
      (A1 : Z)
      (A2 : Z)
      (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      (inb : list Z)
      (d3 : DS)
      (m3 : mem)
      (c3 : vmc)
      (MF03 : mf 0 d d3)
      (n : Z)
      (En : n = zlength inb)
      (ILEN : n <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3)
      (WM3 : wmono psegs m m3)
      (PR03 : presP F (winVP F) m m3)
      (NR : 0 <= n <= 8192)
      (J3P : d_prog d3 = d_prog d)
      (J3C : d_cfg d3 = d_cfg d)
      (J3F : d_fe d3 = d_fe d)
      (J3H : d_h d3 = d_h d)
      (J3T : d_t d3 = d_t d)
      (J3A : d_arena d3 = d_arena d)
      (J3B : d_blocks d3 = d_blocks d)
      (J3S : d_sched32 d3 = d_sched32 d)
      (J3N : d_alloc_n d3 = d_alloc_n d)
      (J3OB : d_out_bytes d3 = d_out_bytes d)
      (J3OW : d_out_written d3 = d_out_written d)
      (J3DG : d_digest d3 = d_digest d)
      (J3TE : d_terse d3 = d_terse d)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (BAND3 : PCONSTS_any F m3)
      (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (F31 : mv_prog c3 = ac_pay F)
      (F32 : mv_prog_len c3 = zlength (d_prog d3))
      (F33 : mv_pc c3 = d_pc d3)
      (F34 : mv_op_off c3 = d_op_off d3)
      (F35 : mv_frame_end c3 = d_fe d3)
      (F3rest : mv_cfg c3 = ac_cfg F /\ mv_cfg_len c3 = zlength (d_cfg d3) /\ mv_repeats c3 = d_repeats d3 /\ mv_terse c3 = zb (d_terse d3) /\ mv_step_max c3 = d_step_max d3 /\ mv_budget c3 = d_budget d3 /\ mv_steps c3 = d_steps d3 /\ mv_n_ok c3 = d_n_ok d3 /\ mv_n_liberr c3 = d_n_liberr d3 /\ mv_n_skip c3 = d_n_skip d3 /\ mv_saw_liberr c3 = zb (d_saw_liberr d3) /\ mv_last_rc c3 = d_last_rc d3 /\ mv_n_chk c3 = d_n_chk d3 /\ mv_n_fail c3 = d_n_fail d3 /\ mv_failed c3 = zb (d_failed d3) /\ mv_alloc_base c3 = d_alloc_base d3 /\ mv_out_bytes c3 = d_out_bytes d3 /\ mv_out_written c3 = d_out_written d3 /\ mv_digest c3 = d_digest d3 /\ mv_rng c3 = d_rng d3 /\ mv_live c3 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c3) /\ mv_bits c3 = d_bits d3 /\ mv_nbits c3 = d_nbits d3)
      (PC3 : d_pc d3 <= d_fe d3)
      (d4 : DS)
      (c4 : vmc)
      (Ec4 : c4 = set_pc c3 (u16_pc c3 P))
      (MF34 : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (d5 : DS)
      (KF5 : Z.b2z true = flag_val c4 P)
      (EF5 : flagD d4 = (true, d5))
      (c5 : vmc)
      (Ec5 : c5 = flag_vmc c4 P)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5 : vm_wf d5)
      (K4P : d_prog d4 = d_prog d3)
      (MF45 : mf 0 d4 d5)
      (DI5 : dinv d5)
      (dl : Z)
      (Edl : dl = u16_val c3 P mod 16385)
      (h2 : list byte)
      (Eh2 : h2 = firstn 232 (skipn 8 hl))
      (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (l1 : list byte)
      (El1 : l1 = firstn 48 (skipn 8 loc))
      (SL1 : rw_cells psegs m (ac_sp F + 1160) [CB 48 l1])
      (T13 : zt_in_ok (d_t d3) = true)
      (T23 : zt_out_ok (d_t d3) = true)
      (T33 : zt_dict_ok (d_t d3) = true)
      (T43 : zt_win_ok (d_t d3) = true)
      (LA03 : list block)
      (p1' : bptr)
      (p2' : bptr)
      (p3' : bptr)
      (p4' : bptr)
      (A3' : Z)
      (A4' : Z)
      (j1' : list byte)
      (j2' : list byte)
      (j3' : list byte)
      (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1'])
      (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
      (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))])
      (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3'])
      (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3))
      (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3))
      (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2)
      (UB : 0 <= u16_val c3 P < 2 ^ 16)
      (z9 : word)
      (m5 : mem)
      (V5 : VAT psegs m5 (ac_sp F + 504) c5)
      (W45 : list (Z * Z))
      (EW45 : W45 = [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 1152, ac_sp F + 1160); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); ( ac_sp F - 16, ac_sp F)])
      (MU35 : munch W45 m3 m5)
      (WM35 : wmono psegs m3 m5)
      (TWC : Z.land (flag_bits c4 P) 1 = 0 \/ Z.land (flag_bits c4 P) 1 = 1)
      (TWR : flag_val c4 P = 0 \/ flag_val c4 P = 1)
      (FV1 : flag_val c4 P = 1)
      (E5P : d_prog d5 = d_prog d3)
      (E5C : d_cfg d5 = d_cfg d3)
      (E5F : d_fe d5 = d_fe d3)
      (E5H : d_h d5 = d_h d3)
      (E5T : d_t d5 = d_t d3)
      (E5A : d_arena d5 = d_arena d3)
      (E5B : d_blocks d5 = d_blocks d3)
      (E5S : d_sched32 d5 = d_sched32 d3)
      (E5N : d_alloc_n d5 = d_alloc_n d3)
      (E5OB : d_out_bytes d5 = d_out_bytes d3)
      (E5OW : d_out_written d5 = d_out_written d3)
      (E5DG : d_digest d5 = d_digest d3)
      (E5TE : d_terse d5 = d_terse d3)
      (DLR : 0 <= dl <= 16384)
      (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil)))))))
      (DSThi : rw_cells psegs m5 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')])) [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))])
      (ALN5 : 0 <= d_alloc_n d5 < 2 ^ 31)
      (rcv : Z)
      (out : list Z)
      (dlen' : Z)
      (slen' : Z)
      (d6 : DS)
      (st6 : PState)
      (ms6 : machine_state)
      (PO : zc_postu d5 st (ac_lb F ++ LA3 ++ LBL3) m5 (ac_lo F) (ac_ab F) (A2 + 16) dl (ac_sp F + 264) (ac_sp F + 1152) (Z_to_bv 64 P_UU_RET_UNC2) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 n) z9 (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 2)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) rcv out dlen' slen' d6 st6 ms6),
    implM psegs ((znote ps_so set_so_ps (s "uncompress two=" ++ sdecZ 1 ++ s " in=" ++ udecZ n ++ s " used=" ++ udecZ slen' ++ s " rc=" ++ sdecZ rcv ++ nl);;; (if (rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s "  out") rcv out;;; keepD raw_malloc raw_free K_RAW out else ret ());;; ret (rc_okZ rcv)) d6) st6 (fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 2) r.1 r.2) st' (arm_postP librep hp F 2 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') ms6.
  Proof.
    intros F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P EP IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n En ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 Ec4 MF34 PC4 d5 KF5 EF5 c5 Ec5 REL5 WF5 K4P MF45 DI5 dl Edl h2 Eh2 SH2 l1 El1 SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 EW45 MU35 WM35 TWC TWR FV1 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO.
    unfold zc_postu in PO. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
        destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                        & OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
        rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
        specialize (SLC6 ltac:(clear - CE AL ALO AH; lia)).
        (* ---- the D-state after the call: the tick counter only ---- *)
        pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
        destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
        assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
        assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45) as Xa; pose proof (mf_fe _ _ _ MF45) as Xb; clear - Xa Xb PC4; lia).
        assert (MF6 : mf 5 d d6).
        { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
          eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                            rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
        assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4; unfold flag_vmc; vmcbn; split; reflexivity).
        destruct EAR5 as [EAR5 EHV5].
        set (S2 := [(A2 + 16, A2 + 16400)]).
        assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
        { (unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by (clear - A16; lia);
          rewrite skipn_app, skipn_all2 by (clear - A16; lia); replace (length LA03 + 1 - length LA03)%nat with 1%nat by (clear - A16; lia); inlst). }
        assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
        assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold P_SAVES_OFF. repeat constructor; cbn; lia.
          - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
            unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X ALO; lia.
            + right. clear - X ALO; unfold P_SAVES_OFF; lia.
            + left. right. right. exact X. }
        Ltac zcx_outU2 := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]].
        assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
        { unfold VAT in *. eapply rpres_rw_cells; [exact PR6| exact V5| left; unfold P_V_OFF; clear - ALO; lia|].
          rewrite vcells_size. unfold P_V_OFF, VSIZE.
          zcx_outU2; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
        { unfold PDSL_STATICS in *.
          assert (SCC5 : rw_cells psegs m5 (AddrU.d_dsl_alloc_armed + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| subst W45; cbn; clear - CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
          cbn. zcx_outU2; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
        assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
        { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
          { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35| rewrite cs8192O; subst W45; cbn; clear - B1 B4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192O; cbn; lia]|].
          rewrite cs8192O. zcx_outU2; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
        assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                           [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
        { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
          cbn [cells_size csize Nat.add]. zcx_outU2; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
        assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
        { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
          { rewrite ELA3 in ND. replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]) with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
            rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
            exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
          assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
          { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35| rewrite cs32768U; subst W45; cbn; clear - Y1 Y4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
          rewrite cs32768U. zcx_outU2; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
        assert (SCR6 : scratch_ok m6 d6 LA3).
        { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
          exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
          split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
          split; [| exact J36].
          cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
          assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                              CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
            replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl)) by (zlen; clear - OL OB DLR; lia).
            exact DSThi6. }
          cbn [app] in DST6'.
          pose proof (rw_cells_merge3 m6 (A2 + 16) _ _ _ _ _ _ DST6') as X.
          assert (E16384' : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat)
            by (transitivity (Z.to_nat 16384); [clear - OL OB DLR; zlen; lia| vm_compute; reflexivity]).
          rewrite E16384' in X. exact X. }
        (* U: the DU constant band has three pieces (bands C, A, B): one disjointness fact each (DU PA_minv.pconsts_transport) *)
        assert (BAND6 : PCONSTS_any F m6).
        { pose proof (pconsts_transport F m3 m5 W45 BAND3 MU35 WM35 ltac:(subst W45; unfold P_BANDC_OFF; cbn; lia)
                        ltac:(subst W45; unfold P_BAND_OFF; cbn; lia) ltac:(subst W45; unfold P_BANDB_OFF; cbn; lia)) as (af5 & rp5 & PCC5 & PCA5 & PCB5).
          exists af5, rp5. unfold PCONSTS in *. split; [| split].
          - eapply rpres_rw_cells; [exact PR6| exact PCC5| left; unfold P_BANDC_OFF; clear - ALO; lia|].
            zcx_outU2; cbn in HaZ; unfold P_BANDC_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCA5| left; unfold P_BAND_OFF; clear - ALO; lia|].
            zcx_outU2; cbn in HaZ; unfold P_BAND_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCB5| left; unfold P_BANDB_OFF; clear - ALO; lia|].
            rewrite const_cellsB_size. zcx_outU2; cbn in HaZ; unfold P_BANDB_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (MC6 : MINVC F d6 st6 m6 c5).
        { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
            first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                  | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                  | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                  | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                  | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
        assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold armXW, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
            repeat (apply Forall_cons;
              [ first [ (right; cbn; clear - ALO; lia)
                      | (left; cbn; intros aZ HaZ; first [ (right; clear - HaZ; lia) | (left; unfold armX; left; clear - HaZ ALO; lia) ]) ] |]).
            apply Forall_nil.
          - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
            unfold zcX, armXW, armX, S2. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X; unfold P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF; lia.
            + right. clear - X; unfold P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF; lia.
            + left. right. right. exact X. }
        assert (PR06 : presP F (W2u F) m m6).
        { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
          exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
        (* U: the line band's tail (the 232 bytes after the dlen word), the rest of the locals, the slen word, sc_out's cell, at m6 *)
        assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SC36 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SB0c| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SL16 : rw_cells psegs m6 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SL1| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        pose proof SLC6 as SLW6.
        assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
        (* ==== +0x2234: back from uncompress: the note's arguments; the note ==== *)
        rewrite (ret_pc_even P_UU_RET_UNC2) by (unfold P_UU_RET_UNC2; cbn; lia).
        apply implM_prefix'.
        eapply (uu2_s2u2 _ (ac_sp F) slen' (Z_to_bv 64 n) (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 rcv) m6 FR6 fc6);
          [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact SLR| exact MI6| exact SLW6|].
        apply evt_done.
        rewrite FV1.
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
        assert (NR64 : 0 <= n < 2^64) by lia.
        assert (R00 : -2^31 <= 1 < 2^31) by lia.
        unfold P_UU_FMT.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_uncompress_two _ [PA_i 1; PA_lu n; PA_lu slen'; PA_i rcv] AddrU.a_target_run_68 [] []);
            [ exact AOK | exact MC6 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
            | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
            | vm_compute; reflexivity
            | cbn [args_static_r2 arg_static_r2 app]; split; [li17 R00|]; split; [luU NR64|]; split; [luU SLR|]; split; [li17 RCR| exact I]
            | unfold nl; apply zline_uncompress; lia
            | vm_compute; reflexivity
            | clear - A16; line_len
            | clear - A16; line_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - A16; lia
            | clear - OB6; lia
            | exact FC6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
        set (ln1 := s"uncompress two=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - A16; line_len).
        pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7).
        assert (DI7 : dinv (vnote_d_r2 true ln1 d6)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
        assert (MF7 : mf 6 d (vnote_d_r2 true ln1 d6)).
        { replace 6 with (5 + 1) by reflexivity. eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
        set (d7 := vnote_d_r2 true ln1 d6) in *.
        assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
        rewrite (ret_pc_even P_UU_RET_NOTE) by (unfold P_UU_RET_NOTE; cbn; lia).
        (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
        { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SC37 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rw_cells_transport; [exact SC36| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SL17 : rw_cells psegs m7 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rw_cells_transport; [exact SL16| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SLW7 : rw_cells psegs m7 (ac_sp F + 1152) [C8 (Z_to_bv 64 slen')]).
        { eapply rw_cells_transport; [exact SLW6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
        assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
        { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
          clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
        assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (subst d7; rewrite O7; clear - OB6 LL1; lia).
        assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
        (* ==== +0x2258: rc != 0 or dlen' > 16384: the snez at +0x23d8 | else the report ==== *)
        apply implM_prefix'. unfold wz.
        eapply (uu2_s3 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
          [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact RCR| exact DLR'| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
        * (* ===== no report: DSL_LIBERR (rc != 0) or DSL_OK with an over-long output ===== *)
          intros NRZ.
          destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
            apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
          apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
          destruct (hn_band_of_partsU F m7 (Z_to_bv 64 dlen') h2 DL7 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH27)) as [hl7 HN7].
          destruct (loc_band_of_partsU F m7 (Z_to_bv 64 slen') l1 SLW7 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL17)) as [loc7 LC7].
          pose proof (pscratch_W2u F m m7 scr sc2 AOK SB0 SB0b PR07 (ex_intro _ sc3 SC37) (ex_intro _ hl7 HN7) (ex_intro _ loc7 LC7)) as PSCR7.
          assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR07]).
          assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          eapply (tailU F d d7 m m7 st7 _ (rc_okZ rcv) FR7 fc7 rcv); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | exact RCR
                | exact RCB | exact MC7 | exact PSCR7 | exact PRA7 | exact DI7 | exact AF7 | exact FRM7 | idtac ].
        * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_RAW, sc_out, dlen'), DSL_OK ===== *)
          intros R0 DLE. subst rcv.
          destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
              change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
          apply evt_done. unfold P_UU_OUT.
          apply implMD_bind_assoc17.
          specialize (EDL6 eq_refl). subst dlen'.
          assert (OLR : 0 <= zlength out <= 16384) by lia.
          eapply implMD_bind.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrU.a_target_run_20 (A2 + 16) 0 []);
              [ exact AOK | exact MC7 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
              | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
              | vm_compute; reflexivity
              | cbn; lia
              | lia
              | exact OB | exact OUTB7 | clear - G1; lia | clear - G1 G4 G5 AH OLR; zlen; lia
              | exact OB7
              | exact FRM7 ]. }
          cbv beta. intros [] d8 st8 ms8 PO8.
          destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
          cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
          rewrite (ret_pc_even P_UU_RET_REP) by (unfold P_UU_RET_REP; cbn; lia).
          set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
          assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
          set (d8 := vnote_d_r2 true ln2 d7) in *.
          pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
          assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
          assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
          assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
          assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
          { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SC38 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
          { eapply rw_cells_transport; [exact SC37| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SL18 : rw_cells psegs m8 (ac_sp F + 1160) [CB 48 l1]).
          { eapply rw_cells_transport; [exact SL17| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SLW8 : rw_cells psegs m8 (ac_sp F + 1152) [C8 (Z_to_bv 64 slen')]).
          { eapply rw_cells_transport; [exact SLW7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OLR. lia. }
          pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
          (* ==== +0x2280: keep(V, K_RAW, sc_out, dlen') ==== *)
          apply implM_prefix'. unfold wz.
          eapply (uu2_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact DLR'| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
          apply evt_done. unfold P_UU_RET_KEEP.
          pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
          assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
          assert (EA2 : A2'' = A2).
          { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
            rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
          subst A2''. clear X5.
          change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
          eapply implMD_bind.
          { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_RAW out (A2 + 16) (pp2, A2, 16400));
              [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
              | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
              | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
              | left; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
              | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
              | cbn [blk_addr fst snd]; lia
              | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
              | vm_compute; reflexivity
              | exact FRM8 ]. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
          cbn [snd] in MC9, DI9, MF9.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
          destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH28)) as [hl8 HN8].
          destruct (loc_band_of_partsU F m8 (Z_to_bv 64 slen') l1 SLW8 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL18)) as [loc8 LC8].
          assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
          assert (SC39 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SC38| exact PR9| clear - A16; lia| cbn; clear - AAB AB47; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
          assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
          pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB0b PR09 (ex_intro _ sc3 SC39) (ex_intro _ hl8 HN9) (ex_intro _ loc8 LC9)) as PSCR9.
          assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
          assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
          assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
          assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          rewrite (ret_pc_even P_UU_RET_KEEP) by (unfold P_UU_RET_KEEP; cbn; lia).
          eapply (uu2_s4r _ m9 FR9 fc9).
          eapply (tailU F d d9 m m9 st9 c9 (rc_okZ 0) FR9 fc9 0); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | (clear - A16; lia)
                | exact RCB0 | exact MC9 | exact PSCR9 | exact PRA9 | exact DI9 | exact AF9 | exact FRM9 | idtac ].
  Qed.

  (** uncompress_tailU: the tail of core c14 (U_A02_core.v          l.1010-1320) as a named lemma (             for          ,
                 ; form agreed with           the hypotheses the tail uses, in context order, with their context names; a
      let-bound name is a variable and its equation). Generated by                                      from a Show dump. *)
  Lemma uncompress_tailU :
    forall (F : actxP)
      (d : DS)
      (st : PState)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr])
      (sc2 : list byte)
      (SB0b : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
      (sc3 : list byte)
      (SB0c : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
      (hl : list byte)
      (loc : list byte)
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (LA : list block)
      (LBL : list block)
      (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (P : list byte)
      (EP : P = to_bytes (d_prog d))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1312 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (T1 : zt_in_ok (d_t d) = true)
      (T2 : zt_out_ok (d_t d) = true)
      (T3 : zt_dict_ok (d_t d) = true)
      (T4 : zt_win_ok (d_t d) = true)
      (p1 : bptr)
      (p2 : bptr)
      (A1 : Z)
      (A2 : Z)
      (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      (inb : list Z)
      (d3 : DS)
      (m3 : mem)
      (c3 : vmc)
      (MF03 : mf 0 d d3)
      (n : Z)
      (En : n = zlength inb)
      (ILEN : n <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3)
      (WM3 : wmono psegs m m3)
      (PR03 : presP F (winVP F) m m3)
      (NR : 0 <= n <= 8192)
      (J3P : d_prog d3 = d_prog d)
      (J3C : d_cfg d3 = d_cfg d)
      (J3F : d_fe d3 = d_fe d)
      (J3H : d_h d3 = d_h d)
      (J3T : d_t d3 = d_t d)
      (J3A : d_arena d3 = d_arena d)
      (J3B : d_blocks d3 = d_blocks d)
      (J3S : d_sched32 d3 = d_sched32 d)
      (J3N : d_alloc_n d3 = d_alloc_n d)
      (J3OB : d_out_bytes d3 = d_out_bytes d)
      (J3OW : d_out_written d3 = d_out_written d)
      (J3DG : d_digest d3 = d_digest d)
      (J3TE : d_terse d3 = d_terse d)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (BAND3 : PCONSTS_any F m3)
      (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (F31 : mv_prog c3 = ac_pay F)
      (F32 : mv_prog_len c3 = zlength (d_prog d3))
      (F33 : mv_pc c3 = d_pc d3)
      (F34 : mv_op_off c3 = d_op_off d3)
      (F35 : mv_frame_end c3 = d_fe d3)
      (F3rest : mv_cfg c3 = ac_cfg F /\ mv_cfg_len c3 = zlength (d_cfg d3) /\ mv_repeats c3 = d_repeats d3 /\ mv_terse c3 = zb (d_terse d3) /\ mv_step_max c3 = d_step_max d3 /\ mv_budget c3 = d_budget d3 /\ mv_steps c3 = d_steps d3 /\ mv_n_ok c3 = d_n_ok d3 /\ mv_n_liberr c3 = d_n_liberr d3 /\ mv_n_skip c3 = d_n_skip d3 /\ mv_saw_liberr c3 = zb (d_saw_liberr d3) /\ mv_last_rc c3 = d_last_rc d3 /\ mv_n_chk c3 = d_n_chk d3 /\ mv_n_fail c3 = d_n_fail d3 /\ mv_failed c3 = zb (d_failed d3) /\ mv_alloc_base c3 = d_alloc_base d3 /\ mv_out_bytes c3 = d_out_bytes d3 /\ mv_out_written c3 = d_out_written d3 /\ mv_digest c3 = d_digest d3 /\ mv_rng c3 = d_rng d3 /\ mv_live c3 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c3) /\ mv_bits c3 = d_bits d3 /\ mv_nbits c3 = d_nbits d3)
      (PC3 : d_pc d3 <= d_fe d3)
      (d4 : DS)
      (c4 : vmc)
      (Ec4 : c4 = set_pc c3 (u16_pc c3 P))
      (MF34 : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (d5 : DS)
      (KF5 : Z.b2z false = flag_val c4 P)
      (EF5 : flagD d4 = (false, d5))
      (c5 : vmc)
      (Ec5 : c5 = flag_vmc c4 P)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5 : vm_wf d5)
      (K4P : d_prog d4 = d_prog d3)
      (MF45 : mf 0 d4 d5)
      (DI5 : dinv d5)
      (dl : Z)
      (Edl : dl = u16_val c3 P mod 16385)
      (h2 : list byte)
      (Eh2 : h2 = firstn 232 (skipn 8 hl))
      (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
      (l1 : list byte)
      (El1 : l1 = firstn 48 (skipn 8 loc))
      (SL1 : rw_cells psegs m (ac_sp F + 1160) [CB 48 l1])
      (T13 : zt_in_ok (d_t d3) = true)
      (T23 : zt_out_ok (d_t d3) = true)
      (T33 : zt_dict_ok (d_t d3) = true)
      (T43 : zt_win_ok (d_t d3) = true)
      (LA03 : list block)
      (p1' : bptr)
      (p2' : bptr)
      (p3' : bptr)
      (p4' : bptr)
      (A3' : Z)
      (A4' : Z)
      (j1' : list byte)
      (j2' : list byte)
      (j3' : list byte)
      (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1'])
      (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
      (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))])
      (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3'])
      (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3))
      (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3))
      (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2)
      (UB : 0 <= u16_val c3 P < 2 ^ 16)
      (z9 : word)
      (m5 : mem)
      (V5 : VAT psegs m5 (ac_sp F + 504) c5)
      (W45 : list (Z * Z))
      (EW45 : W45 = [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 1152, ac_sp F + 1160); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); ( ac_sp F - 16, ac_sp F)])
      (MU35 : munch W45 m3 m5)
      (WM35 : wmono psegs m3 m5)
      (SLW5 : rw_cells psegs m5 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)])
      (TWC : Z.land (flag_bits c4 P) 1 = 0 \/ Z.land (flag_bits c4 P) 1 = 1)
      (TWR : flag_val c4 P = 0 \/ flag_val c4 P = 1)
      (FV0 : flag_val c4 P = 0)
      (E5P : d_prog d5 = d_prog d3)
      (E5C : d_cfg d5 = d_cfg d3)
      (E5F : d_fe d5 = d_fe d3)
      (E5H : d_h d5 = d_h d3)
      (E5T : d_t d5 = d_t d3)
      (E5A : d_arena d5 = d_arena d3)
      (E5B : d_blocks d5 = d_blocks d3)
      (E5S : d_sched32 d5 = d_sched32 d3)
      (E5N : d_alloc_n d5 = d_alloc_n d3)
      (E5OB : d_out_bytes d5 = d_out_bytes d3)
      (E5OW : d_out_written d5 = d_out_written d3)
      (E5DG : d_digest d5 = d_digest d3)
      (E5TE : d_terse d5 = d_terse d3)
      (DLR : 0 <= dl <= 16384)
      (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil)))))))
      (DSThi : rw_cells psegs m5 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')])) [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))])
      (ALN5 : 0 <= d_alloc_n d5 < 2 ^ 31)
      (rcv : Z)
      (out : list Z)
      (dlen' : Z)
      (slen' : Z)
      (d6 : DS)
      (st6 : PState)
      (ms6 : machine_state)
      (PO : zc_postu d5 st (ac_lb F ++ LA3 ++ LBL3) m5 (ac_lo F) (ac_ab F) (A2 + 16) dl (ac_sp F + 264) 0 (Z_to_bv 64 P_UU_RET_UNC) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 n) z9 (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 2)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) rcv out dlen' slen' d6 st6 ms6),
    implM psegs ((znote ps_so set_so_ps (s "uncompress two=" ++ sdecZ 0 ++ s " in=" ++ udecZ n ++ s " used=" ++ udecZ n ++ s " rc=" ++ sdecZ rcv ++ nl);;; (if (rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s "  out") rcv out;;; keepD raw_malloc raw_free K_RAW out else ret ());;; ret (rc_okZ rcv)) d6) st6 (fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 2) r.1 r.2) st' (arm_postP librep hp F 2 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') ms6.
  Proof.
    intros F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P EP IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n En ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 Ec4 MF34 PC4 d5 KF5 EF5 c5 Ec5 REL5 WF5 K4P MF45 DI5 dl Edl h2 Eh2 SH2 l1 El1 SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 EW45 MU35 WM35 SLW5 TWC TWR FV0 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO.
    unfold zc_postu in PO. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
        destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                        & OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
        rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
        (* ---- the D-state after the call: the tick counter only ---- *)
        pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
        destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
        assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
        assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45) as Xa; pose proof (mf_fe _ _ _ MF45) as Xb; clear - Xa Xb PC4; lia).
        assert (MF6 : mf 5 d d6).
        { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
          eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                            rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
        assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4; unfold flag_vmc; vmcbn; split; reflexivity).
        destruct EAR5 as [EAR5 EHV5].
        set (S2 := [(A2 + 16, A2 + 16400)]).
        assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
        { (unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by (clear - A16; lia);
          rewrite skipn_app, skipn_all2 by (clear - A16; lia); replace (length LA03 + 1 - length LA03)%nat with 1%nat by (clear - A16; lia); inlst). }
        assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
        assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold P_SAVES_OFF. repeat constructor; cbn; lia.
          - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
            unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X ALO; lia.
            + exfalso. exact (X0 eq_refl).
            + left. right. right. exact X. }
        Ltac zcx_outU := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]];
          [ | | exfalso; exact (HXZ0 eq_refl) | ].
        assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
        { unfold VAT in *. eapply rpres_rw_cells; [exact PR6| exact V5| left; unfold P_V_OFF; clear - ALO; lia|].
          rewrite vcells_size. unfold P_V_OFF, VSIZE.
          zcx_outU; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
        { unfold PDSL_STATICS in *.
          assert (SCC5 : rw_cells psegs m5 (AddrU.d_dsl_alloc_armed + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| subst W45; cbn; clear - CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
          cbn. zcx_outU; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
        assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
        { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
          { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35| rewrite cs8192O; subst W45; cbn; clear - B1 B4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192O; cbn; lia]|].
          rewrite cs8192O. zcx_outU; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
        assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                           [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
        { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
          cbn [cells_size csize Nat.add]. zcx_outU; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
        assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
        { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
          { rewrite ELA3 in ND. replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]) with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
            rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
            exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
          assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
          { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35| rewrite cs32768U; subst W45; cbn; clear - Y1 Y4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
          rewrite cs32768U. zcx_outU; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
        assert (SCR6 : scratch_ok m6 d6 LA3).
        { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
          exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
          split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
          split; [| exact J36].
          cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
          assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                              CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
            replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl)) by (zlen; clear - OL OB DLR; lia).
            exact DSThi6. }
          cbn [app] in DST6'.
          pose proof (rw_cells_merge3 m6 (A2 + 16) _ _ _ _ _ _ DST6') as X.
          assert (E16384' : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat)
            by (transitivity (Z.to_nat 16384); [clear - OL OB DLR; zlen; lia| vm_compute; reflexivity]).
          rewrite E16384' in X. exact X. }
        (* U: the DU constant band has three pieces (bands C, A, B): one disjointness fact each (DU PA_minv.pconsts_transport) *)
        assert (BAND6 : PCONSTS_any F m6).
        { pose proof (pconsts_transport F m3 m5 W45 BAND3 MU35 WM35 ltac:(subst W45; unfold P_BANDC_OFF; cbn; lia)
                        ltac:(subst W45; unfold P_BAND_OFF; cbn; lia) ltac:(subst W45; unfold P_BANDB_OFF; cbn; lia)) as (af5 & rp5 & PCC5 & PCA5 & PCB5).
          exists af5, rp5. unfold PCONSTS in *. split; [| split].
          - eapply rpres_rw_cells; [exact PR6| exact PCC5| left; unfold P_BANDC_OFF; clear - ALO; lia|].
            zcx_outU; cbn in HaZ; unfold P_BANDC_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCA5| left; unfold P_BAND_OFF; clear - ALO; lia|].
            zcx_outU; cbn in HaZ; unfold P_BAND_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCB5| left; unfold P_BANDB_OFF; clear - ALO; lia|].
            rewrite const_cellsB_size. zcx_outU; cbn in HaZ; unfold P_BANDB_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (MC6 : MINVC F d6 st6 m6 c5).
        { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
            first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                  | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                  | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                  | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                  | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
        assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold armXW, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
            repeat (apply Forall_cons;
              [ first [ (right; cbn; clear - ALO; lia)
                      | (left; cbn; intros aZ HaZ; first [ (right; clear - HaZ; lia) | (left; unfold armX; left; clear - HaZ ALO; lia) ]) ] |]).
            apply Forall_nil.
          - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
            unfold zcX, armXW, armX, S2. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X; unfold P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF; lia.
            + exfalso. exact (X0 eq_refl).
            + left. right. right. exact X. }
        assert (PR06 : presP F (W2u F) m m6).
        { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
          exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
        (* U: the line band's tail (the 232 bytes after the dlen word), the rest of the locals, the slen word, sc_out's cell, at m6 *)
        assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SC36 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SB0c| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SL16 : rw_cells psegs m6 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SL1| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SLW6 : rw_cells psegs m6 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
        { eapply rpres_rw_cells; [exact PR6| exact SLW5| left; clear - ALO; lia| cbn; zcx_outU; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia]. }
        assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
        (* ==== +0x2234: back from uncompress: the note's arguments; the note ==== *)
        rewrite (ret_pc_even P_UU_RET_UNC) by (unfold P_UU_RET_UNC; cbn; lia).
        apply implM_prefix'.
        eapply (uu2_s2u _ (ac_sp F) (Z_to_bv 64 n) (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 rcv) m6 FR6 fc6).
        apply evt_done.
        rewrite FV0.
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
        assert (NR64 : 0 <= n < 2^64) by lia.
        assert (R00 : -2^31 <= 0 < 2^31) by lia.
        unfold P_UU_FMT.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_uncompress_two _ [PA_i 0; PA_lu n; PA_lu n; PA_i rcv] AddrU.a_target_run_68 [] []);
            [ exact AOK | exact MC6 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
            | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
            | vm_compute; reflexivity
            | cbn [args_static_r2 arg_static_r2 app]; split; [li17 R00|]; split; [luU NR64|]; split; [luU NR64|]; split; [li17 RCR| exact I]
            | unfold nl; apply zline_uncompress; lia
            | vm_compute; reflexivity
            | clear - A16; line_len
            | clear - A16; line_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - A16; lia
            | clear - OB6; lia
            | exact FC6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
        set (ln1 := s"uncompress two=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - A16; line_len).
        pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7).
        assert (DI7 : dinv (vnote_d_r2 true ln1 d6)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
        assert (MF7 : mf 6 d (vnote_d_r2 true ln1 d6)).
        { replace 6 with (5 + 1) by reflexivity. eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
        set (d7 := vnote_d_r2 true ln1 d6) in *.
        assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
        rewrite (ret_pc_even P_UU_RET_NOTE) by (unfold P_UU_RET_NOTE; cbn; lia).
        (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
        { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SC37 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]).
        { eapply rw_cells_transport; [exact SC36| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SL17 : rw_cells psegs m7 (ac_sp F + 1160) [CB 48 l1]).
        { eapply rw_cells_transport; [exact SL16| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SLW7 : rw_cells psegs m7 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
        { eapply rw_cells_transport; [exact SLW6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
        assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
        { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
          clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
        assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (subst d7; rewrite O7; clear - OB6 LL1; lia).
        assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
        (* ==== +0x2258: rc != 0 or dlen' > 16384: the snez at +0x23d8 | else the report ==== *)
        apply implM_prefix'. unfold wz.
        eapply (uu2_s3 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
          [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact RCR| exact DLR'| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
        * (* ===== no report: DSL_LIBERR (rc != 0) or DSL_OK with an over-long output ===== *)
          intros NRZ.
          destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
            apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
          apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
          destruct (hn_band_of_partsU F m7 (Z_to_bv 64 dlen') h2 DL7 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH27)) as [hl7 HN7].
          destruct (loc_band_of_partsU F m7 (Z_to_bv 64 n) l1 SLW7 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL17)) as [loc7 LC7].
          pose proof (pscratch_W2u F m m7 scr sc2 AOK SB0 SB0b PR07 (ex_intro _ sc3 SC37) (ex_intro _ hl7 HN7) (ex_intro _ loc7 LC7)) as PSCR7.
          assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR07]).
          assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          eapply (tailU F d d7 m m7 st7 _ (rc_okZ rcv) FR7 fc7 rcv); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | exact RCR
                | exact RCB | exact MC7 | exact PSCR7 | exact PRA7 | exact DI7 | exact AF7 | exact FRM7 | idtac ].
        * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_RAW, sc_out, dlen'), DSL_OK ===== *)
          intros R0 DLE. subst rcv.
          destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
              change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
          apply evt_done. unfold P_UU_OUT.
          apply implMD_bind_assoc17.
          specialize (EDL6 eq_refl). subst dlen'.
          assert (OLR : 0 <= zlength out <= 16384) by lia.
          eapply implMD_bind.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrU.a_target_run_20 (A2 + 16) 0 []);
              [ exact AOK | exact MC7 | apply rw_cells_nil17; clear - CE AL ALO AAB AB47; lia | cbn [cells_size]; rewrite Z.add_0_r; reflexivity | exact A16
              | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
              | vm_compute; reflexivity
              | cbn; lia
              | lia
              | exact OB | exact OUTB7 | clear - G1; lia | clear - G1 G4 G5 AH OLR; zlen; lia
              | exact OB7
              | exact FRM7 ]. }
          cbv beta. intros [] d8 st8 ms8 PO8.
          destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
          cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
          rewrite (ret_pc_even P_UU_RET_REP) by (unfold P_UU_RET_REP; cbn; lia).
          set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
          assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
          set (d8 := vnote_d_r2 true ln2 d7) in *.
          pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
          assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
          assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
          assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
          assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
          { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SC38 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
          { eapply rw_cells_transport; [exact SC37| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SL18 : rw_cells psegs m8 (ac_sp F + 1160) [CB 48 l1]).
          { eapply rw_cells_transport; [exact SL17| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SLW8 : rw_cells psegs m8 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
          { eapply rw_cells_transport; [exact SLW7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OLR. lia. }
          pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
          (* ==== +0x2280: keep(V, K_RAW, sc_out, dlen') ==== *)
          apply implM_prefix'. unfold wz.
          eapply (uu2_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact DLR'| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
          apply evt_done. unfold P_UU_RET_KEEP.
          pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
          assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
          assert (EA2 : A2'' = A2).
          { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
            rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
          subst A2''. clear X5.
          change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
          eapply implMD_bind.
          { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_RAW out (A2 + 16) (pp2, A2, 16400));
              [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
              | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
              | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
              | left; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
              | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
              | cbn [blk_addr fst snd]; lia
              | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
              | vm_compute; reflexivity
              | exact FRM8 ]. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
          cbn [snd] in MC9, DI9, MF9.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
          destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 272) by (unfold P_S_OFF; lia); exact SH28)) as [hl8 HN8].
          destruct (loc_band_of_partsU F m8 (Z_to_bv 64 n) l1 SLW8 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1160) by (unfold P_LOCALS_OFF; lia); exact SL18)) as [loc8 LC8].
          assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
          assert (SC39 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SC38| exact PR9| clear - A16; lia| cbn; clear - AAB AB47; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
          assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
            intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
          pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB0b PR09 (ex_intro _ sc3 SC39) (ex_intro _ hl8 HN9) (ex_intro _ loc8 LC9)) as PSCR9.
          assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
          assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
          assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
          assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          rewrite (ret_pc_even P_UU_RET_KEEP) by (unfold P_UU_RET_KEEP; cbn; lia).
          eapply (uu2_s4r _ m9 FR9 fc9).
          eapply (tailU F d d9 m m9 st9 c9 (rc_okZ 0) FR9 fc9 0); first [ exact AOK | exact NOK | exact NLE | exact NSK | reflexivity | (clear - A16; lia)
                | exact RCB0 | exact MC9 | exact PSCR9 | exact PRA9 | exact DI9 | exact AF9 | exact FRM9 | idtac ].
  Qed.



  Theorem uncompress_U : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    (* U: five scratch bands *)
    destruct PSCR as ((scr & SB0) & (sc2 & SB0b) & (sc3 & SB0c) & (hl & SB1) & (loc & SB2)). unfold P_S_OFF, P_LOCALS_OFF in SB1, SB2.
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI0 SCCr]. cbn [cells_size csize Nat.add] in SCCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCCr) as [SO0 _]. cbn [cells_size csize Nat.add] in SO0.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO0 by lia.
    clear SCCr.
    (* ---- the model: split off the accounting; the arm's own step is op_uncompress ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 2%N d) with (zstepD 2%N d).
    rewrite Z2. unfold ZArmsGen.op_uncompress.
    unfold arm_regsP. rewrite <- P_UU_ENTRY_arm. unfold wz in *.
    (* ==== t <- zget: both scratch buffers present ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.implMD_pure_bind.
    cbn [fst snd]. rewrite T1, T2. cbn [negb andb].
    (* ==== +0xbe4: the two NULL tests (never taken), stage_bytes's call ==== *)
    apply implM_prefix'.
    eapply (uu2_s0 _ (ac_sp F) (A1 + 16) (A2 + 16) m FR fc);
      [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| clear - B1 B4 AH; lia| clear - G1 G4 AH; lia| exact MEMI| exact SI0| exact SO0| | |].
    - intros Z0. exfalso. clear - Z0 B1. lia.
    - intros _ Z0. exfalso. clear - Z0 G1. lia.
    - intros _ _. apply evt_done.
      (* ==== inb <- stage SC_IN K_ZBUF (the DU stage site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d st m c (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR fc);
          [ exact AOK | exact MI | exact DI | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI0
          | clear - B1 B4 AH; lia | right; reflexivity
          | unfold STAGE_DEPTHP; clear - ALO; lia | lia
          | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K03 & MF03 & DI3
                       & ILEN & IBY & SRCB3 & MU3 & WM3 & PR03).
      rewrite (ret_pc_even P_UU_RET_STAGE) by (unfold P_UU_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      unfold STAGE_DEPTHP in MU3.
      set (n := zlength inb) in *.
      assert (NR : 0 <= n <= 8192) by (subst n; pose proof (zlength_nonneg' inb); zlen; lia).
      pose proof K03 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & PTOP3).
      pose proof REL3 as (F31 & F32 & F33 & F34 & F35 & F3rest).
      set (P := to_bytes (d_prog d)) in *.
      assert (PB3 : u8ro psegs m3 (mv_prog c3) P).
      { rewrite F31. unfold u8ro. subst P. rewrite <- J3P. exact PAY3. }
      assert (PRE3' : u8_pre (ac_sp F + 504) c3 P) by (subst P; rewrite <- J3P; exact PRE3).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF03); pose proof (mf_fe _ _ _ MF03); lia).
      assert (FOK3 : flag_ok c3).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WF3) as RB. pose proof (vw_nbits _ WF3) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
      (* ==== dl <- dsl_bounded Lz SC_OUT ;; two <- dsl_flag (the model) ==== *)
      eapply (implMD_run_bind _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
      pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d3 c3 REL3 WF3) as (BB & REL4 & WF4 & K34).
      rewrite J3P in BB, REL4. fold P in BB, REL4.
      destruct (boundedD SC_OUT d3) as [dlN d4] eqn:EB4. cbn [fst snd] in BB, REL4, WF4, K34 |- *.
      set (c4 := set_pc c3 (u16_pc c3 P)) in *.
      pose proof (boundedD_prstep SC_OUT d3) as PS4. rewrite EB4 in PS4. cbn [snd] in PS4.
      pose proof (prstep_mf _ _ PS4 PC3) as MF34.
      assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
      pose proof (prstep_dinv _ _ PS4 PC3 DI3) as DI4.
      eapply (implMD_run_bind OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_flag OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.flagD);
        [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.dsl_flag_run|].
      pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (KF5 & REL5 & WF5 & K45).
      pose proof K34 as (K4P & _). rewrite K4P, J3P in KF5, REL5. fold P in KF5, REL5.
      pose proof (flagD_mf d4 PC4) as MF45. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.flagD_dinv d4 DI4) as DI5.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.flagD d4) as [two d5] eqn:EF5. cbn [fst snd] in KF5, REL5, WF5, K45, MF45, DI5 |- *.
      set (c5 := flag_vmc c4 P) in *.
      assert (EDL : Z.of_N dlN = u16_val c3 P mod 16385) by (rewrite BB; unfold bounded_val, cap_clamp; reflexivity).
      assert (FOK4 : flag_ok c4) by (subst c4; unfold flag_ok in *; vmcbn; exact FOK3).
      pose proof (u16_pre_next (ac_sp F + 504) c3 P PRE3') as PRE4. fold c4 in PRE4.
      (* U: the dlen word SPF+264 (the head of the line band) and the slen word SPF+1152 (the head of the locals band) *)
      pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
      cbn [mk_CB_cells app] in SBs.
      lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
      pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h0 [CB 232 h2] SBs) as SBw.
      cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
      set (w264 := zjunk _) in SBw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [DLW SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
      replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
      clear SBw.
      pose proof (rw_cells_split_CB psegs m (ac_sp F + 1152) [] 56 loc [] [8; 48]%nat SB2 ltac:(reflexivity)) as SLs.
      cbn [mk_CB_cells app] in SLs.
      lazymatch type of SLs with rw_cells _ _ _ (CB 8 ?a :: CB 48 ?b :: _) => set (l0 := a) in SLs; set (l1 := b) in SLs end.
      pose proof (rw_cells_cb_words m (ac_sp F + 1152) [] 1 l0 [CB 48 l1] SLs) as SLw.
      cbn [zcells zjunks app map firstn skipn] in SLw. clear SLs.
      set (w1152 := zjunk _) in SLw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SLw) as [SLW SL1]. cbn [cells_size csize Nat.add] in SL1. change (Z.of_nat 8) with 8 in SL1.
      replace (ac_sp F + 1152 + 8) with (ac_sp F + 1160) in SL1 by lia.
      clear SLw.
      assert (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]).
      { eapply rw_cells_transport; [exact DLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (SLW3 : rw_cells psegs m3 (ac_sp F + 1152) [C8 (Z_to_bv 64 w1152)]).
      { eapply rw_cells_transport; [exact SLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      assert (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      (* the scratch blocks as m3's invariant names them: the same sc_in / sc_out payloads (the statics' cells) *)
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA03 & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI3' SCC3r]. cbn [cells_size csize Nat.add] in SCC3r.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3r) as [SO3' _]. cbn [cells_size csize Nat.add] in SO3'.
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO3' by lia. clear SCC3r.
      assert (IN1L3 : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      assert (IN2L3 : In (p2', A2', 16400) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (B1' & B2' & B3' & B4' & B5'). cbn in B1', B2', B3', B4', B5'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (G1' & G2' & G3' & G4' & G5'). cbn in G1', G2', G3', G4', G5'.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_eqO _ _ _ _ SIN3 SI3') as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - B1 B4 B1' B4' AH; lia). clear - E; lia. }
      assert (A2E : A2' = A2).
      { pose proof (rw_cells_C8_eqO _ _ _ _ SOU3 SO3') as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - G1 G4 G1' G4' AH; lia). clear - E; lia. }
      subst A1' A2'. clear SI3' SO3'.
      pose proof (scr_last_sep st (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ _ HP3 ELA3 ltac:(apply in_or_app; right; right; right; left; reflexivity)) as D12. cbn in D12.
      pose proof (u16_bounds (mv_frame_end c3) P (mv_pc c3) ltac:(destruct PRE3' as (_ & _ & _ & _ & _ & X & _); exact X)) as [UB _].
      fold (u16_val c3 P) in UB.
      (* ==== +0xc10: U: the two dsl_u8 calls, the mod, dlen and slen stored, at dsl_flag's entry (uu2_s1) ==== *)
      apply implM_prefix'. unfold wz.
      eapply (uu2_s1 _ (ac_sp F) n c3 P (Z_to_bv 64 w264) (Z_to_bv 64 w1152) m3 FR fc);
        [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| clear - NR; lia| unfold P_V_OFF in V3; exact V3| exact PB3| exact MEMI3| exact PRE3'
        | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | exact DLW3 | exact SLW3 |].
      intros m4 z9 z11' z12' z13' V4 PB4 MI4 DLW4 SLW4 MU34 WM34. fold c4 in V4.
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU34| exact WM34| cbn; lia]).
      (* ==== U: two <- dsl_flag: the site dsl_flag_spec_r2 at sp = SPF (writes V's cursor / bits / nbits and 16 bytes below sp) ==== *)
      eapply evt_cut.
      { eapply (dsl_flag_spec_r2 (ac_sp F) (ac_sp F + 504) c4 P (ac_lo F) m4 FR fc);
          [ exact V4 | subst c4; vmcbn; exact PB4 | exact MI4 | exact PRE4 | exact FOK4 | exact ST4 | lia | lia
          | subst c4; vmcbn; rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia ]. }
      intros ms5 PO5. unfold dsl_flag_post in PO5.
      destruct PO5 as (x1f & x11f & x12f & x13f & m5 & -> & MU45f & WM45f & MI5 & V5 & PB5 & ST5f).
      fold c5 in V5.
      rewrite (ret_pc_even P_UU_RET_FLAG) by (unfold P_UU_RET_FLAG; cbn; lia).
      set (W45 := [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 1152, ac_sp F + 1160);
                   (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)]).
      assert (MU45 : munch W45 m4 m5) by (eapply munch_weaken; [| exact MU45f]; unfold sub_fp, W45; cbn [outside]; intros; lia).
      assert (MU35 : munch W45 m3 m5).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, W45. cbn [outside]. intros; lia. }
      assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45f]).
      assert (DLW5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 (u16_val c3 P mod 16385))])
        by (eapply rw_cells_transport; [exact DLW4| exact MU45f| exact WM45f| cbn; lia]).
      assert (SLW5 : rw_cells psegs m5 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)])
        by (eapply rw_cells_transport; [exact SLW4| exact MU45f| exact WM45f| cbn; lia]).
      assert (SIN5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIN3| exact MU35| exact WM35|]. unfold PDSL_STATICS, W45. cbn. clear - CE ALO AL AH. lia. }
      assert (SOU5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOU3| exact MU35| exact WM35|]. unfold PDSL_STATICS, W45. cbn. clear - CE ALO AL AH. lia. }
      (* ---- the facts the library call needs at m5 (11-15 l.259-295, the window W45 of the UBSan walk) ---- *)
      assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
      assert (PAD0 : bytes_at psegs m3 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0])).
      { destruct (arena_chain_cellU _ _ _ _ _ _ _ CH3 IN1) as (nx & CC).
        pose proof (proj1 (rw_cells_app psegs m3 A1 [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
        change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
        pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
        replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
          by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
        apply bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
        replace (A1 + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A1 + 16 - 4) in ZB2 by (cbn; clear; lia).
        exact ZB2. }
      assert (SI0' : scr_ivs LA3 []) by (intros iv []).
      assert (WA35 : warm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) []).
      { subst W45. unfold P_SAVES_OFF. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|].
        apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
      pose proof (RHEAP_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35) as HP5.
      pose proof (allocinj_cells_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3) as AEF5.
      pose proof (errno_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3) as ERR5.
      pose proof (rauxv_ok_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(unfold P_SAVES_OFF; lia) AUX3) as AUX5.
      pose proof (prelro_cells0_frame_arm W45 (ac_lo F) (ac_sp F + P_SAVES_OFF) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3) as UR5.
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by exact ST5f.
      assert (SRC5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact SRCB3| exact MU35|]; subst W45; rewrite to_bytes_length; cbn; zlen;
          repeat split; try exact I; clear - B1 B4 CE ALO AL AH ILEN; lia. }
      assert (PAD5 : bytes_at psegs m5 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0])).
      { eapply bytes_at_transport; [exact PAD0| exact MU35|]. subst W45; cbn; repeat split; try exact I; clear - B1 B4 CE ALO AL AH; lia. }
      assert (DST5 : rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
      { eapply rw_cells_transport; [exact J23| exact MU35| exact WM35| rewrite cs16384O; subst W45; cbn; clear - G1 G4 CE ALO AL AH; lia]. }
      (* ==== +0xc68: U: the call's arguments, then uncompress (two = 0) or uncompress2 (two = 1) (uu2_s1b) ==== *)
      pose proof (land1_casesU (flag_bits c4 P)) as TWC.
      assert (TWR : flag_val c4 P = 0 \/ flag_val c4 P = 1) by (unfold flag_val; exact TWC).
      eapply (uu2_s1b _ (ac_sp F) (flag_val c4 P) (A1 + 16) (A2 + 16) m5 FR fc);
        [ clear - CE AL ALO AH; lia | clear - AAB AB47; lia | exact TWR | clear - B1 B4 AH; lia | clear - G1 G4 AH; lia | exact MI5 | exact SIN5 | exact SOU5 | | ].
      + (* ===== two = 0: uncompress(sc_out, &dlen, sc_in, n) ===== *)
        intros FV0.
        assert (TW0 : two = false) by (rewrite FV0 in KF5; destruct two; [cbv [Z.b2z] in KF5; discriminate KF5| reflexivity]).
        subst two. cbv beta iota.
        apply evt_done.
        rewrite EDL.
        assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
        pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
        assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
        set (dl := u16_val c3 P mod 16385) in *.
        assert (DLR : 0 <= dl <= 16384) by (subst dl; pose proof (Z.mod_pos_bound (u16_val c3 P) 16385 ltac:(lia)); lia).
        assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
          by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
        pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
        pose proof (vw_alloc_n _ WF5) as ALN5.
        (* ==== uncompress (the DU zc site, callee level, sp = SPF, &dlen = SPF+264) ==== *)
        eapply implMD_bind.
        { eapply ((zc_uncompress zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (ac_sp F + 264) (A1 + 16) dl inb (firstn (Z.to_nat dl) j2') errv3);
            rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
            first [ exact UR5 | exact PAD5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                  | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
          all: try (unfold ZC_STACK_U; clear - ALO; lia).
          all: try (clear - AAB AB47; lia).
          all: try (clear - A16; Z.div_mod_to_equations; lia).
          all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
          all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
          all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
          all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO CE AL; lia).
          all: try (clear - D12 NR DLR; lia).
          all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
          all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
          all: try (clear - G4 DLR CE AL ALO AAB; lia).
          all: try (clear - B4 NR CE AL ALO AAB; lia).
          all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
          all: fail "zside". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO.
        exact (uncompress_tailU F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P eq_refl IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n eq_refl ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 eq_refl MF34 PC4 d5 KF5 EF5 c5 eq_refl REL5 WF5 K4P MF45 DI5 dl eq_refl h2 eq_refl SH2 l1 eq_refl SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 eq_refl MU35 WM35 SLW5 TWC TWR FV0 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO).
      + (* ===== two = 1: uncompress2(sc_out, &dlen, sc_in, &slen) ===== *)
        intros FV1.
        assert (TW1 : two = true) by (rewrite FV1 in KF5; destruct two; [reflexivity| cbv [Z.b2z] in KF5; discriminate KF5]).
        subst two. cbv beta iota.
        apply evt_done.
        rewrite EDL.
        assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
        pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
        assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
        set (dl := u16_val c3 P mod 16385) in *.
        assert (DLR : 0 <= dl <= 16384) by (subst dl; pose proof (Z.mod_pos_bound (u16_val c3 P) 16385 ltac:(lia)); lia).
        assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
          by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
        pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
        pose proof (vw_alloc_n _ WF5) as ALN5.
        (* ==== uncompress2 (the DU zc site, callee level, sp = SPF, &dlen = SPF+264, &slen = SPF+1152) ==== *)
        eapply implMD_bind.
        { eapply ((zc_uncompress2 zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (ac_sp F + 264) (A1 + 16) (ac_sp F + 1152) dl inb (firstn (Z.to_nat dl) j2') errv3);
            rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
            first [ exact UR5 | exact PAD5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                  | exact DSTlo | exact DLW5 | exact SLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
          all: try (unfold ZC_STACK_U; clear - ALO; lia).
          all: try (clear - AAB AB47; lia).
          all: try (clear - A16; Z.div_mod_to_equations; lia).
          all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
          all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
          all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
          all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO CE AL; lia).
          all: try (clear - D12 NR DLR; lia).
          all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
          all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
          all: try (clear - G4 DLR CE AL ALO AAB; lia).
          all: try (clear - B4 NR CE AL ALO AAB; lia).
          all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
          all: fail "zside". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO.
        exact (uncompress2_tailU F d st m AOK scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK NB0 LA LBL HP P eq_refl IB1 IB2 IB3 A16 CE ALO AAB AB47 PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 p1 p2 A1 A2 IN1L IN2L inb d3 m3 c3 MF03 n eq_refl ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 eq_refl MF34 PC4 d5 KF5 EF5 c5 eq_refl REL5 WF5 K4P MF45 DI5 dl eq_refl h2 eq_refl SH2 l1 eq_refl SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 D12 UB z9 m5 V5 W45 eq_refl MU35 WM35 TWC TWR FV1 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO).
  Qed.

  (** THE SEGMENT:                's U_A02_stmt (= arm_stmtPxB 2), from uncompress_U by the x form and the budget lift
      (sites/du/ArmBud_r2.arm_stmtPxB_of0,    ) *)
  Theorem U_A02_stmt_proof : U_A02.U_A02_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A02.U_A02_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N); [| exact BK2| exact BKK2].
    apply arm_stmtPx_of. exact uncompress_U.
  Qed.
End ArmU2.
